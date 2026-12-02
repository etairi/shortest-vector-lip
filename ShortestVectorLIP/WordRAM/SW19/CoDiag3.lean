import ShortestVectorLIP.WordRAM.SW19.CoDiag2

/-!
# [SW19, Lemma 5] on the word RAM: the scans of the first transition of CL_Diag (M9, W3)

The first transition of CL_Diag (`diagStart`, `WordRAM/SW19/CoDiag.lean`) makes the tests of
`clDiag` (`A = ∅`, `|A| = 1`, `minOrbit D (liftV A) = liftV A`) and builds the focus sets it
needs. This file implements the four scans it uses, each on its own register file (the first
transition runs them in its bank, `WordRAM/SW19/CoDiag4.lean`). It proves no numbered statement of
[SW19] or of the paper.

* `DiagScanW` (12 registers): `|A|` and, for nonempty `A`, its least element `A.min'`
  (`diag_head?_vertexList`: the head of `vertexList A`). `time N = 12 N + 10`.
* `DiagLiftW` (12 registers): the focus `liftV A ⊆ Fin (n + n)` (`VSetAt`) from `A ⊆ Fin n`
  (`diag_mem_liftV_iff`). `time n = 12 (n + n) + 14`, `n + n + 1` cells.
* `DiagEqW` (12 registers): whether two sets of vertices of the same degree are equal (a word `0`
  or `1`). `time N = 12 N + 8`.
* `DiagSplitW` (16 registers): the two parts `{a ∈ A | v_a ∈ O}` and `{a ∈ A | v_a ∉ O}` of the
  focus (`diagOrbit`, `diagRest` for `O = minOrbit D (liftV A)`). `time n = 22 n + 20`,
  `2 n + 2` cells.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 LiftRepF

/-! ### Level F -/

section LevelF

variable {n : ℕ}

/-- **The least element of a nonempty focus** is the head of `vertexList A`. -/
theorem diag_head?_vertexList {A : Finset (Fin n)} (hA : A.Nonempty) :
    (vertexList A).head? = some (A.min' hA) := by
  have hm := (A.min' hA).isLt
  have h := head?_vertexList_of_first (S := A) hm (by simpa using A.min'_mem hA)
    (fun j hj hjA => by
      have := A.min'_le _ hjA
      rw [Fin.le_def] at this
      simp only at this
      omega)
  simpa using h

/-- **The points of `liftV A`**: the vertices of the first block whose index lies in `A`. -/
theorem diag_mem_liftV_iff {A : Finset (Fin n)} (i : Fin (n + n)) :
    i ∈ liftV A ↔ ∃ h : (i : ℕ) < n, (⟨i, h⟩ : Fin n) ∈ A := by
  rw [CLDiag.mem_liftV]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, by simpa using ha⟩
  · rintro ⟨h, hA⟩
    exact ⟨⟨i, h⟩, hA, Fin.ext (by simp)⟩

end LevelF

/-! ### `DiagScanW`: the size and the least element of the focus -/

namespace DiagScanW

/-- Input: the focus `A` (`VSetAt`; preserved). -/
abbrev pA : Fin 12 := 0
/-- Output: `|A|`. -/
abbrev cnt : Fin 12 := 1
/-- Output: the least element of `A` (for nonempty `A`). -/
abbrev first : Fin 12 := 2
/-- The degree. -/
abbrev n : Fin 12 := 3
/-- The index. -/
abbrev i : Fin 12 := 4
/-- Scratch. -/
abbrev t : Fin 12 := 5
/-- Constant one. -/
abbrev one : Fin 12 := 6
/-- Constant zero. -/
abbrev zero : Fin 12 := 7

/-- One vertex: count it if it lies in `A`, and keep the first one. -/
def body : Code .standard 12 := ram[
  t ← pA + one; t ← t + i; t ← *t;
  if t = one then [ if cnt = zero then [ first ← i ] else [ first ← first ]; cnt ← cnt + one ]
  else [ t ← t ];
  i ← i + one ]

/-- All vertices. -/
def loop : Code .standard 12 := .loop (.lt i n) body

/-- **The size and the least element of `A`.** -/
def program : Code .standard 12 := ram[
  one ← #1; zero ← #0; n ← *pA; cnt ← #0; first ← #0; i ← #0; ⟪loop⟫ ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 12 * N + 10

/-- The invariant after the vertices below `k`. -/
def Inv {N : ℕ} (A : Finset (Fin N)) (x₀ : Data 12) (k : ℕ) (y : Data 12) : Prop :=
  y.regs cnt = (preIn A k).length ∧ (∀ v, (preIn A k).head? = some v → y.regs first = v) ∧
    y.mem = x₀.mem ∧ ∀ r : Fin 12, r ≠ cnt → r ≠ first → r ≠ i → r ≠ t → y.regs r = x₀.regs r

theorem step {w N P f : ℕ} {A : Finset (Fin N)} {x₀ : Data 12} (hA : VSetAt w x₀.mem P A f)
    (hP : x₀.regs pA = P) (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0) (hfit : Fits w f)
    (y : Data 12) (hy : Inv A x₀ (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv A x₀ (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ycnt, yfirst, ym, yregs⟩ := hy
  have hAf := hA.1
  have yP : y.regs pA = P := by rw [yregs pA (by decide) (by decide) (by decide) (by decide), hP]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have yzero : y.regs zero = 0 := by
    rw [yregs zero (by decide) (by decide) (by decide) (by decide), hzero]
  have hflag : y.mem (P + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ A then 1 else 0 := by
    rw [ym]; exact hA.2.2 ⟨k, hlt⟩
  have hlen := length_preIn_le A k
  have f1 : Fits w (P + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  have f3 : Fits w ((preIn A k).length + 1) := hfit.of_le (by omega)
  have hpre := preIn_succ A hlt
  unfold body
  by_cases hkA : (⟨k, hlt⟩ : Fin N) ∈ A
  · rw [ite_eq_left hkA] at hflag hpre
    by_cases hc : (preIn A k).length = 0
    · have hnil : preIn A k = [] := List.length_eq_zero_iff.1 hc
      rw [hc] at ycnt
      wram_exec [yP, hk, hflag, yone, ycnt, yzero]
      refine ⟨⟨by wram_simp; rw [hpre, hnil]; rfl, fun v hv => ?_, by wram_simp [ym],
        fun r h₁ h₂ h₃ h₄ => by wram_simp; exact yregs r h₁ h₂ h₃ h₄⟩, by wram_simp⟩
      rw [hpre, hnil] at hv
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hv
      subst hv
      wram_simp
    · obtain ⟨a, l, hal⟩ : ∃ a l, preIn A k = a :: l := by
        cases h : preIn A k with
        | nil => rw [h] at hc; exact absurd rfl hc
        | cons a l => exact ⟨a, l, rfl⟩
      wram_exec [yP, hk, hflag, yone, yzero, ycnt, hc]
      refine ⟨⟨by wram_simp; rw [hpre, List.length_append, List.length_singleton],
        fun v hv => ?_, by wram_simp [ym],
        fun r h₁ h₂ h₃ h₄ => by wram_simp; exact yregs r h₁ h₂ h₃ h₄⟩, by wram_simp⟩
      rw [hpre, hal, List.cons_append, List.head?_cons] at hv
      wram_simp
      exact yfirst v (by rw [hal, List.head?_cons]; exact hv)
  · rw [ite_eq_right hkA] at hflag hpre
    rw [List.append_nil] at hpre
    wram_exec [yP, hk, hflag, yone]
    refine ⟨⟨by wram_simp; rw [hpre, ycnt], fun v hv => ?_, by wram_simp [ym],
      fun r h₁ h₂ h₃ h₄ => by wram_simp; exact yregs r h₁ h₂ h₃ h₄⟩, by wram_simp⟩
    rw [hpre] at hv
    wram_simp
    exact yfirst v hv

set_option maxHeartbeats 1000000 in
/-- **The size and the least element of the focus on the word RAM.** With `A` at `pA` (`VSetAt`,
degree `N`) below `f` and `f` fitting a word, the program leaves `|A|` in `cnt` and, for nonempty
`A`, the least element `A.min'` in `first`, within `time N` instructions; memory and `pA` are
unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} {A : Finset (Fin N)}
    (hA : VSetAt w x.mem (x.regs pA) A f) (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs cnt = A.card ∧
      (∀ hA : A.Nonempty, y.regs first = (A.min' hA : ℕ)) ∧ y.mem = x.mem ∧
      y.regs pA = x.regs pA := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pA = p := ⟨_, rfl⟩
  rw [hP] at hA
  have hAf := hA.1
  have hAN := hA.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hAN]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv A y₁ (y₁.regs i) y₁ := by
    rw [hy₁i]
    refine ⟨by subst hy₁; wram_simp; simp [preIn_zero], fun v hv => ?_, rfl,
      fun r _ _ _ _ => rfl⟩
    simp [preIn_zero] at hv
  obtain ⟨y₂, hy₂, ⟨y₂cnt, y₂first, y₂m, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (N := N) (T := 10)
      (Inv A y₁)
      (fun z hz => by
        rw [hz.2.2.2 n (by decide) (by decide) (by decide) (by decide)]
        subst hy₁; wram_simp [hAN])
      (step (x₀ := y₁) (by rw [show y₁.mem = x.mem by subst hy₁; rfl]; exact hA)
        (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
        hfit)
      (by omega) hI₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  rw [preIn_self] at y₂cnt y₂first
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, by rw [y₂cnt, length_vertexList],
    fun hne => y₂first _ (diag_head?_vertexList hne), by rw [y₂m]; subst hy₁; rfl, ?_⟩
  rw [y₂regs pA (by decide) (by decide) (by decide) (by decide)]
  subst hy₁
  wram_simp [hP]

end DiagScanW

/-! ### `DiagLiftW`: the focus inside the doubled ground set -/

namespace DiagLiftW

/-- Input: the focus `A ⊆ Fin n` (`VSetAt`; preserved). -/
abbrev pA : Fin 12 := 0
/-- The frontier. -/
abbrev frontier : Fin 12 := 1
/-- Output: `liftV A` (the initial frontier). -/
abbrev res : Fin 12 := 2
/-- The degree `n`. -/
abbrev n : Fin 12 := 3
/-- The degree `n + n`. -/
abbrev nn : Fin 12 := 4
/-- The index. -/
abbrev i : Fin 12 := 5
/-- Scratch. -/
abbrev t : Fin 12 := 6
/-- Scratch. -/
abbrev u : Fin 12 := 7
/-- Constant one. -/
abbrev one : Fin 12 := 8
/-- Constant zero. -/
abbrev zero : Fin 12 := 9

/-- One vertex of `Fin (n + n)`: the flag of `A` below `n`, `0` above. -/
def body : Code .standard 12 := ram[
  if i < n then [ t ← pA + one; t ← t + i; t ← *t ] else [ t ← zero ];
  u ← res + one; u ← u + i; *u ← t; i ← i + one ]

/-- All vertices. -/
def loop : Code .standard 12 := .loop (.lt i nn) body

/-- **The focus `liftV A`** at the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; zero ← #0; n ← *pA; nn ← n + n; res ← frontier; *res ← nn; i ← #0; ⟪loop⟫;
  t ← res + one; t ← t + nn; frontier ← t ]

/-- The instruction bound for the parameter `n`. -/
def time (n : ℕ) : ℕ := 12 * (n + n) + 14

/-- The flag of `u` in `liftV A`. -/
def liftE {n : ℕ} (A : Finset (Fin n)) (u : ℕ) : ℕ :=
  if h : u < n + n then (if (⟨u, h⟩ : Fin (n + n)) ∈ liftV A then 1 else 0) else 0

/-- The invariant after the vertices below `k` (output at `F`). -/
def Inv {n : ℕ} (A : Finset (Fin n)) (x₀ : Data 12) (F k : ℕ) (y : Data 12) : Prop :=
  (∀ u < k, y.mem (F + 1 + u) = liftE A u) ∧
    (∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + k) → y.mem a = x₀.mem a) ∧
    ∀ r : Fin 12, r ≠ i → r ≠ t → r ≠ u → y.regs r = x₀.regs r

theorem step {w n0 P F : ℕ} {A : Finset (Fin n0)} {x₀ : Data 12} (hA : VSetAt w x₀.mem P A F)
    (hP : x₀.regs pA = P) (hn : x₀.regs n = n0) (hres : x₀.regs res = F)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0) (hfit : Fits w (F + (n0 + n0) + 1))
    (y : Data 12) (hy : Inv A x₀ F (y.regs i) y) (hlt : y.regs i < n0 + n0) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv A x₀ F (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hdone, hrest, yregs⟩ := hy
  have hAf := hA.1
  have yP : y.regs pA = P := by rw [yregs pA (by decide) (by decide) (by decide), hP]
  have yn : y.regs n = n0 := by rw [yregs n (by decide) (by decide) (by decide), hn]
  have yres : y.regs res = F := by rw [yregs res (by decide) (by decide) (by decide), hres]
  have yone : y.regs one = 1 := by rw [yregs one (by decide) (by decide) (by decide), hone]
  have yzero : y.regs zero = 0 := by rw [yregs zero (by decide) (by decide) (by decide), hzero]
  have f1 : Fits w (F + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  by_cases hkn : k < n0
  · have f3 : Fits w (P + 1 + k) := hfit.of_le (by omega)
    have hflag : y.mem (P + 1 + k) = liftE A k := by
      rw [hrest _ (by omega), hA.2.2 ⟨k, hkn⟩, liftE, dite_eq_left hlt]
      by_cases hkA : (⟨k, hkn⟩ : Fin n0) ∈ A
      · rw [ite_eq_left hkA, ite_eq_left ((diag_mem_liftV_iff _).2 ⟨hkn, hkA⟩)]
      · rw [ite_eq_right hkA, ite_eq_right fun h => hkA (by
          obtain ⟨_, h'⟩ := (diag_mem_liftV_iff _).1 h; exact h')]
    obtain ⟨hc', hr'⟩ := prefix_write_step (e := liftE A) hdone hrest
      (z := Function.update y.mem (F + 1 + k) (liftE A k)) rfl
    wram_exec [hk, yn, hkn, yP, hflag, yres, yone]
    refine ⟨⟨fun v hv => ?_, fun a ha => ?_, fun r h₁ h₂ h₃ => ?_⟩, by wram_simp⟩
    · wram_simp; exact hc' v hv
    · wram_simp; exact hrest a (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃
  · have hzero' : (0 : ℕ) = liftE A k := by
      rw [liftE, dite_eq_left hlt, ite_eq_right fun h => hkn ((diag_mem_liftV_iff _).1 h).1]
    obtain ⟨hc', hr'⟩ := prefix_write_step (e := liftE A) hdone hrest
      (z := Function.update y.mem (F + 1 + k) (liftE A k)) rfl
    wram_exec [hk, yn, hkn, yzero, yres, yone]
    refine ⟨⟨fun v hv => ?_, fun a ha => ?_, fun r h₁ h₂ h₃ => ?_⟩, by wram_simp⟩
    · wram_simp; rw [hzero']; exact hc' v hv
    · wram_simp; exact hrest a (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃

set_option maxHeartbeats 1000000 in
/-- **The focus inside the doubled ground set on the word RAM.** With `A ⊆ Fin n` at `pA`
(`VSetAt`) below the frontier `f` and `f + (n + n) + 1` fitting a word, the program writes
`liftV A` (`VSetAt`, degree `n + n`) at `f` (left in `res`), within `time n` instructions; the
frontier ends at `f + (n + n) + 1`, memory below `f` and `pA` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {n0 f : ℕ} {A : Finset (Fin n0)} (hf : x.regs frontier = f)
    (hA : VSetAt w x.mem (x.regs pA) A f) (hfit : Fits w (f + (n0 + n0) + 1)) :
    ∃ y, ExecWithin w program x y (time n0) ∧ y.regs res = f ∧
      VSetAt w y.mem f (liftV A) (y.regs frontier) ∧ y.regs frontier = f + (n0 + n0) + 1 ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pA = x.regs pA := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pA = p := ⟨_, rfl⟩
  rw [hP] at hA
  have hAf := hA.1
  have hAN := hA.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fnn : Fits w (n0 + n0) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hAN, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv A y₁ f (y₁.regs i) y₁ := by
    rw [hy₁i]
    exact ⟨fun v hv => absurd hv (Nat.not_lt_zero _), fun a _ => rfl, fun r _ _ _ => rfl⟩
  have hm₁ : ∀ c, c ≠ f → y₁.mem c = x.mem c := fun c hc => by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨hdone, hrest, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := nn) (body := body) (N := n0 + n0) (T := 10)
      (Inv A y₁ f)
      (fun z hz => by
        rw [hz.2.2 nn (by decide) (by decide) (by decide)]
        subst hy₁; wram_simp)
      (step (x₀ := y₁) (VSetAt.frame hA fun a h₁ h₂ => hm₁ a (by omega))
        (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
        (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) hfit)
      (by omega) hI₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  have y₂res : y₂.regs res = f := by
    rw [y₂regs res (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have y₂nn : y₂.regs nn = n0 + n0 := by
    rw [y₂regs nn (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by
    rw [y₂regs one (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have y₂f : y₂.mem f = n0 + n0 := by rw [hrest _ (by omega)]; subst hy₁; wram_simp
  have hfit' : Fits w (f + 1) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂res, y₂nn, y₂one]
  refine ⟨by unfold time; omega, by wram_simp [y₂res], ?_, by wram_simp; omega, fun c hc => ?_, ?_⟩
  · wram_simp
    refine ⟨by omega, y₂f, fun v => ?_⟩
    rw [hdone v v.2, liftE, dite_eq_left v.2]
  · wram_simp
    rw [hrest c (by omega), hm₁ c (by omega)]
  · wram_simp
    rw [y₂regs pA (by decide) (by decide) (by decide)]
    subst hy₁
    wram_simp [hP]

end DiagLiftW

/-! ### `DiagEqW`: equality of two sets of vertices -/

namespace DiagEqW

/-- Input: the first set `X` (`VSetAt`; preserved). -/
abbrev pX : Fin 12 := 0
/-- Input: the second set `Y` (`VSetAt`; preserved). -/
abbrev pY : Fin 12 := 1
/-- Output: `0` if `X = Y`, else `1`. -/
abbrev neq : Fin 12 := 2
/-- The degree. -/
abbrev n : Fin 12 := 3
/-- The index. -/
abbrev i : Fin 12 := 4
/-- Scratch. -/
abbrev t : Fin 12 := 5
/-- Scratch. -/
abbrev u : Fin 12 := 6
/-- Constant one. -/
abbrev one : Fin 12 := 7

/-- One vertex: compare the flags. -/
def body : Code .standard 12 := ram[
  t ← pX + one; t ← t + i; t ← *t; u ← pY + one; u ← u + i; u ← *u;
  if t = u then [ t ← t ] else [ neq ← one ];
  i ← i + one ]

/-- All vertices. -/
def loop : Code .standard 12 := .loop (.lt i n) body

/-- **Equality of two sets of vertices.** -/
def program : Code .standard 12 := ram[ one ← #1; n ← *pX; neq ← #0; i ← #0; ⟪loop⟫ ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 12 * N + 8

/-- The invariant after the vertices below `k`. -/
def Inv {N : ℕ} (X Y : Finset (Fin N)) (x₀ : Data 12) (k : ℕ) (y : Data 12) : Prop :=
  (y.regs neq = 0 ↔ ∀ v (_ : v < k) (hN : v < N), ((⟨v, hN⟩ : Fin N) ∈ X ↔ ⟨v, hN⟩ ∈ Y)) ∧
    (y.regs neq = 0 ∨ y.regs neq = 1) ∧ y.mem = x₀.mem ∧
    ∀ r : Fin 12, r ≠ neq → r ≠ i → r ≠ t → r ≠ u → y.regs r = x₀.regs r

theorem step {w N P Q f : ℕ} {X Y : Finset (Fin N)} {x₀ : Data 12} (hX : VSetAt w x₀.mem P X f)
    (hY : VSetAt w x₀.mem Q Y f) (hP : x₀.regs pX = P) (hQ : x₀.regs pY = Q)
    (hone : x₀.regs one = 1) (hfit : Fits w f) (y : Data 12) (hy : Inv X Y x₀ (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv X Y x₀ (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yiff, y01, ym, yregs⟩ := hy
  have hXf := hX.1
  have hYf := hY.1
  have yP : y.regs pX = P := by
    rw [yregs pX (by decide) (by decide) (by decide) (by decide), hP]
  have yQ : y.regs pY = Q := by
    rw [yregs pY (by decide) (by decide) (by decide) (by decide), hQ]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have hfx : y.mem (P + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ X then 1 else 0 := by
    rw [ym]; exact hX.2.2 ⟨k, hlt⟩
  have hfy : y.mem (Q + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ Y then 1 else 0 := by
    rw [ym]; exact hY.2.2 ⟨k, hlt⟩
  have f1 : Fits w (P + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (Q + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (k + 1) := hfit.of_le (by omega)
  -- the condition after one more vertex
  have hsucc : (∀ v (_ : v < k + 1) (hN : v < N), ((⟨v, hN⟩ : Fin N) ∈ X ↔ ⟨v, hN⟩ ∈ Y)) ↔
      (∀ v (_ : v < k) (hN : v < N), ((⟨v, hN⟩ : Fin N) ∈ X ↔ ⟨v, hN⟩ ∈ Y)) ∧
        ((⟨k, hlt⟩ : Fin N) ∈ X ↔ ⟨k, hlt⟩ ∈ Y) := by
    constructor
    · intro h
      exact ⟨fun v hv hN => h v (by omega) hN, h k (by omega) hlt⟩
    · rintro ⟨h, hk'⟩ v hv hN
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact h v hv hN
      · exact hk'
  unfold body
  by_cases hkX : (⟨k, hlt⟩ : Fin N) ∈ X <;> by_cases hkY : (⟨k, hlt⟩ : Fin N) ∈ Y
  · rw [ite_eq_left hkX] at hfx
    rw [ite_eq_left hkY] at hfy
    wram_exec [yP, hk, hfx, yQ, hfy, yone]
    refine ⟨⟨?_, by wram_simp; exact y01, by wram_simp [ym],
      fun r h₁ h₂ h₃ h₄ => by wram_simp; exact yregs r h₁ h₂ h₃ h₄⟩, by wram_simp⟩
    wram_simp
    rw [yiff, hsucc]
    exact ⟨fun h => ⟨h, iff_of_true hkX hkY⟩, fun h => h.1⟩
  · rw [ite_eq_left hkX] at hfx
    rw [ite_eq_right hkY] at hfy
    wram_exec [yP, hk, hfx, yQ, hfy, yone]
    refine ⟨⟨?_, Or.inr (by wram_simp), by wram_simp [ym],
      fun r h₁ h₂ h₃ h₄ => by wram_simp; exact yregs r h₁ h₂ h₃ h₄⟩, by wram_simp⟩
    wram_simp
    rw [hsucc]
    exact ⟨fun h => absurd h (by simp), fun h => absurd (h.2.1 hkX) hkY⟩
  · rw [ite_eq_right hkX] at hfx
    rw [ite_eq_left hkY] at hfy
    wram_exec [yP, hk, hfx, yQ, hfy, yone]
    refine ⟨⟨?_, Or.inr (by wram_simp), by wram_simp [ym],
      fun r h₁ h₂ h₃ h₄ => by wram_simp; exact yregs r h₁ h₂ h₃ h₄⟩, by wram_simp⟩
    wram_simp
    rw [hsucc]
    exact ⟨fun h => absurd h (by simp), fun h => absurd (h.2.2 hkY) hkX⟩
  · rw [ite_eq_right hkX] at hfx
    rw [ite_eq_right hkY] at hfy
    wram_exec [yP, hk, hfx, yQ, hfy, yone]
    refine ⟨⟨?_, by wram_simp; exact y01, by wram_simp [ym],
      fun r h₁ h₂ h₃ h₄ => by wram_simp; exact yregs r h₁ h₂ h₃ h₄⟩, by wram_simp⟩
    wram_simp
    rw [yiff, hsucc]
    exact ⟨fun h => ⟨h, iff_of_false hkX hkY⟩, fun h => h.1⟩

set_option maxHeartbeats 1000000 in
/-- **Equality of two sets of vertices on the word RAM.** With `X` at `pX` and `Y` at `pY`
(`VSetAt`, degree `N`) below `f` and `f` fitting a word, the program leaves in `neq` the word `0`
if `X = Y` and `1` otherwise, within `time N` instructions; memory and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} {X Y : Finset (Fin N)}
    (hX : VSetAt w x.mem (x.regs pX) X f) (hY : VSetAt w x.mem (x.regs pY) Y f) (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time N) ∧ (y.regs neq = 0 ↔ X = Y) ∧
      (y.regs neq = 0 ∨ y.regs neq = 1) ∧ y.mem = x.mem ∧ y.regs pX = x.regs pX ∧
      y.regs pY = x.regs pY := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pX = p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pY = p := ⟨_, rfl⟩
  rw [hP] at hX
  rw [hQ] at hY
  have hXf := hX.1
  have hXN := hX.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hXN]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hI₁ : Inv X Y y₁ (y₁.regs i) y₁ := by
    rw [hy₁i]
    refine ⟨⟨fun _ v hv => absurd hv (Nat.not_lt_zero _), fun _ => by subst hy₁; wram_simp⟩,
      Or.inl (by subst hy₁; wram_simp), rfl, fun r _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂iff, y₂01, y₂m, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (N := N) (T := 10)
      (Inv X Y y₁)
      (fun z hz => by
        rw [hz.2.2.2 n (by decide) (by decide) (by decide) (by decide)]
        subst hy₁; wram_simp [hXN])
      (step (x₀ := y₁) (by rw [em₁]; exact hX) (by rw [em₁]; exact hY)
        (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp [hQ]) (by subst hy₁; wram_simp)
        hfit)
      (by omega) hI₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, ?_, y₂01, by rw [y₂m, em₁], ?_, ?_⟩
  · rw [y₂iff]
    constructor
    · intro h
      ext v
      exact h v v.2 v.2
    · rintro rfl v _ _
      exact Iff.rfl
  · rw [y₂regs pX (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hP]
  · rw [y₂regs pY (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hQ]

end DiagEqW

/-! ### `DiagSplitW`: the two parts of the focus -/

namespace DiagSplitW

/-- Input: the focus `A ⊆ Fin n` (`VSetAt`; preserved). -/
abbrev pA : Fin 16 := 0
/-- Input: a set `O ⊆ Fin (n + n)` (`VSetAt`; preserved). -/
abbrev pO : Fin 16 := 1
/-- The frontier. -/
abbrev frontier : Fin 16 := 2
/-- Output: `{a ∈ A | v_a ∈ O}` (the initial frontier). -/
abbrev res1 : Fin 16 := 3
/-- Output: `{a ∈ A | v_a ∉ O}`. -/
abbrev res2 : Fin 16 := 4
/-- The degree `n`. -/
abbrev n : Fin 16 := 5
/-- The index. -/
abbrev i : Fin 16 := 6
/-- The flag of `A`. -/
abbrev t : Fin 16 := 7
/-- The flag of `O`. -/
abbrev u : Fin 16 := 8
/-- Address scratch. -/
abbrev s : Fin 16 := 9
/-- Constant one. -/
abbrev one : Fin 16 := 10
/-- Constant zero. -/
abbrev zero : Fin 16 := 11
/-- The first flag written. -/
abbrev a1 : Fin 16 := 12
/-- The second flag written. -/
abbrev a2 : Fin 16 := 13

/-- One vertex `a < n`: the flags of `a ∈ A ∧ v_a ∈ O` and `a ∈ A ∧ v_a ∉ O`. -/
def body : Code .standard 16 := ram[
  t ← pA + one; t ← t + i; t ← *t; u ← pO + one; u ← u + i; u ← *u;
  if t = one then [ if u = one then [ a1 ← one; a2 ← zero ] else [ a1 ← zero; a2 ← one ] ]
  else [ a1 ← zero; a2 ← zero ];
  s ← res1 + one; s ← s + i; *s ← a1; s ← res2 + one; s ← s + i; *s ← a2; i ← i + one ]

/-- All vertices. -/
def loop : Code .standard 16 := .loop (.lt i n) body

/-- **The two parts of the focus** at the frontier. -/
def program : Code .standard 16 := ram[
  one ← #1; zero ← #0; n ← *pA; res1 ← frontier; *res1 ← n; t ← res1 + one; res2 ← t + n;
  *res2 ← n; i ← #0; ⟪loop⟫; t ← res2 + one; t ← t + n; frontier ← t ]

/-- The instruction bound for the parameter `n`. -/
def time (n : ℕ) : ℕ := 22 * n + 20

/-- The part `{a ∈ A | v_a ∈ O}`. -/
abbrev part1 {n : ℕ} (A : Finset (Fin n)) (O : Finset (Fin (n + n))) : Finset (Fin n) :=
  A.filter fun a => Fin.castAdd n a ∈ O

/-- The part `{a ∈ A | v_a ∉ O}`. -/
abbrev part2 {n : ℕ} (A : Finset (Fin n)) (O : Finset (Fin (n + n))) : Finset (Fin n) :=
  A.filter fun a => Fin.castAdd n a ∉ O

/-- The invariant after the vertices below `k` (outputs at `F` and `G`). -/
def Inv {n : ℕ} (A : Finset (Fin n)) (O : Finset (Fin (n + n))) (x₀ : Data 16) (F G k : ℕ)
    (y : Data 16) : Prop :=
  (∀ v (_ : v < k) (hn : v < n),
      y.mem (F + 1 + v) = (if (⟨v, hn⟩ : Fin n) ∈ part1 A O then 1 else 0) ∧
      y.mem (G + 1 + v) = (if (⟨v, hn⟩ : Fin n) ∈ part2 A O then 1 else 0)) ∧
    (∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + k) → ¬(G + 1 ≤ a ∧ a < G + 1 + k) → y.mem a = x₀.mem a) ∧
    ∀ r : Fin 16, r ≠ i → r ≠ t → r ≠ u → r ≠ s → r ≠ a1 → r ≠ a2 → y.regs r = x₀.regs r

set_option maxHeartbeats 2000000 in
theorem step {w n0 P Q F : ℕ} {A : Finset (Fin n0)} {O : Finset (Fin (n0 + n0))} {x₀ : Data 16}
    (hA : VSetAt w x₀.mem P A F) (hO : VSetAt w x₀.mem Q O F) (hP : x₀.regs pA = P)
    (hQ : x₀.regs pO = Q) (hr1 : x₀.regs res1 = F) (hr2 : x₀.regs res2 = F + n0 + 1)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0) (hfit : Fits w (F + 2 * n0 + 2))
    (y : Data 16) (hy : Inv A O x₀ F (F + n0 + 1) (y.regs i) y) (hlt : y.regs i < n0) :
    ∃ z, ExecWithin w body y z 20 ∧ Inv A O x₀ F (F + n0 + 1) (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hdone, hrest, yregs⟩ := hy
  have hAf := hA.1
  have hOf := hO.1
  have yP : y.regs pA = P := by
    rw [yregs pA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP]
  have yQ : y.regs pO = Q := by
    rw [yregs pO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hQ]
  have yr1 : y.regs res1 = F := by
    rw [yregs res1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr1]
  have yr2 : y.regs res2 = F + n0 + 1 := by
    rw [yregs res2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr2]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have yzero : y.regs zero = 0 := by
    rw [yregs zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hzero]
  have hfa : y.mem (P + 1 + k) = if (⟨k, hlt⟩ : Fin n0) ∈ A then 1 else 0 := by
    rw [hrest _ (by omega) (by omega)]; exact hA.2.2 ⟨k, hlt⟩
  have hfo : y.mem (Q + 1 + k) = if Fin.castAdd n0 (⟨k, hlt⟩ : Fin n0) ∈ O then 1 else 0 := by
    rw [hrest _ (by omega) (by omega)]; exact hO.2.2 (Fin.castAdd n0 ⟨k, hlt⟩)
  have f1 : Fits w (P + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (Q + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (F + n0 + 1 + 1 + k) := hfit.of_le (by omega)
  have f4 : Fits w (k + 1) := hfit.of_le (by omega)
  have hm1 : ∀ v (hv : v < n0), ((⟨v, hv⟩ : Fin n0) ∈ part1 A O ↔
      (⟨v, hv⟩ : Fin n0) ∈ A ∧ Fin.castAdd n0 (⟨v, hv⟩ : Fin n0) ∈ O) := fun v hv =>
    Finset.mem_filter
  have hm2 : ∀ v (hv : v < n0), ((⟨v, hv⟩ : Fin n0) ∈ part2 A O ↔
      (⟨v, hv⟩ : Fin n0) ∈ A ∧ Fin.castAdd n0 (⟨v, hv⟩ : Fin n0) ∉ O) := fun v hv =>
    Finset.mem_filter
  unfold body
  by_cases hkA : (⟨k, hlt⟩ : Fin n0) ∈ A <;>
    by_cases hkO : Fin.castAdd n0 (⟨k, hlt⟩ : Fin n0) ∈ O
  · rw [ite_eq_left hkA] at hfa
    rw [ite_eq_left hkO] at hfo
    have e1 : (if (⟨k, hlt⟩ : Fin n0) ∈ part1 A O then 1 else 0) = 1 :=
      ite_eq_left ((hm1 k hlt).2 ⟨hkA, hkO⟩)
    have e2 : (if (⟨k, hlt⟩ : Fin n0) ∈ part2 A O then 1 else 0) = 0 :=
      ite_eq_right fun h => ((hm2 k hlt).1 h).2 hkO
    wram_exec [yP, hk, hfa, yQ, hfo, yone, yzero, yr1, yr2]
    refine ⟨⟨fun v hv hn => ?_, fun a h₁ h₂ => ?_, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · obtain ⟨d1, d2⟩ := hdone v hv hn
        exact ⟨by wram_simp; exact d1, by wram_simp; exact d2⟩
      · exact ⟨by wram_simp; exact e1.symm, by wram_simp; exact e2.symm⟩
    · wram_simp; exact hrest a (by omega) (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃ h₄ h₅ h₆
  · rw [ite_eq_left hkA] at hfa
    rw [ite_eq_right hkO] at hfo
    have e1 : (if (⟨k, hlt⟩ : Fin n0) ∈ part1 A O then 1 else 0) = 0 :=
      ite_eq_right fun h => hkO ((hm1 k hlt).1 h).2
    have e2 : (if (⟨k, hlt⟩ : Fin n0) ∈ part2 A O then 1 else 0) = 1 :=
      ite_eq_left ((hm2 k hlt).2 ⟨hkA, hkO⟩)
    wram_exec [yP, hk, hfa, yQ, hfo, yone, yzero, yr1, yr2]
    refine ⟨⟨fun v hv hn => ?_, fun a h₁ h₂ => ?_, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · obtain ⟨d1, d2⟩ := hdone v hv hn
        exact ⟨by wram_simp; exact d1, by wram_simp; exact d2⟩
      · exact ⟨by wram_simp; exact e1.symm, by wram_simp; exact e2.symm⟩
    · wram_simp; exact hrest a (by omega) (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃ h₄ h₅ h₆
  · rw [ite_eq_right hkA] at hfa
    rw [ite_eq_left hkO] at hfo
    have e1 : (if (⟨k, hlt⟩ : Fin n0) ∈ part1 A O then 1 else 0) = 0 :=
      ite_eq_right fun h => hkA ((hm1 k hlt).1 h).1
    have e2 : (if (⟨k, hlt⟩ : Fin n0) ∈ part2 A O then 1 else 0) = 0 :=
      ite_eq_right fun h => hkA ((hm2 k hlt).1 h).1
    wram_exec [yP, hk, hfa, yQ, hfo, yone, yzero, yr1, yr2]
    refine ⟨⟨fun v hv hn => ?_, fun a h₁ h₂ => ?_, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · obtain ⟨d1, d2⟩ := hdone v hv hn
        exact ⟨by wram_simp; exact d1, by wram_simp; exact d2⟩
      · exact ⟨by wram_simp; exact e1.symm, by wram_simp; exact e2.symm⟩
    · wram_simp; exact hrest a (by omega) (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃ h₄ h₅ h₆
  · rw [ite_eq_right hkA] at hfa
    rw [ite_eq_right hkO] at hfo
    have e1 : (if (⟨k, hlt⟩ : Fin n0) ∈ part1 A O then 1 else 0) = 0 :=
      ite_eq_right fun h => hkA ((hm1 k hlt).1 h).1
    have e2 : (if (⟨k, hlt⟩ : Fin n0) ∈ part2 A O then 1 else 0) = 0 :=
      ite_eq_right fun h => hkA ((hm2 k hlt).1 h).1
    wram_exec [yP, hk, hfa, yQ, hfo, yone, yzero, yr1, yr2]
    refine ⟨⟨fun v hv hn => ?_, fun a h₁ h₂ => ?_, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · obtain ⟨d1, d2⟩ := hdone v hv hn
        exact ⟨by wram_simp; exact d1, by wram_simp; exact d2⟩
      · exact ⟨by wram_simp; exact e1.symm, by wram_simp; exact e2.symm⟩
    · wram_simp; exact hrest a (by omega) (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃ h₄ h₅ h₆

set_option maxHeartbeats 1000000 in
/-- **The two parts of the focus on the word RAM.** With `A ⊆ Fin n` at `pA` and `O ⊆ Fin (n + n)`
at `pO` (`VSetAt`) below the frontier `f` and `f + 2 n + 2` fitting a word, the program writes
`part1 A O = {a ∈ A | v_a ∈ O}` at `f` (left in `res1`) and `part2 A O = {a ∈ A | v_a ∉ O}` at
`f + n + 1` (left in `res2`), within `time n` instructions; the frontier ends at `f + 2 n + 2`,
memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {n0 f : ℕ} {A : Finset (Fin n0)} {O : Finset (Fin (n0 + n0))}
    (hf : x.regs frontier = f) (hA : VSetAt w x.mem (x.regs pA) A f)
    (hO : VSetAt w x.mem (x.regs pO) O f) (hfit : Fits w (f + 2 * n0 + 2)) :
    ∃ y, ExecWithin w program x y (time n0) ∧ y.regs res1 = f ∧ y.regs res2 = f + n0 + 1 ∧
      VSetAt w y.mem f (part1 A O) (y.regs frontier) ∧
      VSetAt w y.mem (f + n0 + 1) (part2 A O) (y.regs frontier) ∧
      y.regs frontier = f + 2 * n0 + 2 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pA = x.regs pA ∧ y.regs pO = x.regs pO := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pA = p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pO = p := ⟨_, rfl⟩
  rw [hP] at hA
  rw [hQ] at hO
  have hAf := hA.1
  have hOf := hO.1
  have hAN := hA.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fn : Fits w (f + n0 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hAN, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hm₁ : ∀ c, c ≠ f → c ≠ f + 1 + n0 → y₁.mem c = x.mem c := fun c h₁ h₂ => by
    subst hy₁; wram_simp
  have hI₁ : Inv A O y₁ f (f + n0 + 1) (y₁.regs i) y₁ := by
    rw [hy₁i]
    exact ⟨fun v hv => absurd hv (Nat.not_lt_zero _), fun a _ _ => rfl,
      fun r _ _ _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨hdone, hrest, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (N := n0) (T := 20)
      (Inv A O y₁ f (f + n0 + 1))
      (fun z hz => by
        rw [hz.2.2 n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hy₁; wram_simp [hAN])
      (step (x₀ := y₁) (VSetAt.frame hA fun a h₁ h₂ => hm₁ a (by omega) (by omega))
        (VSetAt.frame hO fun a h₁ h₂ => hm₁ a (by omega) (by omega))
        (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp [hQ]) (by subst hy₁; wram_simp)
        (by subst hy₁; wram_simp; omega) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
        hfit)
      (by omega) hI₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  have hk₂ : ∀ r : Fin 16, r ≠ i → r ≠ t → r ≠ u → r ≠ s → r ≠ a1 → r ≠ a2 →
      y₂.regs r = y₁.regs r := y₂regs
  have y₂r1 : y₂.regs res1 = f := by
    rw [hk₂ res1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have y₂r2 : y₂.regs res2 = f + n0 + 1 := by
    rw [hk₂ res2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp; omega
  have y₂n : y₂.regs n = n0 := by
    rw [hk₂ n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hAN]
  have y₂one : y₂.regs one = 1 := by
    rw [hk₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have y₂f : y₂.mem f = n0 := by
    rw [hrest _ (by omega) (by omega)]; subst hy₁; wram_simp [hAN]
  have y₂g : y₂.mem (f + n0 + 1) = n0 := by
    rw [hrest _ (by omega) (by omega)]; subst hy₁; wram_simp [hAN]
  have hfit' : Fits w (f + n0 + 1 + 1 + n0) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂r1, y₂r2, y₂n, y₂one]
  refine ⟨by unfold time; omega, by wram_simp [y₂r1], by wram_simp [y₂r2], ?_, ?_,
    by wram_simp; omega, fun c hc => ?_, ?_, ?_⟩
  · wram_simp
    exact ⟨by omega, y₂f, fun v => (hdone v v.2 v.2).1⟩
  · wram_simp
    exact ⟨by omega, y₂g, fun v => (hdone v v.2 v.2).2⟩
  · wram_simp
    rw [hrest c (by omega) (by omega), hm₁ c (by omega) (by omega)]
  · wram_simp
    rw [hk₂ pA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hP]
  · wram_simp
    rw [hk₂ pO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hQ]

end DiagSplitW

end ShortestVectorLIP.WordRAM.SW19W
