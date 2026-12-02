import ShortestVectorLIP.WordRAM.SW19.CoHyperObj3
import ShortestVectorLIP.WordRAM.SW19.CoInt

/-!
# [SW19, Lemma 12] on the word RAM: intersection and difference of sets of vertices (M9, W4)

`HyperSplitW` (24 registers): from two sets of vertices `X`, `Y` of the same degree `N`
(`VSetAt`), the sets `X ∩ Y` (at the frontier `f`) and `X \ Y` (at `f + N + 1`) and the numbers
`|X ∩ Y|`, `|X \ Y|`, `|Y \ X|`, in one pass over the flags. The transitions of CL_Hyper use it for
`|A|` (`X = Y = A`), the test `minOrbit D A = A` with `A₂ = A \ minOrbit D A`, the keys
`S ∩ A₁` of the bundles, and the test `S ∩ A = ∅` of the base case. It proves no numbered
statement of [SW19] or of the paper.

`time N = 30 N + 30`; the frontier ends at `f + 2 N + 2`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperSplitW

/-- Input: `X` (`VSetAt`; preserved). -/
abbrev pX : Fin 24 := 0
/-- Input: `Y` (`VSetAt`, same degree; preserved). -/
abbrev pY : Fin 24 := 1
/-- The frontier. -/
abbrev frontier : Fin 24 := 2
/-- Output: `X ∩ Y` (the initial frontier). -/
abbrev res1 : Fin 24 := 3
/-- Output: `X \ Y`. -/
abbrev res2 : Fin 24 := 4
/-- Output: `|X ∩ Y|`. -/
abbrev c1 : Fin 24 := 5
/-- Output: `|X \ Y|`. -/
abbrev c2 : Fin 24 := 6
/-- Output: `|Y \ X|`. -/
abbrev c3 : Fin 24 := 7
/-- The degree. -/
abbrev n : Fin 24 := 8
/-- The index. -/
abbrev i : Fin 24 := 9
/-- The flag of `X`. -/
abbrev a : Fin 24 := 10
/-- The flag of `Y`. -/
abbrev b : Fin 24 := 11
/-- Address scratch. -/
abbrev s : Fin 24 := 12
/-- Constant one. -/
abbrev one : Fin 24 := 13
/-- Constant zero. -/
abbrev zero : Fin 24 := 14
/-- The flag of `X ∩ Y`. -/
abbrev f1 : Fin 24 := 15
/-- The flag of `X \ Y`. -/
abbrev f2 : Fin 24 := 16
/-- The flag of `Y \ X`. -/
abbrev f3 : Fin 24 := 17

/-- One vertex: its three flags, the counts, the two output flags. -/
def body : Code .standard 24 := ram[
  a ← pX + one; a ← a + i; a ← *a; b ← pY + one; b ← b + i; b ← *b;
  if a = one then [ if b = one then [ f1 ← one; f2 ← zero; f3 ← zero ]
    else [ f1 ← zero; f2 ← one; f3 ← zero ] ]
  else [ if b = one then [ f1 ← zero; f2 ← zero; f3 ← one ]
    else [ f1 ← zero; f2 ← zero; f3 ← zero ] ];
  c1 ← c1 + f1; c2 ← c2 + f2; c3 ← c3 + f3;
  s ← res1 + one; s ← s + i; *s ← f1; s ← res2 + one; s ← s + i; *s ← f2; i ← i + one ]

/-- All vertices. -/
def loop : Code .standard 24 := .loop (.lt i n) body

/-- **Intersection, difference and counts** at the frontier. -/
def program : Code .standard 24 := ram[
  one ← #1; zero ← #0; n ← *pX; res1 ← frontier; *res1 ← n; s ← res1 + one; res2 ← s + n;
  *res2 ← n; c1 ← #0; c2 ← #0; c3 ← #0; i ← #0; ⟪loop⟫; s ← res2 + one; s ← s + n;
  frontier ← s ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 30 * N + 30

/-- The cells written: two sets of vertices. -/
def alloc (N : ℕ) : ℕ := 2 * N + 2

theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by unfold time; omega

theorem alloc_mono {N N' : ℕ} (h : N ≤ N') : alloc N ≤ alloc N' := by unfold alloc; omega

/-- The values of a set of vertices, as natural numbers. -/
abbrev vals {N : ℕ} (X : Finset (Fin N)) : Finset ℕ := X.map Fin.valEmbedding

theorem mem_vals {N : ℕ} {X : Finset (Fin N)} {v : ℕ} (hv : v < N) :
    v ∈ vals X ↔ (⟨v, hv⟩ : Fin N) ∈ X := by
  simp only [Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro h; exact ⟨_, h, rfl⟩

/-- The count of a set of vertices over all indices. -/
theorem card_filter_range_vals {N : ℕ} (X : Finset (Fin N)) :
    ((Finset.range N).filter (· ∈ vals X)).card = X.card := by
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2, Finset.card_map]
  intro v hv
  simp only [Finset.mem_map, Fin.valEmbedding_apply] at hv
  obtain ⟨j, -, rfl⟩ := hv
  exact Finset.mem_range.2 j.2

/-- The count over the first `k` indices. -/
abbrev cnt (S : Finset ℕ) (k : ℕ) : ℕ := ((Finset.range k).filter (· ∈ S)).card

/-- The invariant after the vertices below `k` (outputs at `F` and `G`). -/
def Inv {N : ℕ} (X Y : Finset (Fin N)) (x₀ : Data 24) (F G k : ℕ) (y : Data 24) : Prop :=
  (∀ v (_ : v < k) (hn : v < N),
      y.mem (F + 1 + v) = (if (⟨v, hn⟩ : Fin N) ∈ X ∩ Y then 1 else 0) ∧
      y.mem (G + 1 + v) = (if (⟨v, hn⟩ : Fin N) ∈ X \ Y then 1 else 0)) ∧
    (∀ c, ¬(F + 1 ≤ c ∧ c < F + 1 + k) → ¬(G + 1 ≤ c ∧ c < G + 1 + k) → y.mem c = x₀.mem c) ∧
    y.regs c1 = cnt (vals (X ∩ Y)) k ∧ y.regs c2 = cnt (vals (X \ Y)) k ∧
    y.regs c3 = cnt (vals (Y \ X)) k ∧
    ∀ r : Fin 24, r ≠ i → r ≠ a → r ≠ b → r ≠ s → r ≠ f1 → r ≠ f2 → r ≠ f3 → r ≠ c1 → r ≠ c2 →
      r ≠ c3 → y.regs r = x₀.regs r

/-- One more index in a count. -/
theorem cnt_succ (S : Finset ℕ) (k : ℕ) : cnt S (k + 1) = cnt S k + if k ∈ S then 1 else 0 :=
  int_card_filter_range_succ (· ∈ S) k

set_option maxHeartbeats 4000000 in
theorem step {w N P Q F : ℕ} {X Y : Finset (Fin N)} {x₀ : Data 24}
    (hX : VSetAt w x₀.mem P X F) (hY : VSetAt w x₀.mem Q Y F) (hP : x₀.regs pX = P)
    (hQ : x₀.regs pY = Q) (hr1 : x₀.regs res1 = F) (hr2 : x₀.regs res2 = F + N + 1)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0) (hfit : Fits w (F + 2 * N + 2))
    (y : Data 24) (hy : Inv X Y x₀ F (F + N + 1) (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 25 ∧ Inv X Y x₀ F (F + N + 1) (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hdone, hrest, yc1, yc2, yc3, yregs⟩ := hy
  have hXf := hX.1
  have hYf := hY.1
  have yP : y.regs pX = P := by
    rw [yregs pX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hP]
  have yQ : y.regs pY = Q := by
    rw [yregs pY (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hQ]
  have yr1 : y.regs res1 = F := by
    rw [yregs res1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hr1]
  have yr2 : y.regs res2 = F + N + 1 := by
    rw [yregs res2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hr2]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hone]
  have yzero : y.regs zero = 0 := by
    rw [yregs zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hzero]
  have hfa : y.mem (P + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ X then 1 else 0 := by
    rw [hrest _ (by omega) (by omega)]; exact hX.2.2 ⟨k, hlt⟩
  have hfb : y.mem (Q + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ Y then 1 else 0 := by
    rw [hrest _ (by omega) (by omega)]; exact hY.2.2 ⟨k, hlt⟩
  have f1' : Fits w (P + 1 + k) := hfit.of_le (by omega)
  have f2' : Fits w (Q + 1 + k) := hfit.of_le (by omega)
  have f3' : Fits w (F + N + 1 + 1 + k) := hfit.of_le (by omega)
  have f4' : Fits w (k + 1) := hfit.of_le (by omega)
  have hcl : ∀ S : Finset ℕ, cnt S k ≤ k := fun S =>
    (Finset.card_filter_le _ _).trans (Finset.card_range k).le
  have fc1 : Fits w (cnt (vals (X ∩ Y)) k + 1) := hfit.of_le (by have := hcl (vals (X ∩ Y)); omega)
  have fc2 : Fits w (cnt (vals (X \ Y)) k + 1) := hfit.of_le (by have := hcl (vals (X \ Y)); omega)
  have fc3 : Fits w (cnt (vals (Y \ X)) k + 1) := hfit.of_le (by have := hcl (vals (Y \ X)); omega)
  have m1 := mem_vals (X := X ∩ Y) hlt
  have m2 := mem_vals (X := X \ Y) hlt
  have m3 := mem_vals (X := Y \ X) hlt
  rw [Finset.mem_inter] at m1
  rw [Finset.mem_sdiff] at m2 m3
  have s1 := cnt_succ (vals (X ∩ Y)) k
  have s2 := cnt_succ (vals (X \ Y)) k
  have s3 := cnt_succ (vals (Y \ X)) k
  unfold body
  by_cases hkX : (⟨k, hlt⟩ : Fin N) ∈ X <;> by_cases hkY : (⟨k, hlt⟩ : Fin N) ∈ Y
  · rw [ite_eq_left hkX] at hfa
    rw [ite_eq_left hkY] at hfb
    rw [ite_eq_left (m1.2 ⟨hkX, hkY⟩)] at s1
    rw [ite_eq_right fun h => (m2.1 h).2 hkY] at s2
    rw [ite_eq_right fun h => (m3.1 h).2 hkX] at s3
    have e1 : (if (⟨k, hlt⟩ : Fin N) ∈ X ∩ Y then 1 else 0) = 1 :=
      ite_eq_left (Finset.mem_inter.2 ⟨hkX, hkY⟩)
    have e2 : (if (⟨k, hlt⟩ : Fin N) ∈ X \ Y then 1 else 0) = 0 :=
      ite_eq_right fun h => (Finset.mem_sdiff.1 h).2 hkY
    wram_exec [yP, hk, hfa, yQ, hfb, yone, yzero, yr1, yr2, yc1, yc2, yc3]
    refine ⟨⟨fun v hv hn => ?_, fun c h₁ h₂ => ?_, by wram_simp; omega, by wram_simp; omega,
      by wram_simp; omega, fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · obtain ⟨d1, d2⟩ := hdone v hv hn
        exact ⟨by wram_simp; exact d1, by wram_simp; exact d2⟩
      · exact ⟨by wram_simp; exact e1.symm, by wram_simp; exact e2.symm⟩
    · wram_simp; exact hrest c (by omega) (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  · rw [ite_eq_left hkX] at hfa
    rw [ite_eq_right hkY] at hfb
    rw [ite_eq_right fun h => hkY (m1.1 h).2] at s1
    rw [ite_eq_left (m2.2 ⟨hkX, hkY⟩)] at s2
    rw [ite_eq_right fun h => (m3.1 h).2 hkX] at s3
    have e1 : (if (⟨k, hlt⟩ : Fin N) ∈ X ∩ Y then 1 else 0) = 0 :=
      ite_eq_right fun h => hkY (Finset.mem_inter.1 h).2
    have e2 : (if (⟨k, hlt⟩ : Fin N) ∈ X \ Y then 1 else 0) = 1 :=
      ite_eq_left (Finset.mem_sdiff.2 ⟨hkX, hkY⟩)
    wram_exec [yP, hk, hfa, yQ, hfb, yone, yzero, yr1, yr2, yc1, yc2, yc3]
    refine ⟨⟨fun v hv hn => ?_, fun c h₁ h₂ => ?_, by wram_simp; omega, by wram_simp; omega,
      by wram_simp; omega, fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · obtain ⟨d1, d2⟩ := hdone v hv hn
        exact ⟨by wram_simp; exact d1, by wram_simp; exact d2⟩
      · exact ⟨by wram_simp; exact e1.symm, by wram_simp; exact e2.symm⟩
    · wram_simp; exact hrest c (by omega) (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  · rw [ite_eq_right hkX] at hfa
    rw [ite_eq_left hkY] at hfb
    rw [ite_eq_right fun h => hkX (m1.1 h).1] at s1
    rw [ite_eq_right fun h => hkX (m2.1 h).1] at s2
    rw [ite_eq_left (m3.2 ⟨hkY, hkX⟩)] at s3
    have e1 : (if (⟨k, hlt⟩ : Fin N) ∈ X ∩ Y then 1 else 0) = 0 :=
      ite_eq_right fun h => hkX (Finset.mem_inter.1 h).1
    have e2 : (if (⟨k, hlt⟩ : Fin N) ∈ X \ Y then 1 else 0) = 0 :=
      ite_eq_right fun h => hkX (Finset.mem_sdiff.1 h).1
    wram_exec [yP, hk, hfa, yQ, hfb, yone, yzero, yr1, yr2, yc1, yc2, yc3]
    refine ⟨⟨fun v hv hn => ?_, fun c h₁ h₂ => ?_, by wram_simp; omega, by wram_simp; omega,
      by wram_simp; omega, fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · obtain ⟨d1, d2⟩ := hdone v hv hn
        exact ⟨by wram_simp; exact d1, by wram_simp; exact d2⟩
      · exact ⟨by wram_simp; exact e1.symm, by wram_simp; exact e2.symm⟩
    · wram_simp; exact hrest c (by omega) (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  · rw [ite_eq_right hkX] at hfa
    rw [ite_eq_right hkY] at hfb
    rw [ite_eq_right fun h => hkX (m1.1 h).1] at s1
    rw [ite_eq_right fun h => hkX (m2.1 h).1] at s2
    rw [ite_eq_right fun h => hkY (m3.1 h).1] at s3
    have e1 : (if (⟨k, hlt⟩ : Fin N) ∈ X ∩ Y then 1 else 0) = 0 :=
      ite_eq_right fun h => hkX (Finset.mem_inter.1 h).1
    have e2 : (if (⟨k, hlt⟩ : Fin N) ∈ X \ Y then 1 else 0) = 0 :=
      ite_eq_right fun h => hkX (Finset.mem_sdiff.1 h).1
    wram_exec [yP, hk, hfa, yQ, hfb, yone, yzero, yr1, yr2, yc1, yc2, yc3]
    refine ⟨⟨fun v hv hn => ?_, fun c h₁ h₂ => ?_, by wram_simp; omega, by wram_simp; omega,
      by wram_simp; omega, fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · obtain ⟨d1, d2⟩ := hdone v hv hn
        exact ⟨by wram_simp; exact d1, by wram_simp; exact d2⟩
      · exact ⟨by wram_simp; exact e1.symm, by wram_simp; exact e2.symm⟩
    · wram_simp; exact hrest c (by omega) (by omega)
    · wram_simp; exact yregs r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀

set_option maxHeartbeats 2000000 in
/-- **Intersection, difference and counts on the word RAM.** With `X` at `pX` and `Y` at `pY`
(`VSetAt`, degree `N`) below the frontier `f` and `f + 2 N + 2` fitting a word, the program writes
`X ∩ Y` at `f` (left in `res1`) and `X \ Y` at `f + N + 1` (left in `res2`), leaves `|X ∩ Y|`,
`|X \ Y|`, `|Y \ X|` in `c1`, `c2`, `c3`, within `time N` instructions; the frontier ends at
`f + 2 N + 2`, memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 24) {N f : ℕ} {X Y : Finset (Fin N)}
    (hf : x.regs frontier = f) (hX : VSetAt w x.mem (x.regs pX) X f)
    (hY : VSetAt w x.mem (x.regs pY) Y f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res1 = f ∧ y.regs res2 = f + N + 1 ∧
      VSetAt w y.mem f (X ∩ Y) (y.regs frontier) ∧
      VSetAt w y.mem (f + N + 1) (X \ Y) (y.regs frontier) ∧
      y.regs c1 = (X ∩ Y).card ∧ y.regs c2 = (X \ Y).card ∧ y.regs c3 = (Y \ X).card ∧
      y.regs frontier = f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pX = x.regs pX ∧ y.regs pY = x.regs pY := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pX = p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pY = p := ⟨_, rfl⟩
  rw [hP] at hX
  rw [hQ] at hY
  have hal : alloc N = 2 * N + 2 := rfl
  rw [hal] at hfit ⊢
  have hXf := hX.1
  have hYf := hY.1
  have hXN := hX.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fn : Fits w (f + N + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hXN, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hm₁ : ∀ c, c ≠ f → c ≠ f + 1 + N → y₁.mem c = x.mem c := fun c h₁ h₂ => by
    subst hy₁; wram_simp
  have hI₁ : Inv X Y y₁ f (f + N + 1) (y₁.regs i) y₁ := by
    rw [hy₁i]
    refine ⟨fun v hv => absurd hv (Nat.not_lt_zero _), fun c _ _ => rfl, ?_, ?_, ?_,
      fun r _ _ _ _ _ _ _ _ _ _ => rfl⟩ <;>
    · subst hy₁; wram_simp; simp [cnt]
  obtain ⟨y₂, hy₂, ⟨hdone, hrest, y₂c1, y₂c2, y₂c3, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (N := N) (T := 25)
      (Inv X Y y₁ f (f + N + 1))
      (fun z hz => by
        rw [hz.2.2.2.2.2 n (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hy₁; wram_simp [hXN])
      (step (x₀ := y₁) (VSetAt.frame hX fun c h₁ h₂ => hm₁ c (by omega) (by omega))
        (VSetAt.frame hY fun c h₁ h₂ => hm₁ c (by omega) (by omega))
        (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp [hQ]) (by subst hy₁; wram_simp)
        (by subst hy₁; wram_simp; omega) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
        hfit)
      (by omega) hI₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  have hk₂ : ∀ r : Fin 24, r ≠ i → r ≠ a → r ≠ b → r ≠ s → r ≠ f1 → r ≠ f2 → r ≠ f3 → r ≠ c1 →
      r ≠ c2 → r ≠ c3 → y₂.regs r = y₁.regs r := y₂regs
  have y₂r1 : y₂.regs res1 = f := by
    rw [hk₂ res1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have y₂r2 : y₂.regs res2 = f + N + 1 := by
    rw [hk₂ res2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp; omega
  have y₂n : y₂.regs n = N := by
    rw [hk₂ n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hXN]
  have y₂one : y₂.regs one = 1 := by
    rw [hk₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have y₂f : y₂.mem f = N := by
    rw [hrest _ (by omega) (by omega)]; subst hy₁; wram_simp [hXN]
  have y₂g : y₂.mem (f + N + 1) = N := by
    rw [hrest _ (by omega) (by omega)]; subst hy₁; wram_simp [hXN]
  have hfit' : Fits w (f + N + 1 + 1 + N) := hfit.of_le (by omega)
  rw [show cnt (vals (X ∩ Y)) N = (X ∩ Y).card from card_filter_range_vals _] at y₂c1
  rw [show cnt (vals (X \ Y)) N = (X \ Y).card from card_filter_range_vals _] at y₂c2
  rw [show cnt (vals (Y \ X)) N = (Y \ X).card from card_filter_range_vals _] at y₂c3
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂r1, y₂r2, y₂n, y₂one]
  refine ⟨by unfold time; omega, by wram_simp [y₂r1], by wram_simp [y₂r2], ?_, ?_,
    by wram_simp [y₂c1], by wram_simp [y₂c2], by wram_simp [y₂c3],
    by wram_simp; omega, fun c hc => ?_, ?_, ?_⟩
  · wram_simp
    exact ⟨by omega, y₂f, fun v => (hdone v v.2 v.2).1⟩
  · wram_simp
    exact ⟨by omega, y₂g, fun v => (hdone v v.2 v.2).2⟩
  · wram_simp
    rw [hrest c (by omega) (by omega), hm₁ c (by omega) (by omega)]
  · wram_simp
    rw [hk₂ pX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hP]
  · wram_simp
    rw [hk₂ pY (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hQ]

end HyperSplitW

end ShortestVectorLIP.WordRAM.SW19W
