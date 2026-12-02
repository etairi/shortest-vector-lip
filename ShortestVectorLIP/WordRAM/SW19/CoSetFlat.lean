import ShortestVectorLIP.WordRAM.SW19.CoSetKey2

/-!
# [SW19, Lemma 15] on the word RAM: the items of the case `|A| ≤ 1` of CL_Set (M9, W5)

In the case `|A| ≤ 1` CL_Set iterates CL_Int over `smallList ser x`, the first cosets of the entries
of the ordered partition, then their second cosets:
`(ordClasses key x.L).flatten.map Prod.fst ++ (ordClasses key x.L).flatten.map Prod.snd`. This file
writes this list of cosets from the stored classes. It proves no numbered statement of [SW19] or of
the paper.

## `CoSet.FlatSmallW` (24 registers, no subroutine)

Interface `pq 0` (the classes `cls`, `SetListListAt`, kept), `frontier 1`, `res 2`. A first pass adds
the lengths of the classes (`T = |cls.flatten|`); the array `[2T, …]` is written at the frontier:
the pointer to the first coset of the `i`-th entry of the flattened classes at `f + 1 + i`, the
pointer to its second coset at `f + 1 + T + i` (two nested loops over the classes and their
entries). Result: `LCosetListAt` of `cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd`, ending
exactly at `f + 2T + 1`. `time c T = 8c + c (15 T + 12) + 30` for `c` classes.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

namespace FlatSmallW

/-- Input: the classes (kept). -/
abbrev pq : Fin 24 := 0
/-- The frontier. -/
abbrev frontier : Fin 24 := 1
/-- Output: the array of the cosets. -/
abbrev res : Fin 24 := 2
/-- Constant one. -/
abbrev one : Fin 24 := 3
/-- The number of classes. -/
abbrev nc : Fin 24 := 4
/-- The class index. -/
abbrev k : Fin 24 := 5
/-- The number of entries `T`. -/
abbrev tot : Fin 24 := 6
/-- Address scratch. -/
abbrev t : Fin 24 := 7
/-- Value scratch. -/
abbrev u : Fin 24 := 8
/-- The class block. -/
abbrev blk : Fin 24 := 9
/-- The length of the class. -/
abbrev len : Fin 24 := 10
/-- The entry index in the class. -/
abbrev n : Fin 24 := 11
/-- The index in the flattened list. -/
abbrev pos : Fin 24 := 12
/-- Address scratch. -/
abbrev s : Fin 24 := 13
/-- The address of the second half (`f + 1 + T`). -/
abbrev base2 : Fin 24 := 14

/-- One class of the first pass: add its length. -/
def countBody : Code .standard 24 := ram[
  t ← pq + one; t ← t + k; blk ← *t; u ← *blk; tot ← tot + u; k ← k + one ]

/-- The first pass. -/
def countLoop : Code .standard 24 := .loop (.lt k nc) countBody

/-- One entry: its two coset pointers. -/
def innerBody : Code .standard 24 := ram[
  t ← blk + one; t ← t + n; t ← t + n; u ← *t; s ← res + one; s ← s + pos; *s ← u;
  t ← t + one; u ← *t; s ← base2 + pos; *s ← u; pos ← pos + one; n ← n + one ]

/-- All entries of a class. -/
def innerLoop : Code .standard 24 := .loop (.lt n len) innerBody

/-- One class. -/
def outerBody : Code .standard 24 := ram[
  t ← pq + one; t ← t + k; blk ← *t; len ← *blk; n ← #0; ⟪innerLoop⟫; k ← k + one ]

/-- All classes. -/
def outerLoop : Code .standard 24 := .loop (.lt k nc) outerBody

/-- **The cosets of the flattened classes**, first cosets then second cosets. -/
def program : Code .standard 24 := ram[
  one ← #1; nc ← *pq; tot ← #0; k ← #0; ⟪countLoop⟫;
  res ← frontier; t ← tot + tot; *res ← t; base2 ← res + one; base2 ← base2 + tot;
  pos ← #0; k ← #0; ⟪outerLoop⟫;
  t ← res + one; t ← t + tot; t ← t + tot; frontier ← t ]

/-- The instruction bound for `c` classes and `T` entries in all. -/
def time (c T : ℕ) : ℕ := c * (6 + 2) + c * (15 * T + 10 + 2) + 30

theorem time_mono {c c' T T' : ℕ} (hc : c ≤ c') (hT : T ≤ T') : time c T ≤ time c' T' := by
  unfold time
  have h₁ : c * (6 + 2) ≤ c' * (6 + 2) := Nat.mul_le_mul_right _ hc
  have h₂ : c * (15 * T + 10 + 2) ≤ c' * (15 * T' + 10 + 2) := Nat.mul_le_mul hc (by omega)
  omega

variable {w : ℕ} {N : ℕ}

/-- The length of a flattened prefix. -/
theorem length_flatten_take (cls : List (List (LCoset N × LCoset N))) (j : ℕ) :
    ((cls.take j).flatten).length = ((cls.take j).map List.length).sum := by
  rw [List.length_flatten]

/-- The flattened prefix grows by one class. -/
theorem flatten_take_succ {cls : List (List (LCoset N × LCoset N))} {j : ℕ} (hj : j < cls.length) :
    (cls.take (j + 1)).flatten = (cls.take j).flatten ++ cls[j] := by
  rw [List.take_succ_eq_append_getElem hj, List.flatten_append, List.flatten_singleton]

/-- The invariant of the first pass after `j` classes. -/
def CInv (x₀ : Data 24) (cls : List (List (LCoset N × LCoset N))) (j : ℕ) (y : Data 24) : Prop :=
  y.regs tot = ((cls.take j).map List.length).sum ∧ y.mem = x₀.mem ∧
    ∀ r : Fin 24, r ≠ t → r ≠ blk → r ≠ u → r ≠ tot → r ≠ k → y.regs r = x₀.regs r

theorem count_step {x₀ : Data 24} {cls : List (List (LCoset N × LCoset N))} {Q f : ℕ}
    (hq : SetListListAt w x₀.mem Q cls f) (hpq : x₀.regs pq = Q) (hone : x₀.regs one = 1)
    (hfit : Fits w (f + 2 * cls.flatten.length + 1)) (y : Data 24)
    (hy : CInv x₀ cls (y.regs k) y) (hlt : y.regs k < cls.length) :
    ∃ z, ExecWithin w countBody y z 6 ∧ CInv x₀ cls (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ytot, ymem, yregs⟩ := hy
  have ypq : y.regs pq = Q := by rw [yregs pq (by decide) (by decide) (by decide) (by decide)
    (by decide), hpq]
  have yone : y.regs one = 1 := by rw [yregs one (by decide) (by decide) (by decide) (by decide)
    (by decide), hone]
  have hQf := hq.1
  have hb := hq.2.2 j hlt
  obtain ⟨B, hB⟩ : ∃ v, x₀.mem (Q + 1 + j) = v := ⟨_, rfl⟩
  rw [hB] at hb
  have yB : y.mem (Q + 1 + j) = B := by rw [ymem, hB]
  have yBl : y.mem B = cls[j].length := by rw [ymem]; exact hb.2.1
  have hsum : ((cls.take (j + 1)).map List.length).sum =
      ((cls.take j).map List.length).sum + cls[j].length := by
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
  have hle : ((cls.take (j + 1)).map List.length).sum ≤ cls.flatten.length := by
    rw [List.length_flatten]
    exact ((List.take_sublist (j + 1) cls).map List.length).sum_le_sum fun _ _ => Nat.zero_le _
  have f1 : Fits w (Q + 1 + j) := hfit.of_le (by have := hq.1; omega)
  have f2 : Fits w (((cls.take j).map List.length).sum + cls[j].length) :=
    hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by have := hq.1; omega)
  unfold countBody
  wram_exec [ypq, yone, hj, yB, yBl, ytot]
  refine ⟨⟨by wram_simp; rw [hsum], by wram_simp; exact ymem, fun r h₁ h₂ h₃ h₄ h₅ => ?_⟩,
    by wram_simp⟩
  wram_simp
  exact yregs r h₁ h₂ h₃ h₄ h₅


/-- The invariant of the entry loop of a class after `n` entries (`pre0` the entries of the classes
before, `cl` the class). -/
def IInv (x₀ : Data 24) (F T : ℕ) (pre0 cl : List (LCoset N × LCoset N)) (m₀ : ℕ → ℕ) (nn : ℕ)
    (y : Data 24) : Prop :=
  y.regs pos = pre0.length + nn ∧
    (∀ i (hi : i < (pre0 ++ cl.take nn).length),
      LCosetAt w y.mem (y.mem (F + 1 + i)) (pre0 ++ cl.take nn)[i].1 F ∧
        LCosetAt w y.mem (y.mem (F + 1 + T + i)) (pre0 ++ cl.take nn)[i].2 F) ∧
    (∀ c ≤ F, y.mem c = m₀ c) ∧
    ∀ r : Fin 24, r ≠ t → r ≠ u → r ≠ s → r ≠ pos → r ≠ n → y.regs r = x₀.regs r

theorem inner_step {x₀ : Data 24} {F T B : ℕ} {pre0 cl : List (LCoset N × LCoset N)}
    {m₀ : ℕ → ℕ} (hB : SetListAt w m₀ B cl F) (hT : pre0.length + cl.length ≤ T)
    (hblk : x₀.regs blk = B) (hres : x₀.regs res = F) (hbase : x₀.regs base2 = F + 1 + T)
    (hone : x₀.regs one = 1) (hfit : Fits w (F + 2 * T + 1)) (y : Data 24)
    (hy : IInv (w := w) x₀ F T pre0 cl m₀ (y.regs n) y) (hlt : y.regs n < cl.length) :
    ∃ z, ExecWithin w innerBody y z 13 ∧ IInv (w := w) x₀ F T pre0 cl m₀ (y.regs n + 1) z ∧
      z.regs n = y.regs n + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs n = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ypos, ycells, ymem, yregs⟩ := hy
  have yblk : y.regs blk = B := by
    rw [yregs blk (by decide) (by decide) (by decide) (by decide) (by decide), hblk]
  have yres : y.regs res = F := by
    rw [yregs res (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  have ybase : y.regs base2 = F + 1 + T := by
    rw [yregs base2 (by decide) (by decide) (by decide) (by decide) (by decide), hbase]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hBf := hB.1
  obtain ⟨hc1, hc2⟩ := hB.2.2 j hlt
  have r1 : y.mem (B + 1 + j + j) = m₀ (B + 1 + 2 * j) := by
    rw [show B + 1 + j + j = B + 1 + 2 * j by omega]; exact ymem _ (by omega)
  have r2 : y.mem (B + 1 + j + j + 1) = m₀ (B + 2 + 2 * j) := by
    rw [show B + 1 + j + j + 1 = B + 2 + 2 * j by omega]; exact ymem _ (by omega)
  obtain ⟨P, hP⟩ : ∃ v, y.regs pos = v := ⟨_, rfl⟩
  have hPv : P = pre0.length + j := by rw [← hP, ypos]
  have hlen : (pre0 ++ cl.take j).length = P := by
    rw [List.length_append, List.length_take, hPv]; omega
  have hlist : pre0 ++ cl.take (j + 1) = (pre0 ++ cl.take j) ++ [cl[j]] := by
    rw [List.take_succ_eq_append_getElem hlt, List.append_assoc]
  have f1 : Fits w (B + 1 + j + j + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + T + P) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  have f4 : Fits w (P + 1) := hfit.of_le (by omega)
  unfold innerBody
  wram_exec [yblk, yone, hj, r1, yres, hP, ybase, r2]
  refine ⟨⟨by wram_simp; omega, fun i hi => ?_, fun c hc => ?_, fun r h₁ h₂ h₃ h₄ h₅ => ?_⟩,
    by wram_simp⟩
  · have he : (pre0 ++ cl.take (j + 1))[i] = ((pre0 ++ cl.take j) ++ [cl[j]])[i]'(by
        rw [← hlist]; exact hi) := List.getElem_of_eq hlist hi
    rw [he]
    have hi2 : i < P + 1 := by
      have := hi; rw [hlist, List.length_append, List.length_singleton, hlen] at this; exact this
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi2 with hi' | rfl
    · rw [List.getElem_append_left (by rw [hlen]; exact hi')]
      obtain ⟨e₁, e₂⟩ := ycells i (by rw [hlen]; exact hi')
      constructor
      · wram_simp
        exact e₁.mono_mem fun c hc => by sw19co_upd
      · wram_simp
        exact e₂.mono_mem fun c hc => by sw19co_upd
    · rw [List.getElem_append_right (by rw [hlen]), List.getElem_singleton]
      constructor
      · wram_simp
        exact hc1.mono_mem fun c hc => by sw19co_upd; exact ymem c (by omega)
      · wram_simp
        exact hc2.mono_mem fun c hc => by sw19co_upd; exact ymem c (by omega)
  · wram_simp
    exact ymem c hc
  · wram_simp
    exact yregs r h₁ h₂ h₃ h₄ h₅


/-- The invariant of the class loop after `j` classes. -/
def OInv (x₀ : Data 24) (F T : ℕ) (cls : List (List (LCoset N × LCoset N))) (m₀ : ℕ → ℕ)
    (j : ℕ) (y : Data 24) : Prop :=
  y.regs pos = (cls.take j).flatten.length ∧
    (∀ i (hi : i < (cls.take j).flatten.length),
      LCosetAt w y.mem (y.mem (F + 1 + i)) ((cls.take j).flatten)[i].1 F ∧
        LCosetAt w y.mem (y.mem (F + 1 + T + i)) ((cls.take j).flatten)[i].2 F) ∧
    (∀ c ≤ F, y.mem c = m₀ c) ∧
    ∀ r : Fin 24, r ≠ t → r ≠ u → r ≠ s → r ≠ pos → r ≠ n → r ≠ blk → r ≠ len → r ≠ k →
      y.regs r = x₀.regs r

set_option maxHeartbeats 4000000 in
theorem outer_step {x₀ : Data 24} {F T Q : ℕ} {cls : List (List (LCoset N × LCoset N))}
    {m₀ : ℕ → ℕ} (hq : SetListListAt w m₀ Q cls F) (hT : cls.flatten.length = T)
    (hpq : x₀.regs pq = Q) (hres : x₀.regs res = F) (hbase : x₀.regs base2 = F + 1 + T)
    (hone : x₀.regs one = 1) (hfit : Fits w (F + 2 * T + 1)) (y : Data 24)
    (hy : OInv (w := w) x₀ F T cls m₀ (y.regs k) y) (hlt : y.regs k < cls.length) :
    ∃ z, ExecWithin w outerBody y z (15 * T + 10) ∧
      OInv (w := w) x₀ F T cls m₀ (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ypos, ycells, ymem, yregs⟩ := hy
  have ypq : y.regs pq = Q := by
    rw [yregs pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpq]
  have yres : y.regs res = F := by
    rw [yregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hres]
  have ybase : y.regs base2 = F + 1 + T := by
    rw [yregs base2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hbase]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hone]
  have hQf := hq.1
  have hb := hq.2.2 j hlt
  obtain ⟨B, hB⟩ : ∃ v, m₀ (Q + 1 + j) = v := ⟨_, rfl⟩
  rw [hB] at hb
  have hBf := hb.1
  have yB : y.mem (Q + 1 + j) = B := by rw [ymem _ (by omega), hB]
  have yBl : y.mem B = cls[j].length := by rw [ymem _ (by omega)]; exact hb.2.1
  have hfl : (cls.take (j + 1)).flatten = (cls.take j).flatten ++ cls[j] := flatten_take_succ hlt
  have hT' : (cls.take j).flatten.length + cls[j].length ≤ T := by
    have h1 : (cls.take (j + 1)).flatten.length ≤ cls.flatten.length := by
      rw [List.length_flatten, List.length_flatten]
      exact ((List.take_sublist (j + 1) cls).map List.length).sum_le_sum fun _ _ => Nat.zero_le _
    rw [hfl, List.length_append] at h1
    omega
  have hTi : cls[j].length * (13 + 2) + 2 + 6 ≤ 15 * T + 10 := by
    have : cls[j].length * (13 + 2) ≤ T * 15 := Nat.mul_le_mul (by omega) (le_refl _)
    omega
  have f1 : Fits w (Q + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold outerBody
  wram_exec [ypq, yone, hj, yB, yBl]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁n : z₁.regs n = 0 := by subst hz₁; wram_simp
  have z₁mem : z₁.mem = y.mem := by subst hz₁; rfl
  have z₁r : ∀ r : Fin 24, r ≠ t → r ≠ blk → r ≠ len → r ≠ n → z₁.regs r = y.regs r := by
    intro r h₁ h₂ h₃ h₄; subst hz₁; wram_simp
  have z₁blk : z₁.regs blk = B := by subst hz₁; wram_simp
  have z₁len : z₁.regs len = cls[j].length := by subst hz₁; wram_simp
  have hI₀ : IInv (w := w) z₁ F T (cls.take j).flatten cls[j] m₀ (z₁.regs n) z₁ := by
    rw [z₁n]
    unfold IInv
    rw [List.take_zero, List.append_nil, Nat.add_zero]
    refine ⟨by rw [z₁r pos (by decide) (by decide) (by decide) (by decide), ypos], ?_,
      fun c hc => by rw [z₁mem, ymem c hc], fun r _ _ _ _ _ => rfl⟩
    rw [z₁mem]
    exact ycells
  obtain ⟨z₂, hz₂, ⟨z₂pos, z₂cells, z₂mem, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := n) (limit := len) (body := innerBody) (N := cls[j].length)
      (T := 13) (IInv (w := w) z₁ F T (cls.take j).flatten cls[j] m₀)
      (fun y hy => by
        rw [hy.2.2.2 len (by decide) (by decide) (by decide) (by decide) (by decide), z₁len])
      (inner_step hb hT' z₁blk
        (by rw [z₁r res (by decide) (by decide) (by decide) (by decide), yres])
        (by rw [z₁r base2 (by decide) (by decide) (by decide) (by decide), ybase])
        (by rw [z₁r one (by decide) (by decide) (by decide) (by decide), yone]) hfit)
      (by omega) hI₀
  rw [z₁n, Nat.sub_zero] at hz₂
  rw [List.take_of_length_le le_rfl] at z₂cells
  have z₂k : z₂.regs k = j := by
    rw [z₂regs k (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r k (by decide) (by decide) (by decide) (by decide), hj]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r one (by decide) (by decide) (by decide) (by decide), yone]
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂k, z₂one]
  refine ⟨⟨?_, ?_, fun c hc => by wram_simp; exact z₂mem c hc,
    fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [z₂pos, hfl, List.length_append]
  · rw [hfl]
    wram_simp
    exact z₂cells
  · wram_simp
    rw [z₂regs r h₁ h₂ h₃ h₄ h₅, z₁r r h₁ h₆ h₇ h₅]
    exact yregs r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

/-- **The two halves of the flattened list.** -/
theorem lcosetList_halves {m : ℕ → ℕ} {F T f : ℕ} {fl : List (LCoset N × LCoset N)}
    (hT : fl.length = T) (hF : m F = T + T) (hb : F + 1 + T + T ≤ f)
    (h : ∀ i (hi : i < fl.length), LCosetAt w m (m (F + 1 + i)) fl[i].1 f ∧
      LCosetAt w m (m (F + 1 + T + i)) fl[i].2 f) :
    LCosetListAt w m F (fl.map Prod.fst ++ fl.map Prod.snd) f := by
  refine ⟨by simp only [List.length_append, List.length_map]; omega,
    by rw [hF]; simp only [List.length_append, List.length_map]; omega, fun idx hidx => ?_⟩
  simp only [List.length_append, List.length_map] at hidx
  rcases Nat.lt_or_ge idx T with h1 | h1
  · rw [List.getElem_append_left (by simp only [List.length_map]; omega)]
    simp only [List.getElem_map]
    exact (h idx (by omega)).1
  · rw [List.getElem_append_right (by simp only [List.length_map]; omega)]
    simp only [List.getElem_map, List.length_map]
    have := (h (idx - fl.length) (by omega)).2
    rw [show F + 1 + T + (idx - fl.length) = F + 1 + idx by omega] at this
    exact this

set_option maxHeartbeats 8000000 in
/-- **The cosets of the flattened classes on the word RAM.** With the classes `cls` at `pq`
(`SetListListAt`) below the frontier `f` and `f + 2 |cls.flatten| + 1` fitting a word, the program
writes `cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd` (`LCosetListAt`) at `f` (left in
`res`), within `time |cls| |cls.flatten|` instructions; the frontier ends at `f + 2 |cls.flatten| + 1`,
memory below `f` and `pq` are unchanged. -/
theorem exec {w : ℕ} (x : Data 24) {N f : ℕ} {cls : List (List (LCoset N × LCoset N))}
    (hf : x.regs frontier = f) (hq : SetListListAt w x.mem (x.regs pq) cls f)
    (hfit : Fits w (f + 2 * cls.flatten.length + 1)) :
    ∃ y, ExecWithin w program x y (time cls.length cls.flatten.length) ∧ y.regs res = f ∧
      LCosetListAt w y.mem f (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd)
        (y.regs frontier) ∧
      y.regs frontier = f + 2 * cls.flatten.length + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pq = x.regs pq := by
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pq = v := ⟨_, rfl⟩
  rw [hQ] at hq ⊢
  obtain ⟨T, hT⟩ : ∃ v, cls.flatten.length = v := ⟨_, rfl⟩
  rw [hT] at hfit ⊢
  have hc : x.mem Q = cls.length := hq.2.1
  have hQf := hq.1
  have hTv : (cls.map List.length).sum = T := by rw [← List.length_flatten, hT]
  have htime : time cls.length T = cls.length * (6 + 2) + cls.length * (15 * T + 10 + 2) + 30 :=
    rfl
  have f1 : Fits w (f + T + T) := hfit.of_le (by omega)
  unfold program
  wram_exec [hQ, hc]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁k : z₁.regs k = 0 := by subst hz₁; wram_simp
  have z₁mem : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁r : ∀ r : Fin 24, r ≠ one → r ≠ nc → r ≠ tot → r ≠ k → z₁.regs r = x.regs r := by
    intro r h₁ h₂ h₃ h₄; subst hz₁; wram_simp
  have z₁nc : z₁.regs nc = cls.length := by subst hz₁; wram_simp
  have z₁one : z₁.regs one = 1 := by subst hz₁; wram_simp
  have hC₀ : CInv z₁ cls (z₁.regs k) z₁ := by
    rw [z₁k]
    exact ⟨by subst hz₁; wram_simp; simp, rfl, fun r _ _ _ _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨z₂tot, z₂mem, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := nc) (body := countBody) (N := cls.length) (T := 6)
      (CInv z₁ cls)
      (fun y hy => by
        rw [hy.2.2 nc (by decide) (by decide) (by decide) (by decide) (by decide), z₁nc])
      (count_step (w := w) (by rw [z₁mem]; exact hq)
        (by rw [z₁r pq (by decide) (by decide) (by decide) (by decide), hQ]) z₁one
        (by rw [hT]; exact hfit))
      (by omega) hC₀
  rw [z₁k, Nat.sub_zero] at hz₂
  rw [List.take_of_length_le le_rfl, hTv] at z₂tot
  have z₂fr : z₂.regs frontier = f := by
    rw [z₂regs frontier (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r frontier (by decide) (by decide) (by decide) (by decide), hf]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by decide) (by decide) (by decide) (by decide) (by decide), z₁one]
  have z₂pq : z₂.regs pq = Q := by
    rw [z₂regs pq (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r pq (by decide) (by decide) (by decide) (by decide), hQ]
  have z₂nc : z₂.regs nc = cls.length := by
    rw [z₂regs nc (by decide) (by decide) (by decide) (by decide) (by decide), z₁nc]
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂fr, z₂tot, z₂one]
  refine WP.name fun z₃ hz₃ => ?_
  have z₃k : z₃.regs k = 0 := by subst hz₃; wram_simp
  have z₃low : ∀ c < f, z₃.mem c = x.mem c := fun c hc => by
    subst hz₃; wram_simp; rw [z₂mem, z₁mem]
  have z₃F : z₃.mem f = T + T := by subst hz₃; wram_simp
  have z₃r : ∀ r : Fin 24, r ≠ res → r ≠ t → r ≠ base2 → r ≠ pos → r ≠ k →
      z₃.regs r = z₂.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅; subst hz₃; wram_simp
  have hO₀ : OInv (w := w) z₃ f T cls z₃.mem (z₃.regs k) z₃ := by
    rw [z₃k]
    unfold OInv
    rw [List.take_zero, List.flatten_nil]
    refine ⟨by subst hz₃; wram_simp; rfl, fun i hi => absurd hi (by simp), fun c _ => rfl,
      fun r _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨z₄, hz₄, ⟨z₄pos, z₄cells, z₄mem, z₄regs⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := nc) (body := outerBody) (N := cls.length)
      (T := 15 * T + 10) (OInv (w := w) z₃ f T cls z₃.mem)
      (fun y hy => by
        rw [hy.2.2.2 nc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), z₃r nc (by decide) (by decide) (by decide) (by decide)
          (by decide), z₂nc])
      (outer_step (hq.mono_mem fun c hc => z₃low c hc) hT
        (by rw [z₃r pq (by decide) (by decide) (by decide) (by decide) (by decide), z₂pq])
        (by subst hz₃; wram_simp) (by subst hz₃; wram_simp)
        (by rw [z₃r one (by decide) (by decide) (by decide) (by decide) (by decide), z₂one])
        hfit)
      (by omega) hO₀
  rw [z₃k, Nat.sub_zero] at hz₄
  rw [List.take_of_length_le le_rfl] at z₄cells
  have z₃res : z₃.regs res = f := by subst hz₃; wram_simp
  have z₄res : z₄.regs res = f := by
    rw [z₄regs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z₃res]
  have z₄tot : z₄.regs tot = T := by
    rw [z₄regs tot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z₃r tot (by decide) (by decide) (by decide) (by decide)
      (by decide), z₂tot]
  have z₄one : z₄.regs one = 1 := by
    rw [z₄regs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z₃r one (by decide) (by decide) (by decide) (by decide)
      (by decide), z₂one]
  have z₄pq : z₄.regs pq = Q := by
    rw [z₄regs pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z₃r pq (by decide) (by decide) (by decide) (by decide)
      (by decide), z₂pq]
  have hL : LCosetListAt w z₄.mem f (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd)
      (f + 1 + T + T) :=
    lcosetList_halves hT (by rw [z₄mem f le_rfl, z₃F]) le_rfl fun i hi =>
      ⟨(z₄cells i hi).1.mono (by omega), (z₄cells i hi).2.mono (by omega)⟩
  refine WP.of_execWithin hz₄ ?_
  wram_exec [z₄res, z₄tot, z₄one]
  refine ⟨by wram_simp; exact z₄res, by wram_simp; exact hL, by wram_simp; omega,
    fun c hc => by wram_simp; rw [z₄mem c (by omega), z₃low c hc], by wram_simp; exact z₄pq⟩

/-- `FlatSmallW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 24 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {cls : List (List (LCoset N × LCoset N))} (hf : x.regs (g frontier) = f)
    (hq : SetListListAt w x.mem (x.regs (g pq)) cls f)
    (hfit : Fits w (f + 2 * cls.flatten.length + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time cls.length cls.flatten.length) ∧
      y.regs (g res) = f ∧
      LCosetListAt w y.mem f (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd)
        (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 2 * cls.flatten.length + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pq) = x.regs (g pq) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hq hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end FlatSmallW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
