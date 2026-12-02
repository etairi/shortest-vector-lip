import ShortestVectorLIP.WordRAM.SW19.CoSetFlat

/-!
# [SW19, Lemma 15] on the word RAM: the branch pairs of the transitive case of CL_Set (M9, W5)

In the transitive case CL_Set pairs the first coset `Δ_k` of every entry `k` of `L` with every
branch `c` of its second coset: `transBr = L.flatMap fun p => (branches p.2 B).map fun c => (p.1, c)`.
This file writes this list of pairs from `L` and the stored branches. It proves no numbered
statement of [SW19] or of the paper.

## Level F

* `CoSet.brPairs L Bs = (L.zip Bs).flatMap fun e => e.2.map fun c => (e.1.1, c)`;
  `brPairs_map`: `brPairs L (L.map h) = L.flatMap fun p => (h p).map fun c => (p.1, c)`.

## `CoSet.FlatBrW` (24 registers, no subroutine)

Interface `pL 0` (`L`, `SetListAt`, kept), `pB 1` (the branches `Bs`, an array of pointers to
`LCosetListAt`s, `|Bs| = |L|`, kept), `frontier 2`, `res 3`. A first pass adds the numbers of
branches (`T = |brPairs L Bs|`); the list `[T, …]` is written at the frontier (two nested loops: for
each entry `k`, for each branch `c` of `Bs[k]`, the pointer of `Δ_k` copied from the cell
`pL + 1 + 2k` and the pointer of `c`). Result: `SetListAt` of `brPairs L Bs`, ending exactly at
`f + 2T + 1`. `time c T = 8c + c (15 T + 20) + 30` for `c = |L|`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- **The branch pairs**: `(Δ_k, c)` for every entry `k` of `L` and every `c ∈ Bs[k]`, in order. -/
def brPairs (L : List (LCoset N × LCoset N)) (Bs : List (List (LCoset N))) :
    List (LCoset N × LCoset N) :=
  (L.zip Bs).flatMap fun e => e.2.map fun c => (e.1.1, c)

/-- **The branch pairs of the branches of the entries.** -/
theorem brPairs_map (L : List (LCoset N × LCoset N)) (h : LCoset N × LCoset N → List (LCoset N)) :
    brPairs L (L.map h) = L.flatMap fun p => (h p).map fun c => (p.1, c) := by
  rw [brPairs, zip_map_self, List.flatMap_map]

/-- The branch pairs of the first `j` entries. -/
abbrev brPre (L : List (LCoset N × LCoset N)) (Bs : List (List (LCoset N))) (j : ℕ) :
    List (LCoset N × LCoset N) :=
  ((L.zip Bs).take j).flatMap fun e => e.2.map fun c => (e.1.1, c)

theorem brPre_succ {L : List (LCoset N × LCoset N)} {Bs : List (List (LCoset N))} {j : ℕ}
    (hj : j < L.length) (hl : L.length = Bs.length) :
    brPre L Bs (j + 1) = brPre L Bs j ++ (Bs[j]'(by omega)).map fun c => (L[j].1, c) := by
  have hj' : j < (L.zip Bs).length := by rw [List.length_zip]; omega
  rw [brPre, brPre, List.take_succ_eq_append_getElem hj', List.flatMap_append,
    List.flatMap_singleton, List.getElem_zip]

theorem length_brPre {L : List (LCoset N × LCoset N)} {Bs : List (List (LCoset N))}
    (hl : L.length = Bs.length) : ∀ j ≤ L.length,
      (brPre L Bs j).length = ((Bs.take j).map List.length).sum
  | 0, _ => by simp
  | j + 1, hj => by
    rw [brPre_succ (by omega) hl, List.length_append, length_brPre hl j (by omega),
      List.length_map, List.take_succ_eq_append_getElem (by omega), List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]

theorem brPre_length {L : List (LCoset N × LCoset N)} {Bs : List (List (LCoset N))}
    (hl : L.length = Bs.length) : brPre L Bs L.length = brPairs L Bs := by
  rw [brPre, List.take_of_length_le (by rw [List.length_zip]; omega)]
  rfl

end LevelF

namespace FlatBrW

/-- Input: the list `L` (kept). -/
abbrev pL : Fin 24 := 0
/-- Input: the branches (kept). -/
abbrev pB : Fin 24 := 1
/-- The frontier. -/
abbrev frontier : Fin 24 := 2
/-- Output: the list of pairs. -/
abbrev res : Fin 24 := 3
/-- Constant one. -/
abbrev one : Fin 24 := 4
/-- The number of entries. -/
abbrev nc : Fin 24 := 5
/-- The entry index. -/
abbrev k : Fin 24 := 6
/-- The number of pairs `T`. -/
abbrev tot : Fin 24 := 7
/-- Address scratch. -/
abbrev t : Fin 24 := 8
/-- Value scratch. -/
abbrev u : Fin 24 := 9
/-- The branches of the entry. -/
abbrev blk : Fin 24 := 10
/-- Their number. -/
abbrev len : Fin 24 := 11
/-- The branch index. -/
abbrev n : Fin 24 := 12
/-- The index in the list of pairs. -/
abbrev pos : Fin 24 := 13
/-- Address scratch. -/
abbrev s : Fin 24 := 14
/-- The pointer of `Δ_k`. -/
abbrev dl : Fin 24 := 15

/-- One entry of the first pass: add its number of branches. -/
def countBody : Code .standard 24 := ram[
  t ← pB + one; t ← t + k; blk ← *t; u ← *blk; tot ← tot + u; k ← k + one ]

/-- The first pass. -/
def countLoop : Code .standard 24 := .loop (.lt k nc) countBody

/-- One branch: the pair `(→Δ_k, →c)`. -/
def innerBody : Code .standard 24 := ram[
  t ← blk + one; t ← t + n; u ← *t; s ← res + one; s ← s + pos; s ← s + pos; *s ← dl;
  s ← s + one; *s ← u; pos ← pos + one; n ← n + one ]

/-- All branches of an entry. -/
def innerLoop : Code .standard 24 := .loop (.lt n len) innerBody

/-- One entry. -/
def outerBody : Code .standard 24 := ram[
  t ← pB + one; t ← t + k; blk ← *t; len ← *blk; t ← pL + one; t ← t + k; t ← t + k; dl ← *t;
  n ← #0; ⟪innerLoop⟫; k ← k + one ]

/-- All entries. -/
def outerLoop : Code .standard 24 := .loop (.lt k nc) outerBody

/-- **The branch pairs.** -/
def program : Code .standard 24 := ram[
  one ← #1; nc ← *pB; tot ← #0; k ← #0; ⟪countLoop⟫;
  res ← frontier; *res ← tot; pos ← #0; k ← #0; ⟪outerLoop⟫;
  t ← res + one; t ← t + tot; t ← t + tot; frontier ← t ]

/-- The instruction bound for `c` entries and `T` pairs in all. -/
def time (c T : ℕ) : ℕ := c * (6 + 2) + c * (15 * T + 18 + 2) + 30

theorem time_mono {c c' T T' : ℕ} (hc : c ≤ c') (hT : T ≤ T') : time c T ≤ time c' T' := by
  unfold time
  have h₁ : c * (6 + 2) ≤ c' * (6 + 2) := Nat.mul_le_mul_right _ hc
  have h₂ : c * (15 * T + 18 + 2) ≤ c' * (15 * T' + 18 + 2) := Nat.mul_le_mul hc (by omega)
  omega

variable {w : ℕ} {N : ℕ}

/-- The array of the branches. -/
def BrArrAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (Bs : List (List (LCoset N))) (f : ℕ) : Prop :=
  q + 1 + Bs.length ≤ f ∧ m q = Bs.length ∧
    ∀ k (hk : k < Bs.length), LCosetListAt w m (m (q + 1 + k)) Bs[k] f

theorem BrArrAt.mono_mem {m m' : ℕ → ℕ} {q f : ℕ} {Bs : List (List (LCoset N))}
    (h : BrArrAt w m q Bs f) (hm : ∀ a < f, m' a = m a) : BrArrAt w m' q Bs f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

/-- The invariant of the first pass after `j` entries. -/
def CInv (x₀ : Data 24) (Bs : List (List (LCoset N))) (j : ℕ) (y : Data 24) : Prop :=
  y.regs tot = ((Bs.take j).map List.length).sum ∧ y.mem = x₀.mem ∧
    ∀ r : Fin 24, r ≠ t → r ≠ blk → r ≠ u → r ≠ tot → r ≠ k → y.regs r = x₀.regs r

theorem count_step {x₀ : Data 24} {Bs : List (List (LCoset N))} {Q f T : ℕ}
    (hq : BrArrAt w x₀.mem Q Bs f) (hT : (Bs.map List.length).sum = T) (hpB : x₀.regs pB = Q)
    (hone : x₀.regs one = 1) (hfit : Fits w (f + 2 * T + 1)) (y : Data 24)
    (hy : CInv x₀ Bs (y.regs k) y) (hlt : y.regs k < Bs.length) :
    ∃ z, ExecWithin w countBody y z 6 ∧ CInv x₀ Bs (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ytot, ymem, yregs⟩ := hy
  have ypB : y.regs pB = Q := by rw [yregs pB (by decide) (by decide) (by decide) (by decide)
    (by decide), hpB]
  have yone : y.regs one = 1 := by rw [yregs one (by decide) (by decide) (by decide) (by decide)
    (by decide), hone]
  have hQf := hq.1
  have hb := hq.2.2 j hlt
  obtain ⟨B, hB⟩ : ∃ v, x₀.mem (Q + 1 + j) = v := ⟨_, rfl⟩
  rw [hB] at hb
  have yB : y.mem (Q + 1 + j) = B := by rw [ymem, hB]
  have yBl : y.mem B = Bs[j].length := by rw [ymem]; exact hb.2.1
  have hsum : ((Bs.take (j + 1)).map List.length).sum =
      ((Bs.take j).map List.length).sum + Bs[j].length := by
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
  have hle : ((Bs.take (j + 1)).map List.length).sum ≤ T := by
    rw [← hT]
    exact ((List.take_sublist (j + 1) Bs).map List.length).sum_le_sum fun _ _ => Nat.zero_le _
  have f1 : Fits w (Q + 1 + j) := hfit.of_le (by have := hq.1; omega)
  have f2 : Fits w (((Bs.take j).map List.length).sum + Bs[j].length) :=
    hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by have := hq.1; omega)
  unfold countBody
  wram_exec [ypB, yone, hj, yB, yBl, ytot]
  refine ⟨⟨by wram_simp; rw [hsum], by wram_simp; exact ymem, fun r h₁ h₂ h₃ h₄ h₅ => ?_⟩,
    by wram_simp⟩
  wram_simp
  exact yregs r h₁ h₂ h₃ h₄ h₅


/-- The invariant of the branch loop of an entry after `nn` branches (`pre0` the pairs of the
entries before, `Δ` the first coset of the entry, `cl` its branches). -/
def IInv (x₀ : Data 24) (F : ℕ) (pre0 : List (LCoset N × LCoset N)) (Δ : LCoset N)
    (cl : List (LCoset N)) (m₀ : ℕ → ℕ) (nn : ℕ) (y : Data 24) : Prop :=
  y.regs pos = pre0.length + nn ∧
    (∀ i (hi : i < (pre0 ++ (cl.take nn).map fun c => (Δ, c)).length),
      LCosetAt w y.mem (y.mem (F + 1 + i + i)) (pre0 ++ (cl.take nn).map fun c => (Δ, c))[i].1 F ∧
        LCosetAt w y.mem (y.mem (F + 1 + i + i + 1))
          (pre0 ++ (cl.take nn).map fun c => (Δ, c))[i].2 F) ∧
    (∀ c ≤ F, y.mem c = m₀ c) ∧
    ∀ r : Fin 24, r ≠ t → r ≠ u → r ≠ s → r ≠ pos → r ≠ n → y.regs r = x₀.regs r

set_option maxHeartbeats 4000000 in
theorem inner_step {x₀ : Data 24} {F T Bk D : ℕ} {pre0 : List (LCoset N × LCoset N)}
    {Δ : LCoset N} {cl : List (LCoset N)} {m₀ : ℕ → ℕ} (hB : LCosetListAt w m₀ Bk cl F)
    (hΔ : LCosetAt w m₀ D Δ F) (hT : pre0.length + cl.length ≤ T)
    (hblk : x₀.regs blk = Bk) (hres : x₀.regs res = F) (hdl : x₀.regs dl = D)
    (hone : x₀.regs one = 1) (hfit : Fits w (F + 2 * T + 1)) (y : Data 24)
    (hy : IInv (w := w) x₀ F pre0 Δ cl m₀ (y.regs n) y) (hlt : y.regs n < cl.length) :
    ∃ z, ExecWithin w innerBody y z 11 ∧ IInv (w := w) x₀ F pre0 Δ cl m₀ (y.regs n + 1) z ∧
      z.regs n = y.regs n + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs n = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ypos, ycells, ymem, yregs⟩ := hy
  have yblk : y.regs blk = Bk := by
    rw [yregs blk (by decide) (by decide) (by decide) (by decide) (by decide), hblk]
  have yres : y.regs res = F := by
    rw [yregs res (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  have ydl : y.regs dl = D := by
    rw [yregs dl (by decide) (by decide) (by decide) (by decide) (by decide), hdl]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hBf := hB.1
  have hc := hB.2.2 j hlt
  have r1 : y.mem (Bk + 1 + j) = m₀ (Bk + 1 + j) := ymem _ (by omega)
  obtain ⟨P, hP⟩ : ∃ v, y.regs pos = v := ⟨_, rfl⟩
  have hPv : P = pre0.length + j := by rw [← hP, ypos]
  have hlen : (pre0 ++ (cl.take j).map fun c => (Δ, c)).length = P := by
    rw [List.length_append, List.length_map, List.length_take, hPv]; omega
  have hlist : pre0 ++ (cl.take (j + 1)).map (fun c => (Δ, c)) =
      (pre0 ++ (cl.take j).map fun c => (Δ, c)) ++ [(Δ, cl[j])] := by
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
      List.append_assoc]
  have f1 : Fits w (Bk + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + P + P + 1) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  have f4 : Fits w (P + 1) := hfit.of_le (by omega)
  unfold innerBody
  wram_exec [yblk, yone, hj, r1, yres, hP, ydl]
  refine ⟨⟨by wram_simp; omega, fun i hi => ?_, fun c hc => ?_, fun r h₁ h₂ h₃ h₄ h₅ => ?_⟩,
    by wram_simp⟩
  · have he : (pre0 ++ (cl.take (j + 1)).map fun c => (Δ, c))[i] =
        ((pre0 ++ (cl.take j).map fun c => (Δ, c)) ++ [(Δ, cl[j])])[i]'(by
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
        exact hΔ.mono_mem fun c hc => by sw19co_upd; exact ymem c (by omega)
      · wram_simp
        exact hc.mono_mem fun c hc => by sw19co_upd; exact ymem c (by omega)
  · wram_simp
    exact ymem c hc
  · wram_simp
    exact yregs r h₁ h₂ h₃ h₄ h₅

/-- The invariant of the entry loop after `j` entries. -/
def OInv (x₀ : Data 24) (F : ℕ) (L : List (LCoset N × LCoset N)) (Bs : List (List (LCoset N)))
    (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 24) : Prop :=
  y.regs pos = (brPre L Bs j).length ∧
    (∀ i (hi : i < (brPre L Bs j).length),
      LCosetAt w y.mem (y.mem (F + 1 + i + i)) (brPre L Bs j)[i].1 F ∧
        LCosetAt w y.mem (y.mem (F + 1 + i + i + 1)) (brPre L Bs j)[i].2 F) ∧
    (∀ c ≤ F, y.mem c = m₀ c) ∧
    ∀ r : Fin 24, r ≠ t → r ≠ u → r ≠ s → r ≠ pos → r ≠ n → r ≠ blk → r ≠ len → r ≠ dl →
      r ≠ k → y.regs r = x₀.regs r

set_option maxHeartbeats 4000000 in
theorem outer_step {x₀ : Data 24} {F T QL QB : ℕ} {L : List (LCoset N × LCoset N)}
    {Bs : List (List (LCoset N))} {m₀ : ℕ → ℕ} (hL : SetListAt w m₀ QL L F)
    (hB : BrArrAt w m₀ QB Bs F) (hl : L.length = Bs.length) (hT : (brPairs L Bs).length = T)
    (hpL : x₀.regs pL = QL) (hpB : x₀.regs pB = QB) (hres : x₀.regs res = F)
    (hone : x₀.regs one = 1) (hfit : Fits w (F + 2 * T + 1)) (y : Data 24)
    (hy : OInv (w := w) x₀ F L Bs m₀ (y.regs k) y) (hlt : y.regs k < L.length) :
    ∃ z, ExecWithin w outerBody y z (15 * T + 18) ∧
      OInv (w := w) x₀ F L Bs m₀ (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ypos, ycells, ymem, yregs⟩ := hy
  have ypL : y.regs pL = QL := by
    rw [yregs pL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hpL]
  have ypB : y.regs pB = QB := by
    rw [yregs pB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hpB]
  have yres : y.regs res = F := by
    rw [yregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hres]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hone]
  have hjB : j < Bs.length := by omega
  have hLf := hL.1
  have hQf := hB.1
  have hb := hB.2.2 j hjB
  obtain ⟨Bk, hBk⟩ : ∃ v, m₀ (QB + 1 + j) = v := ⟨_, rfl⟩
  rw [hBk] at hb
  have hBkf := hb.1
  obtain ⟨hΔ, -⟩ := hL.2.2 j hlt
  obtain ⟨D, hD⟩ : ∃ v, m₀ (QL + 1 + 2 * j) = v := ⟨_, rfl⟩
  rw [hD] at hΔ
  have yBk : y.mem (QB + 1 + j) = Bk := by rw [ymem _ (by omega), hBk]
  have yBl : y.mem Bk = Bs[j].length := by rw [ymem _ (by omega)]; exact hb.2.1
  have yD : y.mem (QL + 1 + j + j) = D := by
    rw [ymem _ (by omega), show QL + 1 + j + j = QL + 1 + 2 * j by omega, hD]
  have hfl : brPre L Bs (j + 1) = brPre L Bs j ++ Bs[j].map fun c => (L[j].1, c) :=
    brPre_succ hlt hl
  have hT' : (brPre L Bs j).length + Bs[j].length ≤ T := by
    have h1 : (brPre L Bs (j + 1)).length ≤ (brPairs L Bs).length := by
      rw [length_brPre hl _ (by omega), ← brPre_length hl, length_brPre hl _ le_rfl]
      exact ((List.take_sublist_take_left (by omega)).map List.length).sum_le_sum
        fun _ _ => Nat.zero_le _
    rw [hfl, List.length_append, List.length_map] at h1
    omega
  have hTi : Bs[j].length * (11 + 2) + 2 + 10 ≤ 15 * T + 18 := by
    have : Bs[j].length * (11 + 2) ≤ T * 15 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have f1 : Fits w (QB + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (QL + 1 + j + j) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold outerBody
  wram_exec [ypB, yone, hj, yBk, yBl, ypL, yD]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁n : z₁.regs n = 0 := by subst hz₁; wram_simp
  have z₁mem : z₁.mem = y.mem := by subst hz₁; rfl
  have z₁r : ∀ r : Fin 24, r ≠ t → r ≠ blk → r ≠ len → r ≠ dl → r ≠ n →
      z₁.regs r = y.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅; subst hz₁; wram_simp
  have z₁blk : z₁.regs blk = Bk := by subst hz₁; wram_simp
  have z₁len : z₁.regs len = Bs[j].length := by subst hz₁; wram_simp
  have z₁dl : z₁.regs dl = D := by subst hz₁; wram_simp
  have hI₀ : IInv (w := w) z₁ F (brPre L Bs j) L[j].1 Bs[j] m₀ (z₁.regs n) z₁ := by
    rw [z₁n]
    unfold IInv
    rw [List.take_zero, List.map_nil, List.append_nil, Nat.add_zero]
    refine ⟨by rw [z₁r pos (by decide) (by decide) (by decide) (by decide) (by decide), ypos],
      ?_, fun c hc => by rw [z₁mem, ymem c hc], fun r _ _ _ _ _ => rfl⟩
    rw [z₁mem]
    exact ycells
  obtain ⟨z₂, hz₂, ⟨z₂pos, z₂cells, z₂mem, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := n) (limit := len) (body := innerBody) (N := Bs[j].length)
      (T := 11) (IInv (w := w) z₁ F (brPre L Bs j) L[j].1 Bs[j] m₀)
      (fun y hy => by
        rw [hy.2.2.2 len (by decide) (by decide) (by decide) (by decide) (by decide), z₁len])
      (inner_step hb hΔ hT' z₁blk
        (by rw [z₁r res (by decide) (by decide) (by decide) (by decide) (by decide), yres])
        z₁dl
        (by rw [z₁r one (by decide) (by decide) (by decide) (by decide) (by decide), yone]) hfit)
      (by omega) hI₀
  rw [z₁n, Nat.sub_zero] at hz₂
  rw [List.take_of_length_le le_rfl] at z₂cells
  have z₂k : z₂.regs k = j := by
    rw [z₂regs k (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r k (by decide) (by decide) (by decide) (by decide) (by decide), hj]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r one (by decide) (by decide) (by decide) (by decide) (by decide), yone]
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂k, z₂one]
  refine ⟨⟨?_, ?_, fun c hc => by wram_simp; exact z₂mem c hc,
    fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [z₂pos, hfl, List.length_append, List.length_map]
  · rw [hfl]
    wram_simp
    exact z₂cells
  · wram_simp
    rw [z₂regs r h₁ h₂ h₃ h₄ h₅, z₁r r h₁ h₆ h₇ h₈ h₅]
    exact yregs r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉

set_option maxHeartbeats 8000000 in
/-- **The branch pairs on the word RAM.** With `L` at `pL` (`SetListAt`) and its branches `Bs` at
`pB` (`BrArrAt`, `|Bs| = |L|`) below the frontier `f`, and `f + 2 |brPairs L Bs| + 1` fitting a
word, the program writes `brPairs L Bs` (`SetListAt`) at `f` (left in `res`), within
`time |L| |brPairs L Bs|` instructions; the frontier ends at `f + 2 |brPairs L Bs| + 1`, memory below
`f` and `pL`, `pB` are unchanged. -/
theorem exec {w : ℕ} (x : Data 24) {N f : ℕ} {L : List (LCoset N × LCoset N)}
    {Bs : List (List (LCoset N))} (hf : x.regs frontier = f)
    (hL : SetListAt w x.mem (x.regs pL) L f) (hB : BrArrAt w x.mem (x.regs pB) Bs f)
    (hl : L.length = Bs.length) (hfit : Fits w (f + 2 * (brPairs L Bs).length + 1)) :
    ∃ y, ExecWithin w program x y (time L.length (brPairs L Bs).length) ∧ y.regs res = f ∧
      SetListAt w y.mem f (brPairs L Bs) (y.regs frontier) ∧
      y.regs frontier = f + 2 * (brPairs L Bs).length + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pL = x.regs pL ∧ y.regs pB = x.regs pB := by
  obtain ⟨QL, hQL⟩ : ∃ v, x.regs pL = v := ⟨_, rfl⟩
  obtain ⟨QB, hQB⟩ : ∃ v, x.regs pB = v := ⟨_, rfl⟩
  rw [hQL] at hL ⊢
  rw [hQB] at hB ⊢
  obtain ⟨T, hT⟩ : ∃ v, (brPairs L Bs).length = v := ⟨_, rfl⟩
  rw [hT] at hfit ⊢
  have hc : x.mem QB = L.length := by rw [hB.2.1, hl]
  have hQf := hB.1
  have hTv : (Bs.map List.length).sum = T := by
    rw [← hT, ← brPre_length hl, length_brPre hl _ le_rfl,
      List.take_of_length_le (by omega)]
  have f1 : Fits w (f + T + T) := hfit.of_le (by omega)
  unfold program
  wram_exec [hQB, hc]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁k : z₁.regs k = 0 := by subst hz₁; wram_simp
  have z₁mem : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁r : ∀ r : Fin 24, r ≠ one → r ≠ nc → r ≠ tot → r ≠ k → z₁.regs r = x.regs r := by
    intro r h₁ h₂ h₃ h₄; subst hz₁; wram_simp
  have z₁nc : z₁.regs nc = L.length := by subst hz₁; wram_simp
  have z₁one : z₁.regs one = 1 := by subst hz₁; wram_simp
  have hC₀ : CInv z₁ Bs (z₁.regs k) z₁ := by
    rw [z₁k]
    exact ⟨by subst hz₁; wram_simp; simp, rfl, fun r _ _ _ _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨z₂tot, z₂mem, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := nc) (body := countBody) (N := L.length) (T := 6)
      (CInv z₁ Bs)
      (fun y hy => by
        rw [hy.2.2 nc (by decide) (by decide) (by decide) (by decide) (by decide), z₁nc])
      (fun y hy hlt => count_step (w := w) (by rw [z₁mem]; exact hB) hTv
        (by rw [z₁r pB (by decide) (by decide) (by decide) (by decide), hQB]) z₁one hfit y hy
        (by omega))
      (by omega) hC₀
  rw [z₁k, Nat.sub_zero] at hz₂
  rw [List.take_of_length_le (by omega), hTv] at z₂tot
  have z₂fr : z₂.regs frontier = f := by
    rw [z₂regs frontier (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r frontier (by decide) (by decide) (by decide) (by decide), hf]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by decide) (by decide) (by decide) (by decide) (by decide), z₁one]
  have z₂pL : z₂.regs pL = QL := by
    rw [z₂regs pL (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r pL (by decide) (by decide) (by decide) (by decide), hQL]
  have z₂pB : z₂.regs pB = QB := by
    rw [z₂regs pB (by decide) (by decide) (by decide) (by decide) (by decide),
      z₁r pB (by decide) (by decide) (by decide) (by decide), hQB]
  have z₂nc : z₂.regs nc = L.length := by
    rw [z₂regs nc (by decide) (by decide) (by decide) (by decide) (by decide), z₁nc]
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂fr, z₂tot]
  refine WP.name fun z₃ hz₃ => ?_
  have z₃k : z₃.regs k = 0 := by subst hz₃; wram_simp
  have z₃low : ∀ c < f, z₃.mem c = x.mem c := fun c hc => by
    subst hz₃; wram_simp; rw [z₂mem, z₁mem]
  have z₃F : z₃.mem f = T := by subst hz₃; wram_simp
  have z₃r : ∀ r : Fin 24, r ≠ res → r ≠ pos → r ≠ k → z₃.regs r = z₂.regs r := by
    intro r h₁ h₂ h₃; subst hz₃; wram_simp
  have z₃res : z₃.regs res = f := by subst hz₃; wram_simp
  have hO₀ : OInv (w := w) z₃ f L Bs z₃.mem (z₃.regs k) z₃ := by
    rw [z₃k]
    unfold OInv
    rw [brPre, List.take_zero, List.flatMap_nil]
    refine ⟨by subst hz₃; wram_simp; rfl, fun i hi => absurd hi (by simp), fun c _ => rfl,
      fun r _ _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨z₄, hz₄, ⟨z₄pos, z₄cells, z₄mem, z₄regs⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := nc) (body := outerBody) (N := L.length)
      (T := 15 * T + 18) (OInv (w := w) z₃ f L Bs z₃.mem)
      (fun y hy => by
        rw [hy.2.2.2 nc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), z₃r nc (by decide) (by decide) (by decide), z₂nc])
      (outer_step (hL.mono_mem fun c hc => z₃low c hc) (hB.mono_mem fun c hc => z₃low c hc) hl
        hT (by rw [z₃r pL (by decide) (by decide) (by decide), z₂pL])
        (by rw [z₃r pB (by decide) (by decide) (by decide), z₂pB]) z₃res
        (by rw [z₃r one (by decide) (by decide) (by decide), z₂one]) hfit)
      (by omega) hO₀
  rw [z₃k, Nat.sub_zero] at hz₄
  rw [brPre_length hl] at z₄cells
  have z₄res : z₄.regs res = f := by
    rw [z₄regs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), z₃res]
  have z₄tot : z₄.regs tot = T := by
    rw [z₄regs tot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), z₃r tot (by decide) (by decide) (by decide), z₂tot]
  have z₄one : z₄.regs one = 1 := by
    rw [z₄regs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), z₃r one (by decide) (by decide) (by decide), z₂one]
  have z₄pL : z₄.regs pL = QL := by
    rw [z₄regs pL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), z₃r pL (by decide) (by decide) (by decide), z₂pL]
  have z₄pB : z₄.regs pB = QB := by
    rw [z₄regs pB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), z₃r pB (by decide) (by decide) (by decide), z₂pB]
  have hS : SetListAt w z₄.mem f (brPairs L Bs) (f + 1 + T + T) := by
    refine ⟨by omega, by rw [z₄mem f le_rfl, z₃F, hT], fun i hi => ?_⟩
    obtain ⟨e₁, e₂⟩ := z₄cells i hi
    rw [show f + 1 + 2 * i = f + 1 + i + i by omega, show f + 2 + 2 * i = f + 1 + i + i + 1 by omega]
    exact ⟨e₁.mono (by omega), e₂.mono (by omega)⟩
  refine WP.of_execWithin hz₄ ?_
  wram_exec [z₄res, z₄tot, z₄one]
  refine ⟨by unfold time; omega, by wram_simp; exact z₄res, by wram_simp; exact hS,
    by wram_simp; omega, fun c hc => by wram_simp; rw [z₄mem c (by omega), z₃low c hc],
    by wram_simp; exact z₄pL, by wram_simp; exact z₄pB⟩

/-- `FlatBrW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 24 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {L : List (LCoset N × LCoset N)} {Bs : List (List (LCoset N))} (hf : x.regs (g frontier) = f)
    (hL : SetListAt w x.mem (x.regs (g pL)) L f) (hB : BrArrAt w x.mem (x.regs (g pB)) Bs f)
    (hl : L.length = Bs.length) (hfit : Fits w (f + 2 * (brPairs L Bs).length + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length (brPairs L Bs).length) ∧
      y.regs (g res) = f ∧ SetListAt w y.mem f (brPairs L Bs) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 2 * (brPairs L Bs).length + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pL) = x.regs (g pL) ∧ y.regs (g pB) = x.regs (g pB) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hL hB hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end FlatBrW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
