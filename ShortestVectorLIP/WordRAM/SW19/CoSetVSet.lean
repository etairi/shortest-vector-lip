import ShortestVectorLIP.WordRAM.SW19.CoSetStart1
import ShortestVectorLIP.WordRAM.SW19.CoSetClasses3

/-!
# [SW19, Lemma 15] on the word RAM: operations on sets of vertices for CL_Set (M9, W5)

The first transition of CL_Set needs the sets `A₁ ∪ C` and `A ∖ A₁` of the case "all `A_{i,1}`
equal" (`eqInstOne`, `eqBundleInst`, `eqKey`, `Algorithm/SW19/CLSetIntr.lean`), and two of its
tests reduce to the number of distinct keys of a list. It proves no numbered statement of [SW19] or
of the paper.

* `CoSet.VSetUnionW` (12 registers): `A ∪ B` (`VSetAt`) from `A`, `B` of the same degree `N`.
  `time N = 15 N + 12`, `N + 1` cells.
* `CoSet.VSetDiffW` (12 registers): `A ∖ B`. Same costs.
* Level F: `CoSet.allEq_iff_length_sortDedup` (the test "all `A_{i,1}` equal" is "one distinct
  flag list"), `CoSet.length_ordClasses_eq_sortDedup` (the number of classes is the number of
  distinct keys).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Level F -/

section LevelF

variable {α : Type*}

/-- **The number of classes** of an ordered partition is the number of distinct keys. -/
theorem length_ordClasses_eq_sortDedup (key : α → List ℕ) (l : List α) :
    (ordClasses key l).length = (Keys.sortDedup (l.map key)).length := by
  unfold ordClasses
  rw [List.length_map, keyList_eq_sortDedup]

/-- **All entries of a nonempty list have the key of the first** iff there is exactly one
distinct key. -/
theorem all_eq_head_iff_length_sortDedup {l : List α} (key : α → List ℕ) {a : α}
    (hl : l.head? = some a) :
    (∀ b ∈ l, key b = key a) ↔ (Keys.sortDedup (l.map key)).length = 1 := by
  have ha : a ∈ l := List.mem_of_mem_head? hl
  constructor
  · intro h
    have e : Keys.sortDedup (l.map key) = [key a] := by
      refine Keys.eq_sortDedup_of (List.pairwise_singleton _ _) fun s => ?_
      rw [List.mem_singleton, List.mem_map]
      constructor
      · rintro rfl
        exact ⟨a, ha, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact h b hb
    rw [e, List.length_singleton]
  · intro h b hb
    obtain ⟨k, hk⟩ : ∃ k, Keys.sortDedup (l.map key) = [k] := List.length_eq_one_iff.1 h
    have h1 : key b ∈ Keys.sortDedup (l.map key) :=
      Keys.mem_sortDedup.2 (List.mem_map_of_mem hb)
    have h2 : key a ∈ Keys.sortDedup (l.map key) :=
      Keys.mem_sortDedup.2 (List.mem_map_of_mem ha)
    rw [hk, List.mem_singleton] at h1 h2
    rw [h1, h2]

variable {N : ℕ}

/-- **The test "all `A_{i,1}` equal"** of `clSet`, for nonempty `L`, is that the flag lists of the
canonical orbits `minOrbit Θᵢτᵢ A` have one distinct value. -/
theorem allEq_iff_length_sortDedup (x : SetInst N) (hL : x.L ≠ []) :
    x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true ↔
      (Keys.sortDedup (x.L.map fun p => vflags (minOrbit p.2 x.A))).length = 1 := by
  obtain ⟨p₀, l, hx⟩ : ∃ p₀ l, x.L = p₀ :: l := List.exists_cons_of_ne_nil hL
  have hhd : x.L.head? = some p₀ := by rw [hx]; rfl
  have hset : setHd x = p₀ := by rw [setHd, firstPair, hx]; rfl
  rw [← all_eq_head_iff_length_sortDedup (fun p : LCoset N × LCoset N =>
    vflags (minOrbit p.2 x.A)) hhd, List.all_eq_true, hset]
  refine forall₂_congr fun b _ => ?_
  rw [decide_eq_true_iff]
  exact ⟨fun h => by rw [h], fun h => vflags_injective h⟩

end LevelF

/-! ### `VSetUnionW` -/

namespace VSetUnionW

/-- Input: `A` (kept). -/
abbrev pa : Fin 12 := 0
/-- Input: `B` (kept). -/
abbrev pb : Fin 12 := 1
/-- The frontier. -/
abbrev frontier : Fin 12 := 2
/-- Output: `A ∪ B`, at the initial frontier. -/
abbrev res : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- The degree. -/
abbrev n : Fin 12 := 5
/-- The vertex. -/
abbrev i : Fin 12 := 6
/-- Scratch. -/
abbrev t : Fin 12 := 7
/-- Scratch. -/
abbrev u : Fin 12 := 8
/-- Scratch. -/
abbrev s : Fin 12 := 9

/-- One vertex: its flag in `A ∪ B`. -/
def body : Code .standard 12 := ram[
  t ← pa + one; t ← t + i; t ← *t; u ← pb + one; u ← u + i; u ← *u; s ← res + one; s ← s + i;
  if t = one then [ *s ← one ] else [ *s ← u ]; i ← i + one ]

/-- **The union** `A ∪ B` at the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; n ← *pa; *res ← n; t ← res + one; t ← t + n; frontier ← t; i ← #0;
  while i < n do [ ⟪body⟫ ] ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := N * (13 + 2) + 12

/-- The cells written for degree `N`. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- The invariant after the vertices below `k`. -/
def Inv {N : ℕ} (A B : Finset (Fin N)) (x₀ : Data 12) (f k : ℕ) (y : Data 12) : Prop :=
  (∀ c, ¬(f + 1 ≤ c ∧ c < f + 1 + k) → y.mem c = x₀.mem c) ∧
    (∀ j : Fin N, (j : ℕ) < k → y.mem (f + 1 + j) = if j ∈ A ∪ B then 1 else 0) ∧
    ∀ r : Fin 12, r ≠ i → r ≠ t → r ≠ u → r ≠ s → y.regs r = x₀.regs r

theorem step {w N P Q f : ℕ} {A B : Finset (Fin N)} {x₀ : Data 12} (hA : VSetAt w x₀.mem P A f)
    (hB : VSetAt w x₀.mem Q B f) (hP : x₀.regs pa = P) (hQ : x₀.regs pb = Q)
    (hres : x₀.regs res = f) (hone : x₀.regs one = 1) (hfit : Fits w (f + N + 1))
    (y : Data 12) (hy : Inv A B x₀ f (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 13 ∧ Inv A B x₀ f (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ymem, yset, yregs⟩ := hy
  have hAf := hA.1
  have hBf := hB.1
  have yP : y.regs pa = P := by rw [yregs pa (by decide) (by decide) (by decide) (by decide), hP]
  have yQ : y.regs pb = Q := by rw [yregs pb (by decide) (by decide) (by decide) (by decide), hQ]
  have yres : y.regs res = f := by
    rw [yregs res (by decide) (by decide) (by decide) (by decide), hres]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have ha : y.mem (P + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ A then 1 else 0 := by
    rw [ymem _ (by omega)]; exact hA.2.2 ⟨k, hlt⟩
  have hb : y.mem (Q + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ B then 1 else 0 := by
    rw [ymem _ (by omega)]; exact hB.2.2 ⟨k, hlt⟩
  have f1 : Fits w (P + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (Q + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f4 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  by_cases hkA : (⟨k, hlt⟩ : Fin N) ∈ A
  · rw [ite_eq_left hkA] at ha
    wram_exec [yP, yQ, yres, yone, ha, hb, hk]
    refine ⟨⟨fun c hc => ?_, fun j hj => ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
    · wram_simp
      exact ymem c (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · wram_simp
        exact yset j hj
      · have e : j = ⟨k, hlt⟩ := Fin.ext hj
        subst e
        wram_simp
        rw [ite_eq_left (Finset.mem_union_left _ hkA)]
    · wram_simp
      exact yregs r h₁ h₂ h₃ h₄
  · rw [ite_eq_right hkA] at ha
    wram_exec [yP, yQ, yres, yone, ha, hb, hk]
    refine ⟨⟨fun c hc => ?_, fun j hj => ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
    · wram_simp
      exact ymem c (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · wram_simp
        exact yset j hj
      · have e : j = ⟨k, hlt⟩ := Fin.ext hj
        subst e
        wram_simp
        by_cases hkB : (⟨k, hlt⟩ : Fin N) ∈ B
        · rw [ite_eq_left hkB, ite_eq_left (Finset.mem_union_right _ hkB)]
        · rw [ite_eq_right hkB, ite_eq_right (fun h => (Finset.mem_union.1 h).elim hkA hkB)]
    · wram_simp
      exact yregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 2000000 in
/-- **The union of two sets of vertices on the word RAM**: with `A`, `B` of degree `N` at `pa`,
`pb` (`VSetAt`) below the frontier `f`, the program writes `A ∪ B` at `f` (`VSetAt`), leaves `f`
in `res` and the frontier at `f + N + 1`, within `time N` instructions. -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} {A B : Finset (Fin N)} (hf : x.regs frontier = f)
    (hA : VSetAt w x.mem (x.regs pa) A f) (hB : VSetAt w x.mem (x.regs pb) B f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      VSetAt w y.mem f (A ∪ B) (y.regs frontier) ∧ y.regs frontier = f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hP] at hA ⊢
  rw [hQ] at hB ⊢
  have hal : alloc N = N + 1 := rfl
  have hAf := hA.1
  have hAN := hA.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fN : Fits w (f + N + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hP, hAN]
  refine WP.name fun y₁ hy₁ => ?_
  have y₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have y₁n : y₁.regs n = N := by subst hy₁; wram_simp [hAN]
  have y₁f : y₁.mem f = N := by subst hy₁; wram_simp [hAN]
  have y₁low : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by subst hy₁; wram_simp
  have hA₁ : VSetAt w y₁.mem P A f := hA.mono_mem y₁low
  have hB₁ : VSetAt w y₁.mem Q B f := hB.mono_mem y₁low
  have hI₀ : Inv A B y₁ f (y₁.regs i) y₁ := by
    rw [y₁i]
    exact ⟨fun c _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun r _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂mem, y₂set, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (N := N) (T := 13)
      (Inv A B y₁ f)
      (fun y hy => by rw [hy.2.2 n (by decide) (by decide) (by decide) (by decide), y₁n])
      (step hA₁ hB₁ (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp [hQ])
        (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp) fN)
      (by omega) hI₀
  rw [y₁i, Nat.sub_zero] at hy₂
  have y₂fr : y₂.regs frontier = f + N + 1 := by
    rw [y₂regs frontier (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
    omega
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, ?_, ?_, by rw [y₂fr, hal]; omega,
    fun c hc => by rw [y₂mem c (by omega), y₁low c hc], ?_, ?_⟩
  · rw [y₂regs res (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  · rw [y₂fr]
    refine ⟨by omega, by rw [y₂mem f (by omega), y₁f], fun j => ?_⟩
    exact y₂set j j.2
  · rw [y₂regs pa (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hP]
  · rw [y₂regs pb (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hQ]

/-- `VSetUnionW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 12 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {A B : Finset (Fin N)} (hf : x.regs (g frontier) = f)
    (hA : VSetAt w x.mem (x.regs (g pa)) A f) (hB : VSetAt w x.mem (x.regs (g pb)) B f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      VSetAt w y.mem f (A ∪ B) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hA hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end VSetUnionW

/-! ### `VSetDiffW` -/

namespace VSetDiffW

/-- Input: `A` (kept). -/
abbrev pa : Fin 12 := 0
/-- Input: `B` (kept). -/
abbrev pb : Fin 12 := 1
/-- The frontier. -/
abbrev frontier : Fin 12 := 2
/-- Output: `A ∖ B`, at the initial frontier. -/
abbrev res : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- The degree. -/
abbrev n : Fin 12 := 5
/-- The vertex. -/
abbrev i : Fin 12 := 6
/-- Scratch. -/
abbrev t : Fin 12 := 7
/-- Scratch. -/
abbrev u : Fin 12 := 8
/-- Scratch. -/
abbrev s : Fin 12 := 9
/-- Constant zero. -/
abbrev zero : Fin 12 := 10

/-- One vertex: its flag in `A ∖ B`. -/
def body : Code .standard 12 := ram[
  t ← pa + one; t ← t + i; t ← *t; u ← pb + one; u ← u + i; u ← *u; s ← res + one; s ← s + i;
  if u = one then [ *s ← zero ] else [ *s ← t ]; i ← i + one ]

/-- **The difference** `A ∖ B` at the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; zero ← #0; res ← frontier; n ← *pa; *res ← n; t ← res + one; t ← t + n;
  frontier ← t; i ← #0; while i < n do [ ⟪body⟫ ] ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := N * (13 + 2) + 12

/-- The cells written for degree `N`. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- The invariant after the vertices below `k`. -/
def Inv {N : ℕ} (A B : Finset (Fin N)) (x₀ : Data 12) (f k : ℕ) (y : Data 12) : Prop :=
  (∀ c, ¬(f + 1 ≤ c ∧ c < f + 1 + k) → y.mem c = x₀.mem c) ∧
    (∀ j : Fin N, (j : ℕ) < k → y.mem (f + 1 + j) = if j ∈ A \ B then 1 else 0) ∧
    ∀ r : Fin 12, r ≠ i → r ≠ t → r ≠ u → r ≠ s → y.regs r = x₀.regs r

theorem step {w N P Q f : ℕ} {A B : Finset (Fin N)} {x₀ : Data 12} (hA : VSetAt w x₀.mem P A f)
    (hB : VSetAt w x₀.mem Q B f) (hP : x₀.regs pa = P) (hQ : x₀.regs pb = Q)
    (hres : x₀.regs res = f) (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0)
    (hfit : Fits w (f + N + 1))
    (y : Data 12) (hy : Inv A B x₀ f (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 13 ∧ Inv A B x₀ f (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ymem, yset, yregs⟩ := hy
  have hAf := hA.1
  have hBf := hB.1
  have yP : y.regs pa = P := by rw [yregs pa (by decide) (by decide) (by decide) (by decide), hP]
  have yQ : y.regs pb = Q := by rw [yregs pb (by decide) (by decide) (by decide) (by decide), hQ]
  have yres : y.regs res = f := by
    rw [yregs res (by decide) (by decide) (by decide) (by decide), hres]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have yzero : y.regs zero = 0 := by
    rw [yregs zero (by decide) (by decide) (by decide) (by decide), hzero]
  have ha : y.mem (P + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ A then 1 else 0 := by
    rw [ymem _ (by omega)]; exact hA.2.2 ⟨k, hlt⟩
  have hb : y.mem (Q + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ B then 1 else 0 := by
    rw [ymem _ (by omega)]; exact hB.2.2 ⟨k, hlt⟩
  have f1 : Fits w (P + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (Q + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f4 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  by_cases hkB : (⟨k, hlt⟩ : Fin N) ∈ B
  · rw [ite_eq_left hkB] at hb
    wram_exec [yP, yQ, yres, yone, yzero, ha, hb, hk]
    refine ⟨⟨fun c hc => ?_, fun j hj => ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
    · wram_simp
      exact ymem c (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · wram_simp
        exact yset j hj
      · have e : j = ⟨k, hlt⟩ := Fin.ext hj
        subst e
        wram_simp
        rw [ite_eq_right (fun h => (Finset.mem_sdiff.1 h).2 hkB)]
    · wram_simp
      exact yregs r h₁ h₂ h₃ h₄
  · rw [ite_eq_right hkB] at hb
    wram_exec [yP, yQ, yres, yone, yzero, ha, hb, hk]
    refine ⟨⟨fun c hc => ?_, fun j hj => ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
    · wram_simp
      exact ymem c (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · wram_simp
        exact yset j hj
      · have e : j = ⟨k, hlt⟩ := Fin.ext hj
        subst e
        wram_simp
        by_cases hkA : (⟨k, hlt⟩ : Fin N) ∈ A
        · rw [ite_eq_left hkA, ite_eq_left (Finset.mem_sdiff.2 ⟨hkA, hkB⟩)]
        · rw [ite_eq_right hkA, ite_eq_right (fun h => hkA (Finset.mem_sdiff.1 h).1)]
    · wram_simp
      exact yregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 2000000 in
/-- **The difference of two sets of vertices on the word RAM**: with `A`, `B` of degree `N` at
`pa`, `pb` (`VSetAt`) below the frontier `f`, the program writes `A ∖ B` at `f` (`VSetAt`), leaves
`f` in `res` and the frontier at `f + N + 1`, within `time N` instructions. -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} {A B : Finset (Fin N)} (hf : x.regs frontier = f)
    (hA : VSetAt w x.mem (x.regs pa) A f) (hB : VSetAt w x.mem (x.regs pb) B f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      VSetAt w y.mem f (A \ B) (y.regs frontier) ∧ y.regs frontier = f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hP] at hA ⊢
  rw [hQ] at hB ⊢
  have hal : alloc N = N + 1 := rfl
  have hAf := hA.1
  have hAN := hA.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fN : Fits w (f + N + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hP, hAN]
  refine WP.name fun y₁ hy₁ => ?_
  have y₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have y₁n : y₁.regs n = N := by subst hy₁; wram_simp [hAN]
  have y₁f : y₁.mem f = N := by subst hy₁; wram_simp [hAN]
  have y₁low : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by subst hy₁; wram_simp
  have hA₁ : VSetAt w y₁.mem P A f := hA.mono_mem y₁low
  have hB₁ : VSetAt w y₁.mem Q B f := hB.mono_mem y₁low
  have hI₀ : Inv A B y₁ f (y₁.regs i) y₁ := by
    rw [y₁i]
    exact ⟨fun c _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun r _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂mem, y₂set, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (N := N) (T := 13)
      (Inv A B y₁ f)
      (fun y hy => by rw [hy.2.2 n (by decide) (by decide) (by decide) (by decide), y₁n])
      (step hA₁ hB₁ (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp [hQ])
        (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) fN)
      (by omega) hI₀
  rw [y₁i, Nat.sub_zero] at hy₂
  have y₂fr : y₂.regs frontier = f + N + 1 := by
    rw [y₂regs frontier (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
    omega
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, ?_, ?_, by rw [y₂fr, hal]; omega,
    fun c hc => by rw [y₂mem c (by omega), y₁low c hc], ?_, ?_⟩
  · rw [y₂regs res (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  · rw [y₂fr]
    refine ⟨by omega, by rw [y₂mem f (by omega), y₁f], fun j => ?_⟩
    exact y₂set j j.2
  · rw [y₂regs pa (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hP]
  · rw [y₂regs pb (by decide) (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hQ]

/-- `VSetDiffW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 12 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {A B : Finset (Fin N)} (hf : x.regs (g frontier) = f)
    (hA : VSetAt w x.mem (x.regs (g pa)) A f) (hB : VSetAt w x.mem (x.regs (g pb)) B f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      VSetAt w y.mem f (A \ B) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hA hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end VSetDiffW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
