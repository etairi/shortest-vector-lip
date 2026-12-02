import ShortestVectorLIP.WordRAM.SW19.ToolSwaps

/-!
# [SW19] on the word RAM: the representative of `Label(S)↑V` and the keys of `Sym_{(B)}` (M9, W1)

Two small routines of the coset toolkit (`Algorithm/SW19/Toolkit.lean`). This file proves no
numbered statement of [SW19] or of the paper.

* `LiftRepW` (13 registers): the labeling `liftRep S` (`PermAt`) from a set of vertices `S`
  (`VSetAt`): `ρ_S(v)` is the number of vertices of `S` below `v` if `v ∈ S`, and `|S|` plus the
  number of vertices outside `S` below `v` otherwise (`val_liftRep_eq`, from
  `ρ_S(v) = (liftOrder S).idxOf v`). Two passes: count `|S|`, then write `ρ_S(v)` for every `v`.
  `time N = 20 N + 20`, `alloc N = N + 1`.
* `KeyW` (12 registers): the key array of `restrKey B` (`v + 1` for `v ∈ B`, `0` otherwise) at the
  frontier, `N` words; equal words are equal keys (`restrKey_words`), as `SwapsW` needs.
  `time N = 11 N + 12`, `alloc N = N`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

/-! ### Level F: `liftRep` by counting -/

namespace LiftRepF

variable {N : ℕ}

/-- The vertices of `S` below `k`. -/
def preIn (S : Finset (Fin N)) (k : ℕ) : List (Fin N) :=
  ((List.finRange N).take k).filter fun u => decide (u ∈ S)

/-- The vertices outside `S` below `k`. -/
def preOut (S : Finset (Fin N)) (k : ℕ) : List (Fin N) :=
  ((List.finRange N).take k).filter fun u => !decide (u ∈ S)

theorem preIn_zero (S : Finset (Fin N)) : preIn S 0 = [] := by simp [preIn]

theorem preOut_zero (S : Finset (Fin N)) : preOut S 0 = [] := by simp [preOut]

theorem preIn_succ (S : Finset (Fin N)) {k : ℕ} (h : k < N) :
    preIn S (k + 1) = preIn S k ++ (if (⟨k, h⟩ : Fin N) ∈ S then [⟨k, h⟩] else []) := by
  rw [preIn, preIn, take_finRange_succ h, List.filter_append]
  congr 1
  by_cases hk : (⟨k, h⟩ : Fin N) ∈ S
  · rw [ite_eq_left hk]; simp [hk]
  · rw [ite_eq_right hk]; simp [hk]

theorem preOut_succ (S : Finset (Fin N)) {k : ℕ} (h : k < N) :
    preOut S (k + 1) = preOut S k ++ (if (⟨k, h⟩ : Fin N) ∈ S then [] else [⟨k, h⟩]) := by
  rw [preOut, preOut, take_finRange_succ h, List.filter_append]
  congr 1
  by_cases hk : (⟨k, h⟩ : Fin N) ∈ S
  · rw [ite_eq_left hk]; simp [hk]
  · rw [ite_eq_right hk]; simp [hk]

/-- All vertices of `S`: `|S|` of them. -/
theorem length_preIn_self (S : Finset (Fin N)) : (preIn S N).length = S.card := by
  rw [preIn, take_finRange_self]
  exact length_vertexList S

theorem length_preIn_le (S : Finset (Fin N)) (k : ℕ) : (preIn S k).length ≤ k := by
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_take]
  exact Nat.min_le_left _ _

theorem length_preOut_le (S : Finset (Fin N)) (k : ℕ) : (preOut S k).length ≤ k := by
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- The vertices below `v` precede `v`: the position of `v` in a filter of all vertices is the
number of kept vertices below `v`. -/
theorem idxOf_filter_finRange (p : Fin N → Bool) (v : Fin N) (hv : p v = true) :
    ((List.finRange N).filter p).idxOf v = (((List.finRange N).take v).filter p).length := by
  have hsplit : List.finRange N =
      (List.finRange N).take v ++ v :: (List.finRange N).drop (v + 1) := by
    conv_lhs => rw [← List.take_append_drop v (List.finRange N)]
    rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact v.2),
      List.getElem_finRange]
    rfl
  have hnot : v ∉ ((List.finRange N).take v).filter p := by
    intro h
    have hmem := (List.mem_filter.1 h).1
    obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 hmem
    rw [List.getElem_finRange] at e
    have e' := congrArg Fin.val e
    simp only [Fin.val_cast] at e'
    omega
  conv_lhs => rw [hsplit]
  rw [List.filter_append, List.filter_cons_of_pos hv, List.idxOf_append_of_notMem hnot,
    List.idxOf_cons_self, Nat.add_zero]

/-- **`liftRep` by counting**: `ρ_S(v)` is the number of vertices of `S` below `v` for `v ∈ S`,
and `|S|` plus the number of vertices outside `S` below `v` otherwise. -/
theorem val_liftRep_eq (S : Finset (Fin N)) (v : Fin N) :
    ((liftRep S v : Fin N) : ℕ) =
      if v ∈ S then (preIn S v).length else S.card + (preOut S v).length := by
  rw [val_liftRep, liftOrder]
  by_cases h : v ∈ S
  · rw [ite_eq_left h, List.idxOf_append_of_mem (List.mem_filter.2 ⟨List.mem_finRange v, by
      simpa using h⟩), idxOf_filter_finRange _ v (by simpa using h)]
    rfl
  · rw [ite_eq_right h, List.idxOf_append_of_notMem (fun hm => h (by
      simpa using (List.mem_filter.1 hm).2)), idxOf_filter_finRange _ v (by simpa using h)]
    rw [show ((List.finRange N).filter fun v => decide (v ∈ S)) = vertexList S from rfl,
      length_vertexList]
    rfl

end LiftRepF

/-! ### `LiftRepW` -/

namespace LiftRepW

open LiftRepF

/-- Input: the address of `S` (`VSetAt`; preserved). -/
abbrev pS : Fin 13 := 0
/-- The frontier. -/
abbrev frontier : Fin 13 := 1
/-- Output: the address of `liftRep S` (the initial frontier). -/
abbrev res : Fin 13 := 2
/-- The degree `N`. -/
abbrev n : Fin 13 := 3
/-- Constant one. -/
abbrev one : Fin 13 := 4
/-- The vertex index. -/
abbrev v : Fin 13 := 5
/-- The number of vertices of `S` so far. -/
abbrev c1 : Fin 13 := 6
/-- `|S|` plus the number of vertices outside `S` so far. -/
abbrev c2 : Fin 13 := 7
/-- `|S|`. -/
abbrev sz : Fin 13 := 8
/-- `pS + 1`. -/
abbrev sa : Fin 13 := 9
/-- `res + 1`. -/
abbrev dst : Fin 13 := 10
/-- The flag of `v`. -/
abbrev tt : Fin 13 := 11
/-- Address scratch. -/
abbrev ad : Fin 13 := 12

/-- Count the flags. -/
def countBody : Code .standard 13 := ram[ tt ← sa + v; tt ← *tt; sz ← sz + tt; v ← v + one ]

/-- All flags. -/
def countLoop : Code .standard 13 := .loop (.lt v n) countBody

/-- The entry of `v`. -/
def scanBody : Code .standard 13 := ram[
  tt ← sa + v; tt ← *tt; ad ← dst + v;
  if tt = one then [ *ad ← c1; c1 ← c1 + one ] else [ *ad ← c2; c2 ← c2 + one ];
  v ← v + one ]

/-- All entries. -/
def scanLoop : Code .standard 13 := .loop (.lt v n) scanBody

/-- **`liftRep S`**: count `|S|`, then write `ρ_S(v)` for every vertex `v` at the frontier. -/
def program : Code .standard 13 := ram[
  one ← #1; n ← *pS; sa ← pS + one; sz ← #0; v ← #0; ⟪countLoop⟫;
  res ← frontier; *res ← n; dst ← res + one; c1 ← #0; c2 ← sz; v ← #0; ⟪scanLoop⟫;
  frontier ← dst + n ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 20 * N + 20

/-- The cells allocated for degree `N`. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- The invariant of the count after `k` vertices. -/
def CInv (P0 N : ℕ) (S : Finset (Fin N)) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 13) : Prop :=
  y.regs pS = P0 ∧ y.regs sa = P0 + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧
    y.regs sz = (preIn S k).length ∧ y.mem = m₀

theorem count_step {w P0 N f : ℕ} {S : Finset (Fin N)} {m₀ : ℕ → ℕ} (hS : VSetAt w m₀ P0 S f)
    (hfit : Fits w f) (y : Data 13) (hy : CInv P0 N S m₀ (y.regs v) y) (hlt : y.regs v < N) :
    ∃ z, ExecWithin w countBody y z 4 ∧ CInv P0 N S m₀ (y.regs v + 1) z ∧
      z.regs v = y.regs v + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs v = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ypS, ysa, yn, yone, ysz, ym⟩ := hy
  have hSf := hS.1
  have hflag : y.mem (P0 + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ S then 1 else 0 := by
    rw [ym]; exact hS.2.2 ⟨k, hlt⟩
  have hlen := length_preIn_le S k
  have f1 : Fits w (P0 + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  have f3 : Fits w ((preIn S k).length + 1) := hfit.of_le (by omega)
  have hpre := preIn_succ S hlt
  unfold countBody
  by_cases hkS : (⟨k, hlt⟩ : Fin N) ∈ S
  · rw [ite_eq_left hkS] at hflag hpre
    wram_exec [ysa, hk, hflag, ysz, yone]
    refine ⟨⟨by wram_simp [ypS], by wram_simp [ysa], by wram_simp [yn], by wram_simp [yone],
      by wram_simp; rw [hpre, List.length_append, List.length_singleton], by wram_simp [ym]⟩,
      by wram_simp⟩
  · rw [ite_eq_right hkS] at hflag hpre
    wram_exec [ysa, hk, hflag, ysz, yone]
    refine ⟨⟨by wram_simp [ypS], by wram_simp [ysa], by wram_simp [yn], by wram_simp [yone],
      by wram_simp; rw [hpre, List.append_nil], by wram_simp [ym]⟩, by wram_simp⟩

/-- The entry of the vertex `u` (`0` past the degree). -/
def entry (N : ℕ) (S : Finset (Fin N)) (u : ℕ) : ℕ :=
  if h : u < N then ((liftRep S ⟨u, h⟩ : Fin N) : ℕ) else 0

/-- The invariant of the scan after `k` vertices, from the memory `m₀` at its start. -/
def SInv (P0 N f : ℕ) (S : Finset (Fin N)) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 13) : Prop :=
  y.regs pS = P0 ∧ y.regs sa = P0 + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧ y.regs dst = f + 1 ∧
    y.regs res = f ∧ y.regs c1 = (preIn S k).length ∧
    y.regs c2 = S.card + (preOut S k).length ∧
    (∀ u < k, y.mem (f + 1 + u) = entry N S u) ∧
    ∀ c, ¬(f + 1 ≤ c ∧ c < f + 1 + k) → y.mem c = m₀ c

theorem scan_step {w P0 N f : ℕ} {S : Finset (Fin N)} {m₀ : ℕ → ℕ} (hS : VSetAt w m₀ P0 S f)
    (hfit : Fits w (f + alloc N)) (y : Data 13) (hy : SInv P0 N f S m₀ (y.regs v) y)
    (hlt : y.regs v < N) :
    ∃ z, ExecWithin w scanBody y z 10 ∧ SInv P0 N f S m₀ (y.regs v + 1) z ∧
      z.regs v = y.regs v + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs v = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ypS, ysa, yn, yone, ydst, yres, yc1, yc2, hdone, hrest⟩ := hy
  have hal : alloc N = N + 1 := rfl
  have hSf := hS.1
  have hflag : y.mem (P0 + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ S then 1 else 0 := by
    rw [hrest _ (by omega)]; exact hS.2.2 ⟨k, hlt⟩
  have hl1 := length_preIn_le S k
  have hl2 := length_preOut_le S k
  have hcard : S.card ≤ N := by simpa using Finset.card_le_univ S
  have f1 : Fits w (P0 + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f4 : Fits w ((preIn S k).length + 1) := hfit.of_le (by omega)
  have f5 : Fits w (S.card + (preOut S k).length + 1) := by
    refine hfit.of_le ?_
    have := LiftRepF.length_preIn_self S
    omega
  have hval := val_liftRep_eq S ⟨k, hlt⟩
  have hpre1 := preIn_succ S hlt
  have hpre2 := preOut_succ S hlt
  have hent : entry N S k = ((liftRep S ⟨k, hlt⟩ : Fin N) : ℕ) := by
    rw [entry, dite_eq_left hlt]
  unfold scanBody
  by_cases hkS : (⟨k, hlt⟩ : Fin N) ∈ S
  · rw [ite_eq_left hkS] at hflag hpre1 hval
    rw [ite_eq_left hkS] at hpre2
    obtain ⟨hc', hr'⟩ := prefix_write_step (e := entry N S) hdone hrest
      (z := Function.update y.mem (f + 1 + k) (preIn S k).length)
      (by rw [hent, hval])
    wram_exec [ysa, hk, hflag, ydst, yone, yc1]
    refine ⟨⟨by wram_simp [ypS], by wram_simp [ysa], by wram_simp [yn], by wram_simp [yone],
      by wram_simp [ydst], by wram_simp [yres], ?_, ?_, fun u hu => ?_, fun c hc => ?_⟩,
      by wram_simp⟩
    · wram_simp
      rw [hpre1, List.length_append, List.length_singleton]
    · wram_simp [yc2]
      rw [hpre2, List.append_nil]
    · wram_simp
      exact hc' u hu
    · wram_simp
      exact hrest c (by omega)
  · rw [ite_eq_right hkS] at hflag hpre1 hval
    rw [ite_eq_right hkS] at hpre2
    obtain ⟨hc', hr'⟩ := prefix_write_step (e := entry N S) hdone hrest
      (z := Function.update y.mem (f + 1 + k) (S.card + (preOut S k).length))
      (by rw [hent, hval])
    wram_exec [ysa, hk, hflag, ydst, yone, yc2]
    refine ⟨⟨by wram_simp [ypS], by wram_simp [ysa], by wram_simp [yn], by wram_simp [yone],
      by wram_simp [ydst], by wram_simp [yres], ?_, ?_, fun u hu => ?_, fun c hc => ?_⟩,
      by wram_simp⟩
    · wram_simp [yc1]
      rw [hpre1, List.append_nil]
    · wram_simp
      rw [hpre2, List.length_append, List.length_singleton]
      omega
    · wram_simp
      exact hc' u hu
    · wram_simp
      exact hrest c (by omega)

set_option maxHeartbeats 400000 in
/-- **The representative of `Label(S)↑V` on the word RAM** (refines `liftRep`). With a set of
vertices `S` at `pS` (`VSetAt`, degree `N`) below the frontier `f` and `f + alloc N` fitting a
word, the program writes `liftRep S` (`PermAt`) at `f`, its address in `res`, within `time N`
instructions; the frontier ends at `f + alloc N`, and memory below `f` and `pS` are unchanged. -/
theorem exec {w : ℕ} (x : Data 13) {N f : ℕ} {S : Finset (Fin N)} (hf : x.regs frontier = f)
    (hS : VSetAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      PermAt w y.mem f (liftRep S) (y.regs frontier) ∧ y.regs frontier = f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pS = x.regs pS := by
  obtain ⟨P0, hP0⟩ : ∃ p, x.regs pS = p := ⟨_, rfl⟩
  rw [hP0] at hS ⊢
  have hal : alloc N = N + 1 := rfl
  have hSf := hS.1
  have hSN := hS.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (P0 + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfitf : Fits w f := hfit.of_le (by omega)
  unfold program
  wram_exec [hP0, hSN]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁v : y₁.regs v = 0 := by subst hy₁; wram_simp
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hC₁ : CInv P0 N S x.mem (y₁.regs v) y₁ := by
    rw [hy₁v]
    subst hy₁
    refine ⟨by wram_simp [hP0], by wram_simp [hP0], by wram_simp, by wram_simp,
      by wram_simp [preIn_zero]; rfl, rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂pS, y₂sa, y₂n, y₂one, y₂sz, y₂m⟩, -⟩ :=
    ExecWithin.loop_count (index := v) (limit := n) (body := countBody) (N := N) (T := 4)
      (CInv P0 N S x.mem) (fun z hz => hz.2.2.1) (count_step hS hfitf) (by omega) hC₁
  rw [hy₁v, Nat.sub_zero] at hy₂
  rw [length_preIn_self] at y₂sz
  have y₂f : y₂.regs frontier = f := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have hcard : S.card ≤ N := by simpa using Finset.card_le_univ S
  have fc : Fits w S.card := hfit.of_le (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂f, y₂n, y₂one, y₂sz]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃v : y₃.regs v = 0 := by subst hy₃; wram_simp
  have hS₃ : VSetAt w y₃.mem P0 S f := by
    refine hS.frame fun c hc₁ hc₂ => ?_
    subst hy₃
    wram_simp [show c ≠ f by omega, y₂m]
  have hI₃ : SInv P0 N f S y₃.mem (y₃.regs v) y₃ := by
    rw [hy₃v]
    subst hy₃
    refine ⟨by wram_simp [y₂pS], by wram_simp [y₂sa], by wram_simp [y₂n], by wram_simp [y₂one],
      by wram_simp, by wram_simp, by wram_simp; simp [preIn_zero],
      by wram_simp; simp [preOut_zero],
      fun u hu => absurd hu (Nat.not_lt_zero _), fun c _ => rfl⟩
  obtain ⟨y₄, hy₄, ⟨-, -, y₄n, -, y₄dst, y₄res, -, -, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := v) (limit := n) (body := scanBody) (N := N) (T := 10)
      (SInv P0 N f S y₃.mem) (fun z hz => hz.2.2.1) (scan_step hS₃ hfit) (by omega) hI₃
  rw [hy₃v, Nat.sub_zero] at hy₄
  have y₄pS : y₄.regs pS = P0 := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [y₂pS]
  have hm₃ : ∀ c, c ≠ f → y₃.mem c = x.mem c := by
    intro c hc; subst hy₃; wram_simp [hc, y₂m]
  have hm₃f : y₃.mem f = N := by subst hy₃; wram_simp [y₂n]
  refine WP.of_execWithin hy₄ ?_
  wram_exec [y₄dst, y₄n]
  refine ⟨by unfold time; omega, by wram_simp [y₄res], ⟨by wram_simp; omega, ?_, fun i => ?_⟩,
    by wram_simp; omega, fun c hc => ?_, by wram_simp [y₄pS]⟩
  · wram_simp
    rw [hrest f (by omega), hm₃f]
  · wram_simp
    rw [hdone i i.2, entry, dite_eq_left i.2]
  · wram_simp
    rw [hrest c (by omega), hm₃ c (by omega)]

/-- `LiftRepW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename {r' w : ℕ} (g : Fin 13 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {S : Finset (Fin N)} (hf : x.regs (g frontier) = f) (hS : VSetAt w x.mem (x.regs (g pS)) S f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      PermAt w y.mem f (liftRep S) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pS) = x.regs (g pS) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by unfold time; omega

theorem alloc_mono {N N' : ℕ} (h : N ≤ N') : alloc N ≤ alloc N' := by unfold alloc; omega

end LiftRepW

/-! ### `KeyW`: the keys of `restrKey B` -/

/-- **Keys of the pointwise stabilizer as words**: with `m (f + v) = v + 1` for `v ∈ B` and `0`
otherwise, equal words are equal keys `restrKey B`. -/
theorem restrKey_words {m : ℕ → ℕ} {f N : ℕ} {B : Finset (Fin N)}
    (h : ∀ v : Fin N, m (f + v) = if v ∈ B then (v : ℕ) + 1 else 0) :
    ∀ a b : Fin N, m (f + a) = m (f + b) ↔ restrKey B a = restrKey B b := by
  intro a b
  rw [h a, h b, restrKey, restrKey]
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
  · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
    constructor
    · intro e; exact congrArg some (Fin.ext (by omega))
    · intro e; rw [Option.some_inj] at e; rw [e]
  · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb]
    exact ⟨fun e => by omega, fun e => absurd e (Option.some_ne_none a)⟩
  · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha, ite_eq_left hb]
    exact ⟨fun e => by omega, fun e => absurd e.symm (Option.some_ne_none b)⟩
  · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha, ite_eq_right hb]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

namespace KeyW

/-- Input: the address of `B` (`VSetAt`; preserved). -/
abbrev pB : Fin 12 := 0
/-- The frontier. -/
abbrev frontier : Fin 12 := 1
/-- Output: the address of the keys (the initial frontier). -/
abbrev res : Fin 12 := 2
/-- The degree `N`. -/
abbrev n : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- The vertex index. -/
abbrev v : Fin 12 := 5
/-- `pB + 1`. -/
abbrev sa : Fin 12 := 6
/-- The flag of `v`. -/
abbrev tt : Fin 12 := 7
/-- Address scratch. -/
abbrev ad : Fin 12 := 8
/-- The key of `v`. -/
abbrev val : Fin 12 := 9
/-- Constant zero. -/
abbrev zero : Fin 12 := 10

/-- The key of `v`. -/
def body : Code .standard 12 := ram[
  tt ← sa + v; tt ← *tt; ad ← res + v;
  if tt = one then [ val ← v + one; *ad ← val ] else [ *ad ← zero ];
  v ← v + one ]

/-- All keys. -/
def loop : Code .standard 12 := .loop (.lt v n) body

/-- **The keys of `restrKey B`** at the frontier: `v + 1` for `v ∈ B`, `0` otherwise. -/
def program : Code .standard 12 := ram[
  one ← #1; zero ← #0; n ← *pB; sa ← pB + one; res ← frontier; v ← #0; ⟪loop⟫;
  frontier ← res + n ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 11 * N + 12

/-- The cells allocated for degree `N`. -/
def alloc (N : ℕ) : ℕ := N

/-- The key word of the vertex `u` (`0` past the degree). -/
def key (N : ℕ) (B : Finset (Fin N)) (u : ℕ) : ℕ :=
  if h : u < N then (if (⟨u, h⟩ : Fin N) ∈ B then u + 1 else 0) else 0

/-- The invariant after `k` vertices, from the memory `m₀` at the start. -/
def Inv (P0 N f : ℕ) (B : Finset (Fin N)) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 12) : Prop :=
  y.regs pB = P0 ∧ y.regs sa = P0 + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs res = f ∧ (∀ u < k, y.mem (f + u) = key N B u) ∧
    ∀ c, ¬(f ≤ c ∧ c < f + k) → y.mem c = m₀ c

theorem step {w P0 N f : ℕ} {B : Finset (Fin N)} {m₀ : ℕ → ℕ} (hB : VSetAt w m₀ P0 B f)
    (hfit : Fits w (f + alloc N)) (y : Data 12) (hy : Inv P0 N f B m₀ (y.regs v) y)
    (hlt : y.regs v < N) :
    ∃ z, ExecWithin w body y z 9 ∧ Inv P0 N f B m₀ (y.regs v + 1) z ∧
      z.regs v = y.regs v + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs v = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ypB, ysa, yn, yone, yzero, yres, hdone, hrest⟩ := hy
  have hal : alloc N = N := rfl
  have hBf := hB.1
  have hflag : y.mem (P0 + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ B then 1 else 0 := by
    rw [hrest _ (by omega)]; exact hB.2.2 ⟨k, hlt⟩
  have f1 : Fits w (P0 + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + k) := hfit.of_le (by omega)
  have hkey : key N B k = if (⟨k, hlt⟩ : Fin N) ∈ B then k + 1 else 0 := by
    rw [key, dite_eq_left hlt]
  unfold body
  by_cases hkB : (⟨k, hlt⟩ : Fin N) ∈ B
  · rw [ite_eq_left hkB] at hflag hkey
    obtain ⟨hc', hr'⟩ := prefix_write_step (e := key N B) hdone hrest
      (z := Function.update y.mem (f + k) (k + 1)) (by rw [hkey])
    wram_exec [ysa, hk, hflag, yres, yone]
    refine ⟨⟨by wram_simp [ypB], by wram_simp [ysa], by wram_simp [yn], by wram_simp [yone],
      by wram_simp [yzero], by wram_simp [yres], fun u hu => ?_, fun c hc => ?_⟩, by wram_simp⟩
    · wram_simp
      exact hc' u hu
    · wram_simp
      exact hrest c (by omega)
  · rw [ite_eq_right hkB] at hflag hkey
    obtain ⟨hc', hr'⟩ := prefix_write_step (e := key N B) hdone hrest
      (z := Function.update y.mem (f + k) 0) (by rw [hkey])
    wram_exec [ysa, hk, hflag, yres, yone, yzero]
    refine ⟨⟨by wram_simp [ypB], by wram_simp [ysa], by wram_simp [yn], by wram_simp [yone],
      by wram_simp [yzero], by wram_simp [yres], fun u hu => ?_, fun c hc => ?_⟩, by wram_simp⟩
    · wram_simp
      exact hc' u hu
    · wram_simp
      exact hrest c (by omega)

/-- **The keys of the pointwise stabilizer on the word RAM.** With a set of vertices `B` at `pB`
(`VSetAt`, degree `N`) below the frontier `f` and `f + alloc N` fitting a word, the program writes
at `f + v` the word `v + 1` if `v ∈ B` and `0` otherwise (`v < N`), within `time N` instructions;
the frontier ends at `f + N`, and memory below `f` and `pB` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} {B : Finset (Fin N)} (hf : x.regs frontier = f)
    (hB : VSetAt w x.mem (x.regs pB) B f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      (∀ u : Fin N, y.mem (f + u) = if u ∈ B then (u : ℕ) + 1 else 0) ∧
      y.regs frontier = f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs pB = x.regs pB := by
  obtain ⟨P0, hP0⟩ : ∃ p, x.regs pB = p := ⟨_, rfl⟩
  rw [hP0] at hB ⊢
  have hal : alloc N = N := rfl
  have hBf := hB.1
  have hBN := hB.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (P0 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP0, hBN, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁v : y₁.regs v = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv P0 N f B y₁.mem (y₁.regs v) y₁ := by
    rw [hy₁v]
    subst hy₁
    exact ⟨by wram_simp [hP0], by wram_simp [hP0], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, fun u hu => absurd hu (Nat.not_lt_zero _), fun c _ => rfl⟩
  have hB₁ : VSetAt w y₁.mem P0 B f := by subst hy₁; exact hB
  obtain ⟨y₂, hy₂, ⟨y₂pB, -, y₂n, -, -, y₂res, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := v) (limit := n) (body := body) (N := N) (T := 9)
      (Inv P0 N f B y₁.mem) (fun z hz => hz.2.2.1) (step hB₁ hfit) (by omega) hI₁
  rw [hy₁v, Nat.sub_zero] at hy₂
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂res, y₂n]
  refine ⟨by unfold time; omega, by wram_simp [y₂res], fun u => ?_, by wram_simp [hal],
    fun c hc => ?_, by wram_simp [y₂pB]⟩
  · wram_simp
    rw [hdone u u.2, key, dite_eq_left u.2]
  · wram_simp
    rw [hrest c (by omega), em₁]

/-- `KeyW.exec` for the program run on the registers chosen by an injective `g`; the registers
outside the image of `g` keep their contents. -/
theorem exec_rename {r' w : ℕ} (g : Fin 12 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {B : Finset (Fin N)} (hf : x.regs (g frontier) = f) (hB : VSetAt w x.mem (x.regs (g pB)) B f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      (∀ u : Fin N, y.mem (f + u) = if u ∈ B then (u : ℕ) + 1 else 0) ∧
      y.regs (g frontier) = f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pB) = x.regs (g pB) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by unfold time; omega

end KeyW

end ShortestVectorLIP.WordRAM.SW19W
