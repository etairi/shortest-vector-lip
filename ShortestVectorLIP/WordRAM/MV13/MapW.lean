import ShortestVectorLIP.WordRAM.MV13.Basic

/-!
# [MV13] on the word RAM, III: maps and concatenations of lists of vectors

Two list routines of the word-RAM implementation of the Voronoi cell algorithm of
Micciancio–Voulgaris (`ShortestVectorLIP.MV13.mv13Run`). They prove no numbered lemma of the
paper.

* `MapAxpyW`: from a list of records of `vs` (`VNListAt`), a vector `z` and an integer `r`, the
  list of records of the vectors `z − r v`, `v ∈ vs`, in order (`AxpyW`, `NormRecW`, `AppendW`).
  With `z = 0` it gives the doubled list `2V` (`r = −2`, `map_axpy_zero_two`) and the negated list
  `−U` (`r = 1`, `map_axpy_zero_neg`).
* `ConcatW`: the concatenation of two lists of records, as a fresh array.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

variable {m : ℕ}

/-- The vector `z − r v`. -/
def axpyVec (z : Fin m → ℤ) (r : ℤ) (v : Fin m → ℤ) : Fin m → ℤ := fun c => z c - r * v c

/-- `0 − (−2) v = 2 v` on a list. -/
theorem map_axpy_zero_two (V : List (Fin m → ℤ)) :
    V.map (axpyVec 0 (-2)) = V.map ((2 : ℤ) • ·) := by
  refine List.map_congr_left fun v _ => ?_
  funext c
  simp [axpyVec]

/-- `0 − 1 · v = −v` on a list. -/
theorem map_axpy_zero_neg (U : List (Fin m → ℤ)) :
    U.map (axpyVec 0 1) = U.map Neg.neg := by
  refine List.map_congr_left fun v _ => ?_
  funext c
  simp [axpyVec]

/-! ### The map -/

namespace MapAxpyW

/-- Input `u` of `AxpyW` (bank register `AxpyW.pu`). -/
abbrev xPu : Fin 112 := 80
/-- Input `v` of `AxpyW` (bank register `AxpyW.pv`). -/
abbrev xPv : Fin 112 := 81
/-- Input `r` of `AxpyW` (bank register `AxpyW.pr`). -/
abbrev xPr : Fin 112 := 82
/-- Length of `AxpyW` (bank register `AxpyW.len`). -/
abbrev xLen : Fin 112 := 83
/-- Radix of `AxpyW` (bank register `AxpyW.beta`). -/
abbrev xBeta : Fin 112 := 84
/-- Frontier of `AxpyW` (bank register `AxpyW.frontier`). -/
abbrev xFrontier : Fin 112 := 85
/-- Result of `AxpyW` (bank register `AxpyW.res`). -/
abbrev xRes : Fin 112 := 86
/-- Vector of `NormRecW` (bank register `NormRecW.pv`). -/
abbrev nPv : Fin 112 := 80
/-- Zero of `NormRecW` (bank register `NormRecW.pz`). -/
abbrev nPz : Fin 112 := 81
/-- Length of `NormRecW` (bank register `NormRecW.len`). -/
abbrev nLen : Fin 112 := 82
/-- Radix of `NormRecW` (bank register `NormRecW.beta`). -/
abbrev nBeta : Fin 112 := 83
/-- Frontier of `NormRecW` (bank register `NormRecW.frontier`). -/
abbrev nFrontier : Fin 112 := 84
/-- Result of `NormRecW` (bank register `NormRecW.res`). -/
abbrev nRes : Fin 112 := 85
/-- Array of `AppendW` (bank register `AppendW.pl`). -/
abbrev aPl : Fin 112 := 7
/-- Length of `AppendW` (bank register `AppendW.n`). -/
abbrev aN : Fin 112 := 8
/-- New cell of `AppendW` (bank register `AppendW.val`). -/
abbrev aVal : Fin 112 := 9
/-- Frontier of `AppendW` (bank register `AppendW.frontier`). -/
abbrev aFrontier : Fin 112 := 10
/-- Result of `AppendW` (bank register `AppendW.res`). -/
abbrev aRes : Fin 112 := 11
/-- Input: the list (preserved). -/
abbrev pl : Fin 112 := 96
/-- Input: its length (preserved). -/
abbrev nn : Fin 112 := 97
/-- Input: the vector `z` (preserved). -/
abbrev pzv : Fin 112 := 98
/-- Input: the integer `r` (preserved). -/
abbrev pr : Fin 112 := 99
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 112 := 100
/-- Input: the length `m` of the vectors (preserved). -/
abbrev len : Fin 112 := 101
/-- The radix (preserved). -/
abbrev beta : Fin 112 := 102
/-- The frontier. -/
abbrev frontier : Fin 112 := 103
/-- Output: the new list. -/
abbrev out : Fin 112 := 104
/-- The loop index. -/
abbrev idx : Fin 112 := 105
/-- Scratch. -/
abbrev t : Fin 112 := 106
/-- Constant one. -/
abbrev one : Fin 112 := 107
/-- The current record. -/
abbrev rec : Fin 112 := 108

/-- One entry: `z − r v` (`AxpyW`), its record (`NormRecW`), appended to the output
(`AppendW`). -/
def body : Code .standard 112 := ram[
  t ← pl + idx; rec ← *t; t ← *rec;
  xPu ← pzv; xPv ← t; xPr ← pr; xLen ← len; xBeta ← beta; xFrontier ← frontier;
  ⟪AxpyW.program.rename (natBank (by norm_num))⟫;
  frontier ← xFrontier; t ← xRes;
  nPv ← t; nPz ← pz; nLen ← len; nBeta ← beta; nFrontier ← frontier;
  ⟪NormRecW.program.rename (natBank (by norm_num))⟫;
  frontier ← nFrontier; rec ← nRes;
  aPl ← out; aN ← idx; aVal ← rec; aFrontier ← frontier;
  ⟪AppendW.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; out ← aRes; idx ← idx + one ]

/-- The loop over the entries. -/
def loop : Code .standard 112 := .loop (.lt idx nn) body

/-- **The map** `v ↦ z − r v` over a list of records. -/
def program : Code .standard 112 := ram[ one ← #1; idx ← #0; out ← frontier; ⟪loop⟫ ]

/-- The instruction bound of one entry, for lists of length at most `N`. -/
def bodyTime (m N K K' : ℕ) : ℕ :=
  AxpyW.time m K + NormRecW.time m K' + AppendW.time N + 40

/-- The cells of one entry. -/
def bodyAlloc (m N K K' : ℕ) : ℕ := AxpyW.alloc m K + NormRecW.alloc m K' + N + 1

/-- The instruction bound. -/
def time (m N K K' : ℕ) : ℕ := N * (bodyTime m N K K' + 2) + 10

/-- The cells allocated. -/
def alloc (m N K K' : ℕ) : ℕ := N * bodyAlloc m N K K'

/-- The invariant after `j` entries. -/
def Inv (w : ℕ) (x : Data 112) (F N : ℕ) (E : ℕ) (vs : List (Fin m → ℤ)) (z : Fin m → ℤ)
    (r : ℤ) (j : ℕ) (y : Data 112) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs nn = N ∧ y.regs pzv = x.regs pzv ∧ y.regs pr = x.regs pr ∧
    y.regs pz = x.regs pz ∧ y.regs len = m ∧ y.regs beta = x.regs beta ∧ y.regs one = 1 ∧
    F ≤ y.regs frontier ∧ y.regs frontier ≤ F + j * E ∧ (∀ a < F, y.mem a = x.mem a) ∧
    VNListAt w y.mem (y.regs out) ((vs.take j).map (axpyVec z r)) (y.regs frontier)

/-- Mapping a prefix one entry longer. -/
theorem take_succ_map (vs : List (Fin m → ℤ)) (f : (Fin m → ℤ) → (Fin m → ℤ)) {j : ℕ}
    (hj : j < vs.length) : (vs.take (j + 1)).map f = (vs.take j).map f ++ [f vs[j]] := by
  rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem hj]
  rfl

/-- A register at or above the bank is none of the bank registers set by the body. -/
theorem bank_ne {q : Fin 112} (hq : 96 ≤ q.val) :
    q ≠ xPu ∧ q ≠ xPv ∧ q ≠ xPr ∧ q ≠ xLen ∧ q ≠ xBeta ∧ q ≠ xFrontier ∧ q ≠ nPv ∧ q ≠ nPz ∧
      q ≠ nLen ∧ q ≠ nBeta ∧ q ≠ nFrontier ∧ q ≠ aPl ∧ q ≠ aN ∧ q ≠ aVal ∧ q ≠ aFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **One entry.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 112) {F K K' X' Pzv Pr Pz L : ℕ}
    {vs : List (Fin m → ℤ)} {z : Fin m → ℤ} {r : ℤ}
    (hbeta : x.regs beta = radix w) (hpl : x.regs pl = L) (hpzv : x.regs pzv = Pzv)
    (hpr : x.regs pr = Pr) (hpz : x.regs pz = Pz)
    (hL : VNListAt w x.mem L vs F) (hzv : PVecAt w x.mem Pzv z F) (hr : IntAt w x.mem Pr r F)
    (hz : IntAt w x.mem Pz 0 F)
    (hzK : ∀ c, (z c).natAbs < 2 ^ K) (hvK : ∀ v ∈ vs, ∀ c, (v c).natAbs < 2 ^ K)
    (hrK : r.natAbs < 2 ^ K)
    (hX' : ∀ v ∈ vs, axpyVec z r v ⬝ᵥ axpyVec z r v ≤ (X' : ℤ)) (hK' : 2 * X' < 2 ^ K')
    (hfit : Fits w (F + alloc m vs.length K K')) (y : Data 112)
    (hy : Inv w x F vs.length (bodyAlloc m vs.length K K') vs z r (y.regs idx) y)
    (hlt : y.regs idx < vs.length) :
    ∃ y', ExecWithin w body y y' (bodyTime m vs.length K K') ∧
      Inv w x F vs.length (bodyAlloc m vs.length K K') vs z r (y.regs idx + 1) y' ∧
      y'.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, hF₀, hF₁, hmem, hout⟩ := hy
  obtain ⟨Fy, hFy⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨Po, hPo⟩ : ∃ p, y.regs out = p := ⟨_, rfl⟩
  rw [hFy] at hF₀ hF₁ hout
  rw [hPo] at hout
  set E := bodyAlloc m vs.length K K' with hE
  have hjE : (j + 1) * E ≤ vs.length * E := Nat.mul_le_mul_right _ hlt
  have hsE : (j + 1) * E = j * E + E := by ring
  have hal : alloc m vs.length K K' = vs.length * E := rfl
  have hEdef : E = AxpyW.alloc m K + NormRecW.alloc m K' + vs.length + 1 := rfl
  -- the current entry
  have hrec := hL.get hlt
  obtain ⟨hR2, hRv, -⟩ := hrec
  have hRy : y.mem (L + j) = x.mem (L + j) := hmem _ (by have := hL.1; omega)
  have hRy2 : y.mem (x.mem (L + j)) = x.mem (x.mem (L + j)) := hmem _ (by omega)
  have hfL : Fits w (L + j) := hfit.of_le (by have := hL.1; omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by have := hL.1; omega)
  have hmF : ∀ a < F, y.mem a = x.mem a := hmem
  unfold body
  wram_exec [e₁, hpl, hj, hRy, hRy2, e₃, hpzv, e₄, hpr, e₆, e₇, hbeta, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hv₁ : PVecAt w y₁.mem (x.mem (x.mem (L + j))) vs[j] Fy :=
    ((hRv.mono_mem fun a ha => by rw [em₁, hmF a ha]).mono hF₀)
  wram_call (AxpyW.exec_rename (natBank (k := 96) (n := 112) (by norm_num))
    (natBank_injective _) hw y₁ (Pu := Pzv) (Pv := x.mem (x.mem (L + j))) (Pr := Pr) (F := Fy)
    (K := K) (u := z) (v := vs[j]) (r := r)
    (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp)
    ((hzv.mono_mem fun a ha => by rw [em₁, hmF a ha]).mono hF₀) hv₁
    ((hr.mono_mem fun a ha => by rw [em₁, hmF a ha]).mono hF₀) hzK
    (hvK _ (List.getElem_mem hlt)) hrK (hfit.of_le (by omega)))
    with y₂ ⟨hres₂, hT₂, hF₂, hF₂', hm₂, -, -, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs xFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs xRes = Fy := hres₂
  replace hT₂ : PVecAt w y₂.mem Fy (axpyVec z r vs[j]) F₂ := hF₂e ▸ hT₂
  replace hF₂ : Fy + m ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ Fy + AxpyW.alloc m K := hF₂e ▸ hF₂'
  have g₂ : ∀ q : Fin 112, 96 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs pz = Pz ∧ y₂.regs len = m ∧ y₂.regs beta = radix w ∧ y₂.regs out = Po := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [e₅, hpz, e₆, e₇, hbeta, hPo])
  obtain ⟨k₂z, k₂l, k₂β, k₂o⟩ := k₂
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  wram_exec [hF₂e, hres₂, k₂z, k₂l, k₂β]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (NormRecW.exec_rename (natBank (k := 96) (n := 112) (by norm_num))
    (natBank_injective _) hw y₃ (Pv := Fy) (Pz := Pz) (F := F₂) (X := X') (K := K')
    (v := axpyVec z r vs[j])
    (by subst hy₃; wram_simp [k₂β]) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by rw [em₃]; exact hT₂)
    (by
      rw [em₃]
      exact ((hz.mono_mem fun a ha => by rw [hm₂' a (by omega), hmF a ha]).mono (by omega)))
    (hX' _ (List.getElem_mem hlt)) hK' (hfit.of_le (by omega)))
    with y₄ ⟨hres₄, hrec₄, hF₄e, hF₄', hm₄, -, -, -, -, hout₄⟩
  obtain ⟨R₄, hR₄⟩ : ∃ R, y₄.regs nRes = R := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs nFrontier = F' := ⟨_, rfl⟩
  replace hres₄ : F₂ ≤ R₄ := hR₄ ▸ hres₄
  replace hrec₄ : VNAt w y₄.mem R₄ (axpyVec z r vs[j]) F₄ := hF₄ ▸ hR₄ ▸ hrec₄
  replace hF₄e : F₄ = R₄ + 2 := hF₄ ▸ hR₄ ▸ hF₄e
  replace hF₄' : F₄ ≤ F₂ + NormRecW.alloc m K' := hF₄ ▸ hF₄'
  have g₄ : ∀ q : Fin 112, 96 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have k₄ : y₄.regs out = Po := by rw [g₄ _ (by decide)]; subst hy₃; wram_simp [k₂o]
  have k₄i : y₄.regs idx = j := by
    rw [g₄ _ (by decide)]; subst hy₃; wram_simp
    rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hj]
  have hm₄' : ∀ a < Fy, y₄.mem a = y.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃, hm₂' a ha]
  wram_exec [hR₄, hF₄, k₄, k₄i]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hlenj : ((vs.take j).map (axpyVec z r)).length = j := by
    simp only [List.length_map, List.length_take]; omega
  wram_call (AppendW.exec_rename (natBank (k := 16) (n := 112) (by norm_num))
    (natBank_injective _) y₅ (w := w) (L := Po) (N := j) (V := R₄) (F := F₄)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp [hj]) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by have := hout.1; rw [hlenj] at this; omega)
    (hfit.of_le (by omega)))
    with y₆ ⟨hres₆, hc₆, hl₆, hF₆, hm₆, -, -, -, hout₆⟩
  have g₆ : ∀ q : Fin 112, 16 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ hq)
  have hmid : ∀ q : Fin 112, 96 ≤ q.val → q ≠ t → q ≠ rec → q ≠ frontier → q ≠ out →
      y₆.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅⟩ := bank_ne hq
    rw [g₆ q (by omega)]; subst hy₅; wram_simp
    rw [g₄ q hq]; subst hy₃; wram_simp
    rw [g₂ q hq]; subst hy₁; wram_simp
  have hm₆' : ∀ a < Fy, y₆.mem a = y.mem a := fun a ha => by
    rw [hm₆ a (by omega), em₅, hm₄' a ha]
  have hfr : Fits w (F₄ + j + 1) := hfit.of_le (by omega)
  have hF6v : y₆.regs aFrontier = F₄ + j + 1 := hF₆
  wram_exec [hres₆, hF₆, hmid idx (by decide) (by decide) (by decide) (by decide) (by decide),
    hj, hmid one (by decide) (by decide) (by decide) (by decide) (by decide), e₈]
  refine ⟨by unfold bodyTime AppendW.time; omega,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by
    wram_simp⟩
  · wram_simp; rw [hmid pl (by decide) (by decide) (by decide) (by decide) (by decide), e₁]
  · wram_simp; rw [hmid nn (by decide) (by decide) (by decide) (by decide) (by decide), e₂]
  · wram_simp; rw [hmid pzv (by decide) (by decide) (by decide) (by decide) (by decide), e₃]
  · wram_simp; rw [hmid pr (by decide) (by decide) (by decide) (by decide) (by decide), e₄]
  · wram_simp; rw [hmid pz (by decide) (by decide) (by decide) (by decide) (by decide), e₅]
  · wram_simp; rw [hmid len (by decide) (by decide) (by decide) (by decide) (by decide), e₆]
  · wram_simp; rw [hmid beta (by decide) (by decide) (by decide) (by decide) (by decide), e₇]
  · wram_simp; rw [hmid one (by decide) (by decide) (by decide) (by decide) (by decide), e₈]
  · wram_simp; rw [hF6v]; omega
  · wram_simp; rw [hF6v]; omega
  · intro a ha
    wram_simp
    rw [hm₆' a (by omega), hmem a ha]
  · wram_simp
    rw [take_succ_map vs _ hlt]
    have hrec' : VNAt w y₄.mem R₄ (axpyVec z r vs[j]) F₄ := hrec₄
    have hold : VNListAt w y₄.mem Po ((vs.take j).map (axpyVec z r)) F₄ :=
      ((hout.mono_mem fun a ha => hm₄' a ha).mono (by omega))
    have h := VNListAt.append (mem' := y₆.mem) (F := F₄) hold hrec' (fun i hi => by
        rw [hc₆ i (by rw [hlenj] at hi; exact hi), em₅]) (by rw [hlenj, hl₆])
      (fun a ha => by rw [hm₆ a ha, em₅])
    rw [hlenj] at h
    rw [hF6v, show y₆.regs aRes = F₄ from hres₆]
    exact h

/-- **The map on the word RAM.** For a list of records of `vs` at `pl` (`VNListAt`, length in
`nn`), a vector `z` at `pzv`, an integer `r` at `pr` and the integer `0` at `pz`, below the
frontier `F`, with all entries of `z`, of the vectors of `vs` and `r` below `2 ^ K` and the squared
norms of the results at most `X'`, `2 X' < 2 ^ K'`, the program leaves in `out` a list of records
of `vs.map (axpyVec z r)`, within `time m |vs| K K'` instructions and `alloc m |vs| K K'` cells.
Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 112) {F K K' X' Pzv Pr Pz L : ℕ}
    {vs : List (Fin m → ℤ)} {z : Fin m → ℤ} {r : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpl : x.regs pl = L)
    (hnn : x.regs nn = vs.length) (hpzv : x.regs pzv = Pzv) (hpr : x.regs pr = Pr)
    (hpz : x.regs pz = Pz) (hlen : x.regs len = m)
    (hL : VNListAt w x.mem L vs F) (hzv : PVecAt w x.mem Pzv z F) (hr : IntAt w x.mem Pr r F)
    (hz : IntAt w x.mem Pz 0 F)
    (hzK : ∀ c, (z c).natAbs < 2 ^ K) (hvK : ∀ v ∈ vs, ∀ c, (v c).natAbs < 2 ^ K)
    (hrK : r.natAbs < 2 ^ K)
    (hX' : ∀ v ∈ vs, axpyVec z r v ⬝ᵥ axpyVec z r v ≤ (X' : ℤ)) (hK' : 2 * X' < 2 ^ K')
    (hfit : Fits w (F + alloc m vs.length K K')) :
    ∃ y, ExecWithin w program x y (time m vs.length K K') ∧
      VNListAt w y.mem (y.regs out) (vs.map (axpyVec z r)) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc m vs.length K K' ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pl = L ∧
      y.regs nn = vs.length ∧ y.regs pzv = Pzv ∧ y.regs pr = Pr ∧ y.regs pz = Pz ∧
      y.regs len = m := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hI : Inv w x F vs.length (bodyAlloc m vs.length K K') vs z r (x₁.regs idx) x₁ := by
    have hi : x₁.regs idx = 0 := by subst hx₁; wram_simp
    rw [hi]
    subst hx₁
    refine ⟨by wram_simp, by wram_simp [hnn], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hlen], by wram_simp, by wram_simp, by wram_simp [hf]; exact le_rfl,
      by wram_simp [hf]; omega, fun a _ => by wram_simp, ?_⟩
    wram_simp [hf]
    exact VNListAt.nil le_rfl
  have hi₀ : x₁.regs idx = 0 := by subst hx₁; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := idx) (limit := nn) (N := vs.length)
    (T := bodyTime m vs.length K K') (body := body)
    (Inv w x F vs.length (bodyAlloc m vs.length K K') vs z r)
    (fun y hy => hy.2.1)
    (fun y hy hlt => body_step hw x hbeta hpl hpzv hpr hpz hL hzv hr hz hzK hvK hrK hX' hK' hfit
      y hy hlt)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, -, hF₀, hF₁, hmem, hout⟩ := hyI
  rw [List.take_of_length_le le_rfl] at hout
  refine ⟨by unfold time; omega, hout, hF₀, by unfold alloc; exact hF₁, hmem, by rw [e₇, hbeta],
    by rw [e₁, hpl], e₂, by rw [e₃, hpzv], by rw [e₄, hpr], by rw [e₅, hpz], e₆⟩

/-- `MapAxpyW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 112 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {F K K' X' Pzv Pr Pz L : ℕ} {vs : List (Fin m → ℤ)} {z : Fin m → ℤ} {r : ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (hpl : x.regs (g pl) = L) (hnn : x.regs (g nn) = vs.length) (hpzv : x.regs (g pzv) = Pzv)
    (hpr : x.regs (g pr) = Pr) (hpz : x.regs (g pz) = Pz) (hlen : x.regs (g len) = m)
    (hL : VNListAt w x.mem L vs F) (hzv : PVecAt w x.mem Pzv z F) (hr : IntAt w x.mem Pr r F)
    (hz : IntAt w x.mem Pz 0 F)
    (hzK : ∀ c, (z c).natAbs < 2 ^ K) (hvK : ∀ v ∈ vs, ∀ c, (v c).natAbs < 2 ^ K)
    (hrK : r.natAbs < 2 ^ K)
    (hX' : ∀ v ∈ vs, axpyVec z r v ⬝ᵥ axpyVec z r v ≤ (X' : ℤ)) (hK' : 2 * X' < 2 ^ K')
    (hfit : Fits w (F + alloc m vs.length K K')) :
    ∃ y, ExecWithin w (program.rename g) x y (time m vs.length K K') ∧
      VNListAt w y.mem (y.regs (g out)) (vs.map (axpyVec z r)) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc m vs.length K K' ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g pl) = L ∧
      y.regs (g nn) = vs.length ∧ y.regs (g pzv) = Pzv ∧ y.regs (g pr) = Pr ∧
      y.regs (g pz) = Pz ∧ y.regs (g len) = m ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpl hnn hpzv hpr hpz hlen hL hzv hr
      hz hzK hvK hrK hX' hK' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end MapAxpyW

/-! ### Concatenation -/

namespace ConcatW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 16 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 16 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 16 := 2
/-- Input: the first array (preserved). -/
abbrev pa : Fin 16 := 7
/-- Input: its length (preserved). -/
abbrev na : Fin 16 := 8
/-- Input: the second array (preserved). -/
abbrev pb : Fin 16 := 9
/-- Input: its length (preserved). -/
abbrev nb : Fin 16 := 10
/-- The frontier. -/
abbrev frontier : Fin 16 := 11
/-- Output: the concatenation. -/
abbrev res : Fin 16 := 12
/-- Scratch. -/
abbrev t : Fin 16 := 13

/-- **Concatenate** two arrays into a fresh array at the frontier. -/
def program : Code .standard 16 := ram[
  cSrc ← pa; cDst ← frontier; cLen ← na;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  res ← frontier; t ← frontier + na;
  cSrc ← pb; cDst ← t; cLen ← nb;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  frontier ← t + nb ]

/-- The instruction bound. -/
def time (na nb : ℕ) : ℕ := 7 * (na + nb) + 20

/-- **Concatenation on the word RAM.** -/
theorem exec {w : ℕ} (x : Data 16) {A B NA NB F : ℕ} (hpa : x.regs pa = A) (hna : x.regs na = NA)
    (hpb : x.regs pb = B) (hnb : x.regs nb = NB) (hf : x.regs frontier = F) (hA : A + NA ≤ F)
    (hB : B + NB ≤ F) (hfit : Fits w (F + NA + NB + 1)) :
    ∃ y, ExecWithin w program x y (time NA NB) ∧ y.regs res = F ∧
      (∀ i < NA, y.mem (F + i) = x.mem (A + i)) ∧
      (∀ i < NB, y.mem (F + NA + i) = x.mem (B + i)) ∧
      y.regs frontier = F + NA + NB ∧ (∀ a < F, y.mem a = x.mem a) ∧ y.regs pa = A ∧
      y.regs na = NA ∧ y.regs pb = B ∧ y.regs nb = NB := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  wram_exec [hpa, hf, hna]
  refine WP.name fun x₁ hx₁ => ?_
  refine WP.of_spec (copy_exec (r := 16) (by norm_num) x₁ (S := A) (D := F) (k := NA)
    (by subst hx₁; wram_simp [hpa]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hna]) h1 (hfit.of_le (by omega)) hA) ?_
  rintro y₁ ⟨hc₁, ho₁, hr₁⟩
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : y₁.regs pa = A ∧ y₁.regs na = NA ∧ y₁.regs pb = B ∧ y₁.regs nb = NB ∧
      y₁.regs frontier = F := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hr₁ _ (by decide)]; subst hx₁; wram_simp [hpa, hna, hpb, hnb, hf])
  obtain ⟨k₁a, k₁na, k₁b, k₁nb, k₁f⟩ := k₁
  have hfN : Fits w (F + NA) := hfit.of_le (by omega)
  wram_exec [k₁f, k₁na, k₁b, k₁nb]
  refine WP.name fun x₂ hx₂ => ?_
  refine WP.of_spec (copy_exec (r := 16) (by norm_num) x₂ (S := B) (D := F + NA) (k := NB)
    (by subst hx₂; wram_simp [k₁b]) (by subst hx₂; wram_simp)
    (by subst hx₂; wram_simp [k₁nb]) h1 (hfit.of_le (by omega)) (by omega)) ?_
  rintro y₂ ⟨hc₂, ho₂, hr₂⟩
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : y₂.regs pa = A ∧ y₂.regs na = NA ∧ y₂.regs pb = B ∧ y₂.regs nb = NB ∧
      y₂.regs res = F ∧ y₂.regs t = F + NA := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hr₂ _ (by decide)]; subst hx₂; wram_simp [k₁a, k₁na, k₁b, k₁nb, k₁f])
  obtain ⟨k₂a, k₂na, k₂b, k₂nb, k₂r, k₂t⟩ := k₂
  have hfNB : Fits w (F + NA + NB) := hfit.of_le (by omega)
  wram_exec [k₂t, k₂nb]
  refine ⟨by unfold time; omega, by wram_simp [k₂r], fun i hi => ?_, fun i hi => ?_,
    by wram_simp, fun a ha => ?_, by wram_simp [k₂a], by wram_simp [k₂na], by wram_simp [k₂b],
    by wram_simp [k₂nb]⟩
  · wram_simp
    rw [ho₂ _ (Or.inl (by omega)), em₂, hc₁ i hi, em₁]
  · wram_simp
    rw [hc₂ i hi, em₂, ho₁ _ (Or.inl (by omega)), em₁]
  · wram_simp
    rw [ho₂ _ (Or.inl (by omega)), em₂, ho₁ _ (Or.inl ha), em₁]

/-- `ConcatW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {A B NA NB F : ℕ} (hpa : x.regs (g pa) = A) (hna : x.regs (g na) = NA)
    (hpb : x.regs (g pb) = B) (hnb : x.regs (g nb) = NB) (hf : x.regs (g frontier) = F)
    (hA : A + NA ≤ F) (hB : B + NB ≤ F) (hfit : Fits w (F + NA + NB + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time NA NB) ∧ y.regs (g res) = F ∧
      (∀ i < NA, y.mem (F + i) = x.mem (A + i)) ∧
      (∀ i < NB, y.mem (F + NA + i) = x.mem (B + i)) ∧
      y.regs (g frontier) = F + NA + NB ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs (g pa) = A ∧ y.regs (g na) = NA ∧ y.regs (g pb) = B ∧ y.regs (g nb) = NB ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpa hna hpb hnb hf hA hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end ConcatW

/-- **Concatenating two lists of records.** -/
theorem VNListAt.concat {w : ℕ} {mem mem' : ℕ → ℕ} {A B F : ℕ} {us vs : List (Fin m → ℤ)}
    (hA : VNListAt w mem A us F) (hB : VNListAt w mem B vs F)
    (hca : ∀ i < us.length, mem' (F + i) = mem (A + i))
    (hcb : ∀ i < vs.length, mem' (F + us.length + i) = mem (B + i))
    (hm : ∀ a < F, mem' a = mem a) :
    VNListAt w mem' F (us ++ vs) (F + us.length + vs.length) := by
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [List.length_append] at hi
  by_cases hlt : i < us.length
  · rw [List.getElem_append_left hlt, hca i hlt]
    exact ((hA.get hlt).mono_mem hm).mono (by omega)
  · have hle : us.length ≤ i := by omega
    rw [List.getElem_append_right hle]
    have hi' : i - us.length < vs.length := by omega
    have e : F + i = F + us.length + (i - us.length) := by omega
    rw [e, hcb _ hi']
    exact ((hB.get hi').mono_mem hm).mono (by omega)

end ShortestVectorLIP.WordRAM.MV13W
