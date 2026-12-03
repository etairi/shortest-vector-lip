import ShortestVectorLIP.WordRAM.KL90.RadQuotWFact

/-!
# [KL90] stage W9 on the word RAM: the action on the socle factors of a list

Word-RAM (Level W) refinement of `L.map (factPerm O n fs)` (`Algorithm/KL90/RadQuotFactors.lean`):
the images of the generators `L` under the action `π` of RadQ on the socle factors `fs`. No result
of the paper is proved here.

## The program `FactPermListW C` (`C.r + 112` registers: `FactFunW` in the first `C.r + 80`, then
`pL, pF, nn, beta, half, frontier, res, …`, then the bank of `PermFnW` at `C.r + 96`)

`BuildW` over `L`; per entry `c`, the table of `factFun O n fs c` (`FactFunW`) and then
`permOfFn` of it (`PermFnW`), which is `factPerm O n fs c`. Each entry takes `3 n + 4` cells.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace FactFunW

variable {O : MembershipOracle}

/-- **The table of `factFun` on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (C.r + 16 + 16 + 48) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {n f l : ℕ} {c : Equiv.Perm (Fin n)}
    {fs : List (List (Equiv.Perm (Fin n)))} (hf : x.regs (gr frontier) = f)
    (hnn : x.regs (gr nn) = n) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hc : PermAt w x.mem (x.regs (gr pc)) c f)
    (hF : PermListListAt w x.mem (x.regs (gr pF)) fs f)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (f + 1 + n + 2 + scratch C n l)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C n l) ∧ y.regs (gr res) = f ∧
      (f + 1 + n ≤ y.regs (gr frontier) ∧ y.mem f = n ∧
        ∀ i : Fin n, y.mem (f + 1 + i) = (factFun O n fs c i : ℕ)) ∧
      y.regs (gr frontier) = f + 1 + n + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, -, -, -, -, -⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hnn hbeta hhalf hc hF hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end FactFunW

namespace FactPermListW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- Input: the list `L` (preserved). -/
abbrev pL : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 80, by omega⟩
/-- Input: the factors `fs` (preserved). -/
abbrev pF : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 81, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 82, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 83, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 84, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 85, by omega⟩
/-- Output: the address of the list (the initial frontier). -/
abbrev res : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 86, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 87, by omega⟩
/-- Scratch of the builder. -/
abbrev t : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 88, by omega⟩
/-- Constant one. -/
abbrev one : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 89, by omega⟩
/-- The address of the new entry. -/
abbrev out : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 90, by omega⟩
/-- The length of `L`. -/
abbrev len : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 91, by omega⟩
/-- Scratch. -/
abbrev cg : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 92, by omega⟩
/-- Scratch. -/
abbrev v : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 93, by omega⟩
/-- `FactFunW.pc`. -/
abbrev Xpc : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 32, by omega⟩
/-- `FactFunW.pF`. -/
abbrev XpF : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 33, by omega⟩
/-- `FactFunW.nn`. -/
abbrev Xnn : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 34, by omega⟩
/-- `FactFunW.beta`. -/
abbrev Xbeta : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 35, by omega⟩
/-- `FactFunW.half`. -/
abbrev Xhalf : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 36, by omega⟩
/-- `FactFunW.frontier`. -/
abbrev Xfr : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 37, by omega⟩
/-- `FactFunW.res`. -/
abbrev Xres : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 38, by omega⟩

/-- The bank of `PermFnW`: register `j` is register `C.r + 96 + j`. -/
def pb (C : MembershipCode O) (j : Fin 16) : Fin (C.r + 16 + 16 + 48 + 32) :=
  ⟨C.r + 96 + j.val, by omega⟩

theorem pb_injective (C : MembershipCode O) : (pb C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pb] at this; exact Fin.ext (by omega)

/-- `PermFnW.pg`. -/
abbrev Ppg : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 96, by omega⟩
/-- `PermFnW.frontier`. -/
abbrev Pfr : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 98, by omega⟩
/-- `PermFnW.res`. -/
abbrev Pres : Fin (C.r + 16 + 16 + 48 + 32) := ⟨C.r + 99, by omega⟩

theorem pb_ne_mine (C : MembershipCode O) (j : Fin 16) {i : ℕ}
    (hi : C.r + 80 + i < C.r + 16 + 16 + 48 + 32) (h16 : i < 16) : pb C j ≠ ⟨C.r + 80 + i, hi⟩ := by
  intro e; have := congrArg Fin.val e; simp only [pb] at this; omega

theorem castAdd_ne_mine (C : MembershipCode O) (k : Fin (C.r + 16 + 16 + 48)) {i : ℕ}
    (hi : C.r + 80 + i < C.r + 16 + 16 + 48 + 32) : Fin.castAdd 32 k ≠ ⟨C.r + 80 + i, hi⟩ := by
  intro e; have := congrArg Fin.val e; simp only [Fin.val_castAdd] at this; have := k.2; omega

/-- One entry: the table of `factFun` for the entry `kk` of `L`, then `permOfFn`. -/
def step (C : MembershipCode O) : Code .standard (C.r + 16 + 16 + 48 + 32) := ram[
  cg ← pL + one; cg ← cg + kk; cg ← *cg;
  Xpc ← cg; XpF ← pF; Xnn ← nn; Xbeta ← beta; Xhalf ← half; Xfr ← frontier;
  ⟪(FactFunW.program C).rename (Fin.castAdd 32)⟫;
  cg ← Xres; v ← Xfr; Ppg ← cg; Pfr ← v;
  ⟪PermFnW.program.rename (pb C)⟫;
  out ← Pres; frontier ← Pfr ]

/-- **The action on the factors** `L.map (factPerm O n fs)`. -/
def program (C : MembershipCode O) : Code .standard (C.r + 16 + 16 + 48 + 32) := ram[
  one ← #1; res ← frontier; len ← *pL; *res ← len; t ← res + one; frontier ← t + len; kk ← #0;
  ⟪BuildW.loop (step C) res kk t one out len⟫ ]

/-- The instruction bound of one entry. -/
def stepTime (C : MembershipCode O) (n l : ℕ) : ℕ := FactFunW.time C n l + PermFnW.time n + 20

/-- The instruction bound for `k` entries. -/
def time (C : MembershipCode O) (n l k : ℕ) : ℕ := k * (stepTime C n l + 6) + 2 + 7

/-- The cells allocated for `k` entries. -/
def alloc (n k : ℕ) : ℕ := 1 + k + k * (3 * n + 4)

/-- The registers kept by the entries. -/
def Keep (q : Fin (C.r + 16 + 16 + 48 + 32)) : Prop :=
  q = pL ∨ q = pF ∨ q = nn ∨ q = beta ∨ q = half ∨ q = res ∨ q = one ∨ q = len

theorem keep_val {q : Fin (C.r + 16 + 16 + 48 + 32)} (hq : Keep q ∨ q = kk) :
    ∃ i, ∃ hi : C.r + 80 + i < C.r + 16 + 16 + 48 + 32, q = ⟨C.r + 80 + i, hi⟩ ∧ i < 12 ∧
      i ≠ 5 ∧ i ≠ 8 ∧ i ≠ 10 := by
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  · exact ⟨0, by omega, rfl, by omega, by omega, by omega, by omega⟩
  · exact ⟨1, by omega, rfl, by omega, by omega, by omega, by omega⟩
  · exact ⟨2, by omega, rfl, by omega, by omega, by omega, by omega⟩
  · exact ⟨3, by omega, rfl, by omega, by omega, by omega, by omega⟩
  · exact ⟨4, by omega, rfl, by omega, by omega, by omega, by omega⟩
  · exact ⟨6, by omega, rfl, by omega, by omega, by omega, by omega⟩
  · exact ⟨9, by omega, rfl, by omega, by omega, by omega, by omega⟩
  · exact ⟨11, by omega, rfl, by omega, by omega, by omega, by omega⟩
  · exact ⟨7, by omega, rfl, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 8000000 in
/-- **One entry** of `FactPermListW`. -/
theorem step_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (C.r + 16 + 16 + 48 + 32)) {n F₀ j l : ℕ} {L : List (Equiv.Perm (Fin n))}
    {fs : List (List (Equiv.Perm (Fin n)))}
    (hj : j < L.length) (hkk : y.regs kk = j) (hfr : y.regs frontier = F₀) (hnn : y.regs nn = n)
    (h1 : y.regs one = 1) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hL : PermListAt w y.mem (y.regs pL) L F₀) (hF : PermListListAt w y.mem (y.regs pF) fs F₀)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (F₀ + (3 * n + 4) + FactFunW.scratch C n l)) :
    ∃ z, ExecWithin w (step C) y z (stepTime C n l) ∧
      (∀ q, Keep q ∨ q = kk → z.regs q = y.regs q) ∧ F₀ ≤ z.regs out ∧
      PermAt w z.mem (z.regs out) (factPerm O n fs L[j]) (z.regs frontier) ∧
      z.regs frontier ≤ F₀ + (3 * n + 4) ∧ (∀ a < F₀, z.mem a = y.mem a) := by
  have hLf := hL.1
  have hLj := hL.2.2 j hj
  have fp : Fits w (y.regs pL + 1) := hfit.of_le (by omega)
  have fp2 : Fits w (y.regs pL + 1 + j) := hfit.of_le (by omega)
  unfold step stepTime
  wram_exec [h1, hkk]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have own₁ : ∀ i (hi : C.r + 80 + i < C.r + 16 + 16 + 48 + 32), i ≠ 12 →
      y₁.regs ⟨C.r + 80 + i, hi⟩ = y.regs ⟨C.r + 80 + i, hi⟩ := by
    intro i hi h
    have n₀ : (⟨C.r + 80 + i, hi⟩ : Fin (C.r + 16 + 16 + 48 + 32)) ≠ cg := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have n₁ := castAdd_ne_mine C (FactFunW.pc (C := C)) hi
    have n₂ := castAdd_ne_mine C (FactFunW.pF (C := C)) hi
    have n₃ := castAdd_ne_mine C (FactFunW.nn (C := C)) hi
    have n₄ := castAdd_ne_mine C (FactFunW.beta (C := C)) hi
    have n₅ := castAdd_ne_mine C (FactFunW.half (C := C)) hi
    have n₆ := castAdd_ne_mine C (FactFunW.frontier (C := C)) hi
    subst hy₁; wram_simp
  have hFm : FactFunW.time C n l + 0 ≤ FactFunW.time C n l := le_refl _
  obtain ⟨y₂, hy₂, hres₂, ⟨htab₁, htab₂, htab₃⟩, hfr₂, hmem₂, hframe₂⟩ :=
    FactFunW.exec_rename C (Fin.castAdd 32) (Fin.castAdd_injective _ _) hw y₁ (n := n) (f := F₀)
      (l := l) (c := L[j]) (fs := fs)
      (by show y₁.regs Xfr = F₀; subst hy₁; wram_simp [hfr])
      (by show y₁.regs Xnn = n; subst hy₁; wram_simp [hnn])
      (by show y₁.regs Xbeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs Xhalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermAt w y₁.mem (y₁.regs Xpc) L[j] F₀
          rw [em₁]; subst hy₁; wram_simp [h1, hkk]; exact hLj)
      (by show PermListListAt w y₁.mem (y₁.regs XpF) fs F₀
          rw [em₁]; subst hy₁; wram_simp; exact hF)
      hl (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have hres₂' : y₂.regs Xres = F₀ := hres₂
  have hfr₂' : y₂.regs Xfr = F₀ + 1 + n + 2 := hfr₂
  have own₂ : ∀ i (hi : C.r + 80 + i < C.r + 16 + 16 + 48 + 32), i ≠ 12 →
      y₂.regs ⟨C.r + 80 + i, hi⟩ = y.regs ⟨C.r + 80 + i, hi⟩ :=
    fun i hi h => (hframe₂ _ fun k => castAdd_ne_mine C k hi).trans (own₁ i hi h)
  wram_exec [hres₂', hfr₂']
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, hres₄, hP₄, hfr₄, hmem₄, -, hframe₄⟩ :=
    PermFnW.exec_rename (pb C) (pb_injective C) y₃ (m := n) (f := F₀ + 1 + n + 2)
      (g := factFun O n fs L[j])
      (by show y₃.regs Pfr = _; subst hy₃; wram_simp)
      (by
        have e : y₃.regs (pb C PermFnW.pg) = F₀ := by
          show y₃.regs Ppg = F₀; subst hy₃; wram_simp [hres₂']
        rw [e, em₃]
        exact ⟨by omega, htab₂, htab₃⟩)
      (hfit.of_le (by unfold PermFnW.alloc FactFunW.scratch; omega))
  refine WP.of_execWithin hy₄ ?_
  have hres₄' : y₄.regs Pres = F₀ + 1 + n + 2 := hres₄
  have hfr₄' : y₄.regs Pfr = F₀ + 1 + n + 2 + PermFnW.alloc n := hfr₄
  have hP₄' : PermAt w y₄.mem (F₀ + 1 + n + 2) (factPerm O n fs L[j])
      (F₀ + 1 + n + 2 + PermFnW.alloc n) := by
    rw [← hfr₄']; exact hP₄
  have own₄ : ∀ i (hi : C.r + 80 + i < C.r + 16 + 16 + 48 + 32), i < 16 → i ≠ 12 → i ≠ 13 →
      y₄.regs ⟨C.r + 80 + i, hi⟩ = y.regs ⟨C.r + 80 + i, hi⟩ := by
    intro i hi h16 h12 h13
    rw [hframe₄ _ fun k => pb_ne_mine C k hi h16, ← own₂ i hi h12]
    have n₀ : (⟨C.r + 80 + i, hi⟩ : Fin (C.r + 16 + 16 + 48 + 32)) ≠ cg := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have n₁ : (⟨C.r + 80 + i, hi⟩ : Fin (C.r + 16 + 16 + 48 + 32)) ≠ v := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have n₂ := pb_ne_mine C PermFnW.pg hi h16
    have n₃ := pb_ne_mine C PermFnW.frontier hi h16
    subst hy₃; wram_simp
  have hal : PermFnW.alloc n = 2 * n + 1 := rfl
  wram_exec [hres₄', hfr₄']
  refine ⟨fun q hq => ?_, by wram_simp; omega, ?_, by wram_simp; omega, fun a ha => ?_⟩
  · obtain ⟨i, hi, rfl, h12, h5, h8, h10⟩ := keep_val hq
    have n₀ : (⟨C.r + 80 + i, hi⟩ : Fin (C.r + 16 + 16 + 48 + 32)) ≠ out := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have n₁ : (⟨C.r + 80 + i, hi⟩ : Fin (C.r + 16 + 16 + 48 + 32)) ≠ frontier := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    wram_simp
    exact own₄ i hi (by omega) (by omega) (by omega)
  · wram_simp
    exact hP₄'
  · wram_simp
    rw [hmem₄ a (by omega), em₃, hmem₂ a ha, em₁]

set_option maxHeartbeats 8000000 in
/-- **The action on the factors of a list.** With `L` (`PermListAt`, degree `n` in `nn`) at `pL` and
the factors `fs` (`PermListListAt`, each of length at most `l`) at `pF` below the frontier `f`,
`radix w`, `w / 2` in `beta`, `half`, and `f + alloc n |L|` plus the scratch of `FactFunW` fitting a
word, the program writes `L.map (factPerm O n fs)` (`PermListAt`) at `res = f`, within
`time C n l |L|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 16 + 16 + 48 + 32))
    {n f l : ℕ} {L : List (Equiv.Perm (Fin n))} {fs : List (List (Equiv.Perm (Fin n)))}
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hL : PermListAt w x.mem (x.regs pL) L f)
    (hF : PermListListAt w x.mem (x.regs pF) fs f)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (f + alloc n L.length + FactFunW.scratch C n l)) :
    ∃ y, ExecWithin w (program C) x y (time C n l L.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (L.map (factPerm O n fs)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n L.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pL = x.regs pL ∧ y.regs pF = x.regs pF ∧
      y.regs nn = n ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc n L.length = 1 + L.length + L.length * (3 * n + 4) := rfl
  have hLf := hL.1
  have hLl := hL.2.1
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hLl]
  refine WP.name fun x₁ hx₁ => ?_
  have hres₁ : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have hone₁ : x₁.regs one = 1 := by subst hx₁; wram_simp
  have hlen₁ : x₁.regs len = L.length := by subst hx₁; wram_simp [hLl]
  have hkk₁ : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have hfr₁ : x₁.regs frontier = f + 1 + L.length := by subst hx₁; wram_simp [hf, hLl]
  have hhdr₁ : x₁.mem f = L.length := by subst hx₁; wram_simp [hf, hLl]
  have hm₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp [hf]
  have hpL₁ : x₁.regs pL = x.regs pL := by subst hx₁; wram_simp
  have hpF₁ : x₁.regs pF = x.regs pF := by subst hx₁; wram_simp
  have hnn₁ : x₁.regs nn = n := by subst hx₁; wram_simp [hnn]
  have hbeta₁ : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have hhalf₁ : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  obtain ⟨z, hz, hI⟩ := BuildW.loop_exec (step := step C) (res := res) (kk := kk) (t := t)
    (one := one) (out := out) (len := len) (frontier := frontier) (keep := Keep) x₁
    (N := n) (F := fun k => if h : k < L.length then factPerm O n fs L[k] else 1)
    (w := w) (f := f) (L := L.length) (A := 3 * n + 4) (T := stepTime C n l)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    (fun q hq => by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun q hq => by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
    hres₁ hone₁ hlen₁ hkk₁ hfr₁ hhdr₁ (hfit.of_le (by omega))
    (fun j y hy hj => by
      have kq : ∀ q, Keep q → y.regs q = x₁.regs q := hy.keep_eq
      have hF₀ := hy.fr_lo
      have hF₀' := hy.fr_hi
      have hjA : (j + 1) * (3 * n + 4) ≤ L.length * (3 * n + 4) := Nat.mul_le_mul_right _ hj
      have hexp : (j + 1) * (3 * n + 4) = j * (3 * n + 4) + (3 * n + 4) := by ring
      have mlo : ∀ a < f, y.mem a = x.mem a := fun a ha => (hy.mem_lt a ha).trans (hm₁ a ha)
      obtain ⟨z, hz, hkz, hlo, hP, hfhi, hmz⟩ :=
        step_exec (O := O) C hw y (n := n) (F₀ := y.regs frontier) (j := j) (l := l) (L := L)
          (fs := fs) hj hy.kk_eq rfl
          ((kq nn (Or.inr (Or.inr (Or.inl rfl)))).trans hnn₁)
          ((kq one (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans
            hone₁)
          ((kq beta (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hbeta₁)
          ((kq half (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hhalf₁)
          (by rw [kq pL (Or.inl rfl), hpL₁]; exact (hL.mono_mem mlo).mono (by omega))
          (by
            rw [kq pF (Or.inr (Or.inl rfl)), hpF₁]
            have h' := hF.mono_mem (m' := y.mem) mlo
            exact ⟨by have := h'.1; omega, h'.2.1, fun k hk => (h'.2.2 k hk).mono (by omega)⟩)
          hl (hfit.of_le (by omega))
      refine ⟨z, hz, fun q hq => hkz q (Or.inl hq), (hkz kk (Or.inr rfl)).trans hy.kk_eq, hlo,
        ?_, hfhi, hmz⟩
      show PermAt w z.mem (z.regs out)
        (if h : j < L.length then factPerm O n fs L[j] else 1) (z.regs frontier)
      rw [dite_eq_left hj]
      exact hP)
  refine WP.of_execWithin hz ?_
  have hpl : PermListAt w z.mem f (L.map (factPerm O n fs)) (z.regs frontier) :=
    hI.permListAt (by simp) (fun k hk => by
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      rw [dite_eq_left hk])
  refine ⟨by omega, ?_, hpl, by have := hI.fr_lo; omega, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hI.keep_eq res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hres₁]
  · have := hI.fr_hi; omega
  · rw [hI.mem_lt a ha, hm₁ a ha]
  · rw [hI.keep_eq pL (Or.inl rfl), hpL₁]
  · rw [hI.keep_eq pF (Or.inr (Or.inl rfl)), hpF₁]
  · rw [hI.keep_eq nn (Or.inr (Or.inr (Or.inl rfl))), hnn₁]
  · rw [hI.keep_eq beta (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hbeta₁]
  · rw [hI.keep_eq half (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hhalf₁]

/-- `time` is monotone. -/
theorem time_mono (C : MembershipCode O) {n l l' k k' : ℕ} (hl : l ≤ l') (hk : k ≤ k') :
    time C n l k ≤ time C n l' k' := by
  have := FactFunW.time_mono C (n := n) hl
  unfold time stepTime
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono {n k k' : ℕ} (hk : k ≤ k') : alloc n k ≤ alloc n k' := by
  unfold alloc
  gcongr

end FactPermListW

end ShortestVectorLIP.WordRAM.KL90W
