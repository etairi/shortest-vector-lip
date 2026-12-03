import ShortestVectorLIP.WordRAM.KL90.RepW5

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the search for a subgroup of index `t`

Word-RAM (Level W) refinement of `pickIdx O s t (searchCands O T s)` of
`Algorithm/KL90/RepSearch.lean` (`s = |⟨T⟩|`): the brute force over pairs of elements when
`s ≤ 80 p³`, Kantor's search over pairs of three-point stabilizers otherwise, each candidate tested
by `s / |⟨H⟩| = t` (`IdxTestW`). This file has the candidates; the search loop is in
`RepW7.lean`. No result of the paper is proved here.

## Programs

* `BruteCandW` (straight-line): candidate `k` of the brute force, the list
  `[E[k / |E|], E[k % |E|]]` (three cells at the frontier).
* `KantorCandW C`: candidate `k` of Kantor's search, the base-`p` digits of `k` as words, two
  `PStabW` (three points each) and `PermListAppendW` of their generators.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90

/-! ### Level F -/

/-- The number of candidates of Kantor's search: `p⁵`. -/
theorem length_kantorCands (O : MembershipOracle) {p : ℕ} (T : List (Equiv.Perm (Fin p)))
    (x : Fin p) : (kantorCands O T x).length = p * (p * (p * (p * p))) := by
  have L : ∀ (m : ℕ) (g : Fin p → List (List (Equiv.Perm (Fin p)))), (∀ y, (g y).length = m) →
      ((List.finRange p).flatMap g).length = p * m := fun m g hg => by
    rw [length_flatMap_uniform g m _ (fun y _ => hg y), List.length_finRange]
  have L5 : ∀ (g : Fin p → List (Equiv.Perm (Fin p))), ((List.finRange p).map g).length = p :=
    fun g => by rw [List.length_map, List.length_finRange]
  exact L _ _ fun _ => L _ _ fun _ => L _ _ fun _ => L _ _ fun _ => L5 _

/-! ### `BruteCandW`: one candidate of the brute force -/

namespace BruteCandW

/-- Input: the list `E` (`PermListAt`; preserved). -/
abbrev pE : Fin 12 := 0
/-- Input: `|E|` (preserved). -/
abbrev le : Fin 12 := 1
/-- Input: the index `k` (preserved). -/
abbrev kk : Fin 12 := 2
/-- The frontier. -/
abbrev frontier : Fin 12 := 3
/-- Output: the address of the candidate (the initial frontier). -/
abbrev res : Fin 12 := 4
/-- Scratch. -/
abbrev a : Fin 12 := 5
/-- Scratch. -/
abbrev v : Fin 12 := 6
/-- Scratch. -/
abbrev t : Fin 12 := 7
/-- Constant one. -/
abbrev one : Fin 12 := 8

/-- **Candidate `k` of the brute force**: `[E[k / |E|], E[k % |E|]]` at the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; a ← kk / le; a ← pE + a; a ← a + one; a ← *a;
  v ← kk % le; v ← pE + v; v ← v + one; v ← *v;
  res ← frontier; t ← #2; *res ← t; t ← res + one; *t ← a; t ← t + one; *t ← v;
  frontier ← t + one ]

set_option maxHeartbeats 1000000 in
/-- **Candidate `k` of the brute force on the word RAM.** With a list `E` at `pE` below the
frontier `f`, `|E|` in `le` and `k < |E|²` in `kk`, the program writes the list
`[E.getD (k / |E|) 1, E.getD (k % |E|) 1]` at `f` (pointers shared with `E`), within `20`
instructions; the frontier ends at `f + 3`. -/
theorem exec {w : ℕ} (x : Data 12) {N f k : ℕ} {E : List (Equiv.Perm (Fin N))}
    (hf : x.regs frontier = f) (hE : PermListAt w x.mem (x.regs pE) E f)
    (hle : x.regs le = E.length) (hk : x.regs kk = k) (hkE : k < E.length * E.length)
    (hfit : Fits w (f + 3)) :
    ∃ y, ExecWithin w program x y 20 ∧ y.regs res = f ∧
      PermListAt w y.mem f [E.getD (k / E.length) 1, E.getD (k % E.length) 1]
        (y.regs frontier) ∧ y.regs frontier = f + 3 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pE = x.regs pE ∧ y.regs le = x.regs le ∧ y.regs kk = k := by
  have hpos : 0 < E.length := by
    rcases Nat.eq_zero_or_pos E.length with h | h
    · rw [h] at hkE; simp at hkE
    · exact h
  have hq : k / E.length < E.length := (Nat.div_lt_iff_lt_mul hpos).2 hkE
  have hr : k % E.length < E.length := Nat.mod_lt _ hpos
  obtain ⟨hEf, -, hEe⟩ := hE
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w 2 := hfit.of_le (by omega)
  have fq : Fits w (k / E.length) := hfit.of_le (by omega)
  have fr : Fits w (k % E.length) := hfit.of_le (by omega)
  have fa : Fits w (x.regs pE + k / E.length) := hfit.of_le (by omega)
  have fa1 : Fits w (x.regs pE + k / E.length + 1) := hfit.of_le (by omega)
  have fb : Fits w (x.regs pE + k % E.length) := hfit.of_le (by omega)
  have fb1 : Fits w (x.regs pE + k % E.length + 1) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have ff3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have ha : x.mem (x.regs pE + k / E.length + 1) = x.mem (x.regs pE + 1 + k / E.length) := by
    rw [Nat.add_right_comm]
  have hb : x.mem (x.regs pE + k % E.length + 1) = x.mem (x.regs pE + 1 + k % E.length) := by
    rw [Nat.add_right_comm]
  unfold program
  wram_exec [hk, hle, hf, ha, hb]
  refine ⟨by wram_simp, ⟨by wram_simp; simp only [List.length_cons, List.length_nil]; omega,
    by wram_simp; rfl, fun j hj => ?_⟩, by wram_simp,
    fun c hc => by wram_simp, by wram_simp, by wram_simp, by wram_simp [hk]⟩
  simp only [List.length_cons, List.length_nil] at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · wram_simp
    rw [List.getD_eq_getElem _ _ hq]
    refine ((hEe _ hq).mono_mem fun c hc => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · wram_simp
    rw [List.getD_eq_getElem _ _ hr]
    refine ((hEe _ hr).mono_mem fun c hc => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-- `BruteCandW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (gr : Fin 12 → Fin r) (hgr : gr.Injective) (x : Data r)
    {N f k : ℕ} {E : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f)
    (hE : PermListAt w x.mem (x.regs (gr pE)) E f) (hle : x.regs (gr le) = E.length)
    (hk : x.regs (gr kk) = k) (hkE : k < E.length * E.length) (hfit : Fits w (f + 3)) :
    ∃ y, ExecWithin w (program.rename gr) x y 20 ∧ y.regs (gr res) = f ∧
      PermListAt w y.mem f [E.getD (k / E.length) 1, E.getD (k % E.length) 1]
        (y.regs (gr frontier)) ∧ y.regs (gr frontier) = f + 3 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pE) = x.regs (gr pE) ∧ y.regs (gr le) = x.regs (gr le) ∧
      y.regs (gr kk) = k ∧ ∀ j, (∀ i, gr i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hE hle hk hkE hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end BruteCandW

/-! ### `KantorCandW`: one candidate of Kantor's search -/

namespace KantorCandW

open CtSubW (pbank abank pbank_injective abank_injective pbank_ne abank_ne pstabCode appendCode)

variable {O : MembershipOracle}

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `T` (`PermListAt`; preserved). -/
abbrev pT : Fin (16 + CtSubW.bk C) := ⟨0, by omega⟩
/-- Input: the degree `p` (preserved). -/
abbrev nn : Fin (16 + CtSubW.bk C) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + CtSubW.bk C) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + CtSubW.bk C) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + CtSubW.bk C) := ⟨4, by omega⟩
/-- Output: the address of the candidate. -/
abbrev res : Fin (16 + CtSubW.bk C) := ⟨5, by omega⟩
/-- Input: the index `k` (preserved). -/
abbrev kk : Fin (16 + CtSubW.bk C) := ⟨6, by omega⟩
/-- Input: `p⁴` (preserved). -/
abbrev pw4 : Fin (16 + CtSubW.bk C) := ⟨7, by omega⟩
/-- Input: `p³` (preserved). -/
abbrev pw3 : Fin (16 + CtSubW.bk C) := ⟨8, by omega⟩
/-- Input: `p²` (preserved). -/
abbrev pw2 : Fin (16 + CtSubW.bk C) := ⟨9, by omega⟩
/-- The address of the six digit words. -/
abbrev pP : Fin (16 + CtSubW.bk C) := ⟨10, by omega⟩
/-- Address scratch. -/
abbrev a : Fin (16 + CtSubW.bk C) := ⟨11, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + CtSubW.bk C) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev v : Fin (16 + CtSubW.bk C) := ⟨13, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + CtSubW.bk C) := ⟨14, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + CtSubW.bk C) := ⟨15, by omega⟩

end Regs

/-- The digit words `0, y₁, …, y₅` of `k` at the frontier. -/
def digits (C : MembershipCode O) : Code .standard (16 + CtSubW.bk C) := ram[
  one ← #1; zero ← #0; pP ← frontier; *pP ← zero;
  a ← pP + one; t ← kk / pw4; *a ← t; v ← kk % pw4;
  a ← a + one; t ← v / pw3; *a ← t; v ← v % pw3;
  a ← a + one; t ← v / pw2; *a ← t; v ← v % pw2;
  a ← a + one; t ← v / nn; *a ← t; v ← v % nn;
  a ← a + one; *a ← v; frontier ← a + one ]

/-- **Candidate `k` of Kantor's search** (`k < p⁵`, base point `0`). -/
def program (C : MembershipCode O) : Code .standard (16 + CtSubW.bk C) := ram[
  ⟪digits C⟫; t ← one + one; t ← t + one;
  CtSubW.b0 ← pT; CtSubW.b1 ← nn; CtSubW.b2 ← beta; CtSubW.b3 ← half; CtSubW.b4 ← frontier;
  CtSubW.b6 ← pP; CtSubW.b7 ← t; ⟪pstabCode C⟫; v ← CtSubW.b5; frontier ← CtSubW.b4;
  a ← pP + one; a ← a + one; a ← a + one; t ← one + one; t ← t + one;
  CtSubW.b0 ← pT; CtSubW.b1 ← nn; CtSubW.b2 ← beta; CtSubW.b3 ← half; CtSubW.b4 ← frontier;
  CtSubW.b6 ← a; CtSubW.b7 ← t; ⟪pstabCode C⟫; t ← CtSubW.b5; frontier ← CtSubW.b4;
  v ← v + one; v ← *v; t ← t + one; t ← *t;
  CtSubW.b0 ← v; CtSubW.b1 ← t; CtSubW.b2 ← frontier; ⟪appendCode C⟫; res ← CtSubW.b3;
  frontier ← CtSubW.b2 ]

/-- The instruction bound for degree `N` and `s = |T|`. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ :=
  2 * PStabW.time C N s 3 + PermListAppendW.time (N * N) (N * N) + 100

/-- The cells used. -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ :=
  6 + 2 * PStabW.alloc C N s 3 + (1 + N * N + N * N)

set_option maxHeartbeats 8000000 in
/-- **Candidate `k` of Kantor's search on the word RAM.** With `T` (degree `N > 0`) at `pT` below
the frontier `f`, `N`, `k < N⁵`, `N⁴`, `N³`, `N²` in `nn`, `kk`, `pw4`, `pw3`, `pw2`, the program
writes `(kantorCands O T ⟨0, hp⟩).getD k []` (`PermListAt`) at the address in `res`. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + CtSubW.bk C))
    {N f k : ℕ} {T : List (Equiv.Perm (Fin N))} (hp : 0 < N) (hf : x.regs frontier = f)
    (hnn : x.regs nn = N) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hk : x.regs kk = k)
    (h4 : x.regs pw4 = N * (N * (N * N))) (h3 : x.regs pw3 = N * (N * N))
    (h2 : x.regs pw2 = N * N) (hkN : k < N * (N * (N * (N * N)))) (hkw : Fits w k)
    (hfit : Fits w (f + alloc C N T.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N T.length) ∧
      PermListAt w y.mem (y.regs res) ((kantorCands O T ⟨0, hp⟩).getD k []) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N T.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pT = x.regs pT ∧ y.regs nn = N ∧ y.regs kk = k ∧
      y.regs pw4 = x.regs pw4 ∧ y.regs pw3 = x.regs pw3 ∧ y.regs pw2 = x.regs pw2 ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨βs₁, βs₂, hb₁, hb₂, hget⟩ := getD_kantorCands O T ⟨0, hp⟩ k hkN
  have hal : alloc C N T.length = 6 + 2 * PStabW.alloc C N T.length 3 + (1 + N * N + N * N) := rfl
  have hl₁ : βs₁.length = 3 := by rw [← List.length_map Fin.val, hb₁]; rfl
  have hl₂ : βs₂.length = 3 := by rw [← List.length_map Fin.val, hb₂]; rfl
  have f6 : Fits w (f + 6) := hfit.of_le (by omega)
  have fk1 : Fits w (k / (N * (N * (N * N)))) := hkw.of_le (Nat.div_le_self _ _)
  have fk2 : Fits w (k % (N * (N * (N * N)))) := hkw.of_le (Nat.mod_le _ _)
  have fk3 : Fits w (k % (N * (N * (N * N))) / (N * (N * N))) :=
    hkw.of_le ((Nat.div_le_self _ _).trans (Nat.mod_le _ _))
  have fk4 : Fits w (k % (N * (N * (N * N))) % (N * (N * N))) :=
    hkw.of_le ((Nat.mod_le _ _).trans (Nat.mod_le _ _))
  have fk5 : Fits w (k % (N * (N * (N * N))) % (N * (N * N)) / (N * N)) :=
    hkw.of_le ((Nat.div_le_self _ _).trans ((Nat.mod_le _ _).trans (Nat.mod_le _ _)))
  have fk6 : Fits w (k % (N * (N * (N * N))) % (N * (N * N)) % (N * N)) :=
    hkw.of_le ((Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans (Nat.mod_le _ _)))
  have fk7 : Fits w (k % (N * (N * (N * N))) % (N * (N * N)) % (N * N) / N) :=
    hkw.of_le ((Nat.div_le_self _ _).trans ((Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans
      (Nat.mod_le _ _))))
  have fk8 : Fits w (k % (N * (N * (N * N))) % (N * (N * N)) % (N * N) % N) :=
    hkw.of_le ((Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans
      (Nat.mod_le _ _))))
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w 2 := hfit.of_le (by omega)
  have f3 : Fits w 3 := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have ff3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have ff4 : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have ff5 : Fits w (f + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have ff6 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program digits
  wram_exec [hf, hk, h4, h3, h2, hnn]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by subst hy₁; wram_simp
  have hw₁ : WordsAt y₁.mem f (βs₁.map Fin.val) (f + 1 + 1 + 1 + 1 + 1 + 1) := by
    rw [hb₁]
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      (subst hy₁; wram_simp; rfl)
  have hw₂ : WordsAt y₁.mem (f + 1 + 1 + 1) (βs₂.map Fin.val) (f + 1 + 1 + 1 + 1 + 1 + 1) := by
    rw [hb₂]
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      (subst hy₁; wram_simp; rfl)
  have hT₁ : PermListAt w y₁.mem (x.regs pT) T (f + 1 + 1 + 1 + 1 + 1 + 1) :=
    (hT.mono_mem em₁).mono (by omega)
  have hPA := PStabW.alloc_mono C N T.length (le_refl 3)
  wram_call (PStabW.exec C hw (y₁.comap (pbank C)) (N := N) (f := f + 1 + 1 + 1 + 1 + 1 + 1)
      (P := f) (S := T) (βs := βs₁)
      (by show y₁.regs CtSubW.b4 = _; subst hy₁; wram_simp)
      (by show y₁.regs CtSubW.b1 = N; subst hy₁; wram_simp [hnn])
      (by show y₁.regs CtSubW.b2 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs CtSubW.b3 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs CtSubW.b0) T _; rw [show y₁.regs CtSubW.b0 =
          x.regs pT by subst hy₁; wram_simp]; exact hT₁)
      (by show y₁.regs CtSubW.b6 = f; subst hy₁; wram_simp)
      (by show y₁.regs CtSubW.b7 = βs₁.length; rw [hl₁]; subst hy₁; wram_simp)
      (by show WordsAt y₁.mem f _ _; exact hw₁)
      (hfit.of_le (by rw [hl₁]; omega)))
    renamed (pbank_injective C) with y₂ ⟨⟨hst₂, hlo₂, hfr₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  rw [hl₁] at hfr₂
  have k₂ : ∀ q : Fin (16 + CtSubW.bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => pbank_ne C k q hq
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₂.regs CtSubW.b5 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs CtSubW.b4 = v := ⟨_, rfl⟩
  have hst₂' : StabChainAt w y₂.mem R₁ (PermGroup.pstabChain O T βs₁) F₂ := by
    rw [← hR₁, ← hF₂]; exact hst₂
  have hR₁lo : f + 1 + 1 + 1 + 1 + 1 + 1 ≤ R₁ := by rw [← hR₁]; exact hlo₂
  have hF₂hi : F₂ ≤ f + 1 + 1 + 1 + 1 + 1 + 1 + PStabW.alloc C N T.length 3 := by
    rw [← hF₂]; exact hfr₂
  have hR₁F : R₁ + 3 < F₂ := hst₂'.1
  have m₂ : ∀ c < f + 1 + 1 + 1 + 1 + 1 + 1, y₂.mem c = y₁.mem c := hmem₂
  have own₂ : ∀ q : Fin (16 + CtSubW.bk C), q.val < 16 → y₂.regs q = y₁.regs q := k₂
  have y₂pT : y₂.regs pT = x.regs pT := by rw [own₂ pT (by simp)]; subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by rw [own₂ one (by simp)]; subst hy₁; wram_simp
  have y₂nn : y₂.regs nn = N := by rw [own₂ nn (by simp)]; subst hy₁; wram_simp [hnn]
  have y₂beta : y₂.regs beta = radix w := by rw [own₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [own₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  have y₂pP : y₂.regs pP = f := by rw [own₂ pP (by simp)]; subst hy₁; wram_simp
  wram_exec [hR₁, hF₂, y₂pT, y₂one, y₂nn, y₂beta, y₂half, y₂pP]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (PStabW.exec C hw (y₃.comap (pbank C)) (N := N) (f := F₂)
      (P := f + 1 + 1 + 1) (S := T) (βs := βs₂)
      (by show y₃.regs CtSubW.b4 = _; subst hy₃; wram_simp)
      (by show y₃.regs CtSubW.b1 = N; subst hy₃; wram_simp)
      (by show y₃.regs CtSubW.b2 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs CtSubW.b3 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs CtSubW.b0) T _; rw [show y₃.regs CtSubW.b0 =
          x.regs pT by subst hy₃; wram_simp]; rw [em₃]
          exact (hT₁.mono_mem m₂).mono (by omega))
      (by show y₃.regs CtSubW.b6 = _; subst hy₃; wram_simp)
      (by show y₃.regs CtSubW.b7 = βs₂.length; rw [hl₂]; subst hy₃; wram_simp)
      (by show WordsAt y₃.mem (f + 1 + 1 + 1) _ _; rw [em₃]
          exact ⟨by have := hw₂.1; omega, fun i hi =>
            (m₂ _ (by have := hw₂.1; omega)).trans (hw₂.2 i hi)⟩)
      (hfit.of_le (by rw [hl₂]; omega)))
    renamed (pbank_injective C) with y₄ ⟨⟨hst₄, hlo₄, hfr₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  rw [hl₂] at hfr₄
  have k₄ : ∀ q : Fin (16 + CtSubW.bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => pbank_ne C k q hq
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₄.regs CtSubW.b5 = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs CtSubW.b4 = v := ⟨_, rfl⟩
  have hst₄' : StabChainAt w y₄.mem R₂ (PermGroup.pstabChain O T βs₂) F₄ := by
    rw [← hR₂, ← hF₄]; exact hst₄
  have hR₂lo : F₂ ≤ R₂ := by rw [← hR₂]; exact hlo₄
  have hF₄hi : F₄ ≤ F₂ + PStabW.alloc C N T.length 3 := by rw [← hF₄]; exact hfr₄
  have hR₂F : R₂ + 3 < F₄ := hst₄'.1
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have y₄v : y₄.regs v = R₁ := by rw [k₄ v (by simp)]; subst hy₃; wram_simp
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by simp)]; subst hy₃; wram_simp [y₂one]
  have hv₄ : y₄.mem (R₁ + 1) = y₂.mem (R₁ + 1) := m₄ _ (by omega)
  have hP₁ : PermListAt w y₄.mem (y₂.mem (R₁ + 1)) (PermGroup.pstabChain O T βs₁).perms F₄ :=
    (hst₂'.2.2.1.mono_mem m₄).mono (by omega)
  have hP₂ : PermListAt w y₄.mem (y₄.mem (R₂ + 1)) (PermGroup.pstabChain O T βs₂).perms F₄ :=
    hst₄'.2.2.1
  have hlen₁ := RemRadF.length_perms_pstabChain_le O T βs₁
  have hlen₂ := RemRadF.length_perms_pstabChain_le O T βs₂
  have fR₁ : Fits w (R₁ + 1) := hfit.of_le (by omega)
  have fR₂ : Fits w (R₂ + 1) := hfit.of_le (by omega)
  wram_exec [hR₂, hF₄, y₄v, y₄one, hv₄]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (PermListAppendW.exec (y₅.comap (abank C)) (N := N) (f := F₄)
      (l₁ := (PermGroup.pstabChain O T βs₁).perms) (l₂ := (PermGroup.pstabChain O T βs₂).perms)
      (by show y₅.regs CtSubW.b2 = F₄; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs CtSubW.b0) _ F₄; rw [em₅]; subst hy₅; wram_simp
          exact hP₁)
      (by show PermListAt w y₅.mem (y₅.regs CtSubW.b1) _ F₄; rw [em₅]; subst hy₅; wram_simp
          exact hP₂)
      (hfit.of_le (by omega)))
    renamed (abank_injective C) with y₆ ⟨⟨hres₆, hL₆, hfr₆, hmem₆, -, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin (16 + CtSubW.bk C), q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => abank_ne C k q hq
  have hres₆' : y₆.regs CtSubW.b3 = F₄ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs CtSubW.b2 = v := ⟨_, rfl⟩
  have hF₆e : F₆ = F₄ + 1 + (PermGroup.pstabChain O T βs₁).perms.length +
      (PermGroup.pstabChain O T βs₂).perms.length := by rw [← hF₆]; exact hfr₆
  have hL₆' : PermListAt w y₆.mem F₄ ((kantorCands O T ⟨0, hp⟩).getD k []) F₆ := by
    rw [hget, ← hF₆]; exact hL₆
  have back : ∀ q : Fin (16 + CtSubW.bk C), q.val < 16 → q.val ≠ 4 → q.val ≠ 10 →
      q.val ≠ 11 → q.val ≠ 12 → q.val ≠ 13 → q.val ≠ 14 → q.val ≠ 15 → y₆.regs q = x.regs q := by
    intro q hq h4' h10 h11 h12 h13 h14 h15
    have e1 : q ≠ frontier := Fin.ne_of_val_ne h4'
    have e2 : q ≠ pP := Fin.ne_of_val_ne h10
    have e3 : q ≠ a := Fin.ne_of_val_ne h11
    have e4 : q ≠ t := Fin.ne_of_val_ne h12
    have e5 : q ≠ v := Fin.ne_of_val_ne h13
    have e6 : q ≠ one := Fin.ne_of_val_ne h14
    have e7 : q ≠ zero := Fin.ne_of_val_ne h15
    have b0 : q ≠ CtSubW.b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have b1 : q ≠ CtSubW.b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have b2 : q ≠ CtSubW.b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have b3 : q ≠ CtSubW.b3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have b4 : q ≠ CtSubW.b4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have b6 : q ≠ CtSubW.b6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    have b7 : q ≠ CtSubW.b7 := Fin.ne_of_val_ne (by show q.val ≠ 23; omega)
    rw [k₆ q hq]; subst hy₅; wram_simp
    rw [k₄ q hq]; subst hy₃; wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp
  have hAT : PermListAppendW.time (PermGroup.pstabChain O T βs₁).perms.length
      (PermGroup.pstabChain O T βs₂).perms.length ≤ PermListAppendW.time (N * N) (N * N) := by
    unfold PermListAppendW.time; omega
  have hPT₁ : PStabW.time C N T.length βs₁.length = PStabW.time C N T.length 3 := by rw [hl₁]
  have hPT₂ : PStabW.time C N T.length βs₂.length = PStabW.time C N T.length 3 := by rw [hl₂]
  wram_exec [hres₆', hF₆]
  refine ⟨by unfold time; omega, by wram_simp; exact hL₆', by wram_simp; omega,
    by wram_simp; rw [hal]; omega,
    fun c hc => by wram_simp; rw [hmem₆ c (by omega), em₅, m₄ c (by omega), m₂ c (by omega),
      em₁ c hc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; exact back pT (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  · wram_simp; rw [back nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hnn]
  · wram_simp; rw [back kk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hk]
  · wram_simp; exact back pw4 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  · wram_simp; exact back pw3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  · wram_simp; exact back pw2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  · wram_simp; rw [back beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hbeta]
  · wram_simp; rw [back half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hhalf]

/-- `KantorCandW.exec` on renamed registers. -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + CtSubW.bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f k : ℕ} {T : List (Equiv.Perm (Fin N))}
    (hp : 0 < N) (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = N)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hT : PermListAt w x.mem (x.regs (gr pT)) T f) (hk : x.regs (gr kk) = k)
    (h4 : x.regs (gr pw4) = N * (N * (N * N))) (h3 : x.regs (gr pw3) = N * (N * N))
    (h2 : x.regs (gr pw2) = N * N) (hkN : k < N * (N * (N * (N * N)))) (hkw : Fits w k)
    (hfit : Fits w (f + alloc C N T.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N T.length) ∧
      PermListAt w y.mem (y.regs (gr res)) ((kantorCands O T ⟨0, hp⟩).getD k [])
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C N T.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pT) = x.regs (gr pT) ∧ y.regs (gr nn) = N ∧
      y.regs (gr kk) = k ∧ y.regs (gr pw4) = x.regs (gr pw4) ∧
      y.regs (gr pw3) = x.regs (gr pw3) ∧ y.regs (gr pw2) = x.regs (gr pw2) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ i, gr i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec C hw (x.comap gr) hp hf hnn hbeta hhalf hT hk h4 h3 h2 hkN hkw hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end KantorCandW

end ShortestVectorLIP.WordRAM.KL90W
