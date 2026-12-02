import ShortestVectorLIP.WordRAM.SW19.ToolLiftRep

/-!
# [SW19] on the word RAM: lifted cosets `liftLabel` and `liftRestr` (M9, W1)

Word-RAM refinements of two functions of the coset toolkit (`Algorithm/SW19/Toolkit.lean`), with
the membership oracle `O` given by a `MembershipCode O` (for instance `schreierSimsCode`). This
file proves no numbered statement of [SW19] or of the paper.

* `LiftLabelW` (`26 + (9 + (C.r + 16))` registers): `liftLabel O S` (`Label(S)↑V`) from a set of
  vertices `S` (`VSetAt`): `LiftRepW` (the representative `liftRep S`), `SwapsW` with the flags of
  `S` as keys (the transpositions inside `S` and inside its complement), `PruneNodeW` (pruning and
  the coset node). `LiftRepW` and `SwapsW` share the bank `10 + j`, `PruneNodeW` is in the bank
  `26 + j`. `time C N = LiftRepW.time N + SwapsW.time N + PruneNodeW.time C N N² + 30`.
* `LiftRestrW` (`29 + (9 + (C.r + 16))` registers): `liftRestr O C B` from a labeling coset `C`
  (`LCosetAt`) and a set of vertices `B` (`VSetAt`): `KeyW` (the keys of `restrKey B`), `SwapsW`
  (the transpositions outside `B`), `PermListAppendW` (`C.2 ++ swaps`), `PruneNodeW` with the
  representative `C.1`. `KeyW`, `SwapsW`, `PermListAppendW` share the bank `13 + j`,
  `PruneNodeW` is in the bank `29 + j`. For `s = |C.2|`:
  `time C N s = KeyW.time N + SwapsW.time N + PermListAppendW.time s N² +
  PruneNodeW.time C N (s + N²) + 40`.

Both outputs are fresh coset nodes at addresses at least the initial frontier; their generator
lists are pruned, so they have at most `N²` entries (`length_liftLabel_snd_le`,
`length_liftRestr_snd_le`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

/-- The flags of a set of vertices are keys for membership. -/
theorem vsetAt_flags_keys {w : ℕ} {m : ℕ → ℕ} {p f N : ℕ} {S : Finset (Fin N)}
    (hS : VSetAt w m p S f) :
    ∀ a b : Fin N, m (p + 1 + a) = m (p + 1 + b) ↔ decide (a ∈ S) = decide (b ∈ S) := by
  intro a b
  rw [hS.2.2 a, hS.2.2 b]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]

/-! ### `LiftLabelW` -/

namespace LiftLabelW

open Algorithm.PermGroup

variable {O : MembershipOracle}

/-- The size of the bank of `PruneNodeW`. -/
abbrev bk (C : MembershipCode O) : ℕ := 9 + PruneNodeW.bk C

/-- Input: the address of `S` (`VSetAt`; preserved). -/
abbrev pS {M : ℕ} : Fin (26 + M) := ⟨0, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (26 + M) := ⟨1, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (26 + M) := ⟨2, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (26 + M) := ⟨3, by omega⟩
/-- Output: the address of the coset node of `liftLabel O S`. -/
abbrev res {M : ℕ} : Fin (26 + M) := ⟨4, by omega⟩
/-- The address of `liftRep S`. -/
abbrev rep {M : ℕ} : Fin (26 + M) := ⟨5, by omega⟩
/-- The address of the transpositions. -/
abbrev sw {M : ℕ} : Fin (26 + M) := ⟨6, by omega⟩
/-- The degree `N`. -/
abbrev nreg {M : ℕ} : Fin (26 + M) := ⟨7, by omega⟩
/-- `pS + 1`, the address of the flags. -/
abbrev t {M : ℕ} : Fin (26 + M) := ⟨8, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (26 + M) := ⟨9, by omega⟩

/-- The shared bank of `LiftRepW` and `SwapsW`: register `j` is register `10 + j`. -/
def abank {M k : ℕ} (hk : k ≤ 16) (j : Fin k) : Fin (26 + M) :=
  ⟨10 + j.val, by have := j.2; omega⟩

/-- The bank of `PruneNodeW`: register `j` is register `26 + j`. -/
def nbank (C : MembershipCode O) (j : Fin (9 + PruneNodeW.bk C)) : Fin (26 + bk C) :=
  ⟨26 + j.val, by have := j.2; unfold bk; omega⟩

/-- `LiftRepW` in the shared bank. -/
abbrev lbank {M : ℕ} : Fin 13 → Fin (26 + M) := abank (by norm_num)
/-- `SwapsW` in the shared bank. -/
abbrev sbank {M : ℕ} : Fin 16 → Fin (26 + M) := abank le_rfl

/-- Bank register `LiftRepW.pS`. -/
abbrev lPs {M : ℕ} : Fin (26 + M) := lbank LiftRepW.pS
/-- Bank register `LiftRepW.frontier`. -/
abbrev lFr {M : ℕ} : Fin (26 + M) := lbank LiftRepW.frontier
/-- Bank register `LiftRepW.res`. -/
abbrev lRes {M : ℕ} : Fin (26 + M) := lbank LiftRepW.res
/-- Bank register `SwapsW.n`. -/
abbrev sN {M : ℕ} : Fin (26 + M) := sbank SwapsW.n
/-- Bank register `SwapsW.pk`. -/
abbrev sPk {M : ℕ} : Fin (26 + M) := sbank SwapsW.pk
/-- Bank register `SwapsW.frontier`. -/
abbrev sFr {M : ℕ} : Fin (26 + M) := sbank SwapsW.frontier
/-- Bank register `SwapsW.res`. -/
abbrev sRes {M : ℕ} : Fin (26 + M) := sbank SwapsW.res

section Roles

variable {C : MembershipCode O}

/-- Bank register `PruneNodeW.prep`. -/
abbrev qPrep : Fin (26 + bk C) := nbank C PruneNodeW.prep
/-- Bank register `PruneNodeW.plist`. -/
abbrev qPlist : Fin (26 + bk C) := nbank C PruneNodeW.plist
/-- Bank register `PruneNodeW.beta`. -/
abbrev qBeta : Fin (26 + bk C) := nbank C PruneNodeW.beta
/-- Bank register `PruneNodeW.half`. -/
abbrev qHalf : Fin (26 + bk C) := nbank C PruneNodeW.half
/-- Bank register `PruneNodeW.frontier`. -/
abbrev qFr : Fin (26 + bk C) := nbank C PruneNodeW.frontier
/-- Bank register `PruneNodeW.res`. -/
abbrev qRes : Fin (26 + bk C) := nbank C PruneNodeW.res

end Roles

/-- `LiftRepW` in its bank. -/
def liftRepCode {M : ℕ} : Code .standard (26 + M) := LiftRepW.program.rename lbank
/-- `SwapsW` in its bank. -/
def swapsCode {M : ℕ} : Code .standard (26 + M) := SwapsW.program.rename sbank
/-- `PruneNodeW` in its bank. -/
def nodeCode (C : MembershipCode O) : Code .standard (26 + bk C) :=
  (PruneNodeW.program C).rename (nbank C)

/-- **`liftLabel O S`**: `liftRep S`, the transpositions with keys the flags of `S`, then the
pruned generators and the coset node. -/
def program (C : MembershipCode O) : Code .standard (26 + bk C) := ram[
  lPs ← pS; lFr ← frontier; ⟪liftRepCode⟫; rep ← lRes; frontier ← lFr;
  one ← #1; nreg ← *pS; t ← pS + one;
  sN ← nreg; sPk ← t; sFr ← frontier; ⟪swapsCode⟫; sw ← sRes; frontier ← sFr;
  qPrep ← rep; qPlist ← sw; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪nodeCode C⟫;
  res ← qRes; frontier ← qFr ]

/-- The instruction bound for degree `N`. -/
def time (C : MembershipCode O) (N : ℕ) : ℕ :=
  LiftRepW.time N + SwapsW.time N + PruneNodeW.time C N (N * N) + 30

/-- The cells used above the frontier for degree `N`. -/
def alloc (C : MembershipCode O) (N : ℕ) : ℕ :=
  LiftRepW.alloc N + SwapsW.alloc N + PruneNodeW.alloc C N (N * N)

theorem abank_injective {M k : ℕ} (hk : k ≤ 16) : (abank (M := M) hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne {M k : ℕ} (hk : k ≤ 16) (j : Fin k) (i : Fin (26 + M))
    (hi : i.val < 10 ∨ 26 ≤ i.val) : abank hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [abank] at h₁
  omega

theorem nbank_injective (C : MembershipCode O) : (nbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [nbank] at this
  exact Fin.ext (by omega)

theorem nbank_ne (C : MembershipCode O) (j : Fin (9 + PruneNodeW.bk C)) (i : Fin (26 + bk C))
    (hi : i.val < 26) : nbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [nbank] at this
  omega

/-- The input roles of `PruneNodeW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPrep (C := C)) ≠ qPlist ∧ (qPrep (C := C)) ≠ qBeta ∧ (qPrep (C := C)) ≠ qHalf ∧
      (qPrep (C := C)) ≠ qFr ∧ (qPlist (C := C)) ≠ qBeta ∧ (qPlist (C := C)) ≠ qHalf ∧
      (qPlist (C := C)) ≠ qFr ∧ (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧
      (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [nbank] at h

set_option maxHeartbeats 1000000 in
/-- **`Label(S)↑V` on the word RAM** (refines `liftLabel`). With a set of vertices `S` at `pS`
(`VSetAt`, degree `N`) below the frontier `f`, `radix w` in `beta`, `w / 2` in `half`, and
`f + alloc C N` fitting a word, the program writes the coset node of `liftLabel O S`
(`LCosetAt`) at the address in `res` (at least `f`), within `time C N` instructions. The frontier
ends in `[f, f + alloc C N]`; memory below `f` and the input registers are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (26 + bk C)) {N f : ℕ}
    {S : Finset (Fin N)} (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : VSetAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + alloc C N)) :
    ∃ y, ExecWithin w (program C) x y (time C N) ∧ f ≤ y.regs res ∧
      LCosetAt w y.mem (y.regs res) (liftLabel O S) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pS = x.regs pS ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨P0, hP0⟩ : ∃ p, x.regs pS = p := ⟨_, rfl⟩
  rw [hP0] at hS
  have hSf := hS.1
  have hSN := hS.2.1
  have hal : alloc C N = LiftRepW.alloc N + SwapsW.alloc N + PruneNodeW.alloc C N (N * N) := rfl
  have hLA : LiftRepW.alloc N = N + 1 := rfl
  have hlen : (swapsBy fun v : Fin N => decide (v ∈ S)).length ≤ N * N := length_swapsBy_le _
  have hPA := PruneNodeW.alloc_mono C (le_refl N) hlen
  have hPT := PruneNodeW.time_mono C (le_refl N) hlen
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := qroles C
  unfold program
  wram_exec [hP0, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (LiftRepW.exec (z₁.comap lbank) (N := N) (S := S) (f := f)
      (by show z₁.regs lFr = f; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs lPs) S f; rw [em₁]; subst hz₁; wram_simp; exact hS)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₁ ⟨⟨hres₁, hrep₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (26 + bk C), i.val < 10 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => abank_ne _ j i (Or.inl hi)
  have u₁pS : u₁.regs pS = P0 := by rw [k₁ pS (by simp)]; subst hz₁; wram_simp [hP0]
  have u₁beta : u₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs half = w / 2 := by rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁P0 : u₁.mem P0 = N := by rw [u₁low P0 (by omega), hSN]
  have fP1 : Fits w (P0 + 1) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  wram_exec [hres₁, hfr₁, u₁pS, u₁P0]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  have hS₂ : VSetAt w z₂.mem P0 S f := by
    rw [em₂]; exact hS.mono_mem u₁low
  wram_call (SwapsW.exec (z₂.comap sbank) (N := N) (f := f + LiftRepW.alloc N) (PK := P0 + 1)
      (fun v : Fin N => decide (v ∈ S))
      (by show z₂.regs sFr = f + LiftRepW.alloc N; subst hz₂; wram_simp)
      (by show z₂.regs sN = N; subst hz₂; wram_simp)
      (by show z₂.regs sPk = P0 + 1; subst hz₂; wram_simp)
      (by rw [hLA]; omega)
      (by show ∀ a b : Fin N, z₂.mem (P0 + 1 + a) = z₂.mem (P0 + 1 + b) ↔ _
          exact vsetAt_flags_keys hS₂)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₂ ⟨⟨hres₂, hsw₂, hlo₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ i : Fin (26 + bk C), i.val < 10 → u₂.regs i = z₂.regs i :=
    fun i hi => hframe₂ i fun j => abank_ne _ j i (Or.inl hi)
  have u₂rep : u₂.regs rep = f := by rw [k₂ rep (by simp)]; subst hz₂; wram_simp
  have u₂beta : u₂.regs beta = radix w := by
    rw [k₂ beta (by simp)]; subst hz₂; wram_simp [u₁beta]
  have u₂half : u₂.regs half = w / 2 := by
    rw [k₂ half (by simp)]; subst hz₂; wram_simp [u₁half]
  have u₂pS : u₂.regs pS = P0 := by rw [k₂ pS (by simp)]; subst hz₂; wram_simp [u₁pS]
  obtain ⟨F₂, hF₂⟩ : ∃ F, u₂.regs sFr = F := ⟨_, rfl⟩
  rw [hF₂] at hsw₂ hlo₂ hhi₂
  have hrep₂ : PermAt w u₂.mem f (liftRep S) F₂ := by
    rw [hfr₁] at hrep₁
    refine (hrep₁.mono_mem fun c hc => ?_).mono (by omega)
    rw [hmem₂ c hc, em₂]
  wram_exec [hres₂, hF₂, u₂rep, u₂beta, u₂half]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (PruneNodeW.exec C hw (z₃.comap (nbank C)) (N := N) (f := F₂) (ρ := liftRep S)
      (L := swapsBy fun v : Fin N => decide (v ∈ S))
      (by show z₃.regs qFr = F₂; subst hz₃; wram_simp)
      (by show z₃.regs qBeta = radix w; subst hz₃; wram_simp)
      (by show z₃.regs qHalf = w / 2; subst hz₃; wram_simp)
      (by show PermAt w z₃.mem (z₃.regs qPrep) (liftRep S) F₂
          rw [em₃]; subst hz₃; wram_simp; exact hrep₂)
      (by show PermListAt w z₃.mem (z₃.regs qPlist) _ F₂
          rw [em₃]; subst hz₃; wram_simp; exact hsw₂)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (nbank_injective C) with u₃ ⟨⟨hres₃, hnode₃, hfr₃, hmem₃, -, -, -, -⟩, hframe₃⟩
  have k₃ : ∀ i : Fin (26 + bk C), i.val < 26 → u₃.regs i = z₃.regs i :=
    fun i hi => hframe₃ i fun j => nbank_ne C j i hi
  have u₃pS : u₃.regs pS = P0 := by rw [k₃ pS (by simp)]; subst hz₃; wram_simp [u₂pS]
  have u₃beta : u₃.regs beta = radix w := by rw [k₃ beta (by simp)]; subst hz₃; wram_simp [u₂beta]
  have u₃half : u₃.regs half = w / 2 := by rw [k₃ half (by simp)]; subst hz₃; wram_simp [u₂half]
  wram_exec [hres₃, hfr₃]
  have hPA' : 5 + 2 * (swapsBy fun v : Fin N => decide (v ∈ S)).length ≤
      PruneNodeW.alloc C N (swapsBy fun v : Fin N => decide (v ∈ S)).length := by
    unfold PruneNodeW.alloc PruneW.alloc; omega
  refine ⟨by unfold time; omega, by wram_simp; omega, ?_, by wram_simp; omega,
    by wram_simp; rw [hal]; omega, fun c hc => ?_, by wram_simp [u₃pS]; exact hP0.symm,
    by wram_simp [u₃beta], by wram_simp [u₃half]⟩
  · wram_simp
    rw [← hfr₃, ← hres₃]
    exact hnode₃
  · wram_simp
    rw [hmem₃ c (by omega), em₃, hmem₂ c (by rw [hLA]; omega), em₂, u₁low c hc]

/-- `LiftLabelW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (g : Fin (26 + bk C) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {S : Finset (Fin N)}
    (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hS : VSetAt w x.mem (x.regs (g pS)) S f)
    (hfit : Fits w (f + alloc C N)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C N) ∧ f ≤ y.regs (g res) ∧
      LCosetAt w y.mem (y.regs (g res)) (liftLabel O S) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc C N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pS) = x.regs (g pS) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hbeta hhalf hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- `time` is monotone. -/
theorem time_mono (C : MembershipCode O) {N N' : ℕ} (h : N ≤ N') : time C N ≤ time C N' := by
  unfold time
  have := LiftRepW.time_mono h
  have := SwapsW.time_mono h
  have := PruneNodeW.time_mono C h (Nat.mul_le_mul h h)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono (C : MembershipCode O) {N N' : ℕ} (h : N ≤ N') : alloc C N ≤ alloc C N' := by
  unfold alloc
  have := LiftRepW.alloc_mono h
  have := SwapsW.alloc_mono h
  have := PruneNodeW.alloc_mono C h (Nat.mul_le_mul h h)
  omega

end LiftLabelW

/-! ### `LiftRestrW` -/

namespace LiftRestrW

open Algorithm.PermGroup

variable {O : MembershipOracle}

/-- The size of the bank of `PruneNodeW`. -/
abbrev bk (C : MembershipCode O) : ℕ := 9 + PruneNodeW.bk C

/-- Input: the address of `C` (`LCosetAt`; preserved). -/
abbrev pC {M : ℕ} : Fin (29 + M) := ⟨0, by omega⟩
/-- Input: the address of `B` (`VSetAt`; preserved). -/
abbrev pB {M : ℕ} : Fin (29 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (29 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (29 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (29 + M) := ⟨4, by omega⟩
/-- Output: the address of the coset node of `liftRestr O C B`. -/
abbrev res {M : ℕ} : Fin (29 + M) := ⟨5, by omega⟩
/-- The address of the keys. -/
abbrev kk {M : ℕ} : Fin (29 + M) := ⟨6, by omega⟩
/-- The address of the transpositions. -/
abbrev sw {M : ℕ} : Fin (29 + M) := ⟨7, by omega⟩
/-- The address of `C.2 ++ swaps`. -/
abbrev gl {M : ℕ} : Fin (29 + M) := ⟨8, by omega⟩
/-- The degree `N`. -/
abbrev nreg {M : ℕ} : Fin (29 + M) := ⟨9, by omega⟩
/-- Scratch. -/
abbrev t {M : ℕ} : Fin (29 + M) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (29 + M) := ⟨11, by omega⟩
/-- Constant two. -/
abbrev two {M : ℕ} : Fin (29 + M) := ⟨12, by omega⟩

/-- The shared bank of `KeyW`, `SwapsW`, `PermListAppendW`: register `j` is register `13 + j`. -/
def abank {M k : ℕ} (hk : k ≤ 16) (j : Fin k) : Fin (29 + M) :=
  ⟨13 + j.val, by have := j.2; omega⟩

/-- The bank of `PruneNodeW`: register `j` is register `29 + j`. -/
def nbank (C : MembershipCode O) (j : Fin (9 + PruneNodeW.bk C)) : Fin (29 + bk C) :=
  ⟨29 + j.val, by have := j.2; unfold bk; omega⟩

/-- `KeyW` in the shared bank. -/
abbrev kbank {M : ℕ} : Fin 12 → Fin (29 + M) := abank (by norm_num)
/-- `SwapsW` in the shared bank. -/
abbrev sbank {M : ℕ} : Fin 16 → Fin (29 + M) := abank le_rfl
/-- `PermListAppendW` in the shared bank. -/
abbrev pbank {M : ℕ} : Fin 12 → Fin (29 + M) := abank (by norm_num)

/-- Bank register `KeyW.pB`. -/
abbrev kPb {M : ℕ} : Fin (29 + M) := kbank KeyW.pB
/-- Bank register `KeyW.frontier`. -/
abbrev kFr {M : ℕ} : Fin (29 + M) := kbank KeyW.frontier
/-- Bank register `KeyW.res`. -/
abbrev kRes {M : ℕ} : Fin (29 + M) := kbank KeyW.res
/-- Bank register `SwapsW.n`. -/
abbrev sN {M : ℕ} : Fin (29 + M) := sbank SwapsW.n
/-- Bank register `SwapsW.pk`. -/
abbrev sPk {M : ℕ} : Fin (29 + M) := sbank SwapsW.pk
/-- Bank register `SwapsW.frontier`. -/
abbrev sFr {M : ℕ} : Fin (29 + M) := sbank SwapsW.frontier
/-- Bank register `SwapsW.res`. -/
abbrev sRes {M : ℕ} : Fin (29 + M) := sbank SwapsW.res
/-- Bank register `PermListAppendW.pa`. -/
abbrev aPa {M : ℕ} : Fin (29 + M) := pbank PermListAppendW.pa
/-- Bank register `PermListAppendW.pb`. -/
abbrev aPb {M : ℕ} : Fin (29 + M) := pbank PermListAppendW.pb
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aFr {M : ℕ} : Fin (29 + M) := pbank PermListAppendW.frontier
/-- Bank register `PermListAppendW.res`. -/
abbrev aRes {M : ℕ} : Fin (29 + M) := pbank PermListAppendW.res

section Roles

variable {C : MembershipCode O}

/-- Bank register `PruneNodeW.prep`. -/
abbrev qPrep : Fin (29 + bk C) := nbank C PruneNodeW.prep
/-- Bank register `PruneNodeW.plist`. -/
abbrev qPlist : Fin (29 + bk C) := nbank C PruneNodeW.plist
/-- Bank register `PruneNodeW.beta`. -/
abbrev qBeta : Fin (29 + bk C) := nbank C PruneNodeW.beta
/-- Bank register `PruneNodeW.half`. -/
abbrev qHalf : Fin (29 + bk C) := nbank C PruneNodeW.half
/-- Bank register `PruneNodeW.frontier`. -/
abbrev qFr : Fin (29 + bk C) := nbank C PruneNodeW.frontier
/-- Bank register `PruneNodeW.res`. -/
abbrev qRes : Fin (29 + bk C) := nbank C PruneNodeW.res

end Roles

/-- `KeyW` in its bank. -/
def keyCode {M : ℕ} : Code .standard (29 + M) := KeyW.program.rename kbank
/-- `SwapsW` in its bank. -/
def swapsCode {M : ℕ} : Code .standard (29 + M) := SwapsW.program.rename sbank
/-- `PermListAppendW` in its bank. -/
def appendCode {M : ℕ} : Code .standard (29 + M) := PermListAppendW.program.rename pbank
/-- `PruneNodeW` in its bank. -/
def nodeCode (C : MembershipCode O) : Code .standard (29 + bk C) :=
  (PruneNodeW.program C).rename (nbank C)

/-- **`liftRestr O C B`**: the keys of `restrKey B`, the transpositions outside `B`, the list
`C.2 ++ swaps`, then the pruned generators and the coset node with the representative `C.1`. -/
def program (C : MembershipCode O) : Code .standard (29 + bk C) := ram[
  kPb ← pB; kFr ← frontier; ⟪keyCode⟫; kk ← kRes; frontier ← kFr;
  nreg ← *pB;
  sN ← nreg; sPk ← kk; sFr ← frontier; ⟪swapsCode⟫; sw ← sRes; frontier ← sFr;
  one ← #1; two ← #2; t ← pC + two; t ← *t;
  aPa ← t; aPb ← sw; aFr ← frontier; ⟪appendCode⟫; gl ← aRes; frontier ← aFr;
  t ← pC + one; t ← *t;
  qPrep ← t; qPlist ← gl; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪nodeCode C⟫;
  res ← qRes; frontier ← qFr ]

/-- The instruction bound for degree `N` and `s` generators of `C`. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ :=
  KeyW.time N + SwapsW.time N + PermListAppendW.time s (N * N) +
    PruneNodeW.time C N (s + N * N) + 40

/-- The cells used above the frontier for degree `N` and `s` generators of `C`. -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ :=
  KeyW.alloc N + SwapsW.alloc N + (1 + s + N * N) + PruneNodeW.alloc C N (s + N * N)

theorem abank_injective {M k : ℕ} (hk : k ≤ 16) : (abank (M := M) hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne {M k : ℕ} (hk : k ≤ 16) (j : Fin k) (i : Fin (29 + M))
    (hi : i.val < 13 ∨ 29 ≤ i.val) : abank hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [abank] at h₁
  omega

theorem nbank_injective (C : MembershipCode O) : (nbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [nbank] at this
  exact Fin.ext (by omega)

theorem nbank_ne (C : MembershipCode O) (j : Fin (9 + PruneNodeW.bk C)) (i : Fin (29 + bk C))
    (hi : i.val < 29) : nbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [nbank] at this
  omega

/-- The input roles of `PruneNodeW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPrep (C := C)) ≠ qPlist ∧ (qPrep (C := C)) ≠ qBeta ∧ (qPrep (C := C)) ≠ qHalf ∧
      (qPrep (C := C)) ≠ qFr ∧ (qPlist (C := C)) ≠ qBeta ∧ (qPlist (C := C)) ≠ qHalf ∧
      (qPlist (C := C)) ≠ qFr ∧ (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧
      (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [nbank] at h

set_option maxHeartbeats 1000000 in
/-- **The lifted restriction on the word RAM** (refines `liftRestr`). With a labeling coset `C` at
`pC` (`LCosetAt`, degree `N`, `s` generators) and a set of vertices `B` at `pB` (`VSetAt`) below
the frontier `f`, `radix w` in `beta`, `w / 2` in `half`, and `f + alloc C N s` fitting a word,
the program writes the coset node of `liftRestr O C B` (`LCosetAt`) at the address in `res` (at
least `f`), within `time C N s` instructions. The frontier ends in `[f, f + alloc C N s]`; memory
below `f` and the input registers are unchanged. -/
theorem exec (CM : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (29 + bk CM)) {N f : ℕ}
    {C : LCoset N} {B : Finset (Fin N)} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hC : LCosetAt w x.mem (x.regs pC) C f) (hB : VSetAt w x.mem (x.regs pB) B f)
    (hfit : Fits w (f + alloc CM N C.2.length)) :
    ∃ y, ExecWithin w (program CM) x y (time CM N C.2.length) ∧ f ≤ y.regs res ∧
      LCosetAt w y.mem (y.regs res) (liftRestr O C B) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc CM N C.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pC = x.regs pC ∧ y.regs pB = x.regs pB ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Pc, hPc⟩ : ∃ p, x.regs pC = p := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ p, x.regs pB = p := ⟨_, rfl⟩
  rw [hPc] at hC
  rw [hPb] at hB
  obtain ⟨hCf, -, hρ, hS⟩ := hC
  have hBf := hB.1
  have hBN := hB.2.1
  have hal : alloc CM N C.2.length = KeyW.alloc N + SwapsW.alloc N +
      (1 + C.2.length + N * N) + PruneNodeW.alloc CM N (C.2.length + N * N) := rfl
  have hKA : KeyW.alloc N = N := rfl
  have hlen : (swapsBy (restrKey B)).length ≤ N * N := length_swapsBy_le _
  have hlen' : (C.2 ++ swapsBy (restrKey B)).length ≤ C.2.length + N * N := by
    rw [List.length_append]; omega
  have hPA := PruneNodeW.alloc_mono CM (le_refl N) hlen'
  have hPT := PruneNodeW.time_mono CM (le_refl N) hlen'
  have hAT : PermListAppendW.time C.2.length (swapsBy (restrKey B)).length ≤
      PermListAppendW.time C.2.length (N * N) := by
    unfold PermListAppendW.time; omega
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := qroles CM
  unfold program
  wram_exec [hPb, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (KeyW.exec (z₁.comap kbank) (N := N) (B := B) (f := f)
      (by show z₁.regs kFr = f; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs kPb) B f; rw [em₁]; subst hz₁; wram_simp; exact hB)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₁ ⟨⟨hres₁, hkeys₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (29 + bk CM), i.val < 13 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => abank_ne _ j i (Or.inl hi)
  have u₁pB : u₁.regs pB = Pb := by rw [k₁ pB (by simp)]; subst hz₁; wram_simp [hPb]
  have u₁pC : u₁.regs pC = Pc := by rw [k₁ pC (by simp)]; subst hz₁; wram_simp [hPc]
  have u₁beta : u₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs half = w / 2 := by rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁Pb : u₁.mem Pb = N := by rw [u₁low Pb (by omega), hBN]
  wram_exec [hres₁, hfr₁, u₁pB, u₁Pb]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (SwapsW.exec (z₂.comap sbank) (N := N) (f := f + KeyW.alloc N) (PK := f)
      (restrKey B)
      (by show z₂.regs sFr = f + KeyW.alloc N; subst hz₂; wram_simp)
      (by show z₂.regs sN = N; subst hz₂; wram_simp)
      (by show z₂.regs sPk = f; subst hz₂; wram_simp)
      (by rw [hKA])
      (by show ∀ a b : Fin N, z₂.mem (f + a) = z₂.mem (f + b) ↔ _
          rw [em₂]; exact restrKey_words hkeys₁)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₂ ⟨⟨hres₂, hsw₂, hlo₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ i : Fin (29 + bk CM), i.val < 13 → u₂.regs i = z₂.regs i :=
    fun i hi => hframe₂ i fun j => abank_ne _ j i (Or.inl hi)
  have u₂pC : u₂.regs pC = Pc := by rw [k₂ pC (by simp)]; subst hz₂; wram_simp [u₁pC]
  have u₂pB : u₂.regs pB = Pb := by rw [k₂ pB (by simp)]; subst hz₂; wram_simp [u₁pB]
  have u₂beta : u₂.regs beta = radix w := by
    rw [k₂ beta (by simp)]; subst hz₂; wram_simp [u₁beta]
  have u₂half : u₂.regs half = w / 2 := by
    rw [k₂ half (by simp)]; subst hz₂; wram_simp [u₁half]
  obtain ⟨F₂, hF₂⟩ : ∃ F, u₂.regs sFr = F := ⟨_, rfl⟩
  rw [hF₂] at hsw₂ hlo₂ hhi₂
  have u₂low : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [hmem₂ c (by rw [hKA]; omega), em₂, u₁low c hc]
  have hgen : u₂.mem (Pc + 2) = u₂.mem (Pc + 2) := rfl
  have fPc : Fits w (Pc + 2) := hfit.of_le (by omega)
  have fPc1 : Fits w (Pc + 1) := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hSf : PermListAt w u₂.mem (x.mem (Pc + 2)) C.2 f := hS.mono_mem u₂low
  have hρf : PermAt w u₂.mem (x.mem (Pc + 1)) C.1 f := hρ.mono_mem u₂low
  have hr2 : u₂.mem (Pc + 2) = x.mem (Pc + 2) := u₂low _ (by omega)
  have hr1 : u₂.mem (Pc + 1) = x.mem (Pc + 1) := u₂low _ (by omega)
  wram_exec [hres₂, hF₂, u₂pC, hr2]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (PermListAppendW.exec (z₃.comap pbank) (N := N) (f := F₂) (l₁ := C.2)
      (l₂ := swapsBy (restrKey B))
      (by show z₃.regs aFr = F₂; subst hz₃; wram_simp)
      (by show PermListAt w z₃.mem (z₃.regs aPa) C.2 F₂
          rw [em₃]; subst hz₃; wram_simp; exact hSf.mono (by omega))
      (by show PermListAt w z₃.mem (z₃.regs aPb) _ F₂
          rw [em₃]; subst hz₃; wram_simp; exact hsw₂)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₃ ⟨⟨hres₃, hgl₃, hfr₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ i : Fin (29 + bk CM), i.val < 13 → u₃.regs i = z₃.regs i :=
    fun i hi => hframe₃ i fun j => abank_ne _ j i (Or.inl hi)
  have u₃pC : u₃.regs pC = Pc := by rw [k₃ pC (by simp)]; subst hz₃; wram_simp [u₂pC]
  have u₃pB : u₃.regs pB = Pb := by rw [k₃ pB (by simp)]; subst hz₃; wram_simp [u₂pB]
  have u₃beta : u₃.regs beta = radix w := by
    rw [k₃ beta (by simp)]; subst hz₃; wram_simp [u₂beta]
  have u₃half : u₃.regs half = w / 2 := by
    rw [k₃ half (by simp)]; subst hz₃; wram_simp [u₂half]
  have u₃one : u₃.regs one = 1 := by rw [k₃ one (by simp)]; subst hz₃; wram_simp
  have u₃low : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [hmem₃ c (by omega), em₃, u₂low c hc]
  have hr1' : u₃.mem (Pc + 1) = x.mem (Pc + 1) := u₃low _ (by omega)
  wram_exec [hres₃, hfr₃, u₃pC, u₃one, hr1']
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₃.mem := by subst hz₄; rfl
  wram_call (PruneNodeW.exec CM hw (z₄.comap (nbank CM)) (N := N)
      (f := F₂ + 1 + C.2.length + (swapsBy (restrKey B)).length) (ρ := C.1)
      (L := C.2 ++ swapsBy (restrKey B))
      (by show z₄.regs qFr = _; subst hz₄; wram_simp)
      (by show z₄.regs qBeta = radix w; subst hz₄; wram_simp [u₃beta])
      (by show z₄.regs qHalf = w / 2; subst hz₄; wram_simp [u₃half])
      (by show PermAt w z₄.mem (z₄.regs qPrep) C.1 _
          rw [em₄]; subst hz₄; wram_simp
          exact (hρ.mono_mem u₃low).mono (by omega))
      (by show PermListAt w z₄.mem (z₄.regs qPlist) _ _
          rw [em₄]; subst hz₄; wram_simp; rw [← hfr₃]; exact hgl₃)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (nbank_injective CM) with u₄ ⟨⟨hres₄, hnode₄, hfr₄, hmem₄, -, -, -, -⟩, hframe₄⟩
  have k₄ : ∀ i : Fin (29 + bk CM), i.val < 29 → u₄.regs i = z₄.regs i :=
    fun i hi => hframe₄ i fun j => nbank_ne CM j i hi
  have u₄pC : u₄.regs pC = Pc := by rw [k₄ pC (by simp)]; subst hz₄; wram_simp [u₃pC]
  have u₄pB : u₄.regs pB = Pb := by rw [k₄ pB (by simp)]; subst hz₄; wram_simp [u₃pB]
  have u₄beta : u₄.regs beta = radix w := by
    rw [k₄ beta (by simp)]; subst hz₄; wram_simp [u₃beta]
  have u₄half : u₄.regs half = w / 2 := by
    rw [k₄ half (by simp)]; subst hz₄; wram_simp [u₃half]
  have hPA' : 5 + 2 * (C.2 ++ swapsBy (restrKey B)).length ≤
      PruneNodeW.alloc CM N (C.2 ++ swapsBy (restrKey B)).length := by
    unfold PruneNodeW.alloc PruneW.alloc; omega
  have hlenapp : (C.2 ++ swapsBy (restrKey B)).length =
      C.2.length + (swapsBy (restrKey B)).length := List.length_append
  wram_exec [hres₄, hfr₄]
  refine ⟨by unfold time; omega, by wram_simp; omega, ?_, by wram_simp; omega,
    by wram_simp; rw [hal]; omega, fun c hc => ?_, by wram_simp [u₄pC]; exact hPc.symm,
    by wram_simp [u₄pB]; exact hPb.symm, by wram_simp [u₄beta], by wram_simp [u₄half]⟩
  · wram_simp
    rw [← hfr₄, ← hres₄]
    exact hnode₄
  · wram_simp
    rw [hmem₄ c (by omega), em₄, u₃low c hc]

/-- `LiftRestrW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename (CM : MembershipCode O) {r' w : ℕ} (g : Fin (29 + bk CM) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {C : LCoset N}
    {B : Finset (Fin N)} (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hC : LCosetAt w x.mem (x.regs (g pC)) C f)
    (hB : VSetAt w x.mem (x.regs (g pB)) B f) (hfit : Fits w (f + alloc CM N C.2.length)) :
    ∃ y, ExecWithin w ((program CM).rename g) x y (time CM N C.2.length) ∧ f ≤ y.regs (g res) ∧
      LCosetAt w y.mem (y.regs (g res)) (liftRestr O C B) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc CM N C.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pC) = x.regs (g pC) ∧
      y.regs (g pB) = x.regs (g pB) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CM hw (x.comap g) hf hbeta hhalf hC hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- `time` is monotone. -/
theorem time_mono (CM : MembershipCode O) {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    time CM N s ≤ time CM N' s' := by
  unfold time
  have := KeyW.time_mono hN
  have := SwapsW.time_mono hN
  have := PruneNodeW.time_mono CM hN (Nat.add_le_add hs (Nat.mul_le_mul hN hN))
  have : PermListAppendW.time s (N * N) ≤ PermListAppendW.time s' (N' * N') := by
    unfold PermListAppendW.time
    have := Nat.mul_le_mul hN hN
    omega
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono (CM : MembershipCode O) {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    alloc CM N s ≤ alloc CM N' s' := by
  unfold alloc
  have : KeyW.alloc N ≤ KeyW.alloc N' := hN
  have := SwapsW.alloc_mono hN
  have := PruneNodeW.alloc_mono CM hN (Nat.add_le_add hs (Nat.mul_le_mul hN hN))
  have := Nat.mul_le_mul hN hN
  omega

end LiftRestrW

end ShortestVectorLIP.WordRAM.SW19W
