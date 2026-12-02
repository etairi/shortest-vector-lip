import ShortestVectorLIP.WordRAM.SW19.Layout
import ShortestVectorLIP.Algorithm.SW19.ToolkitCost
import ShortestVectorLIP.WordRAM.Groups.PairStabilizer
import ShortestVectorLIP.WordRAM.Groups.CanonTransporter2
import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW6
import ShortestVectorLIP.WordRAM.Linear.HalvingTools2

/-!
# [SW19] on the word RAM: shared tools of the coset toolkit (M9, W1)

The coset toolkit of `Algorithm/SW19/Toolkit.lean` (stage F1) is refined on the word RAM in the
files `WordRAM/SW19/Tool*.lean`. This file collects what they share. It proves no numbered
statement of [SW19] or of the paper.

* Bridges between the layouts of `WordRAM/SW19/Layout.lean` and those of the reused routines:
  `vsetAt_iff_finsetAt` (`VSetAt` is `FinsetAt` of `WordRAM/Linear/HalvingTools2.lean`),
  `map_toEmbedding_eq_image` (`Finset.map` along a permutation is `Finset.image`), and
  `sumPerm_eq_sumPerm` (the homomorphism `PermGroup.sumPerm` of the doubling is the
  `Algorithm.sumPerm` computed by `SumPermW`).
* `PruneNodeW` (`9 + (C.r + 16)` registers; `PruneW` in the bank `9 + j`): from a representative
  `ρ` (`PermAt`) and a list `L` (`PermListAt`), the labeling coset `(ρ, PermGroup.prune O L)`
  (`LCosetAt`): `PruneW` with the membership code `C`, then the coset node (three cells). Every
  output coset of the toolkit whose generators are pruned (`merge`, `liftLabel`, `liftRestr`,
  `double`) is written this way. `time C N m = PruneW.time C N m + 16`,
  `alloc C N m = PruneW.alloc C N m + 3` for `m = |L|`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

/-! ### Bridges -/

section Bridges

variable {w : ℕ} {m : ℕ → ℕ} {N : ℕ}

/-- `VSetAt` is the layout `FinsetAt` of `WordRAM/Linear/HalvingTools2.lean` (same cells). -/
theorem vsetAt_iff_finsetAt {p f : ℕ} {A : Finset (Fin N)} :
    VSetAt w m p A f ↔ HalvingToolsW.FinsetAt m p A f :=
  Iff.rfl

/-- The image of a set of vertices along a permutation, as `Finset.map` and as `Finset.image`. -/
theorem map_toEmbedding_eq_image (σ : Equiv.Perm (Fin N)) (A : Finset (Fin N)) :
    A.map σ.toEmbedding = A.image σ := by
  rw [Finset.map_eq_image]
  rfl

/-- The homomorphism `PermGroup.sumPerm` of the doubled ground set is `Algorithm.sumPerm`. -/
theorem sumPerm_eq_sumPerm {N₁ N₂ : ℕ} (σ : Equiv.Perm (Fin N₁)) (τ : Equiv.Perm (Fin N₂)) :
    PermGroup.sumPerm N₁ N₂ (σ, τ) = Algorithm.sumPerm σ τ := by
  ext x
  refine Fin.addCases (fun a => ?_) (fun b => ?_) x
  · rw [PermGroup.sumPerm_castAdd, Algorithm.sumPerm_castAdd]
  · rw [PermGroup.sumPerm_natAdd, Algorithm.sumPerm_natAdd]

end Bridges

/-! ### `PruneNodeW`: pruned generators and the coset node -/

namespace PruneNodeW

open Algorithm.PermGroup

variable {O : MembershipOracle}

/-- The size of the bank of `PruneW`. -/
abbrev bk (C : MembershipCode O) : ℕ := C.r + 16

/-- Input: the address of the representative `ρ` (`PermAt`; preserved). -/
abbrev prep {M : ℕ} : Fin (9 + M) := ⟨0, by omega⟩
/-- Input: the address of the list `L` (`PermListAt`; preserved). -/
abbrev plist {M : ℕ} : Fin (9 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (9 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (9 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (9 + M) := ⟨4, by omega⟩
/-- Output: the address of the coset node. -/
abbrev res {M : ℕ} : Fin (9 + M) := ⟨5, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (9 + M) := ⟨6, by omega⟩
/-- The address of the pruned list. -/
abbrev t {M : ℕ} : Fin (9 + M) := ⟨7, by omega⟩
/-- Address scratch. -/
abbrev u {M : ℕ} : Fin (9 + M) := ⟨8, by omega⟩

/-- The bank of `PruneW`: register `j` is register `9 + j`. -/
def pbank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (9 + bk C) :=
  ⟨9 + j.val, by have := j.2; unfold bk; omega⟩

section Roles

variable {C : MembershipCode O}

/-- Bank register `PruneW.pl`. -/
abbrev qPl : Fin (9 + bk C) := pbank C (PruneW.pl (C := C))
/-- Bank register `PruneW.beta`. -/
abbrev qBeta : Fin (9 + bk C) := pbank C (PruneW.beta (C := C))
/-- Bank register `PruneW.half`. -/
abbrev qHalf : Fin (9 + bk C) := pbank C (PruneW.half (C := C))
/-- Bank register `PruneW.frontier`. -/
abbrev qFr : Fin (9 + bk C) := pbank C (PruneW.frontier (C := C))
/-- Bank register `PruneW.res`. -/
abbrev qRes : Fin (9 + bk C) := pbank C (PruneW.res (C := C))

end Roles

/-- `PruneW` in its bank. -/
def pruneCode (C : MembershipCode O) : Code .standard (9 + bk C) :=
  (PruneW.program C).rename (pbank C)

/-- **Pruned generators and the coset node**: prune `L` (`PruneW`), then write the node
`[1, →ρ, →prune O L]` at the frontier. -/
def program (C : MembershipCode O) : Code .standard (9 + bk C) := ram[
  qPl ← plist; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪pruneCode C⟫;
  t ← qRes; frontier ← qFr;
  one ← #1; res ← frontier; *res ← one; u ← res + one; *u ← prep; u ← u + one; *u ← t;
  u ← u + one; frontier ← u ]

/-- The instruction bound for degree `N` and `m` list entries. -/
def time (C : MembershipCode O) (N m : ℕ) : ℕ := PruneW.time C N m + 16

/-- The cells used above the frontier for degree `N` and `m` list entries. -/
def alloc (C : MembershipCode O) (N m : ℕ) : ℕ := PruneW.alloc C N m + 3

theorem pbank_injective (C : MembershipCode O) : (pbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [pbank] at this
  exact Fin.ext (by omega)

theorem pbank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (9 + bk C))
    (hi : i.val < 9) : pbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [pbank] at this
  omega

/-- The input roles of `PruneW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPl (C := C)) ≠ qBeta ∧ (qPl (C := C)) ≠ qHalf ∧ (qPl (C := C)) ≠ qFr ∧
      (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧ (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [pbank] at h

/-- `PruneW.time` is monotone in the number of entries. -/
theorem pruneTime_mono (C : MembershipCode O) {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') :
    PruneW.time C N m ≤ PruneW.time C N' m' := by
  unfold PruneW.time PruneW.bodyTime
  have h1 := membership_citedPolyBound_le C.c (show N + m ≤ N' + m' by omega)
  gcongr

/-- `PruneW.alloc` is monotone in the number of entries. -/
theorem pruneAlloc_mono (C : MembershipCode O) {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') :
    PruneW.alloc C N m ≤ PruneW.alloc C N' m' := by
  unfold PruneW.alloc
  have h1 := membership_citedPolyBound_le C.c (show N + m ≤ N' + m' by omega)
  omega

/-- `time` is monotone. -/
theorem time_mono (C : MembershipCode O) {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') :
    time C N m ≤ time C N' m' := by
  unfold time
  have := pruneTime_mono C hN hm
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono (C : MembershipCode O) {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') :
    alloc C N m ≤ alloc C N' m' := by
  unfold alloc
  have := pruneAlloc_mono C hN hm
  omega

set_option maxHeartbeats 400000 in
/-- **Pruned generators and the coset node on the word RAM.** With a representative `ρ` at
`prep` (`PermAt`) and a list `L` at `plist` (`PermListAt`) of permutations of `Fin N` below the
frontier `f`, `radix w` in `beta`, `w / 2` in `half`, and `f + alloc C N |L|` fitting a word, the
program writes `prune O L` at `f` (`PruneW`, one call of the membership code `C` per entry) and the
coset node of `(ρ, prune O L)` (`LCosetAt`) at `f + 2 + 2 |L|`, its address in `res`, within
`time C N |L|` instructions. The frontier ends at `f + 5 + 2 |L|`; memory below `f` and the input
registers are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (9 + bk C)) {N f : ℕ}
    {ρ : Equiv.Perm (Fin N)} {L : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hρ : PermAt w x.mem (x.regs prep) ρ f) (hL : PermListAt w x.mem (x.regs plist) L f)
    (hfit : Fits w (f + alloc C N L.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N L.length) ∧
      y.regs res = f + 2 + 2 * L.length ∧
      LCosetAt w y.mem (y.regs res) (ρ, prune O L) (y.regs frontier) ∧
      y.regs frontier = f + 5 + 2 * L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs prep = x.regs prep ∧ y.regs plist = x.regs plist ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨P0, hP0⟩ : ∃ p, x.regs plist = p := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ p, x.regs prep = p := ⟨_, rfl⟩
  rw [hP0] at hL
  rw [hR0] at hρ
  have hal : alloc C N L.length = PruneW.alloc C N L.length + 3 := rfl
  have hpal : PruneW.alloc C N L.length = 2 + 2 * L.length + citedPolyBound C.c (N + L.length) :=
    rfl
  have hfitP : Fits w (f + PruneW.alloc C N L.length) := hfit.of_le (by omega)
  have hρf := hρ.1
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := qroles C
  unfold program
  wram_exec [hP0, hbeta, hhalf, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (PruneW.exec C hw (z₁.comap (pbank C)) (N := N) (ps := L) (f := f)
      (by show z₁.regs qFr = f; subst hz₁; wram_simp)
      (by show z₁.regs qBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs qHalf = w / 2; subst hz₁; wram_simp)
      (by show PermListAt w z₁.mem (z₁.regs qPl) L f; rw [em₁]; subst hz₁; wram_simp; exact hL)
      hfitP)
    renamed (pbank_injective C) with u₁ ⟨⟨hres₁, hout₁, -, -, hfr₁, hmem₁, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (9 + bk C), i.val < 9 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => pbank_ne C j i hi
  have u₁prep : u₁.regs prep = R0 := by rw [k₁ prep (by simp)]; subst hz₁; wram_simp [hR0]
  have u₁plist : u₁.regs plist = P0 := by rw [k₁ plist (by simp)]; subst hz₁; wram_simp [hP0]
  have u₁beta : u₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs half = w / 2 := by rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
  have f1 : Fits w ((f + 2 + 2 * L.length) + 1) := hfit.of_le (by omega)
  have f2 : Fits w ((f + 2 + 2 * L.length) + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w ((f + 2 + 2 * L.length) + 1 + 1 + 1) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hout₁' : PermListAt w u₁.mem f (prune O L) (f + 2 + 2 * L.length) := by rw [← hfr₁]; exact hout₁
  have hlow : ∀ a < f, u₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hres₁, hfr₁, u₁prep]
  refine ⟨by unfold time; omega, by wram_simp, ?_, by wram_simp; omega, fun a ha => ?_, ?_, ?_,
    ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · wram_simp
      omega
    · wram_simp
    · wram_simp
      refine (hρ.mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hlow a ha
    · wram_simp
      refine (hout₁'.mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  · wram_simp
    exact hlow a ha
  · wram_simp [u₁prep]
    exact hR0.symm
  · wram_simp [u₁plist]
    exact hP0.symm
  · wram_simp [u₁beta]
  · wram_simp [u₁half]

/-- `PruneNodeW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (g : Fin (9 + bk C) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {ρ : Equiv.Perm (Fin N)}
    {L : List (Equiv.Perm (Fin N))} (hf : x.regs (g frontier) = f)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hρ : PermAt w x.mem (x.regs (g prep)) ρ f) (hL : PermListAt w x.mem (x.regs (g plist)) L f)
    (hfit : Fits w (f + alloc C N L.length)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C N L.length) ∧
      y.regs (g res) = f + 2 + 2 * L.length ∧
      LCosetAt w y.mem (y.regs (g res)) (ρ, prune O L) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 5 + 2 * L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g prep) = x.regs (g prep) ∧ y.regs (g plist) = x.regs (g plist) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hbeta hhalf hρ hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end PruneNodeW

end ShortestVectorLIP.WordRAM.SW19W
