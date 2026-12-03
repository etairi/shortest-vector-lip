import ShortestVectorLIP.WordRAM.KL90.LastDerivedW
import ShortestVectorLIP.WordRAM.KL90.KernelsW
import ShortestVectorLIP.WordRAM.Groups.SocleFactors
import ShortestVectorLIP.Algorithm.KL90.RepOracle

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the guard and the coset trick

Word-RAM (Level W) refinements of the first two steps of `simpleQuotRun O gG gK`
(`Algorithm/KL90/RepOracle.lean`): the guard `repGuard O gG gK` and the subgroup `ctSub O gG gK`
of Luks's coset trick (`Algorithm/KL90/RepCoset.lean`; E. M. Luks, *Computing the composition
factors of a permutation group in polynomial time*, Combinatorica 7 (1987), 87–99, §6). The
membership oracle is a `MembershipCode O`; every program computes its Level-F value exactly (same
lists, same order, same oracle calls). No result of the paper is proved here.

## Level F

* `repGuard_eq_subB`: `repGuard O gG gK = (subB O gK gG && subB O (tableF 0 gG gK) gK) &&
  !subB O gG gK` (the normalization test is one inclusion test on the table of conjugates);
* `ctGens_eq_perms`: `ctGens O gG gK j = (pstabChain O gG (firstPts N (j + 1))).perms ++ gK`;
  `map_val_firstPts`: the points `0, …, j` as words;
* `rep_find?_range_succ`: one more index of a search over `List.range`.

## Programs

* `RepGuardW C` (`16 + bk C` registers, the bank `16, …` shared by `SubBW` and `TableW`): the
  three inclusion tests `subB O gK gG`, `subB O (tableF 0 gG gK) gK` (the table at the frontier,
  as scratch) and `subB O gG gK`; **`flag = if repGuard O gG gK then 1 else 0`**. The frontier is
  not moved.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90

/-! ### Level F -/

section RepLevelF

variable (O : MembershipOracle) {N : ℕ}

/-- **The guard as three inclusion tests**: the normalization test is `subB` of the table of
conjugates (`tableF 0`, generator of `G` major). -/
theorem repGuard_eq_subB (gG gK : List (Equiv.Perm (Fin N))) :
    repGuard O gG gK = ((subB O gK gG && subB O (tableF 0 gG gK) gK) && !subB O gG gK) := by
  unfold repGuard tableF
  congr 2
  unfold subB
  simp only [List.all_flatMap, List.all_map, Function.comp_def, ite_true]

/-- The generators of the coset trick through the stabilizer chain. -/
theorem ctGens_eq_perms (gG gK : List (Equiv.Perm (Fin N))) (j : ℕ) :
    ctGens O gG gK j = (PermGroup.pstabChain O gG (firstPts N (j + 1))).perms ++ gK := by
  rw [ctGens, PermGroup.map_fst_pstab]

/-- The first `j` points as words: `0, …, j - 1` (for `j ≤ N`). -/
theorem map_val_firstPts {j : ℕ} (hj : j ≤ N) : (firstPts N j).map Fin.val = List.range j := by
  have h1 : (firstPts N j).map Fin.val = (List.range N).filter (fun v => decide (v < j)) := by
    rw [firstPts, ← List.map_coe_finRange_eq_range, List.filter_map]
    rfl
  rw [h1]
  clear h1
  induction N with
  | zero =>
    have : j = 0 := by omega
    subst this
    rfl
  | succ N ih =>
    rcases Nat.lt_or_ge N j with h | h
    · have : j = N + 1 := by omega
      subst this
      rw [List.filter_eq_self.2]
      intro v hv
      simp only [List.mem_range] at hv
      simp only [decide_eq_true_eq]
      omega
    · rw [List.range_succ, List.filter_append, ih h]
      simp [Nat.not_lt.2 h]

variable {O}

/-- One more index of a search over `List.range`. -/
theorem rep_find?_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).find? p = ((List.range k).find? p).or (if p k then some k else none) := by
  rw [List.range_succ, List.find?_append, List.find?_singleton]

end RepLevelF

/-! ### `RepGuardW`: the guard -/

namespace RepGuardW

variable {O : MembershipOracle}

/-- The size of the shared bank (`SubBW` and `TableW`). -/
abbrev bk (C : MembershipCode O) : ℕ := max (C.r + 16) 32

theorem le_bk_s (C : MembershipCode O) : C.r + 16 ≤ bk C := le_max_left _ _
theorem le_bk_t (C : MembershipCode O) : 32 ≤ bk C := le_max_right _ _

/-- The bank of `SubBW`: register `j` is register `16 + j`. -/
def sbank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; have := le_bk_s C; omega⟩

/-- The bank of `TableW`: register `j` is register `16 + j`. -/
def tbank (C : MembershipCode O) (j : Fin 32) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; have := le_bk_t C; omega⟩

theorem sbank_injective (C : MembershipCode O) : (sbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sbank] at this; exact Fin.ext (by omega)

theorem tbank_injective (C : MembershipCode O) : (tbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [tbank] at this; exact Fin.ext (by omega)

theorem sbank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (16 + bk C))
    (hi : i.val < 16) : sbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sbank] at this; omega

theorem tbank_ne (C : MembershipCode O) (j : Fin 32) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    tbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [tbank] at this; omega

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `gG` (`PermListAt`; preserved). -/
abbrev pG : Fin (16 + bk C) := ⟨0, by omega⟩
/-- Input: the generators `gK` (`PermListAt`; preserved). -/
abbrev pK : Fin (16 + bk C) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + bk C) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + bk C) := ⟨3, by omega⟩
/-- The frontier (preserved; the table and the oracle's scratch lie above it). -/
abbrev frontier : Fin (16 + bk C) := ⟨4, by omega⟩
/-- Output: `1` iff the guard holds. -/
abbrev flag : Fin (16 + bk C) := ⟨5, by omega⟩
/-- The flag `subB O gK gG`. -/
abbrev f1 : Fin (16 + bk C) := ⟨6, by omega⟩
/-- The flag `subB O (tableF 0 gG gK) gK`. -/
abbrev f2 : Fin (16 + bk C) := ⟨7, by omega⟩
/-- The address of the table. -/
abbrev pT : Fin (16 + bk C) := ⟨8, by omega⟩
/-- The end of the table, then the flag `subB O gG gK`. -/
abbrev t : Fin (16 + bk C) := ⟨9, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + bk C) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + bk C) := ⟨11, by omega⟩
/-- The flag `subB O gG gK`. -/
abbrev f3 : Fin (16 + bk C) := ⟨12, by omega⟩

/-- Bank register `TableW.pX`. -/
abbrev tX : Fin (16 + bk C) := ⟨16, by have := le_bk_t C; omega⟩
/-- Bank register `TableW.pL`. -/
abbrev tL : Fin (16 + bk C) := ⟨17, by have := le_bk_t C; omega⟩
/-- Bank register `TableW.frontier`. -/
abbrev tFr : Fin (16 + bk C) := ⟨18, by have := le_bk_t C; omega⟩
/-- Bank register `TableW.res`. -/
abbrev tRes : Fin (16 + bk C) := ⟨19, by have := le_bk_t C; omega⟩
/-- Bank register `TableW.md`. -/
abbrev tMd : Fin (16 + bk C) := ⟨26, by have := le_bk_t C; omega⟩
/-- Bank register `SubBW.pS`. -/
abbrev sS : Fin (16 + bk C) := ⟨16 + C.r, by have := le_bk_s C; omega⟩
/-- Bank register `SubBW.pT`. -/
abbrev sT : Fin (16 + bk C) := ⟨16 + (C.r + 1), by have := le_bk_s C; omega⟩
/-- Bank register `SubBW.beta`. -/
abbrev sBeta : Fin (16 + bk C) := ⟨16 + (C.r + 2), by have := le_bk_s C; omega⟩
/-- Bank register `SubBW.half`. -/
abbrev sHalf : Fin (16 + bk C) := ⟨16 + (C.r + 3), by have := le_bk_s C; omega⟩
/-- Bank register `SubBW.frontier`. -/
abbrev sFr : Fin (16 + bk C) := ⟨16 + (C.r + 4), by have := le_bk_s C; omega⟩
/-- Bank register `SubBW.flag`. -/
abbrev sFlag : Fin (16 + bk C) := ⟨16 + (C.r + 5), by have := le_bk_s C; omega⟩

end Regs

/-- `SubBW` in its bank. -/
def subCode (C : MembershipCode O) : Code .standard (16 + bk C) := (SubBW.program C).rename (sbank C)

/-- `TableW` in its bank. -/
def tableCode (C : MembershipCode O) : Code .standard (16 + bk C) := TableW.program.rename (tbank C)

/-- **The guard** (`repGuard O gG gK`): `subB O gK gG`, the table of conjugates, its inclusion test,
`subB O gG gK`, and the flag. -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  zero ← #0; one ← #1;
  sS ← pK; sT ← pG; sBeta ← beta; sHalf ← half; sFr ← frontier; ⟪subCode C⟫; f1 ← sFlag;
  tX ← pG; tL ← pK; tFr ← frontier; tMd ← zero; ⟪tableCode C⟫; pT ← tRes; t ← tFr;
  sS ← pT; sT ← pK; sBeta ← beta; sHalf ← half; sFr ← t; ⟪subCode C⟫; f2 ← sFlag;
  sS ← pG; sT ← pK; sBeta ← beta; sHalf ← half; sFr ← frontier; ⟪subCode C⟫; f3 ← sFlag;
  if f1 = zero then [ flag ← zero ] else [
    if f2 = zero then [ flag ← zero ] else [
      if f3 = zero then [ flag ← one ] else [ flag ← zero ] ] ] ]

/-- The instruction bound for degree `N`, `a = |gG|` and `b = |gK|`. -/
def time (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  SubBW.time C N b a + TableW.time N (a * b) + SubBW.time C N (a * b) b + SubBW.time C N a b + 50

/-- The scratch above the frontier: the table and one oracle call. -/
def alloc (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  TableW.alloc N (a * b) + citedPolyBound C.c (N + a + b)

/-- The value of the flag. -/
theorem flag_value (a b c : Bool) :
    (if (if a = true then 1 else 0) = 0 then 0 else
      if (if b = true then 1 else 0) = 0 then 0 else
        if (if c = true then 1 else 0) = 0 then 1 else 0) =
      (if ((a && b) && !c) = true then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> rfl

set_option maxHeartbeats 4000000 in
/-- **The guard on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators
`gG`, `gK` (degree `N`, `PermListAt`) at `pG`, `pK` below the frontier `f`, and
`f + alloc C N |gG| |gK|` fitting a word, the program sets `flag` to `1` if `repGuard O gG gK` and
to `0` otherwise, within `time C N |gG| |gK|` instructions. Memory below `f`, the frontier and the
inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + alloc C N gG.length gK.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N gG.length gK.length) ∧
      y.regs flag = (if repGuard O gG gK = true then 1 else 0) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pG = x.regs pG ∧ y.regs pK = x.regs pK ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 ∧ y.regs frontier = f := by
  have hal : alloc C N gG.length gK.length =
      TableW.alloc N (gG.length * gK.length) + citedPolyBound C.c (N + gG.length + gK.length) := rfl
  have hB1 := citedPolyBound_le_of_le C.c (show N + gG.length ≤ N + gG.length + gK.length by omega)
  have hB2 := citedPolyBound_le_of_le C.c (show N + gK.length ≤ N + gG.length + gK.length by omega)
  have f0 : Fits w 1 := fits_one (by omega)
  unfold program time
  wram_exec [hf]
  -- `subB O gK gG`
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (SubBW.exec C hw (y₁.comap (sbank C)) (N := N) (f := f) (S := gK) (T := gG)
      (by show y₁.regs sFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs sS) gK f; subst hy₁; wram_simp; exact hK)
      (by show PermListAt w y₁.mem (y₁.regs sT) gG f; subst hy₁; wram_simp; exact hG)
      (hfit.of_le (by omega)))
    renamed (sbank_injective C) with y₂ ⟨⟨hfl₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => sbank_ne C k q hq
  have hfl₂' : y₂.regs sFlag = if subB O gK gG = true then 1 else 0 := hfl₂
  have back₁ : ∀ q : Fin (16 + bk C), q.val < 10 → y₂.regs q = x.regs q := by
    intro q hq
    rw [k₂ q (by omega)]
    have s0 : q ≠ sS := Fin.ne_of_val_ne (by show q.val ≠ 16 + C.r; omega)
    have s1 : q ≠ sT := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 1); omega)
    have s2 : q ≠ sBeta := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 2); omega)
    have s3 : q ≠ sHalf := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 3); omega)
    have s4 : q ≠ sFr := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 4); omega)
    have s5 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
    have s6 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    subst hy₁; wram_simp
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp)]; subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂G := back₁ pG (by simp)
  have y₂K := back₁ pK (by simp)
  have y₂fr : y₂.regs frontier = f := by rw [back₁ frontier (by simp), hf]
  wram_exec [hfl₂', y₂G, y₂K, y₂fr, y₂zero]
  -- the table of conjugates
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (TableW.exec (y₃.comap (tbank C)) (n := N) (f := f) (M := 0) (X := gG) (L := gK)
      (by show y₃.regs tFr = f; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs tX) gG f; subst hy₃; wram_simp
          exact hG.mono_mem m₂)
      (by show PermListAt w y₃.mem (y₃.regs tL) gK f; subst hy₃; wram_simp
          exact hK.mono_mem m₂)
      (by show y₃.regs tMd = 0; subst hy₃; wram_simp)
      (hfit.of_le (by omega)))
    renamed (tbank_injective C) with y₄ ⟨⟨hres₄, hT₄, hfr₄, hmem₄, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (16 + bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => tbank_ne C k q hq
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₄.regs tFr = v := ⟨_, rfl⟩
  have hres₄' : y₄.regs tRes = f := hres₄
  have hT₄' : PermListAt w y₄.mem f (tableF 0 gG gK) F₁ := by rw [← hF₁]; exact hT₄
  have hF₁hi : F₁ ≤ f + TableW.alloc N (gG.length * gK.length) := by rw [← hF₁]; exact hfr₄
  have hF₁lo : f ≤ F₁ := by have := hT₄'.1; omega
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [hmem₄ a ha, em₃, m₂ a ha]
  have back₃ : ∀ q : Fin (16 + bk C), q.val < 16 → q ≠ f1 → y₄.regs q = y₂.regs q := by
    intro q hq h1
    rw [k₄ q hq]
    have s0 : q ≠ tX := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have s1 : q ≠ tL := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have s2 : q ≠ tFr := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have s3 : q ≠ tMd := Fin.ne_of_val_ne (by show q.val ≠ 26; omega)
    subst hy₃; wram_simp
  have y₄G : y₄.regs pG = x.regs pG := by rw [back₃ pG (by simp) (by simp), y₂G]
  have y₄K : y₄.regs pK = x.regs pK := by rw [back₃ pK (by simp) (by simp), y₂K]
  have y₄beta : y₄.regs beta = radix w := by
    rw [back₃ beta (by simp) (by simp), back₁ beta (by simp), hbeta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [back₃ half (by simp) (by simp), back₁ half (by simp), hhalf]
  have y₄fr : y₄.regs frontier = f := by rw [back₃ frontier (by simp) (by simp), y₂fr]
  have hTlen : (tableF 0 gG gK).length = gG.length * gK.length := length_tableF 0 gG gK
  wram_exec [hres₄', hF₁, y₄K, y₄beta, y₄half]
  -- `subB O (tableF 0 gG gK) gK`
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (SubBW.exec C hw (y₅.comap (sbank C)) (N := N) (f := F₁) (S := tableF 0 gG gK)
      (T := gK)
      (by show y₅.regs sFr = F₁; subst hy₅; wram_simp)
      (by show y₅.regs sBeta = radix w; subst hy₅; wram_simp)
      (by show y₅.regs sHalf = w / 2; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs sS) _ F₁; subst hy₅; wram_simp; exact hT₄')
      (by show PermListAt w y₅.mem (y₅.regs sT) gK F₁; subst hy₅; wram_simp
          exact (hK.mono_mem m₄).mono hF₁lo)
      (hfit.of_le (by omega)))
    renamed (sbank_injective C) with y₆ ⟨⟨hfl₆, hmem₆, -, -, -, -, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin (16 + bk C), q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => sbank_ne C k q hq
  have hfl₆' : y₆.regs sFlag = if subB O (tableF 0 gG gK) gK = true then 1 else 0 := hfl₆
  have m₆ : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by
    rw [hmem₆ a (by omega), em₅, m₄ a ha]
  have back₅ : ∀ q : Fin (16 + bk C), q.val < 16 → q ≠ pT → q ≠ t → y₆.regs q = y₄.regs q := by
    intro q hq h1 h2
    rw [k₆ q hq]
    have s0 : q ≠ sS := Fin.ne_of_val_ne (by show q.val ≠ 16 + C.r; omega)
    have s1 : q ≠ sT := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 1); omega)
    have s2 : q ≠ sBeta := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 2); omega)
    have s3 : q ≠ sHalf := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 3); omega)
    have s4 : q ≠ sFr := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 4); omega)
    subst hy₅; wram_simp
  have y₆G : y₆.regs pG = x.regs pG := by rw [back₅ pG (by simp) (by simp) (by simp), y₄G]
  have y₆K : y₆.regs pK = x.regs pK := by rw [back₅ pK (by simp) (by simp) (by simp), y₄K]
  have y₆beta : y₆.regs beta = radix w := by rw [back₅ beta (by simp) (by simp) (by simp), y₄beta]
  have y₆half : y₆.regs half = w / 2 := by rw [back₅ half (by simp) (by simp) (by simp), y₄half]
  have y₆fr : y₆.regs frontier = f := by rw [back₅ frontier (by simp) (by simp) (by simp), y₄fr]
  wram_exec [hfl₆', y₆G, y₆K, y₆beta, y₆half, y₆fr]
  -- `subB O gG gK`
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  wram_call (SubBW.exec C hw (y₇.comap (sbank C)) (N := N) (f := f) (S := gG) (T := gK)
      (by show y₇.regs sFr = f; subst hy₇; wram_simp)
      (by show y₇.regs sBeta = radix w; subst hy₇; wram_simp)
      (by show y₇.regs sHalf = w / 2; subst hy₇; wram_simp)
      (by show PermListAt w y₇.mem (y₇.regs sS) gG f; subst hy₇; wram_simp
          exact hG.mono_mem m₆)
      (by show PermListAt w y₇.mem (y₇.regs sT) gK f; subst hy₇; wram_simp
          exact hK.mono_mem m₆)
      (hfit.of_le (by omega)))
    renamed (sbank_injective C) with y₈ ⟨⟨hfl₈, hmem₈, -, -, -, -, -⟩, hout₈⟩
  have k₈ : ∀ q : Fin (16 + bk C), q.val < 16 → y₈.regs q = y₇.regs q :=
    fun q hq => hout₈ q fun k => sbank_ne C k q hq
  have hfl₈' : y₈.regs sFlag = if subB O gG gK = true then 1 else 0 := hfl₈
  have back₇ : ∀ q : Fin (16 + bk C), q.val < 16 → q ≠ f2 → y₈.regs q = y₆.regs q := by
    intro q hq h1
    rw [k₈ q hq]
    have s0 : q ≠ sS := Fin.ne_of_val_ne (by show q.val ≠ 16 + C.r; omega)
    have s1 : q ≠ sT := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 1); omega)
    have s2 : q ≠ sBeta := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 2); omega)
    have s3 : q ≠ sHalf := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 3); omega)
    have s4 : q ≠ sFr := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 4); omega)
    subst hy₇; wram_simp
  have y₈f1 : y₈.regs f1 = if subB O gK gG = true then 1 else 0 := by
    rw [back₇ f1 (by simp) (by simp), back₅ f1 (by simp) (by simp) (by simp)]
    rw [k₄ f1 (by simp)]; subst hy₃; wram_simp [hfl₂']
  have y₈f2 : y₈.regs f2 = if subB O (tableF 0 gG gK) gK = true then 1 else 0 := by
    rw [k₈ f2 (by simp)]; subst hy₇; wram_simp
  have y₈zero : y₈.regs zero = 0 := by
    rw [back₇ zero (by simp) (by simp), back₅ zero (by simp) (by simp) (by simp),
      back₃ zero (by simp) (by simp), y₂zero]
  have y₈one : y₈.regs one = 1 := by
    rw [back₇ one (by simp) (by simp), back₅ one (by simp) (by simp) (by simp),
      back₃ one (by simp) (by simp), y₂one]
  have y₈G : y₈.regs pG = x.regs pG := by rw [back₇ pG (by simp) (by simp), y₆G]
  have y₈K : y₈.regs pK = x.regs pK := by rw [back₇ pK (by simp) (by simp), y₆K]
  have y₈beta : y₈.regs beta = radix w := by rw [back₇ beta (by simp) (by simp), y₆beta]
  have y₈half : y₈.regs half = w / 2 := by rw [back₇ half (by simp) (by simp), y₆half]
  have y₈fr : y₈.regs frontier = f := by rw [back₇ frontier (by simp) (by simp), y₆fr]
  have m₈ : ∀ a < f, y₈.mem a = x.mem a := fun a ha => by rw [hmem₈ a ha, em₇, m₆ a ha]
  have hTm := SubBW.time_mono C (le_refl N) (le_of_eq hTlen) (le_refl gK.length)
  have hrg := repGuard_eq_subB O gG gK
  cases hb1 : subB O gK gG <;> cases hb2 : subB O (tableF 0 gG gK) gK <;>
    cases hb3 : subB O gG gK <;>
    simp only [hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      Bool.and_true, Bool.not_true, Bool.not_false] at hfl₈' y₈f1 y₈f2 hrg <;>
    simp only [hrg, Bool.false_eq_true, ↓reduceIte] <;>
    wram_exec [hfl₈', y₈f1, y₈f2, y₈zero, y₈one] <;>
    exact ⟨by wram_simp, fun a ha => by wram_simp [m₈ a ha], by wram_simp [y₈G],
      by wram_simp [y₈K], by wram_simp [y₈beta], by wram_simp [y₈half], by wram_simp [y₈fr]⟩

/-- **The guard on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hG : PermListAt w x.mem (x.regs (gr pG)) gG f) (hK : PermListAt w x.mem (x.regs (gr pK)) gK f)
    (hfit : Fits w (f + alloc C N gG.length gK.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N gG.length gK.length) ∧
      y.regs (gr flag) = (if repGuard O gG gK = true then 1 else 0) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pG) = x.regs (gr pG) ∧
      y.regs (gr pK) = x.regs (gr pK) ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr half) = w / 2 ∧ y.regs (gr frontier) = f ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hbeta hhalf hG hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- `time` is monotone. -/
theorem time_mono (C : MembershipCode O) (N : ℕ) {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    time C N a b ≤ time C N a' b' := by
  have hab : a * b ≤ a' * b' := Nat.mul_le_mul ha hb
  have h1 := SubBW.time_mono C (le_refl N) hb ha
  have h2 := SubBW.time_mono C (le_refl N) hab hb
  have h3 := SubBW.time_mono C (le_refl N) ha hb
  have h4 : TableW.time N (a * b) ≤ TableW.time N (a' * b') := by
    unfold TableW.time; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hab) _
  unfold time; omega

/-- `alloc` is monotone. -/
theorem alloc_mono (C : MembershipCode O) (N : ℕ) {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    alloc C N a b ≤ alloc C N a' b' := by
  have hab : a * b ≤ a' * b' := Nat.mul_le_mul ha hb
  have h1 := citedPolyBound_le_of_le C.c (show N + a + b ≤ N + a' + b' by omega)
  have h2 : TableW.alloc N (a * b) ≤ TableW.alloc N (a' * b') := by
    unfold TableW.alloc
    have := Nat.mul_le_mul_right (5 * (N + 1)) hab
    omega
  unfold alloc; omega

end RepGuardW

/-! ### `CtSubW`: the subgroup of the coset trick -/

namespace CtSubW

variable {O : MembershipOracle}

/-- The size of the shared bank (`PStabW`; `PermListAppendW` and `SubBW` fit in it). -/
abbrev bk (C : MembershipCode O) : ℕ := 16 + (110 + OrderW.bk C)

/-- The bank of `PStabW`: register `j` is register `16 + j`. -/
def pbank (C : MembershipCode O) (j : Fin (bk C)) : Fin (16 + bk C) := ⟨16 + j.val, by omega⟩

/-- The bank of `PermListAppendW`: register `j` is register `16 + j`. -/
def abank (C : MembershipCode O) (j : Fin 12) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

/-- The bank of `SubBW`: register `j` is register `16 + j`. -/
def sbank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk OrderW.bk; omega⟩

theorem pbank_injective (C : MembershipCode O) : (pbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pbank] at this; exact Fin.ext (by omega)

theorem abank_injective (C : MembershipCode O) : (abank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abank] at this; exact Fin.ext (by omega)

theorem sbank_injective (C : MembershipCode O) : (sbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sbank] at this; exact Fin.ext (by omega)

theorem pbank_ne (C : MembershipCode O) (j : Fin (bk C)) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    pbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [pbank] at this; omega

theorem abank_ne (C : MembershipCode O) (j : Fin 12) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    abank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [abank] at this; omega

theorem sbank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (16 + bk C))
    (hi : i.val < 16) : sbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sbank] at this; omega

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `gG` (`PermListAt`; preserved). -/
abbrev pG : Fin (16 + bk C) := ⟨0, by omega⟩
/-- Input: the generators `gK` (`PermListAt`; preserved). -/
abbrev pK : Fin (16 + bk C) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (16 + bk C) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + bk C) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + bk C) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + bk C) := ⟨5, by omega⟩
/-- Output: the address of `ctSub O gG gK`. -/
abbrev res : Fin (16 + bk C) := ⟨6, by omega⟩
/-- The address of the words `0, …, N - 1`. -/
abbrev pP : Fin (16 + bk C) := ⟨7, by omega⟩
/-- Loop index. -/
abbrev jj : Fin (16 + bk C) := ⟨8, by omega⟩
/-- `1` once the index is found. -/
abbrev fnd : Fin (16 + bk C) := ⟨9, by omega⟩
/-- The address of the current result (`gK` until found). -/
abbrev hp : Fin (16 + bk C) := ⟨10, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + bk C) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + bk C) := ⟨12, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + bk C) := ⟨13, by omega⟩
/-- The number `j + 1` of points. -/
abbrev j1 : Fin (16 + bk C) := ⟨14, by omega⟩
/-- The address of the candidate list. -/
abbrev u : Fin (16 + bk C) := ⟨15, by omega⟩

/-- Bank register `PStabW.pS`, `PermListAppendW.pa`. -/
abbrev b0 : Fin (16 + bk C) := ⟨16, by unfold bk; omega⟩
/-- Bank register `PStabW.nn`, `PermListAppendW.pb`. -/
abbrev b1 : Fin (16 + bk C) := ⟨17, by unfold bk; omega⟩
/-- Bank register `PStabW.beta`, `PermListAppendW.frontier`. -/
abbrev b2 : Fin (16 + bk C) := ⟨18, by unfold bk; omega⟩
/-- Bank register `PStabW.half`, `PermListAppendW.res`. -/
abbrev b3 : Fin (16 + bk C) := ⟨19, by unfold bk; omega⟩
/-- Bank register `PStabW.frontier`. -/
abbrev b4 : Fin (16 + bk C) := ⟨20, by unfold bk; omega⟩
/-- Bank register `PStabW.res`. -/
abbrev b5 : Fin (16 + bk C) := ⟨21, by unfold bk; omega⟩
/-- Bank register `PStabW.pts`. -/
abbrev b6 : Fin (16 + bk C) := ⟨22, by unfold bk; omega⟩
/-- Bank register `PStabW.np`. -/
abbrev b7 : Fin (16 + bk C) := ⟨23, by unfold bk; omega⟩
/-- Bank register `SubBW.pS`. -/
abbrev sS : Fin (16 + bk C) := ⟨16 + C.r, by unfold bk OrderW.bk; omega⟩
/-- Bank register `SubBW.pT`. -/
abbrev sT : Fin (16 + bk C) := ⟨16 + (C.r + 1), by unfold bk OrderW.bk; omega⟩
/-- Bank register `SubBW.beta`. -/
abbrev sBeta : Fin (16 + bk C) := ⟨16 + (C.r + 2), by unfold bk OrderW.bk; omega⟩
/-- Bank register `SubBW.half`. -/
abbrev sHalf : Fin (16 + bk C) := ⟨16 + (C.r + 3), by unfold bk OrderW.bk; omega⟩
/-- Bank register `SubBW.frontier`. -/
abbrev sFr : Fin (16 + bk C) := ⟨16 + (C.r + 4), by unfold bk OrderW.bk; omega⟩
/-- Bank register `SubBW.flag`. -/
abbrev sFlag : Fin (16 + bk C) := ⟨16 + (C.r + 5), by unfold bk OrderW.bk; omega⟩

end Regs

/-- `PStabW` in its bank. -/
def pstabCode (C : MembershipCode O) : Code .standard (16 + bk C) :=
  (PStabW.program C).rename (pbank C)

/-- `PermListAppendW` in its bank. -/
def appendCode (C : MembershipCode O) : Code .standard (16 + bk C) :=
  PermListAppendW.program.rename (abank C)

/-- `SubBW` in its bank. -/
def subCode (C : MembershipCode O) : Code .standard (16 + bk C) := (SubBW.program C).rename (sbank C)

/-- Write the word `jj` at `pP + jj`. -/
def wbody (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  t ← pP + jj; *t ← jj; jj ← jj + one ]

/-- The words `0, …, N - 1`. -/
def wloop (C : MembershipCode O) : Code .standard (16 + bk C) := .loop (.lt jj nn) (wbody C)

/-- One index `j`: unless found, the generators `ctGens O gG gK j` (`PStabW` through the points
`0, …, j`, then `PermListAppendW` with `gK`) and the test `subB O gG _` (`SubBW`); found if it
fails. -/
def body (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  if fnd = zero then [
    j1 ← jj + one;
    b0 ← pG; b1 ← nn; b2 ← beta; b3 ← half; b4 ← frontier; b6 ← pP; b7 ← j1;
    ⟪pstabCode C⟫; t ← b5; frontier ← b4; t ← t + one; t ← *t;
    b0 ← t; b1 ← pK; b2 ← frontier; ⟪appendCode C⟫; u ← b3; frontier ← b2;
    sS ← pG; sT ← u; sBeta ← beta; sHalf ← half; sFr ← frontier; ⟪subCode C⟫; t ← sFlag;
    if t = zero then [ fnd ← one; hp ← u ] else [ t ← t ] ] else [ t ← t ];
  jj ← jj + one ]

/-- All indices `j < N`. -/
def loop (C : MembershipCode O) : Code .standard (16 + bk C) := .loop (.lt jj nn) (body C)

/-- **The subgroup of the coset trick** (`ctSub O gG gK`): the words `0, …, N - 1` at the
frontier, the search for the least `j < N` with `G ⊄ ⟨ctGens O gG gK j⟩`, and its generators
(`gK` if there is none). -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  one ← #1; zero ← #0; pP ← frontier; jj ← #0; ⟪wloop C⟫; frontier ← pP + nn;
  fnd ← #0; hp ← pK; jj ← #0; ⟪loop C⟫; res ← hp ]

/-- The cells of one index, for degree `N`, `a = |gG|`, `b = |gK|`. -/
def iterAlloc (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  PStabW.alloc C N a N + (1 + N * N + b)

/-- The instruction bound of one index. -/
def iterTime (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  PStabW.time C N a N + PermListAppendW.time (N * N) b + SubBW.time C N a (N * N + b) + 40

/-- **The instruction bound** for degree `N`, `a = |gG|`, `b = |gK|`. -/
def time (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  N * (3 + 2) + N * (iterTime C N a b + 2) + 20

/-- **The cells used** (the words, `N` indices and the scratch of one oracle call). -/
def alloc (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  N + N * iterAlloc C N a b + citedPolyBound C.c (N + (N * N + b))

/-- The test of the search. -/
abbrev ctP (O : MembershipOracle) {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) (j : ℕ) : Bool :=
  !subB O gG (ctGens O gG gK j)

/-- The registers kept by the search. -/
structure Keep (C : MembershipCode O) (x : Data (16 + bk C)) (N P : ℕ) (y : Data (16 + bk C)) :
    Prop where
  pG_eq : y.regs pG = x.regs pG
  pK_eq : y.regs pK = x.regs pK
  nn_eq : y.regs nn = N
  beta_eq : y.regs beta = x.regs beta
  half_eq : y.regs half = x.regs half
  pP_eq : y.regs pP = P
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0

/-- The invariant of the search after `k` indices. -/
structure Inv (C : MembershipCode O) (w : ℕ) (x : Data (16 + bk C)) {N : ℕ}
    (gG gK : List (Equiv.Perm (Fin N))) (P F₀ A : ℕ) (M₀ : ℕ → ℕ) (k : ℕ)
    (y : Data (16 + bk C)) : Prop where
  keep : Keep C x N P y
  fr_lo : F₀ ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ F₀ + k * A
  mem_lt : ∀ a < F₀, y.mem a = M₀ a
  found : ∀ j, (List.range k).find? (ctP O gG gK) = some j →
    y.regs fnd = 1 ∧ PermListAt w y.mem (y.regs hp) (ctGens O gG gK j) (y.regs frontier)
  none : (List.range k).find? (ctP O gG gK) = none → y.regs fnd = 0 ∧ y.regs hp = x.regs pK

/-- The kept registers survive a run that changes only the scratch registers. -/
theorem Keep.of_eq {C : MembershipCode O} {x y z : Data (16 + bk C)} {N P : ℕ}
    (h : Keep C x N P y)
    (hz : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 5 → q.val ≠ 6 → q.val ≠ 8 → q.val ≠ 9 →
      q.val ≠ 10 → q.val ≠ 11 → q.val ≠ 14 → q.val ≠ 15 → z.regs q = y.regs q) :
    Keep C x N P z :=
  ⟨(hz pG (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.pG_eq,
    (hz pK (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.pK_eq,
    (hz nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.nn_eq,
    (hz beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.beta_eq,
    (hz half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.half_eq,
    (hz pP (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.pP_eq,
    (hz one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.one_eq,
    (hz zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans h.zero_eq⟩

/-- The words `0, …, j - 1` are a prefix of the words `0, …, N - 1`. -/
theorem wordsAt_range_prefix {m : ℕ → ℕ} {P N F j : ℕ} (h : WordsAt m P (List.range N) F)
    (hj : j ≤ N) : WordsAt m P (List.range j) F := by
  obtain ⟨h1, h2⟩ := h
  rw [List.length_range] at h1 h2
  refine ⟨by rw [List.length_range]; omega, fun a ha => ?_⟩
  rw [List.length_range] at ha
  rw [h2 a (by omega), List.getD_eq_getElem _ _ (by rw [List.length_range]; omega),
    List.getD_eq_getElem _ _ (by rw [List.length_range]; omega), List.getElem_range,
    List.getElem_range]

/-- The number of points `0, …, j - 1`. -/
theorem length_firstPts {N j : ℕ} (hj : j ≤ N) : (firstPts N j).length = j := by
  rw [← List.length_map Fin.val, map_val_firstPts hj, List.length_range]

set_option maxHeartbeats 8000000 in
/-- **One index of the search.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (16 + bk C)}
    {N P F₀ : ℕ} {M₀ : ℕ → ℕ} {gG gK : List (Equiv.Perm (Fin N))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w M₀ (x.regs pG) gG F₀) (hK : PermListAt w M₀ (x.regs pK) gK F₀)
    (hP : WordsAt M₀ P (List.range N) F₀)
    (hfit : Fits w (F₀ + N * iterAlloc C N gG.length gK.length +
      citedPolyBound C.c (N + (N * N + gK.length))))
    (y : Data (16 + bk C))
    (hy : Inv C w x gG gK P F₀ (iterAlloc C N gG.length gK.length) M₀ (y.regs jj) y)
    (hlt : y.regs jj < N) :
    ∃ z, ExecWithin w (body C) y z (iterTime C N gG.length gK.length) ∧
      Inv C w x gG gK P F₀ (iterAlloc C N gG.length gK.length) M₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs jj = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, hflo, hfhi, hmem, hfound, hnone⟩ := hy
  obtain ⟨hpG, hpK, hnn, hb, hh, hpP, hone, hzero⟩ := hkeep
  set A := iterAlloc C N gG.length gK.length with hA
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hflo hfhi hfound
  have hkA : (k + 1) * A ≤ N * A := Nat.mul_le_mul_right A hlt
  have hkA' : (k + 1) * A = k * A + A := Nat.succ_mul k A
  have hsucc := rep_find?_range_succ (ctP O gG gK) k
  have fk : Fits w (k + 1) := hfit.of_le (by have := hP.1; rw [List.length_range] at this; omega)
  cases hfind : (List.range k).find? (ctP O gG gK) with
  | some j =>
    obtain ⟨hfnd, hH⟩ := hfound j hfind
    rw [hfind] at hsucc
    unfold body
    wram_exec [hfnd, hzero, hk, hone]
    refine ⟨by unfold iterTime; omega,
      ⟨Keep.of_eq ⟨hpG, hpK, hnn, hb, hh, hpP, hone, hzero⟩ fun q _ _ _ h8 _ _ h11 _ _ => ?_,
      by wram_simp [hF]; omega, by wram_simp [hF]; rw [Nat.succ_mul]; omega,
      fun a ha => by wram_simp; exact hmem a ha, fun j' hj' => ?_, fun hn => ?_⟩,
      by wram_simp⟩
    · have n1 : q ≠ t := Fin.ne_of_val_ne h11
      have n2 : q ≠ jj := Fin.ne_of_val_ne h8
      wram_simp
    · rw [hsucc] at hj'
      cases hj'
      wram_simp [hfnd, hF]
      exact hH
    · rw [hsucc] at hn
      cases hn
  | none =>
    obtain ⟨hfnd, hhp⟩ := hnone hfind
    rw [hfind, Option.none_or] at hsucc
    have yb : y.regs beta = radix w := hb.trans hbeta
    have yh : y.regs half = w / 2 := hh.trans hhalf
    have hPw := hP.1
    rw [List.length_range] at hPw
    have hmemF : ∀ a < F₀, y.mem a = M₀ a := hmem
    have hGy : PermListAt w y.mem (x.regs pG) gG F := (hG.mono_mem hmemF).mono hflo
    have hKy : PermListAt w y.mem (x.regs pK) gK F := (hK.mono_mem hmemF).mono hflo
    have hPy : WordsAt y.mem P ((firstPts N (k + 1)).map Fin.val) F := by
      rw [map_val_firstPts (show k + 1 ≤ N by omega)]
      obtain ⟨w1, w2⟩ := wordsAt_range_prefix hP (show k + 1 ≤ N by omega)
      rw [List.length_range] at w1
      refine ⟨by rw [List.length_range]; omega, fun a ha => ?_⟩
      rw [List.length_range] at ha
      rw [hmemF _ (by omega)]
      exact w2 a (by rw [List.length_range]; exact ha)
    have hlenP : (firstPts N (k + 1)).length = k + 1 := length_firstPts (by omega)
    have hPal := PStabW.alloc_mono C N gG.length (show k + 1 ≤ N by omega)
    have hPtm := PStabW.time_mono C N gG.length (show k + 1 ≤ N by omega)
    unfold body
    wram_exec [hfnd, hzero, hk, hone, hpG, hnn, yb, yh, hF, hpP]
    -- the stabilizer chain through `0, …, k`
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (PStabW.exec C hw (y₁.comap (pbank C)) (N := N) (f := F) (P := P) (S := gG)
        (βs := firstPts N (k + 1))
        (by show y₁.regs b4 = F; subst hy₁; wram_simp)
        (by show y₁.regs b1 = N; subst hy₁; wram_simp)
        (by show y₁.regs b2 = radix w; subst hy₁; wram_simp)
        (by show y₁.regs b3 = w / 2; subst hy₁; wram_simp)
        (by show PermListAt w y₁.mem (y₁.regs b0) gG F; subst hy₁; wram_simp; exact hGy)
        (by show y₁.regs b6 = P; subst hy₁; wram_simp)
        (by show y₁.regs b7 = (firstPts N (k + 1)).length; subst hy₁; wram_simp [hlenP])
        (by show WordsAt y₁.mem P _ F; rw [em₁]; exact hPy)
        (hfit.of_le (by rw [hlenP]; unfold iterAlloc at hA; omega)))
      renamed (pbank_injective C) with y₂ ⟨⟨hst₂, hlo₂, hfr₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
    rw [hlenP] at hfr₂
    have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
      fun q hq => hout₂ q fun k => pbank_ne C k q hq
    have own₂ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 14 → y₂.regs q = y.regs q := by
      intro q hq h14
      rw [k₂ q hq]
      have e0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
      have e1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
      have e2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
      have e3 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
      have e4 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
      have e6 : q ≠ b6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
      have e7 : q ≠ b7 := Fin.ne_of_val_ne (by show q.val ≠ 23; omega)
      have e8 : q ≠ j1 := Fin.ne_of_val_ne h14
      subst hy₁; wram_simp
    obtain ⟨R, hR⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs b4 = v := ⟨_, rfl⟩
    have hst₂' : StabChainAt w y₂.mem R (PermGroup.pstabChain O gG (firstPts N (k + 1))) F₂ := by
      rw [← hR, ← hF₂]; exact hst₂
    have hR1 : R + 3 < F₂ := hst₂'.1
    have hRlo : F ≤ R := by rw [← hR]; exact hlo₂
    have hF₂hi : F₂ ≤ F + PStabW.alloc C N gG.length (k + 1) := by rw [← hF₂]; exact hfr₂
    set L := (PermGroup.pstabChain O gG (firstPts N (k + 1))).perms with hLdef
    have hLlen : L.length ≤ N * N := RemRadF.length_perms_pstabChain_le O gG _
    have hL₂ : PermListAt w y₂.mem (y₂.mem (R + 1)) L F₂ := hst₂'.2.2.1
    have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have fR : Fits w (R + 1) := hfit.of_le (by unfold iterAlloc at hA; omega)
    have y₂pK : y₂.regs pK = x.regs pK := by rw [own₂ pK (by simp) (by simp), hpK]
    have y₂one : y₂.regs one = 1 := by rw [own₂ one (by simp) (by simp), hone]
    wram_exec [hR, hF₂, y₂pK, y₂one]
    -- the generators `ctGens O gG gK k`
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    wram_call (PermListAppendW.exec (y₃.comap (abank C)) (N := N) (f := F₂) (l₁ := L) (l₂ := gK)
        (by show y₃.regs b2 = F₂; subst hy₃; wram_simp)
        (by show PermListAt w y₃.mem (y₃.regs b0) L F₂; subst hy₃; wram_simp; exact hL₂)
        (by show PermListAt w y₃.mem (y₃.regs b1) gK F₂; subst hy₃; wram_simp
            exact (hKy.mono_mem m₂).mono (by omega))
        (hfit.of_le (by unfold iterAlloc at hA; omega)))
      renamed (abank_injective C) with y₄ ⟨⟨hres₄, hL₄, hfr₄, hmem₄, -, -⟩, hout₄⟩
    have k₄ : ∀ q : Fin (16 + bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
      fun q hq => hout₄ q fun k => abank_ne C k q hq
    have hres₄' : y₄.regs b3 = F₂ := hres₄
    have hfr₄' : y₄.regs b2 = F₂ + 1 + L.length + gK.length := hfr₄
    have hL₄' : PermListAt w y₄.mem F₂ (L ++ gK) (F₂ + 1 + L.length + gK.length) := by
      rw [← hfr₄']; exact hL₄
    have own₄ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 14 → q.val ≠ 11 → q.val ≠ 5 →
        y₄.regs q = y.regs q := by
      intro q hq h14 h11 h5
      rw [k₄ q hq]
      have e0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
      have e1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
      have e2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
      have e3 : q ≠ t := Fin.ne_of_val_ne h11
      have e4 : q ≠ frontier := Fin.ne_of_val_ne h5
      subst hy₃; wram_simp
      exact own₂ q hq h14
    have m₄ : ∀ a < F, y₄.mem a = y.mem a := fun a ha => by
      rw [hmem₄ a (by omega), em₃, m₂ a ha]
    have y₄pG : y₄.regs pG = x.regs pG := by rw [own₄ pG (by simp) (by simp) (by simp) (by simp), hpG]
    have hHlen : (L ++ gK).length ≤ N * N + gK.length := by rw [List.length_append]; omega
    have y₄beta : y₄.regs beta = radix w := by
      rw [own₄ beta (by simp) (by simp) (by simp) (by simp), yb]
    have y₄half : y₄.regs half = w / 2 := by
      rw [own₄ half (by simp) (by simp) (by simp) (by simp), yh]
    wram_exec [hres₄', hfr₄', y₄pG, y₄beta, y₄half]
    -- the inclusion test
    refine WP.name fun y₅ hy₅ => ?_
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    have hB := citedPolyBound_le_of_le C.c (show N + (L ++ gK).length ≤ N + (N * N + gK.length)
      by omega)
    wram_call (SubBW.exec C hw (y₅.comap (sbank C)) (N := N) (f := F₂ + 1 + L.length + gK.length)
        (S := gG) (T := L ++ gK)
        (by show y₅.regs sFr = _; subst hy₅; wram_simp)
        (by show y₅.regs sBeta = radix w; subst hy₅; wram_simp)
        (by show y₅.regs sHalf = w / 2; subst hy₅; wram_simp)
        (by show PermListAt w y₅.mem (y₅.regs sS) gG _; subst hy₅; wram_simp
            exact (hGy.mono_mem m₄).mono (by omega))
        (by show PermListAt w y₅.mem (y₅.regs sT) (L ++ gK) _; subst hy₅; wram_simp; exact hL₄')
        (hfit.of_le (by unfold iterAlloc at hA; omega)))
      renamed (sbank_injective C) with y₆ ⟨⟨hfl₆, hmem₆, -, -, -, -, -⟩, hout₆⟩
    have k₆ : ∀ q : Fin (16 + bk C), q.val < 16 → y₆.regs q = y₅.regs q :=
      fun q hq => hout₆ q fun k => sbank_ne C k q hq
    have hfl₆' : y₆.regs sFlag = if subB O gG (L ++ gK) = true then 1 else 0 := hfl₆
    have own₆ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 14 → q.val ≠ 11 → q.val ≠ 5 →
        q.val ≠ 15 → y₆.regs q = y.regs q := by
      intro q hq h14 h11 h5 h15
      rw [k₆ q hq]
      have e0 : q ≠ sS := Fin.ne_of_val_ne (by show q.val ≠ 16 + C.r; omega)
      have e1 : q ≠ sT := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 1); omega)
      have e2 : q ≠ sBeta := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 2); omega)
      have e3 : q ≠ sHalf := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 3); omega)
      have e4 : q ≠ sFr := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 4); omega)
      have e5 : q ≠ u := Fin.ne_of_val_ne h15
      have e6 : q ≠ frontier := Fin.ne_of_val_ne h5
      subst hy₅; wram_simp
      exact own₄ q hq h14 h11 h5
    have y₆u : y₆.regs u = F₂ := by rw [k₆ u (by simp)]; subst hy₅; wram_simp
    have y₆fr : y₆.regs frontier = F₂ + 1 + L.length + gK.length := by
      rw [k₆ frontier (by simp)]; subst hy₅; wram_simp
    have y₆zero : y₆.regs zero = 0 := by
      rw [own₆ zero (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
    have y₆one : y₆.regs one = 1 := by
      rw [own₆ one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
    have y₆jj : y₆.regs jj = k := by
      rw [own₆ jj (by simp) (by simp) (by simp) (by simp) (by simp), hk]
    have m₆ : ∀ a < F, y₆.mem a = y.mem a := fun a ha => by
      rw [hmem₆ a (by omega), em₅, m₄ a ha]
    have hL₆ : PermListAt w y₆.mem F₂ (L ++ gK) (F₂ + 1 + L.length + gK.length) :=
      hL₄'.mono_mem fun a ha => by rw [hmem₆ a ha, em₅]
    have hct : ctGens O gG gK k = L ++ gK := ctGens_eq_perms O gG gK k
    have hFend : F₂ + 1 + L.length + gK.length ≤ F₀ + (k + 1) * A := by
      rw [Nat.succ_mul]; unfold iterAlloc at hA; omega
    have hAT : PermListAppendW.time L.length gK.length ≤ PermListAppendW.time (N * N) gK.length := by
      unfold PermListAppendW.time; omega
    have hST := SubBW.time_mono C (le_refl N) (le_refl gG.length) hHlen
    have hkeep₆ : Keep C x N P y₆ := Keep.of_eq ⟨hpG, hpK, hnn, hb, hh, hpP, hone, hzero⟩
      fun q hq _ _ _ _ _ h11 h14 h15 => own₆ q hq h14 h11 (by simp_all) h15
    have hPtm' : PStabW.time C N gG.length (firstPts N (k + 1)).length ≤
        PStabW.time C N gG.length N := by rw [hlenP]; exact hPtm
    cases hsub : subB O gG (L ++ gK) with
    | false =>
      rw [hsub] at hfl₆'
      have hpk : ctP O gG gK k = true := by simp [ctP, hct, hsub]
      rw [hpk] at hsucc
      wram_exec [hfl₆', y₆zero, y₆one, y₆jj, y₆u]
      refine ⟨by unfold iterTime; omega, ⟨Keep.of_eq hkeep₆ fun q _ _ _ h8 h9 h10 _ _ _ => ?_,
        by wram_simp [y₆fr]; omega, by wram_simp [y₆fr]; exact hFend,
        fun a ha => by wram_simp; rw [m₆ a (by omega)]; exact hmem a ha,
        fun j' hj' => ?_, fun hn => ?_⟩, by wram_simp⟩
      · have n1 : q ≠ fnd := Fin.ne_of_val_ne h9
        have n2 : q ≠ hp := Fin.ne_of_val_ne h10
        have n3 : q ≠ jj := Fin.ne_of_val_ne h8
        wram_simp
      · rw [hsucc] at hj'
        cases hj'
        refine ⟨by wram_simp, ?_⟩
        wram_simp [y₆fr]
        rw [hct]
        exact hL₆
      · rw [hsucc] at hn
        cases hn
    | true =>
      rw [hsub] at hfl₆'
      have hpk : ctP O gG gK k = false := by simp [ctP, hct, hsub]
      rw [hpk] at hsucc
      wram_exec [hfl₆', y₆zero, y₆one, y₆jj]
      refine ⟨by unfold iterTime; omega, ⟨Keep.of_eq hkeep₆ fun q _ _ _ h8 _ _ h11 _ _ => ?_,
        by wram_simp [y₆fr]; omega, by wram_simp [y₆fr]; exact hFend,
        fun a ha => by wram_simp; rw [m₆ a (by omega)]; exact hmem a ha,
        fun j' hj' => ?_, fun _ => ?_⟩, by wram_simp⟩
      · have n1 : q ≠ t := Fin.ne_of_val_ne h11
        have n3 : q ≠ jj := Fin.ne_of_val_ne h8
        wram_simp
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsucc
        rw [hsucc] at hj'
        cases hj'
      · refine ⟨?_, ?_⟩
        · wram_simp
          rw [own₆ fnd (by simp) (by simp) (by simp) (by simp) (by simp), hfnd]
        · wram_simp
          rw [own₆ hp (by simp) (by simp) (by simp) (by simp) (by simp), hhp]

/-- The invariant of the loop writing the words. -/
structure WInv (C : MembershipCode O) (x₀ : Data (16 + bk C)) (f N : ℕ) (j : ℕ)
    (y : Data (16 + bk C)) : Prop where
  keep : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 8 → q.val ≠ 11 → y.regs q = x₀.regs q
  mem_lt : ∀ a < f, y.mem a = x₀.mem a
  words : ∀ i < j, y.mem (f + i) = i

theorem wbody_step (C : MembershipCode O) {w : ℕ} {x₀ : Data (16 + bk C)} {f N : ℕ}
    (hP : x₀.regs pP = f) (hone : x₀.regs one = 1) (hfit : Fits w (f + N + 1))
    (y : Data (16 + bk C)) (hy : WInv C x₀ f N (y.regs jj) y) (hlt : y.regs jj < N) :
    ∃ z, ExecWithin w (wbody C) y z 3 ∧ WInv C x₀ f N (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hk, hlo, hw⟩ := hy
  have yP : y.regs pP = f := by rw [hk pP (by simp) (by simp) (by simp), hP]
  have y1 : y.regs one = 1 := by rw [hk one (by simp) (by simp) (by simp), hone]
  have f1 : Fits w (f + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold wbody
  wram_exec [yP, hj, y1]
  refine ⟨⟨fun q hq h8 h11 => ?_, fun a ha => ?_, fun i hi => ?_⟩, by wram_simp⟩
  · have n1 : q ≠ t := Fin.ne_of_val_ne h11
    have n2 : q ≠ jj := Fin.ne_of_val_ne h8
    wram_simp
    exact hk q hq h8 h11
  · wram_simp
    exact hlo a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · wram_simp
      exact hw i hi
    · wram_simp

set_option maxHeartbeats 4000000 in
/-- **The subgroup of the coset trick on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2`
in `half`, generators `gG`, `gK` (degree `N`, `PermListAt`) at `pG`, `pK` below the frontier `f`,
`N` in `nn`, and `f + alloc C N |gG| |gK|` fitting a word, the program leaves in `res` the address
of `ctSub O gG gK` (`PermListAt`; possibly `gK` itself), within `time C N |gG| |gK|` instructions.
The frontier ends in `[f, f + alloc C N |gG| |gK|]`; memory below `f` and the inputs are
unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hnn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + alloc C N gG.length gK.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N gG.length gK.length) ∧
      PermListAt w y.mem (y.regs res) (ctSub O gG gK) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N gG.length gK.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pG = x.regs pG ∧ y.regs pK = x.regs pK ∧
      y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set A := iterAlloc C N gG.length gK.length with hA
  have hal : alloc C N gG.length gK.length =
      N + N * A + citedPolyBound C.c (N + (N * N + gK.length)) := rfl
  have hcpb : 1 ≤ citedPolyBound C.c (N + (N * N + gK.length)) := by
    unfold citedPolyBound
    rcases Nat.eq_zero_or_pos C.c with h | h
    · rw [h, pow_zero]
    · exact Nat.one_le_pow _ _ (Nat.mul_pos h (Nat.succ_pos _))
  have f0 : Fits w 1 := fits_one (by omega)
  have fN : Fits w (f + N + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun y₀ hy₀ => ?_
  have hj₀ : y₀.regs jj = 0 := by subst hy₀; wram_simp
  have hW₀ : WInv C y₀ f N (y₀.regs jj) y₀ := by
    rw [hj₀]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have y₀nn : y₀.regs nn = N := by subst hy₀; wram_simp [hnn]
  obtain ⟨y₁, hz₁, hW₁, hj₁⟩ :=
    ExecWithin.loop_count (index := jj) (limit := nn) (body := wbody C) (w := w)
      (WInv C y₀ f N) (fun y hy => by rw [hy.keep nn (by simp) (by simp) (by simp), y₀nn])
      (wbody_step C (by subst hy₀; wram_simp [hf]) (by subst hy₀; wram_simp) fN)
      (by omega) hW₀
  rw [hj₀, Nat.sub_zero] at hz₁
  refine WP.of_execWithin hz₁ ?_
  have k₁ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 8 → q.val ≠ 11 →
      q.val ≠ 12 → q.val ≠ 13 → q.val ≠ 7 → y₁.regs q = x.regs q := by
    intro q hq h8 h11 h12 h13 h7
    rw [hW₁.keep q hq h8 h11]
    have n1 : q ≠ one := Fin.ne_of_val_ne h12
    have n2 : q ≠ zero := Fin.ne_of_val_ne h13
    have n3 : q ≠ pP := Fin.ne_of_val_ne h7
    have n4 : q ≠ jj := Fin.ne_of_val_ne h8
    subst hy₀; wram_simp
  have y₁P : y₁.regs pP = f := by
    rw [hW₁.keep pP (by simp) (by simp) (by simp)]; subst hy₀; wram_simp [hf]
  have y₁one : y₁.regs one = 1 := by
    rw [hW₁.keep one (by simp) (by simp) (by simp)]; subst hy₀; wram_simp
  have y₁zero : y₁.regs zero = 0 := by
    rw [hW₁.keep zero (by simp) (by simp) (by simp)]; subst hy₀; wram_simp
  have y₁nn : y₁.regs nn = N := by
    rw [k₁ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnn]
  have y₁K : y₁.regs pK = x.regs pK :=
    k₁ pK (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have fP : Fits w (f + N) := hfit.of_le (by omega)
  have em₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [hW₁.mem_lt a ha]; subst hy₀; rfl
  wram_exec [y₁P, y₁nn, y₁K]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have hG₀ : PermListAt w y₁.mem (x.regs pG) gG (f + N) := (hG.mono_mem em₁).mono (by omega)
  have hK₀ : PermListAt w y₁.mem (x.regs pK) gK (f + N) := (hK.mono_mem em₁).mono (by omega)
  have hP₀ : WordsAt y₁.mem f (List.range N) (f + N) := by
    refine ⟨by rw [List.length_range], fun a ha => ?_⟩
    rw [List.length_range] at ha
    rw [hW₁.words a ha, List.getD_eq_getElem _ _ (by rw [List.length_range]; exact ha),
      List.getElem_range]
  have hI₀ : Inv C w x gG gK f (f + N) A y₁.mem (y₂.regs jj) y₂ := by
    have : y₂.regs jj = 0 := by subst hy₂; wram_simp
    rw [this]
    subst hy₂
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a _ => by wram_simp, fun j hj => absurd hj (by simp),
      fun _ => ⟨by wram_simp, by wram_simp⟩⟩
    · wram_simp
      exact k₁ pG (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · wram_simp [y₁K]
    · wram_simp [y₁nn]
    · wram_simp
      exact k₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · wram_simp
      exact k₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · wram_simp [y₁P]
    · wram_simp [y₁one]
    · wram_simp [y₁zero]
  obtain ⟨y₃, hz₃, hI₃, -⟩ :=
    ExecWithin.loop_count (index := jj) (limit := nn) (body := body C) (w := w)
      (Inv C w x gG gK f (f + N) A y₁.mem) (fun y hy => hy.keep.nn_eq)
      (body_step C hw hbeta hhalf hG₀ hK₀ hP₀ (by
        have hNA : N * iterAlloc C N gG.length gK.length = N * A := rfl
        rw [hal] at hfit; exact hfit.of_le (by omega)))
      (by subst hy₂; wram_simp; omega) hI₀
  have hj₂ : y₂.regs jj = 0 := by subst hy₂; wram_simp
  rw [hj₂, Nat.sub_zero] at hz₃
  refine WP.of_execWithin hz₃ ?_
  wram_exec
  have hidx : ctIdx? O gG gK = (List.range N).find? (ctP O gG gK) := rfl
  have hres : PermListAt w y₃.mem (y₃.regs hp) (ctSub O gG gK) (y₃.regs frontier) := by
    unfold ctSub
    rw [hidx]
    rcases h : (List.range N).find? (ctP O gG gK) with _ | j
    · rw [(hI₃.none h).2]
      exact ((hK.mono_mem fun a ha => by rw [hI₃.mem_lt a (by omega), em₁ a ha]).mono
        (by have := hI₃.fr_lo; omega))
    · exact (hI₃.found j h).2
  refine ⟨by unfold time; omega, by wram_simp; exact hres, by wram_simp; have := hI₃.fr_lo; omega,
    by wram_simp; have := hI₃.fr_hi; rw [hal]; omega,
    fun a ha => by wram_simp; rw [hI₃.mem_lt a (by omega), em₁ a ha],
    by wram_simp [hI₃.keep.pG_eq], by wram_simp [hI₃.keep.pK_eq], by wram_simp [hI₃.keep.nn_eq],
    by wram_simp [hI₃.keep.beta_eq, hbeta], by wram_simp [hI₃.keep.half_eq, hhalf]⟩

/-- **The subgroup of the coset trick on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f)
    (hnn : x.regs (gr nn) = N) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hG : PermListAt w x.mem (x.regs (gr pG)) gG f)
    (hK : PermListAt w x.mem (x.regs (gr pK)) gK f)
    (hfit : Fits w (f + alloc C N gG.length gK.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N gG.length gK.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (ctSub O gG gK) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C N gG.length gK.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pG) = x.regs (gr pG) ∧
      y.regs (gr pK) = x.regs (gr pK) ∧ y.regs (gr nn) = N ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr half) = w / 2 ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hnn hbeta hhalf hG hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end CtSubW

end ShortestVectorLIP.WordRAM.KL90W
