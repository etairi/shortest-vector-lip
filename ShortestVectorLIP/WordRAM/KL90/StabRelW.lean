import ShortestVectorLIP.WordRAM.KL90.ActionW2
import ShortestVectorLIP.WordRAM.KL90.KernelsW
import ShortestVectorLIP.WordRAM.KL90.LastDerivedW
import ShortestVectorLIP.WordRAM.CostMono2.Groups2
import ShortestVectorLIP.Algorithm.KL90.Centralizer
import ShortestVectorLIP.Algorithm.KL90.Lemma92

/-!
# [KL90] stage W2 on the word RAM: equal point stabilizers as relation codes

The orbit enumerations of the centralizer (Luk93, Prop. 7.3: the classes of `α ∼ β ⟺ H_α = H_β`,
`KL90.stabRel`, `Algorithm/KL90/Centralizer.lean`) and of Lemma 9.2 (pairs with equal two-point
stabilizers, `KL90.pairRel`, `Algorithm/KL90/Lemma92.lean`) test a relation defined by equality of
pointwise stabilizers. This file gives both tests as `EqvCode`s of
`WordRAM/Groups/PairStabilizer.lean`, the generators `H` as context (`PairStabW.permListRep`). No
result of the paper is proved here.

## The program `StabEqW C k`

A point is a word array of `k` entries (`k = 1` for `finRep`, `k = 2` for `finPairRep`). The program
runs the stabilizer chain `RadicalRemovalW.PStabW` of `H` at the entries of the first point and at
those of the second point, reads the generators of the last states (`map_fst_pstab`), and tests the
two inclusions by `SubBW` (`eqB = subB ∧ subB`). The frontier is restored, so the test allocates
nothing that outlives it. Registers: own registers `0–31` (`pc 0, pa 1, pb 2, nn 3, beta 4, half 5,
frontier 6, flag 7`), and one shared bank at `32` for `PStabW` and `SubBW`.

## Main definitions and results

* `StabEqW.exec`: the flag of `eqB O (pstabChain O H βa).perms (pstabChain O H βb).perms`, within
  `StabEqW.time C k N |H|` instructions; `StabEqW.time_mono`;
* `stabEqCode C : EqvCode finRep permListRep (stabRel O)` and
  `pairEqCode C : EqvCode finPairRep permListRep (pairRel O)`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

namespace StabEqW

/-! ### Level F -/

/-- `stabGens` is read off the last state of the stabilizer chain. -/
theorem stabGens_eq (O : MembershipOracle) {n : ℕ} (H : List (Equiv.Perm (Fin n))) (α : Fin n) :
    stabGens O H α = (PermGroup.pstabChain O H [α]).perms :=
  PermGroup.map_fst_pstab O H [α]

/-- `pairStab` is read off the last state of the stabilizer chain. -/
theorem pairStab_eq (O : MembershipOracle) {m : ℕ} (T : List (Equiv.Perm (Fin m)))
    (p : Fin m × Fin m) : pairStab O T p = (PermGroup.pstabChain O T [p.1, p.2]).perms :=
  PermGroup.map_fst_pstab O T [p.1, p.2]

/-- `stabRel` through the stabilizer chain. -/
theorem stabRel_eq (O : MembershipOracle) {n : ℕ} (H : List (Equiv.Perm (Fin n))) (α β : Fin n) :
    stabRel O H α β =
      eqB O (PermGroup.pstabChain O H [α]).perms (PermGroup.pstabChain O H [β]).perms := by
  unfold stabRel
  rw [stabGens_eq, stabGens_eq]

/-- `pairRel` through the stabilizer chain. -/
theorem pairRel_eq (O : MembershipOracle) {m : ℕ} (T : List (Equiv.Perm (Fin m)))
    (p q : Fin m × Fin m) :
    pairRel O T p q =
      eqB O (PermGroup.pstabChain O T [p.1, p.2]).perms
        (PermGroup.pstabChain O T [q.1, q.2]).perms := by
  unfold pairRel
  rw [pairStab_eq, pairStab_eq]

/-- A point of `Fin N` (`finRep`) is a word array of one entry. -/
theorem wordsAt_of_finRep {w : ℕ} {m : ℕ → ℕ} {p N f : ℕ} {a : Fin N}
    (h : finRep.At w m p a f) : WordsAt m p ([a].map Fin.val) f := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp only [List.map_cons, List.map_nil, List.length_singleton]; omega, fun i hi => ?_⟩
  simp only [List.map_cons, List.map_nil, List.length_singleton] at hi
  have hi0 : i = 0 := by omega
  subst hi0
  simpa using h2

/-- A pair of points (`finPairRep`) is a word array of two entries. -/
theorem wordsAt_of_finPairRep {w : ℕ} {m : ℕ → ℕ} {p N f : ℕ} {a : Fin N × Fin N}
    (h : finPairRep.At w m p a f) : WordsAt m p ([a.1, a.2].map Fin.val) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]; omega,
    fun i hi => ?_⟩
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simpa using h2
  · simpa using h3

/-! ### Registers -/

variable {O : MembershipOracle}

/-- The size of the shared bank (that of `PStabW`). -/
abbrev bk (C : MembershipCode O) : ℕ := 16 + (110 + OrderW.bk C)

theorem le_bk (C : MembershipCode O) : C.r + 16 ≤ bk C := by unfold bk OrderW.bk; omega

/-- The bank of `PStabW`: register `j` is register `32 + j`. -/
def pbank (C : MembershipCode O) (j : Fin (bk C)) : Fin (32 + bk C) := ⟨32 + j.val, by omega⟩

/-- The bank of `SubBW`: register `j` is register `32 + j`. -/
def ubank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (32 + bk C) :=
  ⟨32 + j.val, by have := j.2; have := le_bk C; omega⟩

theorem pbank_injective (C : MembershipCode O) : (pbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pbank] at this; exact Fin.ext (by omega)
theorem ubank_injective (C : MembershipCode O) : (ubank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ubank] at this; exact Fin.ext (by omega)
theorem pbank_ne (C : MembershipCode O) (j : Fin (bk C)) (i : Fin (32 + bk C)) (hi : i.val < 32) :
    pbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [pbank] at this; omega
theorem ubank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (32 + bk C))
    (hi : i.val < 32) : ubank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ubank] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the context `H` (`PermListAt`; kept). -/
abbrev pc : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the first point (a word array of `k` entries; kept). -/
abbrev pa : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the second point (kept). -/
abbrev pb : Fin (32 + M) := ⟨2, by omega⟩
/-- Input: the degree `N` (kept). -/
abbrev nn : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨5, by omega⟩
/-- The frontier (restored). -/
abbrev frontier : Fin (32 + M) := ⟨6, by omega⟩
/-- Output: `1` iff the stabilizers agree. -/
abbrev flag : Fin (32 + M) := ⟨7, by omega⟩
/-- The saved frontier. -/
abbrev F0 : Fin (32 + M) := ⟨8, by omega⟩
/-- The generators of the first stabilizer. -/
abbrev gA : Fin (32 + M) := ⟨9, by omega⟩
/-- The generators of the second stabilizer. -/
abbrev gB : Fin (32 + M) := ⟨10, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨12, by omega⟩
/-- The number of entries of a point. -/
abbrev kp : Fin (32 + M) := ⟨13, by omega⟩
/-- The first inclusion flag, then the sum. -/
abbrev f1 : Fin (32 + M) := ⟨14, by omega⟩
/-- The second inclusion flag. -/
abbrev f2 : Fin (32 + M) := ⟨15, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + M) := ⟨16, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `PStabW.pS`. -/
abbrev p0 : Fin (32 + bk C) := ⟨32, by unfold bk; omega⟩
/-- Bank register `PStabW.nn`. -/
abbrev p1 : Fin (32 + bk C) := ⟨33, by unfold bk; omega⟩
/-- Bank register `PStabW.beta`. -/
abbrev p2 : Fin (32 + bk C) := ⟨34, by unfold bk; omega⟩
/-- Bank register `PStabW.half`. -/
abbrev p3 : Fin (32 + bk C) := ⟨35, by unfold bk; omega⟩
/-- Bank register `PStabW.frontier`. -/
abbrev p4 : Fin (32 + bk C) := ⟨36, by unfold bk; omega⟩
/-- Bank register `PStabW.res`. -/
abbrev p5 : Fin (32 + bk C) := ⟨37, by unfold bk; omega⟩
/-- Bank register `PStabW.pts`. -/
abbrev p6 : Fin (32 + bk C) := ⟨38, by unfold bk; omega⟩
/-- Bank register `PStabW.np`. -/
abbrev p7 : Fin (32 + bk C) := ⟨39, by unfold bk; omega⟩
/-- Bank register `SubBW.pS`. -/
abbrev uS : Fin (32 + bk C) := ubank C SubBW.pS
/-- Bank register `SubBW.pT`. -/
abbrev uT : Fin (32 + bk C) := ubank C SubBW.pT
/-- Bank register `SubBW.beta`. -/
abbrev uBeta : Fin (32 + bk C) := ubank C SubBW.beta
/-- Bank register `SubBW.half`. -/
abbrev uHalf : Fin (32 + bk C) := ubank C SubBW.half
/-- Bank register `SubBW.frontier`. -/
abbrev uFr : Fin (32 + bk C) := ubank C SubBW.frontier
/-- Bank register `SubBW.flag`. -/
abbrev uFlag : Fin (32 + bk C) := ubank C SubBW.flag

end BRegs

/-! ### The program -/

variable (C : MembershipCode O)

/-- **Equal pointwise stabilizers** of two points of `k` entries each: the two stabilizer chains,
then the two inclusion tests; the frontier restored. -/
def program (k : ℕ) : Code .standard (32 + bk C) := ram[
  F0 ← frontier; one ← #1; two ← #2; kp ← #k;
  p0 ← pc; p1 ← nn; p2 ← beta; p3 ← half; p4 ← frontier; p6 ← pa; p7 ← kp;
  ⟪(PStabW.program C).rename (pbank C)⟫; t ← p5; frontier ← p4; t ← t + one; gA ← *t;
  p0 ← pc; p1 ← nn; p2 ← beta; p3 ← half; p4 ← frontier; p6 ← pb; p7 ← kp;
  ⟪(PStabW.program C).rename (pbank C)⟫; t ← p5; frontier ← p4; t ← t + one; gB ← *t;
  uS ← gA; uT ← gB; uBeta ← beta; uHalf ← half; uFr ← frontier;
  ⟪(SubBW.program C).rename (ubank C)⟫; f1 ← uFlag;
  uS ← gB; uT ← gA; uBeta ← beta; uHalf ← half; uFr ← frontier;
  ⟪(SubBW.program C).rename (ubank C)⟫; f2 ← uFlag;
  f1 ← f1 + f2; if f1 = two then [ flag ← #1 ] else [ flag ← #0 ]; frontier ← F0 ]

/-- **The instruction bound** for points of `k` entries, degree `N` and `s` generators of the
context (it also bounds the cells used). -/
def time (k N s : ℕ) : ℕ :=
  2 * (PStabW.time C N s k + PStabW.alloc C N s k) + 2 * SubBW.time C N (N * N) (N * N) +
    citedPolyBound C.c (N + N * N) + 80

/-- `time` is monotone in the degree and the number of generators. -/
theorem time_mono {k N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : time C k N s ≤ time C k N' s' := by
  unfold time
  have h1 := RadicalRemovalW.PStabW.time_mono' (C := C) hN hs (le_refl k)
  have h2 := RadicalRemovalW.PStabW.alloc_mono' (C := C) hN hs (le_refl k)
  have h3 := SubBW.time_mono C hN (Nat.mul_le_mul hN hN) (Nat.mul_le_mul hN hN)
  have h4 := membership_citedPolyBound_le C.c (show N + N * N ≤ N' + N' * N' by
    have := Nat.mul_le_mul hN hN; omega)
  omega

set_option maxHeartbeats 16000000 in
/-- **Equal pointwise stabilizers on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, generators `H` (degree `N` in `nn`, `PermListAt`) at `pc` and two points `βa`, `βb` of `k`
entries (word arrays) at `pa`, `pb`, all below the frontier `f`, and `f + time C k N |H|` fitting a
word, the program sets `flag` to the flag of
`eqB O (pstabChain O H βa).perms (pstabChain O H βb).perms` within `time C k N |H|` instructions.
The frontier is restored; memory below `f` and the registers `0–5` are unchanged. -/
theorem exec (k : ℕ) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bk C)) {N f : ℕ}
    {H : List (Equiv.Perm (Fin N))} {βa βb : List (Fin N)} (hka : βa.length = k)
    (hkb : βb.length = k) (hf : x.regs frontier = f) (hnn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hH : PermListAt w x.mem (x.regs pc) H f)
    (ha : WordsAt x.mem (x.regs pa) (βa.map Fin.val) f)
    (hb : WordsAt x.mem (x.regs pb) (βb.map Fin.val) f)
    (hfit : Fits w (f + time C k N H.length)) :
    ∃ y, ExecWithin w (program C k) x y (time C k N H.length) ∧
      y.regs flag = (eqB O (PermGroup.pstabChain O H βa).perms
        (PermGroup.pstabChain O H βb).perms).toNat ∧
      y.regs frontier = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + bk C), q.val < 6 → y.regs q = x.regs q := by
  obtain ⟨PT, hPT⟩ : ∃ v, PStabW.time C N H.length k = v := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ v, PStabW.alloc C N H.length k = v := ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ v, SubBW.time C N (N * N) (N * N) = v := ⟨_, rfl⟩
  obtain ⟨CP, hCP⟩ : ∃ v, citedPolyBound C.c (N + N * N) = v := ⟨_, rfl⟩
  have htime : time C k N H.length = 2 * (PT + PA) + 2 * ST + CP + 80 := by
    unfold time; rw [hPT, hPA, hST, hCP]
  rw [htime] at hfit ⊢
  have hkf : k ≤ f := by have := ha.1; rw [List.length_map] at this; omega
  have fk : Fits w k := hfit.of_le (by omega)
  have f1' : Fits w 1 := hfit.of_le (by omega)
  have f2' : Fits w 2 := by
    unfold Fits
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  unfold program
  wram_exec [hf]
  -- the first stabilizer chain
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have s₁ : ∀ q : Fin (32 + bk C), q.val < 6 → y₁.regs q = x.regs q := by
    intro q hq
    have e1 : q ≠ p0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have e1' : q ≠ p1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have e1'' : q ≠ p2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have e1''' : q ≠ p3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have e6 : q ≠ p4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have e7 : q ≠ p6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have e8 : q ≠ p7 := Fin.ne_of_val_ne (by show q.val ≠ 39; omega)
    have e2 : q ≠ F0 := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have e3 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    have e4 : q ≠ two := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e5 : q ≠ kp := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
    subst hy₁; wram_simp
  have a₁ : y₁.regs p4 = f := by subst hy₁; wram_simp [hf]
  have a₂ : y₁.regs p1 = N := by subst hy₁; wram_simp [hnn]
  have a₃ : y₁.regs p2 = radix w := by subst hy₁; wram_simp [hbeta]
  have a₄ : y₁.regs p3 = w / 2 := by subst hy₁; wram_simp [hhalf]
  have a₅ : PermListAt w y₁.mem (y₁.regs p0) H f := by
    have e : y₁.regs p0 = x.regs pc := by subst hy₁; wram_simp
    rw [em₁, e]; exact hH
  have a₆ : y₁.regs p6 = x.regs pa := by subst hy₁; wram_simp
  have a₇ : y₁.regs p7 = βa.length := by subst hy₁; wram_simp [hka]
  have a₈ : WordsAt y₁.mem (x.regs pa) (βa.map Fin.val) f := by rw [em₁]; exact ha
  have a₉ : Fits w (f + PStabW.alloc C N H.length βa.length) := by
    rw [hka, hPA]; exact hfit.of_le (by omega)
  wram_call (PStabW.exec C hw (y₁.comap (pbank C)) (N := N) (f := f) (P := x.regs pa)
      (S := H) (βs := βa) a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉)
    renamed (pbank_injective C) with y₂ ⟨⟨hst₂, hlo₂, hfr₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₂.regs p5 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs p4 = v := ⟨_, rfl⟩
  have hst₂' : StabChainAt w y₂.mem R₁ (PermGroup.pstabChain O H βa) F₁ := by
    rw [← hR₁, ← hF₁]; exact hst₂
  have hF₁hi : F₁ ≤ f + PA := by rw [← hF₁, ← hPA, ← hka]; exact hfr₂
  have hR₁lo : f ≤ R₁ := by rw [← hR₁]; exact hlo₂
  have hR₁F : R₁ + 3 < F₁ := hst₂'.1
  have k₂ : ∀ q : Fin (32 + bk C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => pbank_ne C j q hq
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  have y₂kp : y₂.regs kp = k := by rw [k₂ kp (by simp)]; subst hy₁; wram_simp
  have y₂pc : y₂.regs pc = x.regs pc := by rw [k₂ pc (by simp)]; exact s₁ pc (by simp)
  have y₂pb : y₂.regs pb = x.regs pb := by rw [k₂ pb (by simp)]; exact s₁ pb (by simp)
  have y₂nn : y₂.regs nn = N := by rw [k₂ nn (by simp), s₁ nn (by simp), hnn]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp), s₁ beta (by simp), hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp), s₁ half (by simp), hhalf]
  have fR₁ : Fits w (R₁ + 1) := hfit.of_le (by omega)
  have hGA := hst₂'.2.2.1
  wram_exec [hR₁, hF₁, y₂one, y₂kp, y₂pc, y₂pb, y₂nn, y₂beta, y₂half]
  -- the second stabilizer chain
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have m₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [em₃, m₂ a ha]
  have s₃ : ∀ q : Fin (32 + bk C), q.val < 6 → y₃.regs q = y₂.regs q := by
    intro q hq
    have e1 : q ≠ p0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have e1' : q ≠ p1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have e1'' : q ≠ p2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have e1''' : q ≠ p3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have e6 : q ≠ p4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have e7 : q ≠ p6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have e8 : q ≠ p7 := Fin.ne_of_val_ne (by show q.val ≠ 39; omega)
    have e2 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have e3 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have e4 : q ≠ gA := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    subst hy₃; wram_simp
  wram_call (PStabW.exec C hw (y₃.comap (pbank C)) (N := N) (f := F₁) (P := x.regs pb)
      (S := H) (βs := βb)
      (by show y₃.regs p4 = F₁; subst hy₃; wram_simp)
      (by show y₃.regs p1 = N; subst hy₃; wram_simp)
      (by show y₃.regs p2 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs p3 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs p0) H F₁
          have e : y₃.regs p0 = x.regs pc := by subst hy₃; wram_simp
          rw [e]; exact (hH.mono_mem m₃).mono (by omega))
      (by show y₃.regs p6 = x.regs pb; subst hy₃; wram_simp)
      (by show y₃.regs p7 = βb.length; subst hy₃; wram_simp [hkb])
      (by show WordsAt y₃.mem (x.regs pb) _ F₁; exact (hb.mono_mem m₃).mono (by omega))
      (by rw [hkb, hPA]; exact hfit.of_le (by omega)))
    renamed (pbank_injective C) with y₄ ⟨⟨hst₄, hlo₄, hfr₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₄.regs p5 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs p4 = v := ⟨_, rfl⟩
  have hst₄' : StabChainAt w y₄.mem R₂ (PermGroup.pstabChain O H βb) F₂ := by
    rw [← hR₂, ← hF₂]; exact hst₄
  have hF₂hi : F₂ ≤ F₁ + PA := by rw [← hF₂, ← hPA, ← hkb]; exact hfr₄
  have hR₂lo : F₁ ≤ R₂ := by rw [← hR₂]; exact hlo₄
  have hR₂F : R₂ + 3 < F₂ := hst₄'.1
  have k₄ : ∀ q : Fin (32 + bk C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun j => pbank_ne C j q hq
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by simp)]; subst hy₃; wram_simp [y₂one]
  have y₄gA : y₄.regs gA = y₂.mem (R₁ + 1) := by rw [k₄ gA (by simp)]; subst hy₃; wram_simp
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by simp), s₃ beta (by simp), y₂beta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [k₄ half (by simp), s₃ half (by simp), y₂half]
  have fR₂ : Fits w (R₂ + 1) := hfit.of_le (by omega)
  -- the two lists of generators
  obtain ⟨GA, hGAv⟩ : ∃ v, y₂.mem (R₁ + 1) = v := ⟨_, rfl⟩
  obtain ⟨GB, hGBv⟩ : ∃ v, y₄.mem (R₂ + 1) = v := ⟨_, rfl⟩
  rw [hGAv] at hGA y₄gA
  have hGB := hst₄'.2.2.1
  rw [hGBv] at hGB
  have hA₄ : PermListAt w y₄.mem GA (PermGroup.pstabChain O H βa).perms F₂ :=
    (hGA.mono_mem m₄).mono (by omega)
  have b1 : uS (C := C) ≠ uT := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b2 : uS (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b3 : uS (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b4 : uS (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b5 : uT (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b6 : uT (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b7 : uT (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b8 : uBeta (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b9 : uBeta (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have b10 : uHalf (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [ubank] at this
  have hlA := RemRadF.length_perms_pstabChain_le O H βa
  have hlB := RemRadF.length_perms_pstabChain_le O H βb
  have hc₁ := membership_citedPolyBound_le C.c (show N + (PermGroup.pstabChain O H βb).perms.length
    ≤ N + N * N by omega)
  have hc₂ := membership_citedPolyBound_le C.c (show N + (PermGroup.pstabChain O H βa).perms.length
    ≤ N + N * N by omega)
  have hT₁ := SubBW.time_mono C (le_refl N) hlA hlB
  have hT₂ := SubBW.time_mono C (le_refl N) hlB hlA
  wram_exec [hR₂, hF₂, y₄one, y₄gA, y₄beta, y₄half, hGBv]
  -- the first inclusion
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  obtain ⟨y₆, hy₆, hfl₆, hmem₆, -, -, -, -, -, hframe₆⟩ :=
    SubBW.exec_rename C (ubank C) (ubank_injective C) hw y₅
      (S := (PermGroup.pstabChain O H βa).perms) (T := (PermGroup.pstabChain O H βb).perms)
      (f := F₂)
      (by show y₅.regs uFr = F₂; subst hy₅; wram_simp)
      (by show y₅.regs uBeta = radix w; subst hy₅; wram_simp)
      (by show y₅.regs uHalf = w / 2; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs uS) _ F₂; rw [em₅]; subst hy₅; wram_simp
          exact hA₄)
      (by show PermListAt w y₅.mem (y₅.regs uT) _ F₂; rw [em₅]; subst hy₅; wram_simp
          exact hGB)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ q : Fin (32 + bk C), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hframe₆ q fun j => ubank_ne C j q hq
  have s₅ : ∀ q : Fin (32 + bk C), q.val < 32 → q ≠ t → q ≠ frontier → q ≠ gB →
      y₅.regs q = y₄.regs q := by
    intro q hq e2 e3 e4
    have e1 : ∀ j, ubank C j ≠ q := fun j => ubank_ne C j q hq
    subst hy₅; wram_simp
  have y₆gA : y₆.regs gA = GA := by rw [k₆ gA (by simp), s₅ gA (by simp) (by simp) (by simp)
    (by simp), y₄gA]
  have y₆gB : y₆.regs gB = GB := by
    rw [k₆ gB (by simp)]
    have e1 : ∀ j, ubank C j ≠ gB := fun j => ubank_ne C j gB (by simp)
    subst hy₅; wram_simp
  have y₆fr : y₆.regs frontier = F₂ := by
    rw [k₆ frontier (by simp)]
    have e1 : ∀ j, ubank C j ≠ frontier := fun j => ubank_ne C j frontier (by simp)
    subst hy₅; wram_simp
  have y₆beta : y₆.regs beta = radix w := by
    rw [k₆ beta (by simp), s₅ beta (by simp) (by simp) (by simp) (by simp), y₄beta]
  have y₆half : y₆.regs half = w / 2 := by
    rw [k₆ half (by simp), s₅ half (by simp) (by simp) (by simp) (by simp), y₄half]
  have m₆ : ∀ a < F₂, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  wram_exec [hfl₆, y₆gA, y₆gB, y₆fr, y₆beta, y₆half]
  -- the second inclusion
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  obtain ⟨y₈, hy₈, hfl₈, hmem₈, -, -, -, -, -, hframe₈⟩ :=
    SubBW.exec_rename C (ubank C) (ubank_injective C) hw y₇
      (S := (PermGroup.pstabChain O H βb).perms) (T := (PermGroup.pstabChain O H βa).perms)
      (f := F₂)
      (by show y₇.regs uFr = F₂; subst hy₇; wram_simp)
      (by show y₇.regs uBeta = radix w; subst hy₇; wram_simp)
      (by show y₇.regs uHalf = w / 2; subst hy₇; wram_simp)
      (by show PermListAt w y₇.mem (y₇.regs uS) _ F₂; rw [em₇]; subst hy₇; wram_simp
          exact hGB.mono_mem m₆)
      (by show PermListAt w y₇.mem (y₇.regs uT) _ F₂; rw [em₇]; subst hy₇; wram_simp
          exact hA₄.mono_mem m₆)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₈ ?_
  have k₈ : ∀ q : Fin (32 + bk C), q.val < 32 → y₈.regs q = y₇.regs q :=
    fun q hq => hframe₈ q fun j => ubank_ne C j q hq
  have s₇ : ∀ q : Fin (32 + bk C), q.val < 32 → q ≠ f1 → y₇.regs q = y₆.regs q := by
    intro q hq e2
    have e1 : ∀ j, ubank C j ≠ q := fun j => ubank_ne C j q hq
    subst hy₇; wram_simp
  obtain ⟨va, hva⟩ : ∃ v,
      (if subB O (PermGroup.pstabChain O H βa).perms (PermGroup.pstabChain O H βb).perms = true
        then 1 else 0) = v := ⟨_, rfl⟩
  obtain ⟨vb, hvb⟩ : ∃ v,
      (if subB O (PermGroup.pstabChain O H βb).perms (PermGroup.pstabChain O H βa).perms = true
        then 1 else 0) = v := ⟨_, rfl⟩
  have hva1 : va ≤ 1 := by rw [← hva]; split <;> omega
  have hvb1 : vb ≤ 1 := by rw [← hvb]; split <;> omega
  have y₈f1 : y₈.regs f1 = va := by
    rw [k₈ f1 (by simp), ← hva]
    have e1 : ∀ j, ubank C j ≠ f1 := fun j => ubank_ne C j f1 (by simp)
    subst hy₇; wram_simp
  have y₈two : y₈.regs two = 2 := by
    rw [k₈ two (by simp), s₇ two (by simp) (by simp), k₆ two (by simp),
      s₅ two (by simp) (by simp) (by simp) (by simp), k₄ two (by simp)]
    subst hy₃; wram_simp
    rw [k₂ two (by simp)]
    subst hy₁; wram_simp
  have y₈F0 : y₈.regs F0 = f := by
    rw [k₈ F0 (by simp), s₇ F0 (by simp) (by simp), k₆ F0 (by simp),
      s₅ F0 (by simp) (by simp) (by simp) (by simp), k₄ F0 (by simp)]
    subst hy₃; wram_simp
    rw [k₂ F0 (by simp)]
    subst hy₁; wram_simp [hf]
  have hfl₈' : y₈.regs uFlag = vb := by rw [← hvb]; exact hfl₈
  have f3 : Fits w (va + vb) := f2'.of_le (by omega)
  have hsum : va + vb = 2 ↔
      eqB O (PermGroup.pstabChain O H βa).perms (PermGroup.pstabChain O H βb).perms = true := by
    rw [← hva, ← hvb, eqB]
    cases subB O (PermGroup.pstabChain O H βa).perms (PermGroup.pstabChain O H βb).perms <;>
    cases subB O (PermGroup.pstabChain O H βb).perms (PermGroup.pstabChain O H βa).perms <;> simp
  have hkeep : ∀ q : Fin (32 + bk C), q.val < 6 → y₈.regs q = x.regs q := by
    intro q hq
    rw [k₈ q (by omega), s₇ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 14; omega)),
      k₆ q (by omega), s₅ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 11; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 6; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 10; omega)),
      k₄ q (by omega), s₃ q hq, k₂ q (by omega), s₁ q hq]
  have hmemf : ∀ a < f, y₈.mem a = x.mem a := fun a ha => by
    rw [hmem₈ a (by omega), em₇, m₆ a (by omega), m₄ a (by omega), m₂ a ha]
  have hT₁' : PStabW.time C N H.length βa.length = PT := by rw [hka, hPT]
  have hT₂' : PStabW.time C N H.length βb.length = PT := by rw [hkb, hPT]
  wram_exec [hfl₈', y₈f1, y₈two, y₈F0]
  · refine ⟨?_, by wram_simp, fun a ha => by wram_simp; exact hmemf a ha, fun q hq => ?_⟩
    · wram_simp
      rw [hsum.1 hc]
      rfl
    · have n1 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      have n2 : q ≠ flag := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      have n3 : q ≠ f1 := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
      have n4 : q ≠ f2 := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
      wram_simp; exact hkeep q hq
  · refine ⟨?_, by wram_simp, fun a ha => by wram_simp; exact hmemf a ha, fun q hq => ?_⟩
    · wram_simp
      have hp : eqB O (PermGroup.pstabChain O H βa).perms
          (PermGroup.pstabChain O H βb).perms = false := by
        rcases h : eqB O (PermGroup.pstabChain O H βa).perms (PermGroup.pstabChain O H βb).perms
        · rfl
        · exact absurd (hsum.2 h) hc
      rw [hp]
      rfl
    · have n1 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      have n2 : q ≠ flag := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      have n3 : q ≠ f1 := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
      have n4 : q ≠ f2 := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
      wram_simp; exact hkeep q hq

end StabEqW

/-! ### The relation codes -/

variable {O : MembershipOracle}

/-- **Equal point stabilizers** (`KL90.stabRel O H`, Luk93, Prop. 7.3) as an `EqvCode` over
`finRep`, the generators `H` as context. -/
def stabEqCode (C : MembershipCode O) :
    EqvCode finRep permListRep (fun H => KL90.stabRel O H) where
  r := 32 + StabEqW.bk C
  code := StabEqW.program C 1
  pc := StabEqW.pc
  pa := StabEqW.pa
  pb := StabEqW.pb
  nn := StabEqW.nn
  beta := StabEqW.beta
  half := StabEqW.half
  frontier := StabEqW.frontier
  flag := StabEqW.flag
  roles_nodup := by simp
  time N cs _ := StabEqW.time C 1 N cs
  exec {w} x {N f H a b} hw hbeta hhalf hnn hf hc ha hb hfit := by
    obtain ⟨y, hy, hfl, hfr, hmem, hkeep⟩ := StabEqW.exec C 1 hw x (H := H) (βa := [a])
      (βb := [b]) rfl rfl hf hnn hbeta hhalf hc (StabEqW.wordsAt_of_finRep ha)
      (StabEqW.wordsAt_of_finRep hb) hfit
    refine ⟨y, hy, ?_, by omega, by omega, hmem, ?_⟩
    · exact hfl.trans (congrArg Bool.toNat (StabEqW.stabRel_eq O H a b).symm)
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hkeep _ (by simp)

/-- **Equal two-point stabilizers** (`KL90.pairRel O T`, Lemma 9.2) as an `EqvCode` over
`finPairRep`, the generators `T` as context. -/
def pairEqCode (C : MembershipCode O) :
    EqvCode finPairRep permListRep (fun T => KL90.pairRel O T) where
  r := 32 + StabEqW.bk C
  code := StabEqW.program C 2
  pc := StabEqW.pc
  pa := StabEqW.pa
  pb := StabEqW.pb
  nn := StabEqW.nn
  beta := StabEqW.beta
  half := StabEqW.half
  frontier := StabEqW.frontier
  flag := StabEqW.flag
  roles_nodup := by simp
  time N cs _ := StabEqW.time C 2 N cs
  exec {w} x {N f T p q} hw hbeta hhalf hnn hf hc hp hq hfit := by
    obtain ⟨y, hy, hfl, hfr, hmem, hkeep⟩ := StabEqW.exec C 2 hw x (H := T) (βa := [p.1, p.2])
      (βb := [q.1, q.2]) rfl rfl hf hnn hbeta hhalf hc (StabEqW.wordsAt_of_finPairRep hp)
      (StabEqW.wordsAt_of_finPairRep hq) hfit
    refine ⟨y, hy, ?_, by omega, by omega, hmem, ?_⟩
    · exact hfl.trans (congrArg Bool.toNat (StabEqW.pairRel_eq O T p q).symm)
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hkeep _ (by simp)

/-- The program of `stabEqCode C`. -/
theorem stabEqCode_code (C : MembershipCode O) : (stabEqCode C).code = StabEqW.program C 1 := rfl

/-- The program of `pairEqCode C`. -/
theorem pairEqCode_code (C : MembershipCode O) : (pairEqCode C).code = StabEqW.program C 2 := rfl

/-- The bound of `stabEqCode C`. -/
theorem stabEqCode_time (C : MembershipCode O) (N cs s : ℕ) :
    (stabEqCode C).time N cs s = StabEqW.time C 1 N cs := rfl

/-- The bound of `pairEqCode C`. -/
theorem pairEqCode_time (C : MembershipCode O) (N cs s : ℕ) :
    (pairEqCode C).time N cs s = StabEqW.time C 2 N cs := rfl

end ShortestVectorLIP.WordRAM.KL90W
