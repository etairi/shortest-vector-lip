import ShortestVectorLIP.WordRAM.KL90.PrimActW
import ShortestVectorLIP.WordRAM.KL90.StabRelW
import ShortestVectorLIP.WordRAM.KL90.SolNormCost
import ShortestVectorLIP.Algorithm.KL90.Lemma92

/-!
# [KL90] stage W3 on the word RAM: Lemma 9.2

`lemma92 O T` (`Algorithm/KL90/Lemma92.lean`, Luk93, Lemma 9.2): for degree `m ≥ 2`, the orbit of
the pair `(0, 1)` modulo `pairRel O T` (equal two-point stabilizers; fuel and cap `m²`), the action
`Ψ` on a minimal block system of it, and its kernel `psiKer`, returned if it is proper and
nontrivial. `Lemma92W C` computes it exactly: the pair at the frontier, `PrimActW` with
`finPairActCode` and `pairEqCode C` (`StabRelW.lean`), `KernelGensW`, `TrivBW`, `SubBW`. No result
of the paper is proved here.

## Main results

* `Lemma92W.program C` (`32 + KB C` registers: `pT 0, nn 1, beta 2, half 3, frontier 4, flag 5,
  res 6`, one shared bank at `32`), `Lemma92W.exec`: `flag = 0` if `lemma92 O T = none`, and
  `flag = 1` with `Y` at `res` if `lemma92 O T = some Y`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

namespace Lemma92W

variable {O : MembershipOracle}

/-! ### Registers -/

/-- The size of the register file of `PrimActW` for pairs. -/
abbrev PB (C : MembershipCode O) : ℕ := 32 + PrimActW.KB finPairActCode (pairEqCode C)

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) : ℕ := max (PB C) (max (16 + KernelGensW.bk C) (C.r + 16))

theorem hP (C : MembershipCode O) : PB C ≤ KB C := le_max_left _ _
theorem hK (C : MembershipCode O) : 16 + KernelGensW.bk C ≤ KB C :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem hU (C : MembershipCode O) : C.r + 16 ≤ KB C := (le_max_right _ _).trans (le_max_right _ _)
theorem hT (C : MembershipCode O) : 16 ≤ KB C := le_trans (Nat.le_add_right 16 _) (hK C)
theorem h48 (C : MembershipCode O) : 48 ≤ KB C :=
  (show 48 ≤ PB C by unfold PB; have := PrimActW.h3 finPairActCode (pairEqCode C); omega).trans (hP C)

/-- The shared bank: register `j` of a routine is register `32 + j`. -/
def bnk (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) (j : Fin k) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem bnk_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) : (bnk C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bnk] at this; exact Fin.ext (by omega)

theorem bnk_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) (j : Fin k) (i : Fin (32 + KB C))
    (hi : i.val < 32) : bnk C hk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bnk] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the degree `m` (kept). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: `1` iff `lemma92 O T` is `some _`. -/
abbrev flag : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the list `Y`. -/
abbrev res : Fin (32 + M) := ⟨6, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨8, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + M) := ⟨9, by omega⟩
/-- The pair `(0, 1)`. -/
abbrev pp : Fin (32 + M) := ⟨10, by omega⟩
/-- The fuel and cap `m²`. -/
abbrev fcv : Fin (32 + M) := ⟨11, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨12, by omega⟩
/-- The images `T.map Ψ`. -/
abbrev pX : Fin (32 + M) := ⟨13, by omega⟩
/-- The number of blocks. -/
abbrev mbv : Fin (32 + M) := ⟨14, by omega⟩
/-- The kernel `psiKer`. -/
abbrev pK : Fin (32 + M) := ⟨15, by omega⟩
/-- The triviality flag. -/
abbrev tf : Fin (32 + M) := ⟨16, by omega⟩
/-- The inclusion flag. -/
abbrev sf : Fin (32 + M) := ⟨17, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `0`. -/
abbrev c0 : Fin (32 + KB C) := ⟨32, by have := h48 C; omega⟩
/-- Bank register `1`. -/
abbrev c1 : Fin (32 + KB C) := ⟨33, by have := h48 C; omega⟩
/-- Bank register `2`. -/
abbrev c2 : Fin (32 + KB C) := ⟨34, by have := h48 C; omega⟩
/-- Bank register `3`. -/
abbrev c3 : Fin (32 + KB C) := ⟨35, by have := h48 C; omega⟩
/-- Bank register `4`. -/
abbrev c4 : Fin (32 + KB C) := ⟨36, by have := h48 C; omega⟩
/-- Bank register `5`. -/
abbrev c5 : Fin (32 + KB C) := ⟨37, by have := h48 C; omega⟩
/-- Bank register `6`. -/
abbrev c6 : Fin (32 + KB C) := ⟨38, by have := h48 C; omega⟩
/-- Bank register `7`. -/
abbrev c7 : Fin (32 + KB C) := ⟨39, by have := h48 C; omega⟩
/-- Bank register `8`. -/
abbrev c8 : Fin (32 + KB C) := ⟨40, by have := h48 C; omega⟩
/-- Bank register `9`. -/
abbrev c9 : Fin (32 + KB C) := ⟨41, by have := h48 C; omega⟩
/-- Bank register `15`. -/
abbrev c15 : Fin (32 + KB C) := ⟨47, by have := h48 C; omega⟩
/-- Bank register `SubBW.pS`. -/
abbrev uS : Fin (32 + KB C) := bnk C (hU C) SubBW.pS
/-- Bank register `SubBW.pT`. -/
abbrev uT : Fin (32 + KB C) := bnk C (hU C) SubBW.pT
/-- Bank register `SubBW.beta`. -/
abbrev uBeta : Fin (32 + KB C) := bnk C (hU C) SubBW.beta
/-- Bank register `SubBW.half`. -/
abbrev uHalf : Fin (32 + KB C) := bnk C (hU C) SubBW.half
/-- Bank register `SubBW.frontier`. -/
abbrev uFr : Fin (32 + KB C) := bnk C (hU C) SubBW.frontier
/-- Bank register `SubBW.flag`. -/
abbrev uFlag : Fin (32 + KB C) := bnk C (hU C) SubBW.flag

end BRegs

/-! ### The program -/

variable (C : MembershipCode O)

/-- Part P: the pair `(0, 1)` at the frontier and the action `Ψ` (`PrimActW` for pairs). -/
def partP : Code .standard (32 + KB C) := ram[
  pp ← frontier; *pp ← zero; t ← pp + one; *t ← one; frontier ← pp + two; fcv ← nn * nn;
  c0 ← pT; c1 ← pp; c2 ← pT; c3 ← nn; c4 ← beta; c5 ← half; c6 ← frontier; c8 ← fcv;
  ⟪(PrimActW.program finPairActCode (pairEqCode C)).rename (bnk C (hP C))⟫;
  t ← c9; pX ← c7; mbv ← c15; frontier ← c6 ]

/-- Part K: the kernel `psiKer` and its triviality flag. -/
def partK : Code .standard (32 + KB C) := ram[
  c0 ← pT; c1 ← pX; c2 ← nn; c3 ← mbv; c4 ← beta; c5 ← half; c6 ← frontier;
  ⟪(KernelGensW.program C).rename (bnk C (hK C))⟫; pK ← c7; frontier ← c6;
  c0 ← pK; c1 ← nn; ⟪TrivBW.program.rename (bnk C (hT C))⟫; tf ← c2 ]

/-- Part S: the inclusion test and the answer. -/
def partS : Code .standard (32 + KB C) := ram[
  uS ← pT; uT ← pK; uBeta ← beta; uHalf ← half; uFr ← frontier;
  ⟪(SubBW.program C).rename (bnk C (hU C))⟫; sf ← uFlag;
  if sf = zero then [ flag ← one; res ← pK ] else [ t ← t ] ]

/-- **Lemma 9.2 on the word RAM.** -/
def program : Code .standard (32 + KB C) := ram[
  zero ← #0; one ← #1; two ← #2; flag ← #0;
  if nn < two then [ t ← t ] else [
    ⟪partP C⟫;
    if t = zero then [ t ← t ] else [
      ⟪partK C⟫; if tf = zero then [ ⟪partS C⟫ ] else [ t ← t ] ] ] ]

/-- The instruction bound for degree `m`, `s` generators, `b` blocks and a kernel of `k`
generators. -/
def time (m s b k : ℕ) : ℕ :=
  PrimActW.time finPairActCode (pairEqCode C) m s s (m * m) (m * m) (m * m) +
    KernelGensW.time C m b s + TrivBW.time m k + SubBW.time C m s k + 100

/-- The cells allocated (and the scratch of the tests). -/
def alloc (m s b k : ℕ) : ℕ :=
  2 + PrimActW.alloc finPairActCode (pairEqCode C) m s s (m * m) (m * m) (m * m) +
    KernelGensW.alloc C m b s + k * m + citedPolyBound C.c (m + k)

/-! ### Monotonicity of the kernel costs -/

theorem kernelGens_time_mono_ms {n m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') :
    KernelGensW.time C n m s ≤ KernelGensW.time C n m' s' := by
  unfold KernelGensW.time HomStabW.time PermOne.time PairGensW.time PairGensW.stepTime
    BlockW.pairTime
  have h1 := RadicalRemovalW.PStabW.time_mono' (C := C) (show n + m ≤ n + m' by omega) hs hm
  have h2 := RestrListW.time_mono (le_refl n)
    (show (n + m) * (n + m) ≤ (n + m') * (n + m') from Nat.mul_le_mul (by omega) (by omega))
  have h3 : s * (9 * (n + m) + 25 + 11 + 6) ≤ s' * (9 * (n + m') + 25 + 11 + 6) :=
    Nat.mul_le_mul hs (by omega)
  omega

theorem kernelGens_alloc_mono_ms {n m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') :
    KernelGensW.alloc C n m s ≤ KernelGensW.alloc C n m' s' := by
  unfold KernelGensW.alloc HomStabW.alloc PermOne.alloc PairGensW.alloc
  have h1 := RadicalRemovalW.PStabW.alloc_mono' (C := C) (show n + m ≤ n + m' by omega) hs hm
  have h2 := RestrListW.alloc_mono (le_refl n)
    (show (n + m) * (n + m) ≤ (n + m') * (n + m') from Nat.mul_le_mul (by omega) (by omega))
  have h3 : s * (n + m + 1) ≤ s' * (n + m' + 1) := Nat.mul_le_mul hs (by omega)
  omega

/-- The kernel of `Ψ` has at most `(m + m²)²` generators. -/
theorem length_psiKer_le {m : ℕ} (T : List (Equiv.Perm (Fin m))) (b₁ b₂ : Fin m)
    (h : 0 < (KL90.orbitPts (KL90.pairRel O T) T [(b₁, b₂)] (m * m)).length) :
    (KL90.psiKer O T b₁ b₂ h).length ≤ (m + m * m) * (m + m * m) := by
  unfold KL90.psiKer
  have h1 := KL90.length_kernelGens_le O T (T.map (KL90.primAct (KL90.pairRel O T) T (b₁, b₂)
    (m * m) h))
  have h2 : (KL90.primPts (KL90.pairRel O T) T (b₁, b₂) (m * m) h).length ≤ m * m := by
    rw [PrimActW.primPts_eq_firstReps]
    refine (length_firstReps_le _ _).trans ?_
    rw [List.length_finRange]
    have := KL90.length_actOrbit_pairRel_le O T (b₁, b₂)
    unfold KL90.orbitPts; rw [List.length_map]; exact this
  exact h1.trans (Nat.mul_le_mul (by omega) (by omega))

/-- The start pair `(0, 1)`. -/
def p01 {m : ℕ} (h : 2 ≤ m) : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)

set_option maxHeartbeats 8000000 in
/-- **Part P**: the pair `(0, 1)` and the action `Ψ` on a minimal block system of its orbit. -/
theorem partP_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {m f : ℕ}
    {T : List (Equiv.Perm (Fin m))} (hm2 : 2 ≤ m) (hf : x.regs frontier = f)
    (hnn : x.regs nn = m) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hzero : x.regs zero = 0) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + 2 + PrimActW.alloc finPairActCode (pairEqCode C) m T.length T.length
      (m * m) (m * m) (m * m))) :
    ∃ y, ExecWithin w (partP C) x y (PrimActW.time finPairActCode (pairEqCode C) m T.length
        T.length (m * m) (m * m) (m * m) + 30) ∧
      (∀ h : 2 ≤ (KL90.orbitPts (KL90.pairRel O T) T [p01 hm2] (m * m)).length,
        y.regs t = 1 ∧
        y.regs mbv = (KL90.primPts (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega)).length ∧
        PermListAt w y.mem (y.regs pX)
          (T.map (KL90.primAct (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega)))
          (y.regs frontier)) ∧
      ((KL90.orbitPts (KL90.pairRel O T) T [p01 hm2] (m * m)).length < 2 → y.regs t = 0) ∧
      f + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + PrimActW.alloc finPairActCode
        (pairEqCode C) m T.length T.length (m * m) (m * m) (m * m) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ pp → q ≠ t → q ≠ frontier → q ≠ fcv → q ≠ pX →
        q ≠ mbv → y.regs q = x.regs q := by
  have fm : Fits w (m * m) := hfit.of_le (by
    have : m * m ≤ PrimActW.alloc finPairActCode (pairEqCode C) m T.length T.length
        (m * m) (m * m) (m * m) := by
      unfold PrimActW.alloc OrbitPtsW.alloc PtsOfW.alloc; omega
    omega)
  have ff2 : Fits w (f + 2) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hcap := KL90.length_actOrbit_pairRel_le O T (p01 hm2)
  have eP : PrimActW.time finPairActCode (pairEqCode C) m T.length (permListRep.size T) (m * m)
      (m * m) (m * m) = PrimActW.time finPairActCode (pairEqCode C) m T.length T.length (m * m)
      (m * m) (m * m) := rfl
  have eA : PrimActW.alloc finPairActCode (pairEqCode C) m T.length (permListRep.size T) (m * m)
      (m * m) (m * m) = PrimActW.alloc finPairActCode (pairEqCode C) m T.length T.length (m * m)
      (m * m) (m * m) := rfl
  unfold partP
  wram_exec [hf, hnn, hzero, hone, htwo]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by subst hy₁; wram_simp
  have hpp1 : y₁.regs c1 = f := by subst hy₁; wram_simp
  have hm0 : y₁.mem f = 0 := by subst hy₁; wram_simp
  have hm1 : y₁.mem (f + 1) = 1 := by subst hy₁; wram_simp
  have hpair : finPairRep.At w y₁.mem (y₁.regs c1) (p01 hm2) (f + 2) := by
    rw [hpp1]; exact ⟨le_refl _, hm0, hm1⟩
  have hT₁ : PermListAt w y₁.mem (x.regs pT) T (f + 2) := (hT.mono_mem m₁).mono (by omega)
  wram_call (PrimActW.exec finPairActCode (pairEqCode C) (X := fun N => Fin N × Fin N)
      (fun g q => rfl) (fun q => rfl) hw (y₁.comap (bnk C (hP C))) (N := m) (f := f + 2)
      (F := m * m) (S := T) (c := T) (x₀ := p01 hm2)
      (by show y₁.regs c6 = f + 2; subst hy₁; wram_simp)
      (by show y₁.regs c3 = m; subst hy₁; wram_simp)
      (by show y₁.regs c4 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs c5 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs c8 = m * m; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs c0) T (f + 2)
          have e : y₁.regs c0 = x.regs pT := by subst hy₁; wram_simp
          rw [e]; exact hT₁)
      hpair
      (by show PermListAt w y₁.mem (y₁.regs c2) T (f + 2)
          have e : y₁.regs c2 = x.regs pT := by subst hy₁; wram_simp
          rw [e]; exact hT₁)
      hcap (by show Fits w (f + 2 + PrimActW.alloc finPairActCode (pairEqCode C) m T.length
            T.length (m * m) (m * m) (m * m))
               exact hfit.of_le (by omega)))
    renamed (bnk_injective C (hP C)) with y₂ ⟨⟨hpos₂, hneg₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => bnk_ne C (hP C) j q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs c6 = v := ⟨_, rfl⟩
  have hF₂lo : f + 2 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hF₂hi : F₂ ≤ f + 2 + PrimActW.alloc finPairActCode (pairEqCode C) m T.length T.length
      (m * m) (m * m) (m * m) := by rw [← hF₂]; exact hhi₂
  obtain ⟨V9, hV9⟩ : ∃ v, y₂.regs c9 = v := ⟨_, rfl⟩
  obtain ⟨V7, hV7⟩ : ∃ v, y₂.regs c7 = v := ⟨_, rfl⟩
  obtain ⟨V15, hV15⟩ : ∃ v, y₂.regs c15 = v := ⟨_, rfl⟩
  wram_exec [hV9, hV7, hV15, hF₂]
  refine ⟨fun h => ?_, fun h => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₂ a (by omega), m₁ a ha], fun q hq e1 e2 e3 e4 e5 e6 => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hpos₂ h
    refine ⟨by wram_simp; rw [← hV9]; exact a1, by wram_simp; rw [← hV15]; exact a2, ?_⟩
    wram_simp; rw [← hV7, ← hF₂]; exact a3
  · wram_simp; rw [← hV9]; exact hneg₂ h
  · have a0 : q ≠ c0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ c1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ c2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ c3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ c4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have a5 : q ≠ c5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have a6 : q ≠ c6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have a8 : q ≠ c8 := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
    wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **Part K**: the kernel of the action given on generators and its triviality flag. -/
theorem partK_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {m b F : ℕ}
    {T : List (Equiv.Perm (Fin m))} {T3 : List (Equiv.Perm (Fin b))} (hf : x.regs frontier = F)
    (hnn : x.regs nn = m) (hmb : x.regs mbv = b) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hT : PermListAt w x.mem (x.regs pT) T F)
    (hX : PermListAt w x.mem (x.regs pX) T3 F)
    (hfit : Fits w (F + KernelGensW.alloc C m b (min T.length T3.length) +
      (KL90.kernelGens O T T3).length * m)) :
    ∃ y, ExecWithin w (partK C) x y (KernelGensW.time C m b (min T.length T3.length) +
        TrivBW.time m (KL90.kernelGens O T T3).length + 20) ∧
      PermListAt w y.mem (y.regs pK) (KL90.kernelGens O T T3) (y.regs frontier) ∧
      y.regs tf = (if KL90.trivB (KL90.kernelGens O T T3) = true then 1 else 0) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + KernelGensW.alloc C m b (min T.length T3.length) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ pK → q ≠ frontier → q ≠ tf → y.regs q = x.regs q := by
  unfold partK
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (KernelGensW.exec C hw (y₁.comap (bnk C (hK C))) (n := m) (m := b) (f := F)
      (S := T) (T := T3)
      (by show y₁.regs c6 = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs c2 = m; subst hy₁; wram_simp [hnn])
      (by show y₁.regs c3 = b; subst hy₁; wram_simp [hmb])
      (by show y₁.regs c4 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs c5 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs c0) T F
          have e : y₁.regs c0 = x.regs pT := by subst hy₁; wram_simp
          rw [e, em₁]; exact hT)
      (by show PermListAt w y₁.mem (y₁.regs c1) T3 F
          have e : y₁.regs c1 = x.regs pX := by subst hy₁; wram_simp
          rw [e, em₁]; exact hX)
      (hfit.of_le (by omega)))
    renamed (bnk_injective C (hK C)) with y₂ ⟨⟨hK₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => bnk_ne C (hK C) j q hq
  obtain ⟨PK, hPK⟩ : ∃ v, y₂.regs c7 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs c6 = v := ⟨_, rfl⟩
  have hK₂' : PermListAt w y₂.mem PK (KL90.kernelGens O T T3) F₁ := by
    rw [← hPK, ← hF₁]; exact hK₂
  have hPKlo : F ≤ PK := by rw [← hPK]; exact hlo₂
  have hF₁hi : F₁ ≤ F + KernelGensW.alloc C m b (min T.length T3.length) := by
    rw [← hF₁]; exact hhi₂
  have hF₁lo : F ≤ F₁ := by have := hK₂'.1; omega
  have y₂nn : y₂.regs nn = m := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [hnn]
  wram_exec [hPK, hF₁, y₂nn]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, htf₄, hmem₄, -, -, hframe₄⟩ :=
    TrivBW.exec_rename (bnk C (Lemma92W.hT C)) (bnk_injective C (Lemma92W.hT C)) y₃ (N := m) (f := F₁)
      (L := KL90.kernelGens O T T3)
      (by show PermListAt w y₃.mem (y₃.regs c0) _ F₁
          have e : y₃.regs c0 = PK := by subst hy₃; wram_simp
          rw [e, em₃]; exact hK₂')
      (by show y₃.regs c1 = m; subst hy₃; wram_simp)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun j => bnk_ne C (Lemma92W.hT C) j q hq
  have htf₄' : y₄.regs c2 = (if KL90.trivB (KL90.kernelGens O T T3) = true then 1 else 0) := htf₄
  wram_exec [htf₄']
  refine ⟨?_, by wram_simp, by wram_simp; rw [k₄ frontier (by simp)]; subst hy₃; wram_simp; omega,
    by wram_simp; rw [k₄ frontier (by simp)]; subst hy₃; wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₄, em₃, hmem₂ a ha, em₁], fun q hq e1 e2 e3 => ?_⟩
  · wram_simp
    rw [k₄ pK (by simp), k₄ frontier (by simp), hmem₄, em₃]
    subst hy₃; wram_simp; exact hK₂'
  · have a0 : q ≠ c0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ c1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ c2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ c3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ c4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have a5 : q ≠ c5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have a6 : q ≠ c6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    wram_simp
    rw [k₄ q hq]; subst hy₃; wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **Part S**: the inclusion test `subB O T K`; the answer `K` if it fails. -/
theorem partS_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {m F : ℕ}
    {T K : List (Equiv.Perm (Fin m))} (hf : x.regs frontier = F) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hT : PermListAt w x.mem (x.regs pT) T F) (hK : PermListAt w x.mem (x.regs pK) K F)
    (hfit : Fits w (F + citedPolyBound C.c (m + K.length))) :
    ∃ y, ExecWithin w (partS C) x y (SubBW.time C m T.length K.length + 20) ∧
      (KL90.subB O T K = true → y.regs flag = x.regs flag) ∧
      (KL90.subB O T K = false → y.regs flag = 1 ∧ y.regs res = x.regs pK) ∧
      y.regs frontier = F ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ flag → q ≠ res → q ≠ sf → q ≠ t →
        y.regs q = x.regs q := by
  have b1 : uS (C := C) ≠ uT := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b2 : uS (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b3 : uS (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b4 : uS (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b5 : uT (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b6 : uT (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b7 : uT (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b8 : uBeta (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b9 : uBeta (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b10 : uHalf (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  unfold partS
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have s₁ : ∀ q : Fin (32 + KB C), q.val < 32 → y₁.regs q = x.regs q := by
    intro q hq
    have e1 : ∀ j, bnk C (hU C) j ≠ q := fun j => bnk_ne C (hU C) j q hq
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hsf₂, hmem₂, -, -, -, -, -, hframe₂⟩ :=
    SubBW.exec_rename C (bnk C (hU C)) (bnk_injective C (hU C)) hw y₁ (S := T) (T := K) (f := F)
      (by show y₁.regs uFr = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs uBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs uHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs uS) T F
          rw [em₁]; subst hy₁; wram_simp; exact hT)
      (by show PermListAt w y₁.mem (y₁.regs uT) K F
          rw [em₁]; subst hy₁; wram_simp; exact hK)
      hfit
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = x.regs q :=
    fun q hq => by rw [hframe₂ q fun j => bnk_ne C (hU C) j q hq, s₁ q hq]
  have hsf₂' : y₂.regs uFlag = (if KL90.subB O T K = true then 1 else 0) := hsf₂
  by_cases hsub : KL90.subB O T K = true
  · have hs : y₂.regs uFlag = 1 := by rw [hsf₂', ite_eq_left_iff.2 (fun h => absurd hsub h)]
    wram_exec [hs, k₂ zero (by simp), hzero]
    refine ⟨fun _ => by wram_simp [k₂ flag (by simp)], fun h => absurd h (by simp [hsub]),
      by wram_simp [k₂ frontier (by simp), hf], fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
      fun q hq e1 e2 e3 e4 => by wram_simp; exact k₂ q hq⟩
  · have hs : y₂.regs uFlag = 0 := by rw [hsf₂', ite_eq_right_iff.2 (fun h => absurd h hsub)]
    wram_exec [hs, k₂ zero (by simp), hzero, k₂ one (by simp), hone, k₂ pK (by simp)]
    refine ⟨fun h => absurd h hsub, fun _ => ⟨by wram_simp, by wram_simp⟩,
      by wram_simp [k₂ frontier (by simp), hf], fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
      fun q hq e1 e2 e3 e4 => by wram_simp; exact k₂ q hq⟩

set_option maxHeartbeats 8000000 in
/-- **Lemma 9.2 on the word RAM.** With `T` (`PermListAt`, degree `m` in `nn`) at `pT` below the
frontier `f`, `radix w` and `w / 2` in `beta`, `half`, and `f + alloc` fitting a word, the program
sets `flag` to `0` if `lemma92 O T = none`, and to `1` with `Y` (`PermListAt`) at `res` if
`lemma92 O T = some Y`, within `time` instructions. Memory below `f` and the registers `pT`, `nn`,
`beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {m f : ℕ}
    {T : List (Equiv.Perm (Fin m))} (hf : x.regs frontier = f) (hnn : x.regs nn = m)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + alloc C m T.length (m * m) ((m + m * m) * (m + m * m)))) :
    ∃ y, ExecWithin w (program C) x y (time C m T.length (m * m) ((m + m * m) * (m + m * m))) ∧
      (match KL90.lemma92 O T with
        | none => y.regs flag = 0
        | some Y => y.regs flag = 1 ∧ PermListAt w y.mem (y.regs res) Y (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C m T.length (m * m) ((m + m * m) * (m + m * m)) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + KB C), q.val < 4 → y.regs q = x.regs q := by
  obtain ⟨k₀, hk₀⟩ : ∃ v, (m + m * m) * (m + m * m) = v := ⟨_, rfl⟩
  rw [hk₀] at hfit ⊢
  obtain ⟨AP, hAP⟩ : ∃ v, PrimActW.alloc finPairActCode (pairEqCode C) m T.length T.length
      (m * m) (m * m) (m * m) = v := ⟨_, rfl⟩
  obtain ⟨AK, hAK⟩ : ∃ v, KernelGensW.alloc C m (m * m) T.length = v := ⟨_, rfl⟩
  have hal : alloc C m T.length (m * m) k₀ = 2 + AP + AK + k₀ * m + citedPolyBound C.c (m + k₀) := by
    unfold alloc; rw [hAP, hAK]
  obtain ⟨TP, hTP⟩ : ∃ v, PrimActW.time finPairActCode (pairEqCode C) m T.length T.length
      (m * m) (m * m) (m * m) = v := ⟨_, rfl⟩
  obtain ⟨TK, hTK⟩ : ∃ v, KernelGensW.time C m (m * m) T.length = v := ⟨_, rfl⟩
  obtain ⟨TT, hTT⟩ : ∃ v, TrivBW.time m k₀ = v := ⟨_, rfl⟩
  obtain ⟨TS, hTS⟩ : ∃ v, SubBW.time C m T.length k₀ = v := ⟨_, rfl⟩
  have htm : time C m T.length (m * m) k₀ = TP + TK + TT + TS + 100 := by
    unfold time; rw [hTP, hTK, hTT, hTS]
  rw [hal] at hfit ⊢
  rw [htm]
  have f2 := PrimActW.fits_two hw
  have f0 : Fits w 0 := f2.of_le (by omega)
  have f1 : Fits w 1 := f2.of_le (by omega)
  unfold program
  by_cases hm2 : 2 ≤ m
  swap
  · have hL : KL90.lemma92 O T = none := by unfold KL90.lemma92; exact dite_eq_right hm2
    wram_exec [hnn]
    rw [hL]
    refine ⟨by wram_simp, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun q hq => ?_⟩
    have n1 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have n2 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have n3 : q ≠ two := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have n4 : q ≠ flag := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
    have n5 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    wram_simp
  have hL : KL90.lemma92 O T = KL90.lemma92Core O T ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    unfold KL90.lemma92; exact dite_eq_left hm2
  wram_exec [hnn]
  refine WP.name fun y₀ hy₀ => ?_
  have r₀ : ∀ q : Fin (32 + KB C), q.val < 5 → y₀.regs q = x.regs q := by
    intro q hq
    have n1 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have n2 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have n3 : q ≠ two := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have n4 : q ≠ flag := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
    subst hy₀; wram_simp
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  obtain ⟨y₁, hy₁, hpos₁, hneg₁, hlo₁, hhi₁, hm₁, hk₁⟩ :=
    partP_exec C hw y₀ (T := T) hm2 (by rw [r₀ frontier (by simp), hf])
      (by rw [r₀ nn (by simp), hnn]) (by rw [r₀ beta (by simp), hbeta])
      (by rw [r₀ half (by simp), hhalf]) (by subst hy₀; wram_simp) (by subst hy₀; wram_simp)
      (by subst hy₀; wram_simp) (by rw [r₀ pT (by simp), em₀]; exact hT)
      (by rw [hAP]; exact hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  rw [hTP] at hy₁
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₀]
  have g₁ : ∀ q : Fin (32 + KB C), q.val < 10 → q ≠ frontier → y₁.regs q = y₀.regs q :=
    fun q hq e => hk₁ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 10; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 12; omega)) e
      (Fin.ne_of_val_ne (by show q.val ≠ 11; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 13; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 14; omega))
  have y₁zero : y₁.regs zero = 0 := by rw [g₁ zero (by simp) (by simp)]; subst hy₀; wram_simp
  have y₁flag : y₁.regs flag = 0 := by rw [g₁ flag (by simp) (by simp)]; subst hy₀; wram_simp
  have hkeepF : ∀ (y : Data (32 + KB C)), (∀ q : Fin (32 + KB C), q.val < 4 → y.regs q = y₁.regs q) →
      ∀ q : Fin (32 + KB C), q.val < 4 → y.regs q = x.regs q := fun y hy q hq => by
    rw [hy q hq, g₁ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 4; omega)), r₀ q (by omega)]
  by_cases ho : 2 ≤ (KL90.orbitPts (KL90.pairRel O T) T [p01 hm2] (m * m)).length
  swap
  · have ht : y₁.regs t = 0 := hneg₁ (by omega)
    have hL' : KL90.lemma92 O T = none := by
      rw [hL]; unfold KL90.lemma92Core; exact dite_eq_right ho
    wram_exec [ht, y₁zero]
    rw [hL']
    refine ⟨by wram_simp [y₁flag], by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact m₁ a ha, hkeepF _ fun q hq => ?_⟩
    have n5 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    wram_simp
  obtain ⟨ht, hmb, hX⟩ := hpos₁ ho
  have hb : (KL90.primPts (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega)).length ≤ m * m := by
    rw [PrimActW.primPts_eq_firstReps]
    refine (length_firstReps_le _ _).trans ?_
    rw [List.length_finRange]
    unfold KL90.orbitPts; rw [List.length_map]
    exact KL90.length_actOrbit_pairRel_le O T (p01 hm2)
  have hlT3 : (T.map (KL90.primAct (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega))).length =
      T.length := by rw [List.length_map]
  have hpsi : KL90.psiKer O T ⟨0, by omega⟩ ⟨1, by omega⟩ (lt_of_lt_of_le (by norm_num) ho) =
      KL90.kernelGens O T (T.map (KL90.primAct (KL90.pairRel O T) T (p01 hm2) (m * m)
        (by omega))) := rfl
  have hpl := length_psiKer_le (O := O) T ⟨0, by omega⟩ ⟨1, by omega⟩ (lt_of_lt_of_le (by norm_num) ho)
  rw [hpsi, hk₀] at hpl
  have hKA := kernelGens_alloc_mono_ms C (n := m) hb (le_refl T.length)
  have hKT := kernelGens_time_mono_ms C (n := m) hb (le_refl T.length)
  rw [hAK] at hKA; rw [hTK] at hKT
  have one' : (1 : ℕ) ≠ 0 := by omega
  wram_exec [ht, y₁zero]
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hX hlo₁ hhi₁
  obtain ⟨y₂, hy₂, hK₂, htf₂, hlo₂, hhi₂, hm₂, hk₂⟩ :=
    partK_exec C hw y₁ (T := T) hF₁ (by rw [g₁ nn (by simp) (by simp), r₀ nn (by simp), hnn]) hmb
      (by rw [g₁ beta (by simp) (by simp), r₀ beta (by simp), hbeta])
      (by rw [g₁ half (by simp) (by simp), r₀ half (by simp), hhalf])
      (by rw [g₁ pT (by simp) (by simp), r₀ pT (by simp)]
          exact (hT.mono_mem m₁).mono (by omega))
      hX
      (by rw [hlT3, min_self]
          have := Nat.mul_le_mul_right m hpl
          exact hfit.of_le (by omega))
  have hminK : KernelGensW.time C m (KL90.primPts (KL90.pairRel O T) T (p01 hm2) (m * m)
      (by omega)).length (min T.length (T.map (KL90.primAct (KL90.pairRel O T) T (p01 hm2) (m * m)
      (by omega))).length) = KernelGensW.time C m (KL90.primPts (KL90.pairRel O T) T (p01 hm2)
      (m * m) (by omega)).length T.length := by rw [hlT3, min_self]
  refine WP.of_execWithin hy₂ ?_
  rw [hlT3, min_self] at hy₂ hhi₂
  have hcore : KL90.lemma92 O T = if KL90.trivB (KL90.kernelGens O T (T.map (KL90.primAct
      (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega)))) || KL90.subB O T (KL90.kernelGens O T
      (T.map (KL90.primAct (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega))))
      then none else some (KL90.kernelGens O T (T.map (KL90.primAct (KL90.pairRel O T) T
      (p01 hm2) (m * m) (by omega)))) := by
    rw [hL]; unfold KL90.lemma92Core; exact dite_eq_left ho
  have hTTm := SolW.trivB_time_mono m hpl
  have hSc := SubBW.time_mono C (le_refl m) (le_refl T.length) hpl
  rw [hTT] at hTTm; rw [hTS] at hSc
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), m₁ a ha]
  have g₂ : ∀ q : Fin (32 + KB C), q.val < 10 → q ≠ frontier → y₂.regs q = y₀.regs q :=
    fun q hq e => by
      rw [hk₂ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 15; omega)) e
        (Fin.ne_of_val_ne (by show q.val ≠ 16; omega)), g₁ q hq e]
  have y₂zero : y₂.regs zero = 0 := by rw [g₂ zero (by simp) (by simp)]; subst hy₀; wram_simp
  have y₂flag : y₂.regs flag = 0 := by rw [g₂ flag (by simp) (by simp)]; subst hy₀; wram_simp
  have hkeep₂ : ∀ q : Fin (32 + KB C), q.val < 4 → y₂.regs q = y₁.regs q := fun q hq => by
    rw [g₂ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 4; omega)),
      g₁ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 4; omega))]
  by_cases htr : KL90.trivB (KL90.kernelGens O T (T.map (KL90.primAct (KL90.pairRel O T) T
      (p01 hm2) (m * m) (by omega)))) = true
  · have htf : y₂.regs tf = 1 := by rw [htf₂, ite_eq_left_iff.2 (fun h => absurd htr h)]
    have hL' : KL90.lemma92 O T = none := by rw [hcore, htr, Bool.true_or]; rfl
    wram_exec [htf, y₂zero]
    rw [hL']
    refine ⟨by wram_simp [y₂flag], by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact m₂ a ha, hkeepF _ fun q hq => ?_⟩
    have n5 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    wram_simp; exact hkeep₂ q hq
  have htf : y₂.regs tf = 0 := by rw [htf₂, ite_eq_right_iff.2 (fun h => absurd h htr)]
  have hc₁ := membership_citedPolyBound_le C.c (show m + (KL90.kernelGens O T (T.map
    (KL90.primAct (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega)))).length ≤ m + k₀ by omega)
  wram_exec [htf, y₂zero]
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at hK₂ hlo₂ hhi₂
  obtain ⟨y₃, hy₃, hsub₃, hnsub₃, hfr₃, hm₃, hk₃⟩ :=
    partS_exec C hw y₂ (T := T) hF₂
      (by rw [hkeep₂ beta (by simp), g₁ beta (by simp) (by simp), r₀ beta (by simp), hbeta])
      (by rw [hkeep₂ half (by simp), g₁ half (by simp) (by simp), r₀ half (by simp), hhalf])
      y₂zero (by rw [g₂ one (by simp) (by simp)]; subst hy₀; wram_simp)
      (by rw [hkeep₂ pT (by simp), g₁ pT (by simp) (by simp), r₀ pT (by simp)]
          exact (hT.mono_mem m₂).mono (by omega))
      hK₂ (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  have hkeep₃ : ∀ q : Fin (32 + KB C), q.val < 4 → y₃.regs q = y₁.regs q := fun q hq => by
    rw [hk₃ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 5; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 6; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 17; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 12; omega)), hkeep₂ q hq]
  by_cases hsub : KL90.subB O T (KL90.kernelGens O T (T.map (KL90.primAct (KL90.pairRel O T) T
      (p01 hm2) (m * m) (by omega)))) = true
  · have hL' : KL90.lemma92 O T = none := by rw [hcore, hsub, Bool.or_true]; rfl
    rw [hL']
    refine ⟨by omega, by rw [hsub₃ hsub, y₂flag], by omega, by omega,
      fun a ha => by rw [hm₃ a (by omega), m₂ a ha], hkeepF _ hkeep₃⟩
  · have hsubF : KL90.subB O T (KL90.kernelGens O T (T.map (KL90.primAct (KL90.pairRel O T) T
        (p01 hm2) (m * m) (by omega)))) = false := by simpa using hsub
    have hL' : KL90.lemma92 O T = some (KL90.kernelGens O T (T.map (KL90.primAct
        (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega)))) := by
      rw [hcore]
      have : (KL90.trivB (KL90.kernelGens O T (T.map (KL90.primAct (KL90.pairRel O T) T
          (p01 hm2) (m * m) (by omega)))) || KL90.subB O T (KL90.kernelGens O T (T.map
          (KL90.primAct (KL90.pairRel O T) T (p01 hm2) (m * m) (by omega))))) = false := by
        rw [hsubF, Bool.or_false]; simpa using htr
      rw [this]; rfl
    rw [hL']
    obtain ⟨hfl₃, hres₃⟩ := hnsub₃ hsubF
    refine ⟨by omega, ⟨hfl₃, ?_⟩, by omega, by omega,
      fun a ha => by rw [hm₃ a (by omega), m₂ a ha], hkeepF _ hkeep₃⟩
    rw [hres₃, hfr₃]
    exact hK₂.mono_mem fun a ha => hm₃ a ha

end Lemma92W

end ShortestVectorLIP.WordRAM.KL90W
