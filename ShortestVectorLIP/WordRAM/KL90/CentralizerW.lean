import ShortestVectorLIP.WordRAM.KL90.StabRelW
import ShortestVectorLIP.WordRAM.KL90.FirstRepsW
import ShortestVectorLIP.WordRAM.KL90.ActKernelW
import ShortestVectorLIP.WordRAM.KL90.ConjActW
import ShortestVectorLIP.WordRAM.KL90.SolNormCodes

/-!
# [KL90] stage W2 on the word RAM: the centralizer of a normalized subgroup

The centralizer code of SOL-NORM (`CentralizerCodeW`, `WordRAM/KL90/SolNormCodes.lean`):
`centralizerGens O S H` of `Algorithm/KL90/Centralizer.lean` (Luk93, Prop. 7.3), computed exactly
(same lists, same order, same oracle calls) by

1. the class representatives `classReps O S H = firstReps (stabRel O H) (finRange n)`
   (`classReps_eq_firstReps`; `FirstRepsW` with the test `stabEqCode C` of `StabRelW.lean`);
2. the kernel `K = gammaKernel O S H` of the action on the classes (`ActKernelW` with `finActCode`
   and `stabEqCode C`; `actKernel_eq`);
3. the images `K.map (chi H)` (`ConjActW` in mode `0`, `map_chi_eq`);
4. `kernelGens O K (K.map (chi H))` (`KernelGensW`), which is `centralizerGens O S H` by definition.

The program reads only the code of the membership oracle `C`: one fixed program. No result of the
paper is proved here.

## Main definitions and results

* `monoEnv3`: the monotone envelope of a bound in three arguments (`le_monoEnv3`,
  `monoEnv3_mono`, `monoEnv3_le`);
* `CentralizerW.program C` (`32 + KB C` registers: `pS 0, pH 1, nn 2, beta 3, half 4, frontier 5,
  res 6`, one shared bank at `32`), `CentralizerW.exec`, with `time`/`alloc` in the degree, `|S|`,
  `|H|`, the number of classes and `|K|`;
* `centralizerCodeOf C : CentralizerCodeW O` (bound `CentralizerW.bound C`, the envelope of
  `time + alloc` over at most `n` classes and `|K| ≤ (2n)²`), `centralizerCodeOf_code`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90 PairStabW

/-! ### Monotone envelopes in three arguments -/

/-- The monotone envelope of a bound in three size arguments. -/
def monoEnv3 (T : ℕ → ℕ → ℕ → ℕ) (n s h : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun a => (Finset.range (s + 1)).sup fun b =>
    (Finset.range (h + 1)).sup fun c => T a b c

/-- A term of a supremum over `range (n + 1)`. -/
theorem le_sup_range {T : ℕ → ℕ} {a n : ℕ} (h : a ≤ n) : T a ≤ (Finset.range (n + 1)).sup T :=
  Finset.le_sup (f := T) (Finset.mem_range.2 (by omega))

theorem le_monoEnv3 (T : ℕ → ℕ → ℕ → ℕ) (n s h : ℕ) : T n s h ≤ monoEnv3 T n s h := by
  unfold monoEnv3
  refine le_trans ?_ (le_sup_range (T := fun a => (Finset.range (s + 1)).sup fun b =>
    (Finset.range (h + 1)).sup fun c => T a b c) (le_refl n))
  refine le_trans ?_ (le_sup_range (T := fun b => (Finset.range (h + 1)).sup fun c => T n b c)
    (le_refl s))
  exact le_sup_range (T := fun c => T n s c) (le_refl h)

theorem monoEnv3_mono (T : ℕ → ℕ → ℕ → ℕ) {n n' s s' h h' : ℕ} (hn : n ≤ n') (hs : s ≤ s')
    (hh : h ≤ h') : monoEnv3 T n s h ≤ monoEnv3 T n' s' h' := by
  unfold monoEnv3
  refine Finset.sup_le fun a ha => Finset.sup_le fun b hb => Finset.sup_le fun c hc => ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  have hc' := Finset.mem_range.1 hc
  refine le_trans ?_ (le_sup_range (T := fun a => (Finset.range (s' + 1)).sup fun b =>
    (Finset.range (h' + 1)).sup fun c => T a b c) (show a ≤ n' by omega))
  refine le_trans ?_ (le_sup_range (T := fun b => (Finset.range (h' + 1)).sup fun c => T a b c)
    (show b ≤ s' by omega))
  exact le_sup_range (T := fun c => T a b c) (show c ≤ h' by omega)

/-- A bound monotone in all arguments bounds the envelope. -/
theorem monoEnv3_le (T P : ℕ → ℕ → ℕ → ℕ)
    (hP : ∀ {a a' b b' c c'}, a ≤ a' → b ≤ b' → c ≤ c' → P a b c ≤ P a' b' c')
    (hTP : ∀ a b c, T a b c ≤ P a b c) (n s h : ℕ) : monoEnv3 T n s h ≤ P n s h := by
  unfold monoEnv3
  refine Finset.sup_le fun a ha => Finset.sup_le fun b hb => Finset.sup_le fun c hc => ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  have hc' := Finset.mem_range.1 hc
  exact (hTP a b c).trans (hP (by omega) (by omega) (by omega))

/-- Raising the instruction bound of an execution. -/
theorem execWithin_mono_time {r w T T' : ℕ} {c : Code .standard r} {x y : Data r}
    (h : ExecWithin w c x y T) (hT : T ≤ T') : ExecWithin w c x y T' :=
  let ⟨k, hk, he⟩ := h
  ⟨k, hk.trans hT, he⟩

/-! ### Level F -/

/-- **The kernel `K` in the form computed by `ActKernelW`** (from the first representatives). -/
theorem kernelGens_inducedFunA_eq_gammaKernel (O : MembershipOracle) {n : ℕ}
    (S H : List (Equiv.Perm (Fin n))) :
    KL90.kernelGens O S (S.map fun g => KL90.permOfFn (inducedFunA (fun g x => g x)
      (KL90.stabRel O H) (firstReps (KL90.stabRel O H) (List.finRange n)) g)) =
      gammaKernel O S H := by
  rw [actKernel_eq O (fun g x => g x) (fun g x => (Equiv.Perm.smul_def g x).symm),
    ← classReps_eq_firstReps]
  rfl

/-- The number of classes is at most the degree. -/
theorem length_classReps_le (O : MembershipOracle) {n : ℕ} (S H : List (Equiv.Perm (Fin n))) :
    (classReps O S H).length ≤ n := by
  rw [classReps_eq_firstReps]
  exact (length_firstReps_le _ _).trans (by rw [List.length_finRange])

/-- `K` has at most `(2n)²` generators. -/
theorem length_gammaKernel_le (O : MembershipOracle) {n : ℕ} (S H : List (Equiv.Perm (Fin n))) :
    (gammaKernel O S H).length ≤ (n + n) * (n + n) := by
  unfold gammaKernel actKernel
  have h1 := length_kernelGens_le O S (actImages (stabRel O H) (classReps O S H) S)
  have h2 := length_classReps_le O S H
  have h3 : (n + (classReps O S H).length) * (n + (classReps O S H).length) ≤ (n + n) * (n + n) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

namespace CentralizerW

variable {O : MembershipOracle}

/-! ### Registers -/

/-- The size of the register file of `ActKernelW` for the class test. -/
abbrev AK (C : MembershipCode O) : ℕ :=
  16 + (48 + ActOrbitW.bk finActCode (stabEqCode C)) + (16 + KernelGensW.bk C)

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) : ℕ :=
  max (32 + (stabEqCode C).r) (max (AK C) (max 96 (16 + KernelGensW.bk C)))

theorem hF (C : MembershipCode O) : 32 + (stabEqCode C).r ≤ KB C := le_max_left _ _
theorem hA (C : MembershipCode O) : AK C ≤ KB C :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem hC (C : MembershipCode O) : 96 ≤ KB C :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem hK (C : MembershipCode O) : 16 + KernelGensW.bk C ≤ KB C :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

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

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the generators `H` (kept). -/
abbrev pH : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the address of `centralizerGens O S H`. -/
abbrev res : Fin (32 + M) := ⟨6, by omega⟩
/-- The class representatives. -/
abbrev pR : Fin (32 + M) := ⟨7, by omega⟩
/-- The kernel `K`. -/
abbrev pK : Fin (32 + M) := ⟨8, by omega⟩
/-- The images `K.map (chi H)`. -/
abbrev pX : Fin (32 + M) := ⟨9, by omega⟩
/-- Constant zero (the mode of `ConjActW`). -/
abbrev zero : Fin (32 + M) := ⟨10, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `0`. -/
abbrev b0 : Fin (32 + KB C) := ⟨32, by have := hC C; omega⟩
/-- Bank register `1`. -/
abbrev b1 : Fin (32 + KB C) := ⟨33, by have := hC C; omega⟩
/-- Bank register `2`. -/
abbrev b2 : Fin (32 + KB C) := ⟨34, by have := hC C; omega⟩
/-- Bank register `3`. -/
abbrev b3 : Fin (32 + KB C) := ⟨35, by have := hC C; omega⟩
/-- Bank register `4`. -/
abbrev b4 : Fin (32 + KB C) := ⟨36, by have := hC C; omega⟩
/-- Bank register `5`. -/
abbrev b5 : Fin (32 + KB C) := ⟨37, by have := hC C; omega⟩
/-- Bank register `6`. -/
abbrev b6 : Fin (32 + KB C) := ⟨38, by have := hC C; omega⟩
/-- Bank register `7`. -/
abbrev b7 : Fin (32 + KB C) := ⟨39, by have := hC C; omega⟩

end BRegs

/-! ### The program -/

variable (C : MembershipCode O)

/-- **The centralizer of a normalized subgroup** (Luk93, Prop. 7.3): the class representatives,
the kernel `K` of the action on the classes, its images under `χ`, and the kernel of `χ` on `K`. -/
def program : Code .standard (32 + KB C) := ram[
  zero ← #0;
  b0 ← pH; b1 ← nn; b2 ← beta; b3 ← half; b4 ← frontier;
  ⟪(FirstRepsW.program (stabEqCode C)).rename (bnk C (hF C))⟫; pR ← b5; frontier ← b4;
  b0 ← pS; b1 ← pR; b2 ← pH; b3 ← nn; b4 ← beta; b5 ← half; b6 ← frontier;
  ⟪(ActKernelW.program finActCode (stabEqCode C) C).rename (bnk C (hA C))⟫; pK ← b7;
  frontier ← b6;
  b0 ← pK; b1 ← pH; b2 ← nn; b3 ← zero; b4 ← frontier;
  ⟪ConjActW.program.rename (bnk C (hC C))⟫; pX ← b5; frontier ← b4;
  b0 ← pK; b1 ← pX; b2 ← nn; b3 ← nn; b4 ← beta; b5 ← half; b6 ← frontier;
  ⟪(KernelGensW.program C).rename (bnk C (hK C))⟫; res ← b7; frontier ← b6 ]

/-- The instruction bound for degree `n`, `s = |S|`, `h = |H|`, `m` classes and `k = |K|`. -/
def time (n s h m k : ℕ) : ℕ :=
  FirstRepsW.time (stabEqCode C) n h + ActKernelW.time finActCode (stabEqCode C) C n s m h 0 +
    ConjActW.time n h k + KernelGensW.time C n n k + 60

/-- The cells allocated. -/
def alloc (n s h m k : ℕ) : ℕ :=
  FirstRepsW.alloc (stabEqCode C) n h + ActKernelW.alloc finActCode (stabEqCode C) C n s m h 0 +
    ConjActW.alloc n h k + KernelGensW.alloc C n n k

set_option maxHeartbeats 16000000 in
/-- **The centralizer of a normalized subgroup on the word RAM.** With `S`, `H` (`PermListAt`,
degree `n` in `nn`) at `pS`, `pH` below the frontier `f`, `radix w` and `w / 2` in `beta`, `half`,
and `f + alloc` fitting a word (at the number of classes `|classReps O S H|` and `|K|`,
`K = gammaKernel O S H`), the program writes `centralizerGens O S H` (`PermListAt`) at the address
in `res` within `time` instructions. Memory below `f` and the registers `0–4` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n f : ℕ}
    {S H : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hH : PermListAt w x.mem (x.regs pH) H f)
    (hfit : Fits w (f + alloc C n S.length H.length (classReps O S H).length
      (gammaKernel O S H).length)) :
    ∃ y, ExecWithin w (program C) x y (time C n S.length H.length (classReps O S H).length
        (gammaKernel O S H).length) ∧
      PermListAt w y.mem (y.regs res) (centralizerGens O S H) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C n S.length H.length
        (classReps O S H).length (gammaKernel O S H).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + KB C), q.val < 5 → y.regs q = x.regs q := by
  obtain ⟨m, hm⟩ : ∃ v, (classReps O S H).length = v := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ v, (gammaKernel O S H).length = v := ⟨_, rfl⟩
  rw [hm, hkk] at hfit ⊢
  have hreps : firstReps (KL90.stabRel O H) (List.finRange n) = classReps O S H :=
    (classReps_eq_firstReps O S H).symm
  have hmr : (firstReps (KL90.stabRel O H) (List.finRange n)).length = m := by rw [hreps, hm]
  obtain ⟨TF, hTF⟩ : ∃ v, FirstRepsW.time (stabEqCode C) n H.length = v := ⟨_, rfl⟩
  obtain ⟨AF, hAF⟩ : ∃ v, FirstRepsW.alloc (stabEqCode C) n H.length = v := ⟨_, rfl⟩
  obtain ⟨TA, hTA⟩ : ∃ v, ActKernelW.time finActCode (stabEqCode C) C n S.length m H.length 0 = v :=
    ⟨_, rfl⟩
  obtain ⟨AA, hAA⟩ : ∃ v, ActKernelW.alloc finActCode (stabEqCode C) C n S.length m H.length 0 = v :=
    ⟨_, rfl⟩
  obtain ⟨TC, hTC⟩ : ∃ v, ConjActW.time n H.length kk = v := ⟨_, rfl⟩
  obtain ⟨AC, hAC⟩ : ∃ v, ConjActW.alloc n H.length kk = v := ⟨_, rfl⟩
  obtain ⟨TK, hTK⟩ : ∃ v, KernelGensW.time C n n kk = v := ⟨_, rfl⟩
  obtain ⟨AK', hAK'⟩ : ∃ v, KernelGensW.alloc C n n kk = v := ⟨_, rfl⟩
  have htime : time C n S.length H.length m kk = TF + TA + TC + TK + 60 := by
    unfold time; rw [hTF, hTA, hTC, hTK]
  have halloc : alloc C n S.length H.length m kk = AF + AA + AC + AK' := by
    unfold alloc; rw [hAF, hAA, hAC, hAK']
  rw [htime]
  rw [halloc] at hfit ⊢
  have hAF2 : 2 * n + 1 ≤ AF := by rw [← hAF]; unfold FirstRepsW.alloc; omega
  have f0 : Fits w 0 := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  -- the class representatives
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have a₁ : y₁.regs b4 = f := by subst hy₁; wram_simp [hf]
  have a₂ : y₁.regs b1 = n := by subst hy₁; wram_simp [hnn]
  have a₃ : y₁.regs b2 = radix w := by subst hy₁; wram_simp [hbeta]
  have a₄ : y₁.regs b3 = w / 2 := by subst hy₁; wram_simp [hhalf]
  have a₅ : PermListAt w y₁.mem (y₁.regs b0) H f := by
    have e : y₁.regs b0 = x.regs pH := by subst hy₁; wram_simp
    rw [em₁, e]; exact hH
  have a₆ : Fits w (f + FirstRepsW.alloc (stabEqCode C) n (permListRep.size H)) := by
    show Fits w (f + FirstRepsW.alloc (stabEqCode C) n H.length)
    rw [hAF]; exact hfit.of_le (by omega)
  have s₁ : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ zero → q ≠ b0 → q ≠ b1 → q ≠ b2 → q ≠ b3 →
      q ≠ b4 → y₁.regs q = x.regs q := by
    intro q hq e0 e1 e2 e3 e4 e5
    subst hy₁; wram_simp
  wram_call (FirstRepsW.exec (stabEqCode C) hw (y₁.comap (bnk C (hF C))) (N := n) (f := f)
      (c := H) a₁ a₂ a₃ a₄ a₅ a₆)
    renamed (bnk_injective C (hF C)) with y₂ ⟨⟨hres₂, hR₂, hfr₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hR₂' : PtsAt finRep w y₂.mem f (firstReps (KL90.stabRel O H) (List.finRange n))
      (f + 2 * n + 1) := by rw [← hfr₂]; exact hR₂
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => bnk_ne C (hF C) j q hq
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have g₂ : ∀ q : Fin (32 + KB C), q.val < 5 → y₂.regs q = x.regs q := by
    intro q hq
    rw [k₂ q (by omega)]
    exact s₁ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 10; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 32; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 33; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 34; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 35; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 36; omega))
  have hres₂' : y₂.regs b5 = f := hres₂
  have hfr₂' : y₂.regs b4 = f + 2 * n + 1 := hfr₂
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp)]; subst hy₁; wram_simp
  wram_exec [hres₂', hfr₂', g₂ pS (by simp), g₂ pH (by simp), g₂ nn (by simp), g₂ beta (by simp),
    g₂ half (by simp), hnn, hbeta, hhalf]
  -- the kernel `K`
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have m₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [em₃, m₂ a ha]
  have c₁ : y₃.regs b6 = f + 2 * n + 1 := by subst hy₃; wram_simp
  have c₂ : y₃.regs b3 = n := by subst hy₃; wram_simp
  have c₃ : y₃.regs b4 = radix w := by subst hy₃; wram_simp
  have c₄ : y₃.regs b5 = w / 2 := by subst hy₃; wram_simp
  have c₅ : PermListAt w y₃.mem (y₃.regs b0) S (f + 2 * n + 1) := by
    have e : y₃.regs b0 = x.regs pS := by subst hy₃; wram_simp
    rw [e]; exact (hS.mono_mem m₃).mono (by omega)
  have c₆ : PtsAt finRep w y₃.mem (y₃.regs b1) (firstReps (KL90.stabRel O H) (List.finRange n))
      (f + 2 * n + 1) := by
    have e : y₃.regs b1 = f := by subst hy₃; wram_simp
    rw [e, em₃]; exact hR₂'
  have c₇ : permListRep.At w y₃.mem (y₃.regs b2) H (f + 2 * n + 1) := by
    have e : y₃.regs b2 = x.regs pH := by subst hy₃; wram_simp
    show PermListAt w y₃.mem (y₃.regs b2) H (f + 2 * n + 1)
    rw [e]; exact (hH.mono_mem m₃).mono (by omega)
  have c₈ : Fits w (f + 2 * n + 1 + ActKernelW.alloc finActCode (stabEqCode C) C n S.length
      (firstReps (KL90.stabRel O H) (List.finRange n)).length (permListRep.size H) 0) := by
    show Fits w (f + 2 * n + 1 + ActKernelW.alloc finActCode (stabEqCode C) C n S.length
      (firstReps (KL90.stabRel O H) (List.finRange n)).length H.length 0)
    rw [hmr, hAA]; exact hfit.of_le (by omega)
  have s₃ : ∀ q : Fin (32 + KB C), q.val < 5 → y₃.regs q = x.regs q := by
    intro q hq
    have e1 : q ≠ pR := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have e2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
    have e3 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have e4 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have e5 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have e6 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have e7 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have e8 : q ≠ b5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have e9 : q ≠ b6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    subst hy₃; wram_simp
    exact g₂ q hq
  have y₃zero : y₃.regs zero = 0 := by subst hy₃; wram_simp [y₂zero]
  wram_call (ActKernelW.exec finActCode (stabEqCode C) C hw (y₃.comap (bnk C (hA C))) (N := n)
      (f := f + 2 * n + 1) (S := S) (c := H)
      (pts := firstReps (KL90.stabRel O H) (List.finRange n)) (s := 0) c₁ c₂ c₃ c₄ c₅ c₆ c₇
      (fun _ _ => rfl) c₈)
    renamed (bnk_injective C (hA C)) with y₄ ⟨⟨hK₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨PK, hPK⟩ : ∃ v, y₄.regs b7 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs b6 = v := ⟨_, rfl⟩
  have hK₄' : PermListAt w y₄.mem PK (gammaKernel O S H) F₂ := by
    rw [← hPK, ← hF₂, ← kernelGens_inducedFunA_eq_gammaKernel O S H]; exact hK₄
  have hF₂lo : f + 2 * n + 1 ≤ F₂ := by rw [← hF₂]; exact hlo₄
  have hF₂hi : F₂ ≤ f + 2 * n + 1 + AA := by
    rw [← hF₂, ← hAA, ← hmr]; exact hhi₄
  have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun j => bnk_ne C (hA C) j q hq
  have m₄ : ∀ a < f + 2 * n + 1, y₄.mem a = y₃.mem a := hmem₄
  have hKlen : (gammaKernel O S H).length = kk := hkk
  wram_exec [hPK, hF₂, k₄ zero (by simp), y₃zero, k₄ pH (by simp), s₃ pH (by simp),
    k₄ nn (by simp), s₃ nn (by simp), hnn]
  -- the images under `χ`
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have m₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [em₅, m₄ a (by omega), m₃ a ha]
  have d₁ : y₅.regs b4 = F₂ := by subst hy₅; wram_simp
  have d₂ : y₅.regs b2 = n := by subst hy₅; wram_simp
  have d₃ : y₅.regs b3 = 0 := by subst hy₅; wram_simp
  have d₄ : PermListAt w y₅.mem (y₅.regs b0) (gammaKernel O S H) F₂ := by
    have e : y₅.regs b0 = PK := by subst hy₅; wram_simp
    rw [e, em₅]; exact hK₄'
  have d₅ : PermListAt w y₅.mem (y₅.regs b1) H F₂ := by
    have e : y₅.regs b1 = x.regs pH := by subst hy₅; wram_simp
    rw [e]; exact (hH.mono_mem m₅).mono (by omega)
  have d₆ : Fits w (F₂ + ConjActW.alloc n H.length (gammaKernel O S H).length) := by
    rw [hKlen, hAC]; exact hfit.of_le (by omega)
  have s₅ : ∀ q : Fin (32 + KB C), q.val < 5 → y₅.regs q = x.regs q := by
    intro q hq
    have e1 : q ≠ pK := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have e2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
    have e3 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have e4 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have e5 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have e6 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have e7 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    subst hy₅; wram_simp
    rw [k₄ q (by omega)]
    exact s₃ q hq
  wram_call (ConjActW.exec hw (y₅.comap (bnk C (hC C))) (n := n) (f := F₂) (M₀ := 0)
      (T := gammaKernel O S H) (A := H) d₁ d₂ d₃ d₄ d₅ d₆)
    renamed (bnk_injective C (hC C)) with y₆ ⟨⟨hX₆, hlo₆, hhi₆, hmem₆, -, -, -, -⟩, hout₆⟩
  obtain ⟨PX, hPX⟩ : ∃ v, y₆.regs b5 = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₆.regs b4 = v := ⟨_, rfl⟩
  have hX₆' : PermListAt w y₆.mem PX ((gammaKernel O S H).map (chi H)) F₃ := by
    rw [← hPX, ← hF₃, map_chi_eq]; exact hX₆
  have hPXlo : F₂ ≤ PX := by rw [← hPX]; exact hlo₆
  have hF₃lo : F₂ ≤ F₃ := by have := hX₆'.1; omega
  have hF₃hi : F₃ ≤ F₂ + AC := by rw [← hF₃, ← hAC, ← hKlen]; exact hhi₆
  have k₆ : ∀ q : Fin (32 + KB C), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun j => bnk_ne C (hC C) j q hq
  have m₆ : ∀ a < F₂, y₆.mem a = y₅.mem a := hmem₆
  have y₆pK : y₆.regs pK = PK := by rw [k₆ pK (by simp)]; subst hy₅; wram_simp
  wram_exec [hPX, hF₃, y₆pK, k₆ nn (by simp), s₅ nn (by simp), hnn, k₆ beta (by simp),
    s₅ beta (by simp), hbeta, k₆ half (by simp), s₅ half (by simp), hhalf]
  -- the kernel of `χ` on `K`
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have hlenX : min (gammaKernel O S H).length ((gammaKernel O S H).map (chi H)).length = kk := by
    rw [List.length_map, min_self, hKlen]
  have l₁ : y₇.regs b6 = F₃ := by subst hy₇; wram_simp
  have l₂ : y₇.regs b2 = n := by subst hy₇; wram_simp
  have l₃ : y₇.regs b3 = n := by subst hy₇; wram_simp
  have l₄ : y₇.regs b4 = radix w := by subst hy₇; wram_simp
  have l₅ : y₇.regs b5 = w / 2 := by subst hy₇; wram_simp
  have l₆ : PermListAt w y₇.mem (y₇.regs b0) (gammaKernel O S H) F₃ := by
    have e : y₇.regs b0 = PK := by subst hy₇; wram_simp
    rw [e, em₇]; exact (hK₄'.mono_mem fun a ha => by rw [m₆ a ha, em₅]).mono hF₃lo
  have l₇ : PermListAt w y₇.mem (y₇.regs b1) ((gammaKernel O S H).map (chi H)) F₃ := by
    have e : y₇.regs b1 = PX := by subst hy₇; wram_simp
    rw [e, em₇]; exact hX₆'
  have l₈ : Fits w (F₃ + KernelGensW.alloc C n n
      (min (gammaKernel O S H).length ((gammaKernel O S H).map (chi H)).length)) := by
    rw [hlenX, hAK']; exact hfit.of_le (by omega)
  have s₇ : ∀ q : Fin (32 + KB C), q.val < 5 → y₇.regs q = x.regs q := by
    intro q hq
    have e1 : q ≠ pX := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have e2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
    have e3 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have e4 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have e5 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have e6 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have e7 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have e8 : q ≠ b5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have e9 : q ≠ b6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    subst hy₇; wram_simp
    rw [k₆ q (by omega)]
    exact s₅ q hq
  wram_call (KernelGensW.exec C hw (y₇.comap (bnk C (hK C))) (n := n) (m := n) (f := F₃)
      (S := gammaKernel O S H) (T := (gammaKernel O S H).map (chi H)) l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)
    renamed (bnk_injective C (hK C)) with y₈ ⟨⟨hZ₈, hlo₈, hhi₈, hmem₈, -, -, -, -, -, -⟩, hout₈⟩
  obtain ⟨PZ, hPZ⟩ : ∃ v, y₈.regs b7 = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₈.regs b6 = v := ⟨_, rfl⟩
  have hZ₈' : PermListAt w y₈.mem PZ (centralizerGens O S H) F₄ := by
    rw [← hPZ, ← hF₄]; exact hZ₈
  have hPZlo : F₃ ≤ PZ := by rw [← hPZ]; exact hlo₈
  have hF₄lo : F₃ ≤ F₄ := by have := hZ₈'.1; omega
  have hF₄hi : F₄ ≤ F₃ + AK' := by rw [← hF₄, ← hAK', ← hlenX]; exact hhi₈
  have k₈ : ∀ q : Fin (32 + KB C), q.val < 32 → y₈.regs q = y₇.regs q :=
    fun q hq => hout₈ q fun j => bnk_ne C (hK C) j q hq
  have m₈ : ∀ a < F₃, y₈.mem a = y₇.mem a := hmem₈
  have hT₁ : FirstRepsW.time (stabEqCode C) n (permListRep.size H) = TF := hTF
  have hT₂ : ActKernelW.time finActCode (stabEqCode C) C n S.length
      (firstReps (KL90.stabRel O H) (List.finRange n)).length (permListRep.size H) 0 = TA := by
    show ActKernelW.time finActCode (stabEqCode C) C n S.length
      (firstReps (KL90.stabRel O H) (List.finRange n)).length H.length 0 = TA
    rw [hmr, hTA]
  have hT₃ : ConjActW.time n H.length (gammaKernel O S H).length = TC := by rw [hKlen, hTC]
  have hT₄ : KernelGensW.time C n n
      (min (gammaKernel O S H).length ((gammaKernel O S H).map (chi H)).length) = TK := by
    rw [hlenX, hTK]
  wram_exec [hPZ, hF₄]
  refine ⟨by wram_simp; exact hZ₈', by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun q hq => ?_⟩
  · wram_simp
    rw [m₈ a (by omega), em₇, m₆ a (by omega), m₅ a ha]
  · have e1 : q ≠ res := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have e2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
    wram_simp
    rw [k₈ q (by omega)]
    exact s₇ q hq

/-- **The bound of the centralizer code**: the monotone envelope of `time + alloc` over at most `n`
classes and `|K| ≤ (2n)²`. -/
def bound (n s h : ℕ) : ℕ :=
  monoEnv3 (fun a b c => (Finset.range (a + 1)).sup fun m =>
    (Finset.range ((a + a) * (a + a) + 1)).sup fun k => time C a b c m k + alloc C a b c m k) n s h

/-- The time and the cells at the actual sizes are within the bound. -/
theorem time_add_alloc_le_bound {n m k : ℕ} (s h : ℕ) (hm : m ≤ n) (hk : k ≤ (n + n) * (n + n)) :
    time C n s h m k + alloc C n s h m k ≤ bound C n s h := by
  refine le_trans ?_ (le_monoEnv3 _ n s h)
  refine le_trans ?_ (le_sup_range (T := fun m => (Finset.range ((n + n) * (n + n) + 1)).sup
    fun k => time C n s h m k + alloc C n s h m k) hm)
  exact le_sup_range (T := fun k => time C n s h m k + alloc C n s h m k) hk

end CentralizerW

variable {O : MembershipOracle}

/-- **The centralizer code** (`CentralizerCodeW`, Luk93, Prop. 7.3) from `CentralizerW C`. -/
def centralizerCodeOf (C : MembershipCode O) : CentralizerCodeW O where
  r := 32 + CentralizerW.KB C
  code := CentralizerW.program C
  pS := CentralizerW.pS
  pH := CentralizerW.pH
  nn := CentralizerW.nn
  beta := CentralizerW.beta
  half := CentralizerW.half
  frontier := CentralizerW.frontier
  res := CentralizerW.res
  roles_nodup := by simp
  time := CentralizerW.bound C
  time_mono := fun hn hs hh => monoEnv3_mono _ hn hs hh
  exec := by
    intro w x n f S H hw hbeta hhalf hf hnn hS hH hfit
    have hle := CentralizerW.time_add_alloc_le_bound C S.length H.length
      (length_classReps_le O S H) (length_gammaKernel_le O S H)
    obtain ⟨y, hy, hout, hlo, hhi, hmem, hkeep⟩ := CentralizerW.exec C hw x hf hnn hbeta hhalf hS hH
      (hfit.of_le (by omega))
    refine ⟨y, execWithin_mono_time hy (by omega), hout, hlo, by omega, hmem, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hkeep _ (by simp)

/-- The program of the centralizer code is `CentralizerW.program C`. -/
theorem centralizerCodeOf_code (C : MembershipCode O) :
    (centralizerCodeOf C).code = CentralizerW.program C := rfl

/-- The bound of the centralizer code. -/
theorem centralizerCodeOf_time (C : MembershipCode O) (n s h : ℕ) :
    (centralizerCodeOf C).time n s h = CentralizerW.bound C n s h := rfl

end ShortestVectorLIP.WordRAM.KL90W
