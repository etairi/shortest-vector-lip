import ShortestVectorLIP.WordRAM.KL90.KernelsW

/-!
# [KL90] toolkit on the word RAM (stage W1): transport along programs and preimages

Word-RAM (Level W) refinements of `slpMap` (`Algorithm/KL90/Basic.lean`) and `preimageGens`
(`Algorithm/KL90/Kernels.lean`): the value on `T` of the oracle's straight-line program for `x`
over `S` (an action known on generators, and lifting along it), and generators of the preimage of
a subgroup (Luk87, Lemma 1.1(8)). The membership oracle is a `MembershipCode O`. Every program
computes its Level-F value exactly. No result of the paper is proved here.

## Programs

* `SLPMapW C` (`C.r + 50` registers: the oracle in the first `C.r`, `SLPEvalPerm` and `BlockW` in
  a shared bank at `C.r + 16`): the oracle on `S` and `x`; the program it returns, or the empty
  program if `x ∉ ⟨S⟩` (`slpMap_eq_eval`); its value on `T` (`SLPEvalPerm`); a fresh copy of the
  value (`BlockW.restr` with offset `0`): **`slpMap O S T x`**, at an address at least the
  initial frontier.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-- `slpMap` is the value of the oracle's program, the empty program if there is none. -/
theorem slpMap_eq_eval (O : MembershipOracle) {n m : ℕ} (S : List (Equiv.Perm (Fin n)))
    (T : List (Equiv.Perm (Fin m))) (x : Equiv.Perm (Fin n)) :
    slpMap O S T x = SLP.eval T ((O.run S x).getD []) := by
  unfold slpMap
  cases O.run S x <;> rfl

/-! ### `SLPMapW` -/

namespace SLPMapW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- Input: the generators `S` (`PermListAt`, degree `n`; preserved). -/
abbrev pS : Fin (C.r + 50) := ⟨C.r, by omega⟩
/-- Input: the images `T` (`PermListAt`, degree `m`; preserved). -/
abbrev pT : Fin (C.r + 50) := ⟨C.r + 1, by omega⟩
/-- Input: the element `x` (`PermAt`, degree `n`; preserved). -/
abbrev px : Fin (C.r + 50) := ⟨C.r + 2, by omega⟩
/-- Input: the degree `m` (preserved). -/
abbrev mm : Fin (C.r + 50) := ⟨C.r + 3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (C.r + 50) := ⟨C.r + 4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (C.r + 50) := ⟨C.r + 5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (C.r + 50) := ⟨C.r + 6, by omega⟩
/-- Output: the address of `slpMap O S T x`. -/
abbrev res : Fin (C.r + 50) := ⟨C.r + 7, by omega⟩
/-- Scratch. -/
abbrev t : Fin (C.r + 50) := ⟨C.r + 8, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (C.r + 50) := ⟨C.r + 9, by omega⟩
/-- The address of the program evaluated. -/
abbrev pp : Fin (C.r + 50) := ⟨C.r + 10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (C.r + 50) := ⟨C.r + 11, by omega⟩
/-- The address of the value. -/
abbrev q : Fin (C.r + 50) := ⟨C.r + 12, by omega⟩

/-- The oracle's generators register. -/
abbrev opS : Fin (C.r + 50) := Fin.castAdd 50 C.pS
/-- The oracle's element register. -/
abbrev opg : Fin (C.r + 50) := Fin.castAdd 50 C.pg
/-- The oracle's radix register. -/
abbrev obeta : Fin (C.r + 50) := Fin.castAdd 50 C.beta
/-- The oracle's half-width register. -/
abbrev ohalf : Fin (C.r + 50) := Fin.castAdd 50 C.half
/-- The oracle's frontier register. -/
abbrev ofr : Fin (C.r + 50) := Fin.castAdd 50 C.frontier
/-- The oracle's flag register. -/
abbrev oflag : Fin (C.r + 50) := Fin.castAdd 50 C.flag
/-- The oracle's result register. -/
abbrev ores : Fin (C.r + 50) := Fin.castAdd 50 C.res

/-- The bank of `SLPEvalPerm`: register `j` is register `C.r + 16 + j`. -/
def ebank (C : MembershipCode O) (j : Fin 34) : Fin (C.r + 50) := ⟨C.r + 16 + j.val, by omega⟩

/-- The bank of `BlockW`: register `j` is register `C.r + 16 + j`. -/
def bbank (C : MembershipCode O) (j : Fin 16) : Fin (C.r + 50) := ⟨C.r + 16 + j.val, by omega⟩

theorem ebank_injective (C : MembershipCode O) : (ebank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ebank] at this; exact Fin.ext (by omega)

theorem bbank_injective (C : MembershipCode O) : (bbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bbank] at this; exact Fin.ext (by omega)

/-- Bank register `SLPEvalPerm.pg`. -/
abbrev ePg : Fin (C.r + 50) := ⟨C.r + 28, by omega⟩
/-- Bank register `SLPEvalPerm.pp`, `BlockW.sub`. -/
abbrev ePp : Fin (C.r + 50) := ⟨C.r + 29, by omega⟩
/-- Bank register `SLPEvalPerm.nn`, `BlockW.lim`. -/
abbrev eNn : Fin (C.r + 50) := ⟨C.r + 30, by omega⟩
/-- Bank register `SLPEvalPerm.frontier`. -/
abbrev eFr : Fin (C.r + 50) := ⟨C.r + 31, by omega⟩
/-- Bank register `SLPEvalPerm.res`. -/
abbrev eRes : Fin (C.r + 50) := ⟨C.r + 32, by omega⟩
/-- Bank register `BlockW.pa`. -/
abbrev bPa : Fin (C.r + 50) := ⟨C.r + 16, by omega⟩
/-- Bank register `BlockW.frontier`. -/
abbrev bFr : Fin (C.r + 50) := ⟨C.r + 18, by omega⟩
/-- Bank register `BlockW.res`. -/
abbrev bRes : Fin (C.r + 50) := ⟨C.r + 19, by omega⟩

/-- The registers of the oracle's bank are below `C.r`. -/
theorem castAdd_ne_own (C : MembershipCode O) {i : ℕ} (hi : C.r + i < C.r + 50) (k : Fin C.r) :
    Fin.castAdd 50 k ≠ ⟨C.r + i, hi⟩ := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd] at this
  omega

/-- The banks lie above the oracle's registers. -/
theorem bank_ne_castAdd (C : MembershipCode O) {i : ℕ} (hi : C.r + i < C.r + 50) (k : Fin C.r) :
    (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ Fin.castAdd 50 k :=
  fun h => castAdd_ne_own C hi k h.symm

/-- The oracle's role registers are distinct. -/
theorem roles_ne (C : MembershipCode O) :
    opS (C := C) ≠ opg ∧ opS (C := C) ≠ obeta ∧ opS (C := C) ≠ ohalf ∧ opS (C := C) ≠ ofr ∧
      opg (C := C) ≠ obeta ∧ opg (C := C) ≠ ohalf ∧ opg (C := C) ≠ ofr ∧
      obeta (C := C) ≠ ohalf ∧ obeta (C := C) ≠ ofr ∧ ohalf (C := C) ≠ ofr ∧
      oflag (C := C) ≠ ofr ∧ oflag (C := C) ≠ ores ∧ ores (C := C) ≠ ofr := by
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -, -⟩, ⟨n23, n24, n25, -, -⟩, ⟨n34, n35, -, -⟩,
    ⟨n45, -, -⟩, ⟨n56, n57⟩, n67, -⟩ := hnd
  have inj := Fin.castAdd_injective C.r 50
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45, (inj.ne n56).symm, inj.ne n67, (inj.ne n57).symm⟩

/-- The program to evaluate: the oracle's, or the empty program written at the oracle's frontier. -/
def pick (C : MembershipCode O) : Code .standard (C.r + 50) := ram[
  t ← oflag; if t = zero then [ pp ← ofr; *pp ← zero; ofr ← pp + one ] else [ pp ← ores ] ]

/-- **The program to evaluate.** -/
theorem pick_exec (C : MembershipCode O) {w : ℕ} (y : Data (C.r + 50)) {N : ℕ}
    {S : List (Equiv.Perm (Fin N))} {g : Equiv.Perm (Fin N)} {F : ℕ}
    (hfl : match O.run S g with
      | none => y.regs oflag = 0
      | some P => y.regs oflag = 1 ∧ SLPAt y.mem (y.regs ores) P (y.regs ofr))
    (hF : y.regs ofr = F) (hz : y.regs zero = 0) (ho : y.regs one = 1) (hfit : Fits w (F + 1)) :
    ∃ z, ExecWithin w (pick C) y z 6 ∧
      SLPAt z.mem (z.regs pp) ((O.run S g).getD []) (z.regs ofr) ∧ F ≤ z.regs ofr ∧
      z.regs ofr ≤ F + 1 ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r, r ≠ t → r ≠ pp → r ≠ ofr → z.regs r = y.regs r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, d1, d2, d3⟩ := roles_ne C
  have nt : ofr (C := C) ≠ t := castAdd_ne_own C _ C.frontier
  have np : ofr (C := C) ≠ pp := castAdd_ne_own C _ C.frontier
  have ntf : oflag (C := C) ≠ t := castAdd_ne_own C _ C.flag
  have ntr : ores (C := C) ≠ t := castAdd_ne_own C _ C.res
  have nzt : zero (C := C) ≠ t := Fin.ne_of_val_ne (by simp)
  have nzp : zero (C := C) ≠ pp := Fin.ne_of_val_ne (by simp)
  have nzo : zero (C := C) ≠ ofr := bank_ne_castAdd C _ C.frontier
  have nop : one (C := C) ≠ pp := Fin.ne_of_val_ne (by simp)
  have not : one (C := C) ≠ t := Fin.ne_of_val_ne (by simp)
  have noo : one (C := C) ≠ ofr := bank_ne_castAdd C _ C.frontier
  cases hrun : O.run S g with
  | none =>
    rw [hrun] at hfl
    unfold pick
    refine WP.exists_execWithin ?_
    wram_exec [hfl, hz, hF, ho, nt.symm, ntf.symm]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun r h1 h2 h3 => by wram_simp [h1, h2, h3]⟩
    · wram_simp [np.symm, nt.symm]
      exact ⟨by simp, by simp [slpWords_nil], by simp [slpWords_nil]⟩
    · have hne : a ≠ F := by omega
      wram_simp [hne]
  | some P =>
    rw [hrun] at hfl
    obtain ⟨hfl1, hP⟩ := hfl
    unfold pick
    refine WP.exists_execWithin ?_
    wram_exec [hfl1, hz, ntf.symm]
    refine ⟨?_, by wram_simp [np.symm, nt.symm, hF]; omega,
      by wram_simp [np.symm, nt.symm, hF]; omega, fun a _ => by wram_simp,
      fun r h1 h2 _ => by wram_simp [h1, h2]⟩
    wram_simp [np.symm, nt.symm, ntr.symm]
    exact hP

/-- Bank register `BlockW.sub`. -/
abbrev bSub : Fin (C.r + 50) := ⟨C.r + 29, by omega⟩
/-- Bank register `BlockW.lim`. -/
abbrev bLim : Fin (C.r + 50) := ⟨C.r + 30, by omega⟩

theorem ebank_ne (C : MembershipCode O) (j : Fin 34) (i : Fin (C.r + 50)) (hi : i.val < C.r + 16) :
    ebank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ebank] at this; omega

theorem bbank_ne (C : MembershipCode O) (j : Fin 16) (i : Fin (C.r + 50)) (hi : i.val < C.r + 16) :
    bbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bbank] at this; omega

/-- **Transport along a program** (`slpMap O S T x`). -/
def program (C : MembershipCode O) : Code .standard (C.r + 50) := ram[
  one ← #1; zero ← #0;
  opS ← pS; opg ← px; obeta ← beta; ohalf ← half; ofr ← frontier;
  ⟪C.code.rename (Fin.castAdd 50)⟫; ⟪pick C⟫;
  ePg ← pT; ePp ← pp; eNn ← mm; eFr ← ofr; ⟪SLPEvalPerm.program.rename (ebank C)⟫; q ← eRes;
  bPa ← q; bFr ← eFr; bSub ← zero; bLim ← mm; ⟪BlockW.restr.rename (bbank C)⟫;
  res ← bRes; frontier ← bFr ]

/-- The instruction bound for degrees `n`, `m` and `s = |S|`. -/
def time (C : MembershipCode O) (n m s : ℕ) : ℕ :=
  citedPolyBound C.c (n + s) + SLPEvalPerm.time m (citedPolyBound C.c (n + s)) +
    BlockW.restrTime m + 30

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (n m s : ℕ) : ℕ :=
  citedPolyBound C.c (n + s) + 1 + SLPEvalPerm.alloc m (citedPolyBound C.c (n + s)) + (m + 1)

set_option maxHeartbeats 4000000 in
/-- **Transport along a program.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators
`S` (degree `n`) at `pS`, images `T` (degree `m`) at `pT` (`PermListAt`) and `x` (degree `n`) at
`px` (`PermAt`), all below the frontier `f`, `m` in `mm`, and `f + alloc C n m |S|` fitting a word,
the program writes `slpMap O S T x` (`PermAt`) at the address in `res` (at least `f`), within
`time C n m |S|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 50)) {n m f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin m))} {g : Equiv.Perm (Fin n)}
    (hf : x.regs frontier = f) (hmm : x.regs mm = m)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hg : PermAt w x.mem (x.regs px) g f) (hfit : Fits w (f + alloc C n m S.length)) :
    ∃ y, ExecWithin w (program C) x y (time C n m S.length) ∧
      PermAt w y.mem (y.regs res) (slpMap O S T g) (y.regs frontier) ∧ f ≤ y.regs res ∧
      y.regs frontier ≤ f + alloc C n m S.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pS = x.regs pS ∧ y.regs pT = x.regs pT ∧ y.regs px = x.regs px ∧ y.regs mm = m ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45, -, -, -⟩ := roles_ne C
  have hal : alloc C n m S.length = citedPolyBound C.c (n + S.length) + 1 +
      SLPEvalPerm.alloc m (citedPolyBound C.c (n + S.length)) + (m + 1) := rfl
  have hps : permListsSize [S] = n + S.length := PruneW.permListsSize_singleton S
  have hSf := hS.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have own₁ : ∀ i (hi : C.r + i < C.r + 50), 9 ≠ i → 11 ≠ i →
      y₁.regs ⟨C.r + i, hi⟩ = x.regs ⟨C.r + i, hi⟩ := by
    intro i hi h9 h11
    subst hy₁
    have n₁ := castAdd_ne_own C hi C.pS
    have n₂ := castAdd_ne_own C hi C.pg
    have n₃ := castAdd_ne_own C hi C.beta
    have n₄ := castAdd_ne_own C hi C.half
    have n₅ := castAdd_ne_own C hi C.frontier
    have n₆ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ zero := fun h => h9 (by
      have := congrArg Fin.val h; simp at this; omega)
    have n₇ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ one := fun h => h11 (by
      have := congrArg Fin.val h; simp at this; omega)
    wram_simp
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hS₁ : PermListAt w y₁.mem (y₁.regs (Fin.castAdd 50 C.pS)) S f := by
    have e : y₁.regs (Fin.castAdd 50 C.pS) = x.regs pS := by
      subst hy₁; wram_simp [d12.symm, d13.symm, d14.symm, d15.symm]
    rw [e, em₁]; exact hS
  have hg₁ : PermAt w y₁.mem (y₁.regs (Fin.castAdd 50 C.pg)) g f := by
    have e : y₁.regs (Fin.castAdd 50 C.pg) = x.regs px := by
      subst hy₁; wram_simp [d23.symm, d24.symm, d25.symm]
    rw [e, em₁]; exact hg
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    C.exec_rename (Fin.castAdd_injective C.r 50) y₁ hw
      (by subst hy₁; wram_simp [d34.symm, d35.symm, hbeta])
      (by subst hy₁; wram_simp [d45.symm, hhalf])
      (by subst hy₁; wram_simp [hf]) hS₁ hg₁
      (hfit.of_le (by rw [hps]; omega))
  refine WP.of_execWithin hy₂ ?_
  rw [hps] at hhi₂
  have own₂ : ∀ i (hi : C.r + i < C.r + 50), 9 ≠ i → 11 ≠ i →
      y₂.regs ⟨C.r + i, hi⟩ = x.regs ⟨C.r + i, hi⟩ :=
    fun i hi h9 h11 => (hframe₂ _ (castAdd_ne_own C hi)).trans (own₁ i hi h9 h11)
  have zero₂ : y₂.regs zero = 0 := by
    rw [hframe₂ _ (castAdd_ne_own C _)]; subst hy₁; wram_simp
  have one₂ : y₂.regs one = 1 := by
    rw [hframe₂ _ (castAdd_ne_own C _)]; subst hy₁; wram_simp
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs ofr = v := ⟨_, rfl⟩
  have hF₁lo : f ≤ F₁ := hF₁ ▸ hlo₂
  have hF₁hi : F₁ ≤ f + citedPolyBound C.c (n + S.length) := hF₁ ▸ hhi₂
  obtain ⟨y₃, hy₃, hP₃, hlo₃, hhi₃, hm₃, hr₃⟩ :=
    pick_exec C y₂ hout₂ hF₁ zero₂ one₂ (hfit.of_le (by omega))
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₃.regs ofr = v := ⟨_, rfl⟩
  have hprog : ((O.run S g).getD []).length ≤ citedPolyBound C.c (n + S.length) := by
    cases hrun : O.run S g with
    | none => simp
    | some P => rw [← hps]; exact C.run_size S g P hrun
  have hEA : SLPEvalPerm.alloc m ((O.run S g).getD []).length ≤
      SLPEvalPerm.alloc m (citedPolyBound C.c (n + S.length)) := by
    unfold SLPEvalPerm.alloc
    have := Nat.mul_le_mul_right (m + 1) hprog
    omega
  have hET : SLPEvalPerm.time m ((O.run S g).getD []).length ≤
      SLPEvalPerm.time m (citedPolyBound C.c (n + S.length)) := by
    unfold SLPEvalPerm.time
    have := Nat.mul_le_mul_right (SLPEvalPerm.bodyTime m + 2) hprog
    omega
  have own₃ : ∀ i (hi : C.r + i < C.r + 50), 8 ≠ i → 9 ≠ i → 10 ≠ i → 11 ≠ i →
      y₃.regs ⟨C.r + i, hi⟩ = x.regs ⟨C.r + i, hi⟩ := by
    intro i hi h8 h9 h10 h11
    rw [hr₃ _ (fun h => h8 (by have := congrArg Fin.val h; simp at this; omega))
      (fun h => h10 (by have := congrArg Fin.val h; simp at this; omega))
      (bank_ne_castAdd C hi C.frontier)]
    exact own₂ i hi h9 h11
  have m₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), hmem₂ a ha, em₁]
  have y₃pT : y₃.regs pT = x.regs pT := own₃ 1 _ (by decide) (by decide) (by decide) (by decide)
  have y₃mm : y₃.regs mm = m := (own₃ 3 _ (by decide) (by decide) (by decide) (by decide)).trans hmm
  have y₃zero : y₃.regs zero = 0 := by
    rw [hr₃ zero (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (bank_ne_castAdd C _ C.frontier)]
    exact zero₂
  have hT₃ : PermListAt w y₃.mem (x.regs pT) T F₂ := (hT.mono_mem m₃).mono (by omega)
  wram_exec [y₃pT, hF₂, y₃mm]
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
  wram_call (SLPEvalPerm.exec hw (y₄.comap (ebank C)) (N := m) (S := T)
      (P := (O.run S g).getD []) (f := F₂)
      (by show y₄.regs eFr = F₂; subst hy₄; wram_simp)
      (by show y₄.regs eNn = m; subst hy₄; wram_simp)
      (by show PermListAt w y₄.mem (y₄.regs ePg) T F₂; subst hy₄; wram_simp; exact hT₃)
      (by show SLPAt y₄.mem (y₄.regs ePp) _ F₂; subst hy₄; wram_simp; rw [← hF₂]; exact hP₃)
      (hfit.of_le (by omega)))
    renamed (ebank_injective C) with y₅ ⟨⟨hv₅, -, hlo₅, hhi₅, hmem₅, -, -, -⟩, hout₅⟩
  obtain ⟨R, hR⟩ : ∃ v, y₅.regs eRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₅.regs eFr = v := ⟨_, rfl⟩
  have hv₅' : PermAt w y₅.mem R (SLP.eval T ((O.run S g).getD [])) F₃ := by
    rw [← hR, ← hF₃]; exact hv₅
  have hF₃lo : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₅
  have hF₃hi : F₃ ≤ F₂ + SLPEvalPerm.alloc m ((O.run S g).getD []).length := by
    rw [← hF₃]; exact hhi₅
  have k₅ : ∀ r : Fin (C.r + 50), r.val < C.r + 16 → y₅.regs r = y₄.regs r :=
    fun r hr => hout₅ r fun k => ebank_ne C k r hr
  have y₅zero : y₅.regs zero = 0 := by
    rw [k₅ zero (by simp)]; subst hy₄; wram_simp [y₃zero]
  have y₅mm : y₅.regs mm = m := by rw [k₅ mm (by simp)]; subst hy₄; wram_simp [y₃mm]
  wram_exec [hR, hF₃, y₅zero, y₅mm]
  refine WP.name fun y₆ hy₆ => ?_
  have em₆ : y₆.mem = y₅.mem := by subst hy₆; rfl
  wram_call (BlockW.restr_exec (y₆.comap (bbank C)) (N := m) (K := m) (o := 0) (f := F₃)
      (σ := SLP.eval T ((O.run S g).getD [])) (τ := SLP.eval T ((O.run S g).getD []))
      (by show y₆.regs bFr = F₃; subst hy₆; wram_simp)
      (by show y₆.regs bSub = 0; subst hy₆; wram_simp)
      (by show y₆.regs bLim = m; subst hy₆; wram_simp)
      (by show PermAt w y₆.mem (y₆.regs bPa) _ F₃; subst hy₆; wram_simp; exact hv₅')
      (by omega)
      (fun j => by
        show y₆.mem (y₆.regs bPa + 1 + 0 + j) = 0 + _
        subst hy₆; wram_simp
        simpa using hv₅'.2.2 j)
      (hfit.of_le (by omega)))
    renamed (bbank_injective C) with y₇ ⟨⟨hres₇, hP₇, hfr₇, hmem₇, -, -, -⟩, hout₇⟩
  have hres₇' : y₇.regs bRes = F₃ := hres₇
  have hfr₇' : y₇.regs bFr = F₃ + (m + 1) := hfr₇
  have k₇ : ∀ r : Fin (C.r + 50), r.val < C.r + 16 → y₇.regs r = y₆.regs r :=
    fun r hr => hout₇ r fun k => bbank_ne C k r hr
  have back : ∀ i (hi : C.r + i < C.r + 50), i < 6 →
      y₇.regs ⟨C.r + i, hi⟩ = x.regs ⟨C.r + i, hi⟩ := by
    intro i hi h6
    have n₁ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ q := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ bPa := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ bFr := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ bSub := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ bLim := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ ePg := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : (⟨C.r + i, hi⟩ : Fin (C.r + 50)) ≠ eFr := Fin.ne_of_val_ne (by simp; omega)
    rw [k₇ _ (by simp; omega)]; subst hy₆; wram_simp
    rw [k₅ _ (by simp; omega)]; subst hy₄; wram_simp
    exact own₃ i hi (by omega) (by omega) (by omega) (by omega)
  have hcp : citedPolyBound C.c (permListsSize [S]) = citedPolyBound C.c (n + S.length) := by
    rw [hps]
  wram_exec [hres₇', hfr₇']
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [show y₇.regs pS = x.regs pS from back 0 _ (by decide)],
    by wram_simp [back 1 _ (by decide)],
    by wram_simp [back 2 _ (by decide)], by wram_simp [back 3 _ (by decide), hmm],
    by wram_simp [back 4 _ (by decide), hbeta], by wram_simp [back 5 _ (by decide), hhalf]⟩
  · wram_simp
    rw [slpMap_eq_eval, ← hfr₇']
    exact hP₇
  · wram_simp
    rw [hmem₇ a (by omega), em₆, hmem₅ a (by omega), em₄]
    exact m₃ a ha

/-- **Transport along a program on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (C.r + 50) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {n m f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin m))} {g : Equiv.Perm (Fin n)}
    (hf : x.regs (gr frontier) = f) (hmm : x.regs (gr mm) = m)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (gr pS)) S f) (hT : PermListAt w x.mem (x.regs (gr pT)) T f)
    (hg : PermAt w x.mem (x.regs (gr px)) g f) (hfit : Fits w (f + alloc C n m S.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C n m S.length) ∧
      PermAt w y.mem (y.regs (gr res)) (slpMap O S T g) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc C n m S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧
      y.regs (gr pT) = x.regs (gr pT) ∧ y.regs (gr px) = x.regs (gr px) ∧ y.regs (gr mm) = m ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hmm hbeta hhalf hS hT hg hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end SLPMapW

/-! ### `SLPMapListW`: transport of a list -/

namespace SLPMapListW

variable {O : MembershipOracle}

/-- The size of the bank (all registers of `SLPMapW`). -/
abbrev bk (C : MembershipCode O) : ℕ := C.r + 50

/-- The bank of `SLPMapW`: register `j` is register `16 + j`. -/
def sbank (C : MembershipCode O) (j : Fin (bk C)) : Fin (16 + bk C) := ⟨16 + j.val, by omega⟩

theorem sbank_injective (C : MembershipCode O) : (sbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sbank] at this; exact Fin.ext (by omega)

theorem sbank_ne (C : MembershipCode O) (j : Fin (bk C)) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    sbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sbank] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (`PermListAt`, degree `a`; preserved). -/
abbrev pS : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the images `T` (`PermListAt`, degree `b`; preserved). -/
abbrev pT : Fin (16 + M) := ⟨1, by omega⟩
/-- Input: the list `U` (`PermListAt`, degree `a`; preserved). -/
abbrev pU : Fin (16 + M) := ⟨2, by omega⟩
/-- Input: the degree `b` (preserved). -/
abbrev mm : Fin (16 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + M) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨6, by omega⟩
/-- Output: the address of `U.map (slpMap O S T)`, the initial frontier. -/
abbrev res : Fin (16 + M) := ⟨7, by omega⟩
/-- The length of `U`. -/
abbrev len : Fin (16 + M) := ⟨8, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (16 + M) := ⟨9, by omega⟩
/-- Scratch of the builder. -/
abbrev t : Fin (16 + M) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨11, by omega⟩
/-- The address of the new entry. -/
abbrev out : Fin (16 + M) := ⟨12, by omega⟩
/-- The address of the current entry of `U`. -/
abbrev u : Fin (16 + M) := ⟨13, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `SLPMapW.pS`. -/
abbrev mS : Fin (16 + bk C) := ⟨16 + C.r, by unfold bk; omega⟩
/-- Bank register `SLPMapW.pT`. -/
abbrev mT : Fin (16 + bk C) := ⟨16 + (C.r + 1), by unfold bk; omega⟩
/-- Bank register `SLPMapW.px`. -/
abbrev mX : Fin (16 + bk C) := ⟨16 + (C.r + 2), by unfold bk; omega⟩
/-- Bank register `SLPMapW.mm`. -/
abbrev mM : Fin (16 + bk C) := ⟨16 + (C.r + 3), by unfold bk; omega⟩
/-- Bank register `SLPMapW.beta`. -/
abbrev mBeta : Fin (16 + bk C) := ⟨16 + (C.r + 4), by unfold bk; omega⟩
/-- Bank register `SLPMapW.half`. -/
abbrev mHalf : Fin (16 + bk C) := ⟨16 + (C.r + 5), by unfold bk; omega⟩
/-- Bank register `SLPMapW.frontier`. -/
abbrev mFr : Fin (16 + bk C) := ⟨16 + (C.r + 6), by unfold bk; omega⟩
/-- Bank register `SLPMapW.res`. -/
abbrev mRes : Fin (16 + bk C) := ⟨16 + (C.r + 7), by unfold bk; omega⟩

end BRegs

/-- One entry: `slpMap O S T U[kk]` at the frontier. -/
def step (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  u ← pU + one; u ← u + kk; u ← *u;
  mS ← pS; mT ← pT; mX ← u; mM ← mm; mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪(SLPMapW.program C).rename (sbank C)⟫; out ← mRes; frontier ← mFr ]

/-- **Transport of a list** (`U.map (slpMap O S T)`). -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  one ← #1; res ← frontier; len ← *pU; *res ← len; t ← res + one; frontier ← t + len; kk ← #0;
  ⟪BuildW.loop (step C) res kk t one out len⟫ ]

/-- The instruction bound of one entry, for degrees `a`, `b` and `s = |S|`. -/
def stepTime (C : MembershipCode O) (a b s : ℕ) : ℕ := SLPMapW.time C a b s + 15

/-- The instruction bound for degrees `a`, `b`, `s = |S|` and `l = |U|`. -/
def time (C : MembershipCode O) (a b s l : ℕ) : ℕ := l * (stepTime C a b s + 6) + 12

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (a b s l : ℕ) : ℕ := 1 + l + l * SLPMapW.alloc C a b s

/-- The kept registers of the builder. -/
def keep {M : ℕ} (q : Fin (16 + M)) : Prop := q.val < 6 ∨ q = res ∨ q = len ∨ q = one

theorem keep_res {M : ℕ} : keep (res : Fin (16 + M)) := Or.inr (Or.inl rfl)
theorem keep_len {M : ℕ} : keep (len : Fin (16 + M)) := Or.inr (Or.inr (Or.inl rfl))
theorem keep_one {M : ℕ} : keep (one : Fin (16 + M)) := Or.inr (Or.inr (Or.inr rfl))

theorem keep_regs {M : ℕ} (q : Fin (16 + M)) (hq : keep q) :
    q.val < 16 ∧ q ≠ t ∧ q ≠ kk ∧ q ≠ out ∧ q ≠ frontier ∧ q ≠ u := by
  have hv : q.val < 6 ∨ q.val = 7 ∨ q.val = 8 ∨ q.val = 11 := by
    rcases hq with h | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact ⟨by omega, Fin.ne_of_val_ne (by show q.val ≠ 10; omega),
    Fin.ne_of_val_ne (by show q.val ≠ 9; omega), Fin.ne_of_val_ne (by show q.val ≠ 12; omega),
    Fin.ne_of_val_ne (by show q.val ≠ 6; omega), Fin.ne_of_val_ne (by show q.val ≠ 13; omega)⟩

set_option maxHeartbeats 2000000 in
/-- **One entry**: `slpMap O S T U[j]` at the frontier. -/
theorem step_spec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C))
    {a b f L : ℕ} {S : List (Equiv.Perm (Fin a))} {T : List (Equiv.Perm (Fin b))}
    {U : List (Equiv.Perm (Fin a))} (hS : PermListAt w x.mem (x.regs pS) S f)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hU : PermListAt w x.mem (x.regs pU) U f)
    (hmm : x.regs mm = b) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hone : x.regs one = 1) (hL : L = U.length)
    (hfit : Fits w (f + 1 + L + L * SLPMapW.alloc C a b S.length)) (j : ℕ) (y : Data (16 + bk C))
    (hy : BuildW.Inv keep kk frontier x (fun k => slpMap O S T (U.getD k 1)) w f L
      (SLPMapW.alloc C a b S.length) j y)
    (hj : j < L) :
    BuildW.StepSpec (step C) keep kk frontier out (fun k => slpMap O S T (U.getD k 1))
      w (stepTime C a b S.length) (SLPMapW.alloc C a b S.length) j y := by
  have hjU : j < U.length := by omega
  have ypS : y.regs pS = x.regs pS := hy.keep_eq pS (Or.inl (by simp))
  have ypT : y.regs pT = x.regs pT := hy.keep_eq pT (Or.inl (by simp))
  have ypU : y.regs pU = x.regs pU := hy.keep_eq pU (Or.inl (by simp))
  have ymm : y.regs mm = b := (hy.keep_eq mm (Or.inl (by simp))).trans hmm
  have ybeta : y.regs beta = radix w := (hy.keep_eq beta (Or.inl (by simp))).trans hbeta
  have yhalf : y.regs half = w / 2 := (hy.keep_eq half (Or.inl (by simp))).trans hhalf
  have yone : y.regs one = 1 := (hy.keep_eq one keep_one).trans hone
  have ykk : y.regs kk = j := hy.kk_eq
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hFlo : f + 1 + L ≤ F := hF ▸ hy.fr_lo
  have hFhi : F ≤ f + 1 + L + j * SLPMapW.alloc C a b S.length := hF ▸ hy.fr_hi
  have hjA : (j + 1) * SLPMapW.alloc C a b S.length ≤ L * SLPMapW.alloc C a b S.length :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hjA
  have hSf := hS.1
  have hTf := hT.1
  have hUf := hU.1
  have ePU : y.mem (x.regs pU + 1 + j) = x.mem (x.regs pU + 1 + j) := hy.mem_lt _ (by omega)
  have hPU : PermAt w y.mem (x.mem (x.regs pU + 1 + j)) U[j] F :=
    ((hU.2.2 j hjU).mono_mem hy.mem_lt).mono (by omega)
  have hS' : PermListAt w y.mem (x.regs pS) S F := (hS.mono_mem hy.mem_lt).mono (by omega)
  have hT' : PermListAt w y.mem (x.regs pT) T F := (hT.mono_mem hy.mem_lt).mono (by omega)
  have f1 : Fits w (x.regs pU + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (x.regs pU + 1) := hfit.of_le (by omega)
  unfold step stepTime
  refine WP.exists_execWithin ?_
  wram_exec [ypU, yone, ykk, ePU, ypS, ypT, ymm, ybeta, yhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (SLPMapW.exec C hw (y₁.comap (sbank C)) (n := a) (m := b) (f := F) (S := S) (T := T)
      (g := U[j])
      (by show y₁.regs mFr = F; subst hy₁; wram_simp)
      (by show y₁.regs mM = b; subst hy₁; wram_simp)
      (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs mHalf = w / 2; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs mS) S F; subst hy₁; wram_simp; exact hS')
      (by show PermListAt w y₁.mem (y₁.regs mT) T F; subst hy₁; wram_simp; exact hT')
      (by show PermAt w y₁.mem (y₁.regs mX) U[j] F; subst hy₁; wram_simp; exact hPU)
      (hfit.of_le (by omega)))
    renamed (sbank_injective C) with y₂ ⟨⟨hP₂, hlo₂, hfr₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => sbank_ne C k q hq
  have y₂kk : y₂.regs kk = j := by rw [k₂ kk (by simp)]; subst hy₁; wram_simp [ykk]
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs mRes = v := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ v, y₂.regs mFr = v := ⟨_, rfl⟩
  have hRlo : F ≤ R := by rw [← hR]; exact hlo₂
  have hF'hi : F' ≤ F + SLPMapW.alloc C a b S.length := by rw [← hF']; exact hfr₂
  wram_exec [hR, hF']
  refine ⟨fun q hq => ?_, by wram_simp [y₂kk], by wram_simp [hF]; omega, ?_,
    by wram_simp [hF]; omega, fun c hc => ?_⟩
  · obtain ⟨hql, e1, -, e3, e4, e5⟩ := keep_regs q hq
    wram_simp
    rw [k₂ q hql]
    have n0 : q ≠ mS := Fin.ne_of_val_ne (by show q.val ≠ 16 + C.r; omega)
    have n1 : q ≠ mT := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 1); omega)
    have n2 : q ≠ mX := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 2); omega)
    have n3 : q ≠ mM := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 3); omega)
    have n4 : q ≠ mBeta := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 4); omega)
    have n5 : q ≠ mHalf := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 5); omega)
    have n6 : q ≠ mFr := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 6); omega)
    subst hy₁
    wram_simp
  · wram_simp
    rw [List.getD_eq_getElem _ _ hjU, ← hR, ← hF']
    exact hP₂
  · wram_simp
    rw [hmem₂ c (by rw [← hF]; exact hc), em₁]

set_option maxHeartbeats 2000000 in
/-- **Transport of a list.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators `S`
(degree `a`), images `T` (degree `b`) and a list `U` (degree `a`) at `pS`, `pT`, `pU` below the
frontier `f` (`PermListAt`), `b` in `mm`, and `f + alloc C a b |S| |U|` fitting a word, the program
writes `U.map (slpMap O S T)` (`PermListAt`, degree `b`) at `f`, within `time C a b |S| |U|`
instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {a b f : ℕ}
    {S : List (Equiv.Perm (Fin a))} {T : List (Equiv.Perm (Fin b))} {U : List (Equiv.Perm (Fin a))}
    (hf : x.regs frontier = f) (hmm : x.regs mm = b) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hU : PermListAt w x.mem (x.regs pU) U f)
    (hfit : Fits w (f + alloc C a b S.length U.length)) :
    ∃ y, ExecWithin w (program C) x y (time C a b S.length U.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (U.map (slpMap O S T)) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc C a b S.length U.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pS = x.regs pS ∧ y.regs pT = x.regs pT ∧ y.regs pU = x.regs pU ∧ y.regs mm = b ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨L, hL⟩ : ∃ L, U.length = L := ⟨_, rfl⟩
  rw [hL] at hfit ⊢
  unfold alloc at hfit ⊢
  have hUf := hU.1
  have hUl := hU.2.1
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + L) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hUl, hL]
  refine WP.name fun x₁ hx₁ => ?_
  have x₁res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁len : x₁.regs len = L := by subst hx₁; wram_simp [hUl, hL]
  have x₁kk : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have x₁fr : x₁.regs frontier = f + 1 + L := by subst hx₁; wram_simp [hf, hUl, hL]
  have x₁hdr : x₁.mem f = L := by subst hx₁; wram_simp [hf, hUl, hL]
  have x₁keep : ∀ q : Fin (16 + bk C), q.val < 6 → x₁.regs q = x.regs q := by
    intro q hq
    have n1 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have n2 : q ≠ res := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have n3 : q ≠ len := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have n4 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
    have n5 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have n6 : q ≠ kk := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    subst hx₁; wram_simp
  have x₁m : ∀ c < f, x₁.mem c = x.mem c := by
    intro c hc
    have hne : c ≠ f := by omega
    subst hx₁; wram_simp [hf, hne]
  have hS₁ : PermListAt w x₁.mem (x₁.regs pS) S f := by
    rw [x₁keep pS (by simp)]; exact hS.mono_mem x₁m
  have hT₁ : PermListAt w x₁.mem (x₁.regs pT) T f := by
    rw [x₁keep pT (by simp)]; exact hT.mono_mem x₁m
  have hU₁ : PermListAt w x₁.mem (x₁.regs pU) U f := by
    rw [x₁keep pU (by simp)]; exact hU.mono_mem x₁m
  obtain ⟨z, hz, hI⟩ := BuildW.loop_exec x₁ (res := res) (kk := kk) (t := t) (one := one)
    (out := out) (len := len) (frontier := frontier) (keep := keep)
    (F := fun k => slpMap O S T (U.getD k 1)) (A := SLPMapW.alloc C a b S.length)
    (T := stepTime C a b S.length) keep_res keep_one keep_len
    (fun q hq => (keep_regs q hq).2.1) (fun q hq => (keep_regs q hq).2.2.1)
    (Fin.ne_of_val_ne (by show (10 : ℕ) ≠ 6; omega)) (Fin.ne_of_val_ne (by show (9 : ℕ) ≠ 6; omega))
    (Fin.ne_of_val_ne (by show (12 : ℕ) ≠ 10; omega)) (Fin.ne_of_val_ne (by show (9 : ℕ) ≠ 10; omega))
    (Fin.ne_of_val_ne (by show (11 : ℕ) ≠ 10; omega)) x₁res x₁one x₁len x₁kk x₁fr x₁hdr
    (hfit.of_le (by omega))
    (fun j y hy hj => step_spec C hw x₁ hS₁ hT₁ hU₁
      ((x₁keep mm (by simp)).trans hmm) ((x₁keep beta (by simp)).trans hbeta)
      ((x₁keep half (by simp)).trans hhalf) x₁one hL.symm (hfit.of_le (by omega)) j y hy hj)
  have zres : z.regs res = f := (hI.keep_eq res keep_res).trans x₁res
  have zk : ∀ q : Fin (16 + bk C), q.val < 6 → z.regs q = x.regs q := fun q hq =>
    (hI.keep_eq q (Or.inl hq)).trans (x₁keep q hq)
  refine WP.of_execWithin hz ⟨by omega, zres, ?_, by have := hI.fr_hi; omega,
    fun c hc => (hI.mem_lt c hc).trans (x₁m c hc), zk pS (by simp), zk pT (by simp),
    zk pU (by simp), (zk mm (by simp)).trans hmm, (zk beta (by simp)).trans hbeta,
    (zk half (by simp)).trans hhalf⟩
  refine hI.permListAt (by rw [List.length_map]; exact hL) fun k hk => ?_
  rw [List.length_map] at hk
  rw [List.getElem_map, List.getD_eq_getElem _ _ hk]

/-- **Transport of a list on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {a b f : ℕ}
    {S : List (Equiv.Perm (Fin a))} {T : List (Equiv.Perm (Fin b))} {U : List (Equiv.Perm (Fin a))}
    (hf : x.regs (gr frontier) = f) (hmm : x.regs (gr mm) = b)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (gr pS)) S f) (hT : PermListAt w x.mem (x.regs (gr pT)) T f)
    (hU : PermListAt w x.mem (x.regs (gr pU)) U f)
    (hfit : Fits w (f + alloc C a b S.length U.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C a b S.length U.length) ∧
      y.regs (gr res) = f ∧ PermListAt w y.mem f (U.map (slpMap O S T)) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc C a b S.length U.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pS) = x.regs (gr pS) ∧ y.regs (gr pT) = x.regs (gr pT) ∧
      y.regs (gr pU) = x.regs (gr pU) ∧ y.regs (gr mm) = b ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr half) = w / 2 ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hmm hbeta hhalf hS hT hU hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end SLPMapListW

/-! ### `PreimageGensW`: generators of a preimage -/

namespace PreimageGensW

variable {O : MembershipOracle}

/-- The size of the shared bank (large enough for `SLPMapListW` and `KernelGensW`). -/
abbrev bk (C : MembershipCode O) : ℕ := (16 + SLPMapListW.bk C) + (16 + KernelGensW.bk C)

/-- The bank of `SLPMapListW`: register `j` is register `16 + j`. -/
def lbank (C : MembershipCode O) (j : Fin (16 + SLPMapListW.bk C)) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

/-- The bank of `KernelGensW`: register `j` is register `16 + j`. -/
def kbank (C : MembershipCode O) (j : Fin (16 + KernelGensW.bk C)) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

/-- The bank of `PermListAppendW`: register `j` is register `16 + j`. -/
def abank (C : MembershipCode O) (j : Fin 12) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

theorem lbank_injective (C : MembershipCode O) : (lbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [lbank] at this; exact Fin.ext (by omega)

theorem kbank_injective (C : MembershipCode O) : (kbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [kbank] at this; exact Fin.ext (by omega)

theorem abank_injective (C : MembershipCode O) : (abank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abank] at this; exact Fin.ext (by omega)

theorem lbank_ne (C : MembershipCode O) (j : Fin (16 + SLPMapListW.bk C)) (i : Fin (16 + bk C))
    (hi : i.val < 16) : lbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [lbank] at this; omega

theorem kbank_ne (C : MembershipCode O) (j : Fin (16 + KernelGensW.bk C)) (i : Fin (16 + bk C))
    (hi : i.val < 16) : kbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [kbank] at this; omega

theorem abank_ne (C : MembershipCode O) (j : Fin 12) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    abank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [abank] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (`PermListAt`, degree `n`; preserved). -/
abbrev pS : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: their images `T` (`PermListAt`, degree `m`; preserved). -/
abbrev pT : Fin (16 + M) := ⟨1, by omega⟩
/-- Input: the generators `U` of the subgroup of the image (`PermListAt`, degree `m`;
preserved). -/
abbrev pU : Fin (16 + M) := ⟨2, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (16 + M) := ⟨3, by omega⟩
/-- Input: the degree `m` (preserved). -/
abbrev mm : Fin (16 + M) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + M) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + M) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨7, by omega⟩
/-- Output: the address of `preimageGens O S T U`. -/
abbrev res : Fin (16 + M) := ⟨8, by omega⟩
/-- The address of the lifts `U.map (slpMap O T S)`. -/
abbrev pA : Fin (16 + M) := ⟨9, by omega⟩
/-- The address of the kernel. -/
abbrev pK : Fin (16 + M) := ⟨10, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register 0 of the callees. -/
abbrev l0 : Fin (16 + bk C) := ⟨16, by unfold bk; omega⟩
/-- Bank register 1 of the callees. -/
abbrev l1 : Fin (16 + bk C) := ⟨17, by unfold bk; omega⟩
/-- Bank register 2 of the callees. -/
abbrev l2 : Fin (16 + bk C) := ⟨18, by unfold bk; omega⟩
/-- Bank register 3 of the callees. -/
abbrev l3 : Fin (16 + bk C) := ⟨19, by unfold bk; omega⟩
/-- Bank register 4 of the callees. -/
abbrev l4 : Fin (16 + bk C) := ⟨20, by unfold bk; omega⟩
/-- Bank register 5 of the callees. -/
abbrev l5 : Fin (16 + bk C) := ⟨21, by unfold bk; omega⟩
/-- Bank register 6 of the callees. -/
abbrev l6 : Fin (16 + bk C) := ⟨22, by unfold bk; omega⟩
/-- Bank register 7 of the callees. -/
abbrev l7 : Fin (16 + bk C) := ⟨23, by unfold bk; omega⟩

end BRegs

/-- **Preimages** (`preimageGens O S T U = U.map (slpMap O T S) ++ kernelGens O S T`). -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  l0 ← pT; l1 ← pS; l2 ← pU; l3 ← nn; l4 ← beta; l5 ← half; l6 ← frontier;
  ⟪(SLPMapListW.program C).rename (lbank C)⟫; pA ← l7; frontier ← l6;
  l0 ← pS; l1 ← pT; l2 ← nn; l3 ← mm; l4 ← beta; l5 ← half; l6 ← frontier;
  ⟪(KernelGensW.program C).rename (kbank C)⟫; pK ← l7; frontier ← l6;
  l0 ← pA; l1 ← pK; l2 ← frontier; ⟪PermListAppendW.program.rename (abank C)⟫;
  res ← l3; frontier ← l2 ]

/-- The instruction bound for degrees `n`, `m` and `s = |S|`, `t = |T|`, `u = |U|`. -/
def time (C : MembershipCode O) (n m s t u : ℕ) : ℕ :=
  SLPMapListW.time C m n t u + KernelGensW.time C n m (min s t) +
    PermListAppendW.time u ((n + m) * (n + m)) + 40

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (n m s t u : ℕ) : ℕ :=
  SLPMapListW.alloc C m n t u + KernelGensW.alloc C n m (min s t) + (1 + u + (n + m) * (n + m))

set_option maxHeartbeats 4000000 in
/-- **Preimages.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators `S` (degree
`n`), images `T` and generators `U` (degree `m`) at `pS`, `pT`, `pU` below the frontier `f`
(`PermListAt`), `n`, `m` in `nn`, `mm`, and `f + alloc C n m |S| |T| |U|` fitting a word, the
program writes `preimageGens O S T U` (`PermListAt`) at the address in `res` (at least `f`), within
`time C n m |S| |T| |U|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {n m f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T U : List (Equiv.Perm (Fin m))}
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hmm : x.regs mm = m)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hU : PermListAt w x.mem (x.regs pU) U f)
    (hfit : Fits w (f + alloc C n m S.length T.length U.length)) :
    ∃ y, ExecWithin w (program C) x y (time C n m S.length T.length U.length) ∧
      PermListAt w y.mem (y.regs res) (preimageGens O S T U) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C n m S.length T.length U.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pT = x.regs pT ∧
      y.regs pU = x.regs pU ∧ y.regs nn = n ∧ y.regs mm = m ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have hal : alloc C n m S.length T.length U.length = SLPMapListW.alloc C m n T.length U.length +
      KernelGensW.alloc C n m (min S.length T.length) + (1 + U.length + (n + m) * (n + m)) := rfl
  have hLA : 1 ≤ SLPMapListW.alloc C m n T.length U.length := by
    unfold SLPMapListW.alloc; omega
  have hKlen := length_kernelGens_le O S T
  have hlift : (U.map (slpMap O T S)).length = U.length := List.length_map _
  unfold program time
  wram_exec [hf, hnn, hbeta, hhalf]
  -- the lifts
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (SLPMapListW.exec C hw (y₁.comap (lbank C)) (a := m) (b := n) (f := f) (S := T)
      (T := S) (U := U)
      (by show y₁.regs l6 = f; subst hy₁; wram_simp)
      (by show y₁.regs l3 = n; subst hy₁; wram_simp)
      (by show y₁.regs l4 = radix w; subst hy₁; wram_simp)
      (by show y₁.regs l5 = w / 2; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs l0) T f; subst hy₁; wram_simp; exact hT)
      (by show PermListAt w y₁.mem (y₁.regs l1) S f; subst hy₁; wram_simp; exact hS)
      (by show PermListAt w y₁.mem (y₁.regs l2) U f; subst hy₁; wram_simp; exact hU)
      (hfit.of_le (by omega)))
    renamed (lbank_injective C) with y₂ ⟨⟨hres₂, hA₂, hfr₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs l6 = v := ⟨_, rfl⟩
  have hA₂' : PermListAt w y₂.mem f (U.map (slpMap O T S)) F₁ := by rw [← hF₁]; exact hA₂
  have hF₁hi : F₁ ≤ f + SLPMapListW.alloc C m n T.length U.length := by rw [← hF₁]; exact hfr₂
  have hF₁lo : f ≤ F₁ := by have := hA₂'.1; omega
  have hres₂' : y₂.regs l7 = f := hres₂
  have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => lbank_ne C k q hq
  have keep₂ : ∀ q : Fin (16 + bk C), q.val < 7 → y₂.regs q = x.regs q := by
    intro q hq
    rw [k₂ q (by omega)]
    have n0 : q ≠ l0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have n1 : q ≠ l1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have n2 : q ≠ l2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have n3 : q ≠ l3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have n4 : q ≠ l4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have n5 : q ≠ l5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have n6 : q ≠ l6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    subst hy₁; wram_simp
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  wram_exec [hres₂', hF₁, keep₂ pS (by simp), keep₂ pT (by simp), keep₂ nn (by simp),
    keep₂ mm (by simp), keep₂ beta (by simp), keep₂ half (by simp), hnn, hmm, hbeta, hhalf]
  -- the kernel
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (KernelGensW.exec C hw (y₃.comap (kbank C)) (n := n) (m := m) (f := F₁) (S := S)
      (T := T)
      (by show y₃.regs l6 = F₁; subst hy₃; wram_simp)
      (by show y₃.regs l2 = n; subst hy₃; wram_simp)
      (by show y₃.regs l3 = m; subst hy₃; wram_simp)
      (by show y₃.regs l4 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs l5 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs l0) S F₁; subst hy₃; wram_simp
          exact (hS.mono_mem m₂).mono hF₁lo)
      (by show PermListAt w y₃.mem (y₃.regs l1) T F₁; subst hy₃; wram_simp
          exact (hT.mono_mem m₂).mono hF₁lo)
      (hfit.of_le (by omega)))
    renamed (kbank_injective C) with y₄
      ⟨⟨hK₄, hlo₄, hfr₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨R, hR⟩ : ∃ v, y₄.regs l7 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs l6 = v := ⟨_, rfl⟩
  have hK₄' : PermListAt w y₄.mem R (kernelGens O S T) F₂ := by rw [← hR, ← hF₂]; exact hK₄
  have hRlo : F₁ ≤ R := by rw [← hR]; exact hlo₄
  have hF₂hi : F₂ ≤ F₁ + KernelGensW.alloc C n m (min S.length T.length) := by
    rw [← hF₂]; exact hfr₄
  have hF₂lo : R + 1 + (kernelGens O S T).length ≤ F₂ := hK₄'.1
  have k₄ : ∀ q : Fin (16 + bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => kbank_ne C k q hq
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have y₄pA : y₄.regs pA = f := by rw [k₄ pA (by simp)]; subst hy₃; wram_simp
  have hA₄ : PermListAt w y₄.mem f (U.map (slpMap O T S)) F₂ :=
    (hA₂'.mono_mem m₄).mono (by omega)
  have hAT : PermListAppendW.time (U.map (slpMap O T S)).length (kernelGens O S T).length ≤
      PermListAppendW.time U.length ((n + m) * (n + m)) := by
    unfold PermListAppendW.time; rw [hlift]; omega
  wram_exec [hR, hF₂, y₄pA]
  -- the concatenation
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (PermListAppendW.exec (y₅.comap (abank C)) (N := n) (f := F₂)
      (l₁ := U.map (slpMap O T S)) (l₂ := kernelGens O S T)
      (by show y₅.regs l2 = F₂; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs l0) _ F₂; subst hy₅; wram_simp; exact hA₄)
      (by show PermListAt w y₅.mem (y₅.regs l1) _ F₂; subst hy₅; wram_simp; exact hK₄')
      (hfit.of_le (by rw [hlift]; omega)))
    renamed (abank_injective C) with y₆ ⟨⟨hres₆, hP₆, hfr₆, hmem₆, -, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin (16 + bk C), q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => abank_ne C k q hq
  have hres₆' : y₆.regs l3 = F₂ := hres₆
  have hfr₆' : y₆.regs l2 = F₂ + 1 + (U.map (slpMap O T S)).length +
      (kernelGens O S T).length := hfr₆
  rw [hlift] at hfr₆'
  wram_exec [hres₆', hfr₆']
  have back : ∀ q : Fin (16 + bk C), q.val < 7 → y₆.regs q = x.regs q := by
    intro q hq
    have n0 : q ≠ l0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have n1 : q ≠ l1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have n2 : q ≠ l2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have n3 : q ≠ l3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have n4 : q ≠ l4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have n5 : q ≠ l5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have n6 : q ≠ l6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    have n7 : q ≠ pK := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
    have n8 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have n9 : q ≠ pA := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    rw [k₆ q (by omega)]; subst hy₅; wram_simp
    rw [k₄ q (by omega)]; subst hy₃; wram_simp
    exact keep₂ q hq
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [back pS (by simp)], by wram_simp [back pT (by simp)],
    by wram_simp [back pU (by simp)], by wram_simp [back nn (by simp), hnn],
    by wram_simp [back mm (by simp), hmm], by wram_simp [back beta (by simp), hbeta],
    by wram_simp [back half (by simp), hhalf]⟩
  · wram_simp
    rw [preimageGens, ← hfr₆']
    exact hP₆
  · wram_simp
    rw [hmem₆ a (by omega), em₅, m₄ a (by omega), m₂ a ha]

/-- **Preimages on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {n m f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T U : List (Equiv.Perm (Fin m))}
    (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n) (hmm : x.regs (gr mm) = m)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (gr pS)) S f) (hT : PermListAt w x.mem (x.regs (gr pT)) T f)
    (hU : PermListAt w x.mem (x.regs (gr pU)) U f)
    (hfit : Fits w (f + alloc C n m S.length T.length U.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C n m S.length T.length U.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (preimageGens O S T U) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc C n m S.length T.length U.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧
      y.regs (gr pT) = x.regs (gr pT) ∧ y.regs (gr pU) = x.regs (gr pU) ∧ y.regs (gr nn) = n ∧
      y.regs (gr mm) = m ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hnn hmm hbeta hhalf hS hT hU hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end PreimageGensW

end ShortestVectorLIP.WordRAM.KL90W
