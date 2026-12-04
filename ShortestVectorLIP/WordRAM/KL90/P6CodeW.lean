import ShortestVectorLIP.WordRAM.KL90.KLW23Cost
import ShortestVectorLIP.WordRAM.KL90.RadQuotWReps
import ShortestVectorLIP.Algorithm.KL90.RadicalSpec
import ShortestVectorLIP.Tools.ExtractWitness

/-!
# [KL90] stage W3 on the word RAM: the cited P6(i) code

The contract `QuotientCentralizerCode` of `WordRAM/OracleContracts.lean` (time `(c (s + 1))^c`)
for the oracle `kl90CentralizerOracle O` of `Algorithm/KL90/RadicalSpec.lean`
(`centralizerModRad O gG gA gB`, P6(i) for `K = Rad G`). The contract has no degree register: the
program reads the degree from the first generator of `A` (its `PermAt` header) and answers `[]` at
once when `A` has no generators (`centralizerModRad_nil`: then the result is `[]` in every degree,
since `kernelGens O [] T = []`). Otherwise it runs `CentralizerModRadW C R Z` with the radical-chain
code `R = radImagesCodeOf C L Z` and the centralizer code `Z = centralizerCodeOf C`. The program is
one fixed term in `C` and the code `L` of Lemma 9.3′ (`p6Code_code`). The constant of the bound,
`p6Const C L hL`, is read off the proof of `exists_p6_bound_le` (the closed forms of
`KLW23Cost.lean`, given a cited bound of `L`) by `extract_witness` (`Tools/ExtractWitness.lean`), so
that it and the code are computable. No result of the paper is proved here.

## Main results

* `centralizerModRad_nil` (Level F);
* `P6CodeW.program C L`, `P6CodeW.exec`;
* `exists_p6_bound_le`, its witness `p6Const C L hL` and `p6Const_spec`;
* `p6Code C L hL : QuotientCentralizerCode (kl90CentralizerOracle O)` for a cited bound `hL` of
  `L`, and `p6Code_code` (rfl).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

/-- **P6(i) without generators of `A`**: the answer is empty in every degree. -/
theorem centralizerModRad_nil (O : MembershipOracle) {n : ℕ} (gG gB : List (Equiv.Perm (Fin n))) :
    centralizerModRad O gG [] gB = [] := by
  have hK : ∀ H : List (Equiv.Perm (Fin n)),
      gammaKernel O ([] : List (Equiv.Perm (Fin n))) H = [] := by
    intro H
    unfold gammaKernel actKernel
    exact radQ_kernelGens_nil_left O _
  have h1 : centralizerGens O ([] : List (Equiv.Perm (Fin n)))
      (gB.map (slpMap O gG (radImages O gG))) = [] := by
    unfold centralizerGens; rw [hK, List.map_nil]; exact radQ_kernelGens_nil_left O _
  unfold centralizerModRad preimageGens
  simp only [List.map_nil]
  rw [h1, List.map_nil, List.nil_append]
  exact radQ_kernelGens_nil_left O _

namespace P6CodeW

variable {O : MembershipOracle}

/-! ### Registers -/

section Codes

variable (C : MembershipCode O) (L : Lemma93Code O)

/-- The radical-chain code. -/
abbrev Rc : RadImagesCodeW O := radImagesCodeOf C L (centralizerCodeOf C)

/-- The size of the bank (the register file of `CentralizerModRadW`). -/
abbrev KB : ℕ := 16 + CentralizerModRadW.KC C (Rc C L) (centralizerCodeOf C)

/-- The bank: register `j` of `CentralizerModRadW` is register `16 + j`. -/
def bnk (j : Fin (KB C L)) : Fin (16 + KB C L) := ⟨16 + j.val, by have := j.2; omega⟩

theorem bnk_injective : (bnk C L).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bnk] at this; exact Fin.ext (by omega)

theorem bnk_ne (j : Fin (KB C L)) (i : Fin (16 + KB C L)) (hi : i.val < 16) : bnk C L j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bnk] at this; omega

end Codes

section Regs

variable {M : ℕ}

/-- Input: the generators of `G` (kept). -/
abbrev pG : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the generators of `K` (kept; not read). -/
abbrev pK : Fin (16 + M) := ⟨1, by omega⟩
/-- Input: the generators of `A` (kept). -/
abbrev pA : Fin (16 + M) := ⟨2, by omega⟩
/-- Input: the generators of `B` (kept). -/
abbrev pB : Fin (16 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (16 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (16 + M) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨6, by omega⟩
/-- Output: the answer. -/
abbrev res : Fin (16 + M) := ⟨7, by omega⟩
/-- The degree, read from the first generator of `A`. -/
abbrev nn : Fin (16 + M) := ⟨8, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + M) := ⟨9, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + M) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨11, by omega⟩

/-- The register roles of the contract are distinct. -/
theorem roles_nodup : [(pG : Fin (16 + M)), pK, pA, pB, beta, half, frontier, res].Nodup := by
  simp [Fin.ext_iff]

end Regs

section BRegs

variable {C : MembershipCode O} {L : Lemma93Code O}

theorem h8 : 8 ≤ KB C L := by unfold KB; omega

/-- Bank register `0`. -/
abbrev c0 : Fin (16 + KB C L) := ⟨16, by have := h8 (C := C) (L := L); omega⟩
/-- Bank register `1`. -/
abbrev c1 : Fin (16 + KB C L) := ⟨17, by have := h8 (C := C) (L := L); omega⟩
/-- Bank register `2`. -/
abbrev c2 : Fin (16 + KB C L) := ⟨18, by have := h8 (C := C) (L := L); omega⟩
/-- Bank register `3`. -/
abbrev c3 : Fin (16 + KB C L) := ⟨19, by have := h8 (C := C) (L := L); omega⟩
/-- Bank register `4`. -/
abbrev c4 : Fin (16 + KB C L) := ⟨20, by have := h8 (C := C) (L := L); omega⟩
/-- Bank register `5`. -/
abbrev c5 : Fin (16 + KB C L) := ⟨21, by have := h8 (C := C) (L := L); omega⟩
/-- Bank register `6`. -/
abbrev c6 : Fin (16 + KB C L) := ⟨22, by have := h8 (C := C) (L := L); omega⟩
/-- Bank register `7`. -/
abbrev c7 : Fin (16 + KB C L) := ⟨23, by have := h8 (C := C) (L := L); omega⟩

end BRegs

/-! ### The program -/

variable (C : MembershipCode O) (L : Lemma93Code O)

/-- **P6(i) for `K = Rad G`**: the empty answer without generators of `A`; otherwise the degree
from the first generator of `A`, then `CentralizerModRadW`. -/
def program : Code .standard (16 + KB C L) := ram[
  zero ← #0; one ← #1; t ← *pA;
  if t = zero then [ res ← frontier; *res ← zero; frontier ← res + one ]
  else [
    t ← pA + one; t ← *t; nn ← *t;
    c0 ← pG; c1 ← pA; c2 ← pB; c3 ← nn; c4 ← beta; c5 ← half; c6 ← frontier;
    ⟪(CentralizerModRadW.program C (Rc C L) (centralizerCodeOf C)).rename (bnk C L)⟫;
    res ← c7; frontier ← c6 ] ]

/-- The instruction bound and the cells. -/
def bound (n g a b : ℕ) : ℕ :=
  CentralizerModRadW.time C (Rc C L) (centralizerCodeOf C) n g a b +
    CentralizerModRadW.alloc C (Rc C L) (centralizerCodeOf C) n g a b + 40

set_option maxHeartbeats 8000000 in
/-- **P6(i) on the word RAM.** With `gG`, `gK`, `gA`, `gB` (`PermListAt`, degree `n`) at `pG`, `pK`,
`pA`, `pB` below the frontier `f`, `radix w` and `w / 2` in `beta`, `half`, and `f + bound` fitting
a word, the program writes `centralizerModRad O gG gA gB` (`PermListAt`) at the address in `res`
within `bound` instructions. Memory below `f` and the registers `0–5` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + KB C L)) {n f : ℕ}
    {gG gA gB : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hA : PermListAt w x.mem (x.regs pA) gA f)
    (hB : PermListAt w x.mem (x.regs pB) gB f)
    (hfit : Fits w (f + bound C L n gG.length gA.length gB.length)) :
    ∃ y, ExecWithin w (program C L) x y (bound C L n gG.length gA.length gB.length) ∧
      PermListAt w y.mem (y.regs res) (centralizerModRad O gG gA gB) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + bound C L n gG.length gA.length gB.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (16 + KB C L), q.val < 6 → y.regs q = x.regs q := by
  have hAf := hA.1
  have hAl := hA.2.1
  have f1 : Fits w 1 := hfit.of_le (by unfold bound; omega)
  have f0 : Fits w 0 := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by unfold bound; omega)
  unfold program
  rcases gA with _ | ⟨g, gA'⟩
  · -- no generators of `A`
    have hl0 : x.mem (x.regs pA) = 0 := hAl
    have hb : 40 ≤ bound C L n gG.length ([] : List (Equiv.Perm (Fin n))).length gB.length := by
      unfold bound; omega
    wram_exec [hl0, hf]
    rw [centralizerModRad_nil]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp, fun q hq => ?_⟩
    · wram_simp
      exact ⟨by simp, by simp, fun k hk => absurd hk (by simp)⟩
    · have n1 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
      have n2 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have n3 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
      have n4 : q ≠ res := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      have n5 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      wram_simp
  · -- the degree from the first generator of `A`
    have hlen : x.mem (x.regs pA) = (g :: gA').length := hAl
    have hne : (g :: gA').length ≠ 0 := by simp
    have hg := hA.2.2 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hg
    have hgN : x.mem (x.mem (x.regs pA + 1)) = n := hg.2.1
    have fA : Fits w (x.regs pA + 1) := hfit.of_le (by simp at hAf; omega)
    wram_exec [hlen, hne, hgN, hf]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
    obtain ⟨y₂, hy₂, hR₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, hframe₂⟩ :=
      CentralizerModRadW.exec_rename C (Rc C L) (centralizerCodeOf C) hw (bnk C L)
        (bnk_injective C L) y₁ (n := n) (f := f) (gG := gG) (gA := g :: gA') (gB := gB)
        (by show y₁.regs c6 = f; subst hy₁; wram_simp)
        (by show y₁.regs c3 = n; subst hy₁; wram_simp)
        (by show y₁.regs c4 = radix w; subst hy₁; wram_simp [hbeta])
        (by show y₁.regs c5 = w / 2; subst hy₁; wram_simp [hhalf])
        (by show PermListAt w y₁.mem (y₁.regs c0) gG f
            have e : y₁.regs c0 = x.regs pG := by subst hy₁; wram_simp
            rw [e, em₁]; exact hG)
        (by show PermListAt w y₁.mem (y₁.regs c1) (g :: gA') f
            have e : y₁.regs c1 = x.regs pA := by subst hy₁; wram_simp
            rw [e, em₁]; exact hA)
        (by show PermListAt w y₁.mem (y₁.regs c2) gB f
            have e : y₁.regs c2 = x.regs pB := by subst hy₁; wram_simp
            rw [e, em₁]; exact hB)
        (hfit.of_le (by unfold bound; omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ q : Fin (16 + KB C L), q.val < 16 → y₂.regs q = y₁.regs q :=
      fun q hq => hframe₂ q fun j => bnk_ne C L j q hq
    obtain ⟨PR, hPR⟩ : ∃ v, y₂.regs c7 = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs c6 = v := ⟨_, rfl⟩
    have hR₂' : PermListAt w y₂.mem PR (centralizerModRad O gG (g :: gA') gB) F₂ := by
      rw [← hPR, ← hF₂]; exact hR₂
    have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ f + CentralizerModRadW.alloc C (Rc C L) (centralizerCodeOf C) n gG.length
        (g :: gA').length gB.length := by rw [← hF₂]; exact hhi₂
    wram_exec [hPR, hF₂]
    refine ⟨by unfold bound; omega, by wram_simp; exact hR₂', by wram_simp; omega,
      by wram_simp; unfold bound; omega, fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
      fun q hq => ?_⟩
    have n4 : q ≠ res := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have n5 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have n6 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
    have n7 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have n8 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have n9 : q ≠ nn := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have a0 : q ≠ c0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have a1 : q ≠ c1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have a2 : q ≠ c2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have a3 : q ≠ c3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have a4 : q ≠ c4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have a5 : q ≠ c5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have a6 : q ≠ c6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    wram_simp
    rw [k₂ q (by omega)]; subst hy₁; wram_simp

end P6CodeW

/-! ### The cited code -/

/-- Raising a cited bound by a constant. -/
theorem citedPolyBound_add_le {c x y : ℕ} (h : x ≤ y) :
    citedPolyBound c x + 40 ≤ citedPolyBound (c + 40) y := by
  unfold citedPolyBound
  have hB : 40 ≤ (c + 40) * (y + 1) := by nlinarith
  have h1 : (c * (x + 1)) ^ c ≤ ((c + 40) * (y + 1)) ^ c :=
    Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) c
  have h2 : 1 ≤ ((c + 40) * (y + 1)) ^ c := Nat.one_le_pow _ _ (by omega)
  have h3 : 41 ≤ ((c + 40) * (y + 1)) ^ 40 := by
    have e2 : ((c + 40) * (y + 1)) ^ 2 ≤ ((c + 40) * (y + 1)) ^ 40 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    have e3 : 40 * 40 ≤ ((c + 40) * (y + 1)) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hB hB
    omega
  rw [pow_add]
  have h4 : ((c + 40) * (y + 1)) ^ c * 41 ≤ ((c + 40) * (y + 1)) ^ c * ((c + 40) * (y + 1)) ^ 40 :=
    Nat.mul_le_mul_left _ h3
  omega

/-- Eight squares are within a cited bound of constant at least `3`. -/
theorem eight_sq_le_citedPolyBound {c N s : ℕ} (hc : 3 ≤ c) (hN : N ≤ s) :
    (N + N) * (N + N) + (N + N) * (N + N) ≤ citedPolyBound c s := by
  unfold citedPolyBound
  have h1 : (c * (s + 1)) ^ 2 ≤ (c * (s + 1)) ^ c :=
    Nat.pow_le_pow_right (by nlinarith) (by omega)
  have h2 : 3 * (N + 1) ≤ c * (s + 1) := Nat.mul_le_mul hc (by omega)
  have h3 : (3 * (N + 1)) ^ 2 ≤ (c * (s + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
  nlinarith

/-- Raising the instruction bound of an execution. -/
private theorem ew_mono_p6 {r w T T' : ℕ} {c : Code .standard r} {x y : Data r}
    (h : ExecWithin w c x y T) (hT : T ≤ T') : ExecWithin w c x y T' :=
  let ⟨k, hk, he⟩ := h
  ⟨k, hk.trans hT, he⟩

section Instance

variable {O : MembershipOracle} (C : MembershipCode O) (L : Lemma93Code O) {cL : ℕ}
  (hL : ∀ n s, L.time n s ≤ citedPolyBound cL (n + s))
include hL

/-- **The cited bound of the P6 program**, from the closed forms of `KLW23Cost.lean`. -/
theorem exists_p6_bound_le : ∃ c, 40 ≤ c ∧
    ∀ n g k a b, P6CodeW.bound C L n g a b ≤ citedPolyBound c (n + g + k + a + b) := by
  obtain ⟨cZ, hZ⟩ := exists_centralizerCodeOf_le C
  obtain ⟨cR, hR⟩ := exists_radTime_le C L (centralizerCodeOf C) hL hZ
  obtain ⟨c₁, h₁⟩ := exists_centralizerModRad_le C (P6CodeW.Rc C L) (centralizerCodeOf C) hR hZ
  refine ⟨c₁ + 40, by omega, fun n g k a b => ?_⟩
  have h := h₁ n g a b
  have h2 := citedPolyBound_add_le (c := c₁) (show n + g + a + b ≤ n + g + k + a + b by omega)
  unfold P6CodeW.bound
  omega

/-- **The constant of the cited P6 code**: the witness of `exists_p6_bound_le C L hL`, read off
its proof by `extract_witness` (a computable term); `p6Const_spec` is its bound
(`40 ≤ p6Const C L hL ∧ ∀ n g k a b, P6CodeW.bound C L n g a b ≤
citedPolyBound (p6Const C L hL) (n + g + k + a + b)`). -/
extract_witness p6Const := exists_p6_bound_le C L hL

/-- The contract of the cited P6 code, as a standalone theorem. -/
theorem p6Code_exec {w : ℕ} (x : Data (16 + P6CodeW.KB C L)) {N f : ℕ}
    {gG gK gA gB : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w) (hbeta : x.regs P6CodeW.beta = radix w)
    (hhalf : x.regs P6CodeW.half = w / 2) (hf : x.regs P6CodeW.frontier = f)
    (hG : PermListAt w x.mem (x.regs P6CodeW.pG) gG f)
    (hA : PermListAt w x.mem (x.regs P6CodeW.pA) gA f)
    (hB : PermListAt w x.mem (x.regs P6CodeW.pB) gB f)
    (hfit : Fits w (f + citedPolyBound (p6Const C L hL) (permListsSize [gG, gK, gA, gB]))) :
    CitedRun w (P6CodeW.program C L) x P6CodeW.frontier
      [P6CodeW.pG, P6CodeW.pK, P6CodeW.pA, P6CodeW.pB, P6CodeW.beta, P6CodeW.half] f
      (citedPolyBound (p6Const C L hL) (permListsSize [gG, gK, gA, gB]))
      fun y => PermListAt w y.mem (y.regs P6CodeW.res) (centralizerModRad O gG gA gB)
        (y.regs P6CodeW.frontier) := by
  have hps : permListsSize [gG, gK, gA, gB] =
      N + (gG.length + (gK.length + (gA.length + (gB.length + 0)))) := rfl
  have hle : P6CodeW.bound C L N gG.length gA.length gB.length ≤
      citedPolyBound (p6Const C L hL) (permListsSize [gG, gK, gA, gB]) := by
    have h := (p6Const_spec C L hL).2 N gG.length gK.length gA.length gB.length
    have e : N + gG.length + gK.length + gA.length + gB.length =
        permListsSize [gG, gK, gA, gB] := by
      rw [hps]; omega
    rwa [e] at h
  obtain ⟨y, hy, hout, hlo, hhi, hmem, hkeep⟩ :=
    P6CodeW.exec C L hw x hf hbeta hhalf hG hA hB (hfit.of_le (by omega))
  refine ⟨y, ew_mono_p6 hy (by omega), hout, hlo, by omega, hmem, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hkeep _ (by simp)

/-- **[KL90, P6(i)] for `K = Rad G` as a cited code** (`QuotientCentralizerCode` of
`WordRAM/OracleContracts.lean`) for the oracle `kl90CentralizerOracle O`, given a cited bound of
the Lemma-9.3′ code `L`. -/
def p6Code : QuotientCentralizerCode (kl90CentralizerOracle O) where
  r := 16 + P6CodeW.KB C L
  code := P6CodeW.program C L
  pG := P6CodeW.pG
  pK := P6CodeW.pK
  pA := P6CodeW.pA
  pB := P6CodeW.pB
  beta := P6CodeW.beta
  half := P6CodeW.half
  frontier := P6CodeW.frontier
  res := P6CodeW.res
  roles_nodup := P6CodeW.roles_nodup
  c := p6Const C L hL
  run_size := fun {N} gG gK gA gB =>
    (length_centralizerModRad_le (O := O) gG gA gB).trans
      (eight_sq_le_citedPolyBound (by have := (p6Const_spec C L hL).1; omega)
        (Nat.le_add_right N _))
  exec := by
    intro w x N f gG gK gA gB hw hbeta hhalf hf hG _ hA hB hfit
    exact p6Code_exec C L hL x hw hbeta hhalf hf hG hA hB hfit

/-- The program of the cited P6 code is `P6CodeW.program C L`: one fixed term in the membership
code and the Lemma-9.3′ code. -/
theorem p6Code_code : (p6Code C L hL).code = P6CodeW.program C L := rfl

end Instance

end ShortestVectorLIP.WordRAM.KL90W
