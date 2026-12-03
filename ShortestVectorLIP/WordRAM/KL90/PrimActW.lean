import ShortestVectorLIP.WordRAM.KL90.OrbitPtsW
import ShortestVectorLIP.WordRAM.KL90.ActImagesW
import ShortestVectorLIP.WordRAM.KL90.FirstRepsW
import ShortestVectorLIP.WordRAM.KL90.MaxBlockW3
import ShortestVectorLIP.Algorithm.KL90.PrimAction

/-!
# [KL90] stage W3 on the word RAM: the action on a minimal block system of an orbit

Lemma 9.3′ (on the orbit of a moved point) and Lemma 9.2 (on the orbit of a pair) use the action of
`G = ⟨S⟩` on a minimal block system of the orbit of `x₀` modulo an invariant relation `r`
(`primAct r S x₀ fuel h`, `Algorithm/KL90/PrimAction.lean`). On generators it is
`actImages (labRel lab) bpts (actImages r pts S)` (`map_primAct_eq`) with `pts` the orbit points,
`lab = maxBlockLabels (actImages r pts S) 0` and `bpts = classPts … lab`. `PrimActW` computes it:
the orbit points (`OrbitPtsW`, fuel and cap `F`), the test `2 ≤ |pts|`, the induced action
(`ActImagesW`), the labels (kl-w1d's `MaxBlockW`), the block representatives (`FirstRepsW` with
`labEqCode`, `classPts_eq_firstReps`) and the action on them (`ActImagesW` with `finActCode`,
`labEqCode`). No result of the paper is proved here.

## Main definitions and results

* `map_primAct_eq` (Level F);
* `PrimActW.program Ca Ce` (`32 + KB` registers: `pS 0, px0 1, pc 2, nn 3, beta 4, half 5,
  frontier 6, res 7, fc 8, flag 9, mb 15`, one shared bank at `32`), `PrimActW.exec`: for an orbit
  of at most `F` entries, `flag = 1`, `|primPts|` in `mb` and `S.map (primAct (rel c) S x₀ F _)` at
  `res` when the orbit has at least two points, and `flag = 0` otherwise.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Level F -/

/-- **The action on the blocks, on generators.** -/
theorem map_primAct_eq {n : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin n)) X] (r : X → X → Bool)
    (S : List (Equiv.Perm (Fin n))) (x₀ : X) (fuel : ℕ)
    (h : 0 < (KL90.orbitPts r S [x₀] fuel).length) :
    S.map (KL90.primAct r S x₀ fuel h) =
      KL90.actImages (KL90.labRel (KL90.primLab r S x₀ fuel h)) (KL90.primPts r S x₀ fuel h)
        (KL90.actImages r (KL90.orbitPts r S [x₀] fuel) S) := by
  unfold KL90.actImages KL90.primAct
  rw [List.map_map]
  rfl

namespace PrimActW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}

/-! ### Registers -/

/-- The size of the shared bank. -/
abbrev KB (Ca : ActCode R act) (Ce : EqvCode R RC rel) : ℕ :=
  max (32 + OrbitPtsW.KB Ca Ce) (max (48 + ActOrbitW.bk Ca Ce) (max 96
    (max (32 + labEqCode.r) (48 + ActOrbitW.bk finActCode labEqCode))))

section Le

variable (Ca : ActCode R act) (Ce : EqvCode R RC rel)

theorem h1 : 32 + OrbitPtsW.KB Ca Ce ≤ KB Ca Ce := le_max_left _ _
theorem h2 : 48 + ActOrbitW.bk Ca Ce ≤ KB Ca Ce := (le_max_left _ _).trans (le_max_right _ _)
theorem h3 : 96 ≤ KB Ca Ce :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem h4 : 32 + labEqCode.r ≤ KB Ca Ce :=
  (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem h5 : 48 + ActOrbitW.bk finActCode labEqCode ≤ KB Ca Ce :=
  (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)

end Le

/-- The shared bank: register `j` of a routine is register `32 + j`. -/
def bnk (Ca : ActCode R act) (Ce : EqvCode R RC rel) {k : ℕ} (hk : k ≤ KB Ca Ce) (j : Fin k) :
    Fin (32 + KB Ca Ce) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem bnk_injective (Ca : ActCode R act) (Ce : EqvCode R RC rel) {k : ℕ} (hk : k ≤ KB Ca Ce) :
    (bnk Ca Ce hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bnk] at this; exact Fin.ext (by omega)

theorem bnk_ne (Ca : ActCode R act) (Ce : EqvCode R RC rel) {k : ℕ} (hk : k ≤ KB Ca Ce)
    (j : Fin k) (i : Fin (32 + KB Ca Ce)) (hi : i.val < 32) : bnk Ca Ce hk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bnk] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the start point (kept). -/
abbrev px0 : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the context of the test (kept). -/
abbrev pc : Fin (32 + M) := ⟨2, by omega⟩
/-- Input: the degree (kept). -/
abbrev nn : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨6, by omega⟩
/-- Output: the images of the generators on the blocks. -/
abbrev res : Fin (32 + M) := ⟨7, by omega⟩
/-- Input: the fuel and cap (kept). -/
abbrev fc : Fin (32 + M) := ⟨8, by omega⟩
/-- Output: `1` iff the orbit has at least two points. -/
abbrev flag : Fin (32 + M) := ⟨9, by omega⟩
/-- The number of orbit points. -/
abbrev mm : Fin (32 + M) := ⟨10, by omega⟩
/-- The orbit points. -/
abbrev pP : Fin (32 + M) := ⟨11, by omega⟩
/-- The induced action on the orbit. -/
abbrev pT1 : Fin (32 + M) := ⟨12, by omega⟩
/-- The labels of the blocks. -/
abbrev pLab : Fin (32 + M) := ⟨13, by omega⟩
/-- The block representatives. -/
abbrev pB : Fin (32 + M) := ⟨14, by omega⟩
/-- Output: the number of blocks. -/
abbrev mb : Fin (32 + M) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨16, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + M) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨18, by omega⟩

end Regs

section BRegs

variable {Ca : ActCode R act} {Ce : EqvCode R RC rel}

/-- Bank register `0`. -/
abbrev o0 : Fin (32 + KB Ca Ce) := ⟨32, by have := h3 Ca Ce; omega⟩
/-- Bank register `1`. -/
abbrev o1 : Fin (32 + KB Ca Ce) := ⟨33, by have := h3 Ca Ce; omega⟩
/-- Bank register `2`. -/
abbrev o2 : Fin (32 + KB Ca Ce) := ⟨34, by have := h3 Ca Ce; omega⟩
/-- Bank register `3`. -/
abbrev o3 : Fin (32 + KB Ca Ce) := ⟨35, by have := h3 Ca Ce; omega⟩
/-- Bank register `4`. -/
abbrev o4 : Fin (32 + KB Ca Ce) := ⟨36, by have := h3 Ca Ce; omega⟩
/-- Bank register `5`. -/
abbrev o5 : Fin (32 + KB Ca Ce) := ⟨37, by have := h3 Ca Ce; omega⟩
/-- Bank register `6`. -/
abbrev o6 : Fin (32 + KB Ca Ce) := ⟨38, by have := h3 Ca Ce; omega⟩
/-- Bank register `7`. -/
abbrev o7 : Fin (32 + KB Ca Ce) := ⟨39, by have := h3 Ca Ce; omega⟩
/-- Bank register `8`. -/
abbrev o8 : Fin (32 + KB Ca Ce) := ⟨40, by have := h3 Ca Ce; omega⟩

end BRegs

/-! ### The program -/

variable (Ca : ActCode R act) (Ce : EqvCode R RC rel)

/-- Part A: the orbit points and their number. -/
def partA : Code .standard (32 + KB Ca Ce) := ram[
  zero ← #0; two ← #2; flag ← #0;
  o0 ← pS; o1 ← px0; o2 ← pc; o3 ← nn; o4 ← beta; o5 ← half; o6 ← frontier; o8 ← fc;
  ⟪(OrbitPtsW.program Ca Ce).rename (bnk Ca Ce (h1 Ca Ce))⟫; pP ← o7; frontier ← o6; mm ← *pP ]

/-- Part B: the induced action on the orbit and the labels of a minimal block system. -/
def partB : Code .standard (32 + KB Ca Ce) := ram[
  flag ← #1;
  o0 ← pS; o1 ← pP; o2 ← pc; o3 ← nn; o4 ← beta; o5 ← half; o6 ← frontier;
  ⟪(ActImagesW.program Ca Ce).rename (bnk Ca Ce (h2 Ca Ce))⟫; pT1 ← o7; frontier ← o6;
  o0 ← pT1; o1 ← zero; o2 ← mm; o3 ← frontier;
  ⟪MaxBlockW.program.rename (bnk Ca Ce (h3 Ca Ce))⟫; pLab ← o4; frontier ← o3 ]

/-- Part C: the block representatives and the action on them. -/
def partC : Code .standard (32 + KB Ca Ce) := ram[
  o0 ← pLab; o1 ← mm; o2 ← beta; o3 ← half; o4 ← frontier;
  ⟪(FirstRepsW.program labEqCode).rename (bnk Ca Ce (h4 Ca Ce))⟫; pB ← o5; frontier ← o4;
  mb ← *pB;
  o0 ← pT1; o1 ← pB; o2 ← pLab; o3 ← mm; o4 ← beta; o5 ← half; o6 ← frontier;
  ⟪(ActImagesW.program finActCode labEqCode).rename (bnk Ca Ce (h5 Ca Ce))⟫; res ← o7;
  frontier ← o6 ]

/-- **The action on a minimal block system of the orbit of `x₀`.** -/
def program : Code .standard (32 + KB Ca Ce) := ram[
  t ← t; ⟪partA Ca Ce⟫; if mm < two then [ t ← t ] else [ ⟪partB Ca Ce⟫; ⟪partC Ca Ce⟫ ] ]

/-- The instruction bound, for degree `N`, `ns` generators, a context of size `cs`, the fuel `F`,
`m` orbit points and `b` blocks. -/
def time (N ns cs F m b : ℕ) : ℕ :=
  OrbitPtsW.time Ca Ce N ns cs 0 F + ActImagesW.time Ca Ce N ns m cs 0 + MaxBlockW.time m ns +
    FirstRepsW.time labEqCode m 0 + ActImagesW.time finActCode labEqCode m ns b 0 0 + 100

/-- The cells allocated. -/
def alloc (N ns cs F m b : ℕ) : ℕ :=
  OrbitPtsW.alloc Ca Ce N cs 0 F + ActImagesW.alloc Ca Ce N ns m cs 0 + MaxBlockW.alloc m ns +
    FirstRepsW.alloc labEqCode m 0 + ActImagesW.alloc finActCode labEqCode m ns b 0 0

/-- The block representatives are the first representatives of the label classes. -/
theorem primPts_eq_firstReps {n : ℕ} {Y : Type*} [MulAction (Equiv.Perm (Fin n)) Y]
    (r : Y → Y → Bool) (S : List (Equiv.Perm (Fin n))) (x₀ : Y) (fuel : ℕ)
    (h : 0 < (KL90.orbitPts r S [x₀] fuel).length) :
    KL90.primPts r S x₀ fuel h =
      firstReps (KL90.labRel (KL90.primLab r S x₀ fuel h))
        (List.finRange (KL90.orbitPts r S [x₀] fuel).length) :=
  classPts_eq_firstReps _ _

/-- The cells of `ActImagesW` bound the final frontier. -/
theorem actImages_fr_le (Ca' : ActCode R act) (Ce' : EqvCode R RC rel) (N ns m cs s : ℕ) :
    1 + ns + ns * (3 * m + 2) ≤ ActImagesW.alloc Ca' Ce' N ns m cs s := by
  unfold ActImagesW.alloc; omega

/-- Two is a word. -/
theorem fits_two {w : ℕ} (hw : 2 ≤ w) : Fits w 2 := by
  unfold Fits
  calc 2 < 2 ^ 2 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw

set_option maxHeartbeats 8000000 in
/-- **Part A**: the orbit points (`OrbitPtsW`) and their number. -/
theorem partA_exec [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]
    (hact : ∀ {N : ℕ} (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q)
    (hR0 : ∀ {N : ℕ} (q : X N), R.size q = 0) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB Ca Ce))
    {N f F : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N} (hf : x.regs frontier = f)
    (hn : x.regs nn = N) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hF : x.regs fc = F) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hcap : (KL90.actOrbit (rel c) S [x₀] F).length ≤ F)
    (hfit : Fits w (f + OrbitPtsW.alloc Ca Ce N (RC.size c) 0 F)) :
    ∃ y, ExecWithin w (partA Ca Ce) x y (OrbitPtsW.time Ca Ce N S.length (RC.size c) 0 F + 20) ∧
      PtsAt R w y.mem (y.regs pP) (KL90.orbitPts (rel c) S [x₀] F) (y.regs frontier) ∧
      f ≤ y.regs pP ∧ y.regs frontier ≤ f + OrbitPtsW.alloc Ca Ce N (RC.size c) 0 F ∧
      y.regs mm = (KL90.orbitPts (rel c) S [x₀] F).length ∧ y.regs flag = 0 ∧ y.regs zero = 0 ∧
      y.regs two = 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB Ca Ce), (q.val < 6 ∨ q = fc) → y.regs q = x.regs q := by
  have hact' : ∀ (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q := fun g q => hact g q
  have hℓ : (actIterCap act (rel c) S F F [(x₀, [])]).length ≤ F := by
    rw [length_actIterCap_eq act hact' (rel c) S x₀ hcap]; exact hcap
  have hsx : R.size x₀ = 0 := hR0 x₀
  have f2 := fits_two hw
  have f0 : Fits w 0 := f2.of_le (by omega)
  unfold partA
  wram_exec [hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hP₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    OrbitPtsW.exec_rename Ca Ce hw (bnk Ca Ce (h1 Ca Ce)) (bnk_injective Ca Ce (h1 Ca Ce)) y₁
      (N := N) (f := f) (F := F) (S := S) (c := c) (x₀ := x₀)
      (by show y₁.regs o6 = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs o3 = N; subst hy₁; wram_simp [hn])
      (by show y₁.regs o4 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs o5 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs o8 = F; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs o0) S f
          have e : y₁.regs o0 = x.regs pS := by subst hy₁; wram_simp
          rw [em₁, e]; exact hS)
      (by show R.At w y₁.mem (y₁.regs o1) x₀ f
          have e : y₁.regs o1 = x.regs px0 := by subst hy₁; wram_simp
          rw [em₁, e]; exact hx₀)
      (by show RC.At w y₁.mem (y₁.regs o2) c f
          have e : y₁.regs o2 = x.regs pc := by subst hy₁; wram_simp
          rw [em₁, e]; exact hc)
      hℓ (by rw [hsx]; exact hfit)
  refine WP.of_execWithin hy₂ ?_
  rw [hsx] at hhi₂
  have k₂ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun j => bnk_ne Ca Ce (h1 Ca Ce) j q hq
  obtain ⟨PP, hPP⟩ : ∃ v, y₂.regs o7 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs o6 = v := ⟨_, rfl⟩
  have hPeq := map_fst_actIterCap_eq act hact' (rel c) S x₀ hcap
  have hP₂' : PtsAt R w y₂.mem PP (KL90.orbitPts (rel c) S [x₀] F) F₁ := by
    rw [← hPP, ← hF₁, ← hPeq]; exact hP₂
  have hPlo : f ≤ PP := by rw [← hPP]; exact hlo₂
  have hF₁hi : F₁ ≤ f + OrbitPtsW.alloc Ca Ce N (RC.size c) 0 F := by rw [← hF₁]; exact hhi₂
  have hmP : y₂.mem PP = (KL90.orbitPts (rel c) S [x₀] F).length := hP₂'.2.1
  have fPP : Fits w PP := hfit.of_le (by have := hP₂'.1; omega)
  have eT : OrbitPtsW.time Ca Ce N S.length (RC.size c) (R.size x₀) F =
      OrbitPtsW.time Ca Ce N S.length (RC.size c) 0 F := by rw [hsx]
  wram_exec [hPP, hF₁, hmP]
  refine ⟨by wram_simp; exact hP₂', by wram_simp; omega, by wram_simp; omega,
    by wram_simp, ?_, ?_, ?_, fun a ha => by wram_simp; rw [hmem₂ a ha, em₁], fun q hq => ?_⟩
  · wram_simp; rw [k₂ flag (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ zero (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ two (by simp)]; subst hy₁; wram_simp
  · have hq' : q.val < 6 ∨ q.val = 8 := by rcases hq with h | rfl; exact Or.inl h; exact Or.inr rfl
    have n1 : q ≠ mm := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
    have n2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have n3 : q ≠ pP := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have n4 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have n5 : q ≠ two := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have n6 : q ≠ flag := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have a0 : q ≠ o0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ o1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ o2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ o3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ o4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have a5 : q ≠ o5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have a6 : q ≠ o6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have a8 : q ≠ o8 := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
    wram_simp
    rw [k₂ q (by omega)]
    subst hy₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **Part B**: the induced action on a list of points (`ActImagesW`) and the labels of a minimal
block system (`MaxBlockW`). -/
theorem partB_exec [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]
    (hact : ∀ {N : ℕ} (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q)
    (hR0 : ∀ {N : ℕ} (q : X N), R.size q = 0) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB Ca Ce))
    {N F : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {pts : List (X N)}
    (h0 : 0 < pts.length) (hf : x.regs frontier = F)
    (hn : x.regs nn = N) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hmm : x.regs mm = pts.length) (hzero : x.regs zero = 0)
    (hS : PermListAt w x.mem (x.regs pS) S F) (hP : PtsAt R w x.mem (x.regs pP) pts F)
    (hc : RC.At w x.mem (x.regs pc) c F)
    (hfit : Fits w (F + ActImagesW.alloc Ca Ce N S.length pts.length (RC.size c) 0 +
      MaxBlockW.alloc pts.length S.length)) :
    ∃ y, ExecWithin w (partB Ca Ce) x y (ActImagesW.time Ca Ce N S.length pts.length (RC.size c) 0 +
        MaxBlockW.time pts.length S.length + 30) ∧
      y.regs pT1 = F ∧
      PermListAt w y.mem F (KL90.actImages (rel c) pts S)
        (F + 1 + S.length + S.length * (3 * pts.length + 2)) ∧
      y.regs pLab = F + 1 + S.length + S.length * (3 * pts.length + 2) ∧
      FunAt y.mem (F + 1 + S.length + S.length * (3 * pts.length + 2))
        (KL90.maxBlockLabels (KL90.actImages (rel c) pts S) ⟨0, h0⟩)
        (F + 1 + S.length + S.length * (3 * pts.length + 2) + 1 + pts.length) ∧
      y.regs frontier = F + 1 + S.length + S.length * (3 * pts.length + 2) + 1 + pts.length ∧
      y.regs flag = 1 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → q ≠ frontier → q ≠ flag → q ≠ pT1 → q ≠ pLab →
        y.regs q = x.regs q := by
  have hact' : ∀ (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q := fun g q => hact g q
  have f1 : Fits w 1 := (fits_two hw).of_le (by omega)
  unfold partB
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have s₁ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → q ≠ flag → y₁.regs q = x.regs q := by
    intro q hq e
    have a0 : q ≠ o0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ o1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ o2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ o3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ o4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have a5 : q ≠ o5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have a6 : q ≠ o6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hres₂, hT₂, hfr₂, hmem₂, -, -, -, -, -, -, hframe₂⟩ :=
    ActImagesW.exec_rename Ca Ce (bnk Ca Ce (h2 Ca Ce)) (bnk_injective Ca Ce (h2 Ca Ce)) hw y₁
      (N := N) (f := F) (S := S) (c := c) (pts := pts) (s := 0)
      (by show y₁.regs o6 = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs o3 = N; subst hy₁; wram_simp [hn])
      (by show y₁.regs o4 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs o5 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs o0) S F
          have e : y₁.regs o0 = x.regs pS := by subst hy₁; wram_simp
          rw [em₁, e]; exact hS)
      (by show PtsAt R w y₁.mem (y₁.regs o1) pts F
          have e : y₁.regs o1 = x.regs pP := by subst hy₁; wram_simp
          rw [em₁, e]; exact hP)
      (by show RC.At w y₁.mem (y₁.regs o2) c F
          have e : y₁.regs o2 = x.regs pc := by subst hy₁; wram_simp
          rw [em₁, e]; exact hc)
      (fun q _ => hR0 q) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun j => bnk_ne Ca Ce (h2 Ca Ce) j q hq
  have hres₂' : y₂.regs o7 = F := hres₂
  have hfr₂' : y₂.regs o6 = F + 1 + S.length + S.length * (3 * pts.length + 2) := hfr₂
  have hTA := map_inducedFunA_eq act hact' (rel c) pts S
  have hT₂' : PermListAt w y₂.mem F (KL90.actImages (rel c) pts S)
      (F + 1 + S.length + S.length * (3 * pts.length + 2)) := by
    rw [← hTA, ← hfr₂']; exact hT₂
  have hlT : (KL90.actImages (rel c) pts S).length = S.length := by
    unfold KL90.actImages; rw [List.length_map]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp), s₁ zero (by simp) (by simp), hzero]
  have y₂mm : y₂.regs mm = pts.length := by
    rw [k₂ mm (by simp), s₁ mm (by simp) (by simp), hmm]
  have hA := actImages_fr_le Ca Ce N S.length pts.length (RC.size c) 0
  have fF : Fits w (F + 1 + S.length + S.length * (3 * pts.length + 2)) := hfit.of_le (by omega)
  wram_exec [hres₂', hfr₂', y₂zero, y₂mm]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, hres₄, hlab₄, hfr₄, hmem₄, -, -, -, hframe₄⟩ :=
    MaxBlockW.exec_rename (bnk Ca Ce (h3 Ca Ce)) (bnk_injective Ca Ce (h3 Ca Ce)) y₃ (w := w)
      (M := pts.length) (f := F + 1 + S.length + S.length * (3 * pts.length + 2))
      (S := KL90.actImages (rel c) pts S) (p := ⟨0, h0⟩)
      (by show y₃.regs o3 = F + 1 + S.length + S.length * (3 * pts.length + 2); subst hy₃; wram_simp)
      (by show y₃.regs o2 = pts.length; subst hy₃; wram_simp)
      (by show y₃.regs o1 = 0; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs o0) _ _
          have e : y₃.regs o0 = F := by subst hy₃; wram_simp
          rw [e, em₃]; exact hT₂')
      (by rw [hlT]; exact hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun j => bnk_ne Ca Ce (h3 Ca Ce) j q hq
  have hres₄' : y₄.regs o4 = F + 1 + S.length + S.length * (3 * pts.length + 2) := hres₄
  have hfr₄' : y₄.regs o3 = F + 1 + S.length + S.length * (3 * pts.length + 2) + 1 + pts.length :=
    hfr₄
  have hMT : MaxBlockW.time pts.length (KL90.actImages (rel c) pts S).length =
      MaxBlockW.time pts.length S.length := by rw [hlT]
  wram_exec [hres₄', hfr₄']
  refine ⟨?_, ?_, by wram_simp, by wram_simp; exact hlab₄, by wram_simp, ?_,
    fun a ha => ?_, fun q hq e1 e2 e3 e4 => ?_⟩
  · wram_simp; rw [k₄ pT1 (by simp)]; subst hy₃; wram_simp
  · wram_simp
    exact hT₂'.mono_mem fun a ha => by rw [hmem₄ a ha, em₃]
  · wram_simp; rw [k₄ flag (by simp)]; subst hy₃; wram_simp
    rw [k₂ flag (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [hmem₄ a (by omega), em₃, hmem₂ a ha, em₁]
  · have a0 : q ≠ o0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ o1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ o2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ o3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    wram_simp
    rw [k₄ q hq]; subst hy₃; wram_simp
    rw [k₂ q hq, s₁ q hq e2]

set_option maxHeartbeats 8000000 in
/-- **Part C**: the block representatives (`FirstRepsW` with `labEqCode`) and the action on them
(`ActImagesW` with `finActCode`, `labEqCode`). -/
theorem partC_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB Ca Ce)) {m F : ℕ}
    {T : List (Equiv.Perm (Fin m))} {lab : Fin m → Fin m} (hf : x.regs frontier = F)
    (hmm : x.regs mm = m) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT1) T F) (hL : FunAt x.mem (x.regs pLab) lab F)
    (hfit : Fits w (F + FirstRepsW.alloc labEqCode m 0 +
      ActImagesW.alloc finActCode labEqCode m T.length m 0 0)) :
    ∃ y, ExecWithin w (partC Ca Ce) x y (FirstRepsW.time labEqCode m 0 +
        ActImagesW.time finActCode labEqCode m T.length
          (firstReps (KL90.labRel lab) (List.finRange m)).length 0 0 + 30) ∧
      y.regs mb = (firstReps (KL90.labRel lab) (List.finRange m)).length ∧
      PermListAt w y.mem (y.regs res)
        (KL90.actImages (KL90.labRel lab) (firstReps (KL90.labRel lab) (List.finRange m)) T)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + FirstRepsW.alloc labEqCode m 0 +
        ActImagesW.alloc finActCode labEqCode m T.length m 0 0 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → q ≠ frontier → q ≠ res → q ≠ pB → q ≠ mb →
        y.regs q = x.regs q := by
  have hlb : (firstReps (KL90.labRel lab) (List.finRange m)).length ≤ m :=
    (length_firstReps_le _ _).trans (by rw [List.length_finRange])
  have hA3 : FirstRepsW.alloc labEqCode m 0 = 2 * m + 1 + 12 := FirstRepsW.alloc_labEqCode m 0
  unfold partC
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hres₂, hB₂, hfr₂, hmem₂, -, -, -, -, hframe₂⟩ :=
    FirstRepsW.exec_rename labEqCode (bnk Ca Ce (h4 Ca Ce)) (bnk_injective Ca Ce (h4 Ca Ce)) hw y₁
      (N := m) (f := F) (c := lab)
      (by show y₁.regs o4 = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs o1 = m; subst hy₁; wram_simp [hmm])
      (by show y₁.regs o2 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs o3 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show FunAt y₁.mem (y₁.regs o0) lab F
          have e : y₁.regs o0 = x.regs pLab := by subst hy₁; wram_simp
          rw [e, em₁]; exact hL)
      (by show Fits w (F + FirstRepsW.alloc labEqCode m 0); exact hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun j => bnk_ne Ca Ce (h4 Ca Ce) j q hq
  have hres₂' : y₂.regs o5 = F := hres₂
  have hfr₂' : y₂.regs o4 = F + 2 * m + 1 := hfr₂
  have hB₂' : PtsAt finRep w y₂.mem F (firstReps (KL90.labRel lab) (List.finRange m))
      (F + 2 * m + 1) := by rw [← hfr₂']; exact hB₂
  have hmB : y₂.mem F = (firstReps (KL90.labRel lab) (List.finRange m)).length := hB₂'.2.1
  have m₂ : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have s₁ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₁.regs q = x.regs q := by
    intro q hq
    have a0 : q ≠ o0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ o1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ o2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ o3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ o4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    subst hy₁; wram_simp
  have y₂v : y₂.regs pT1 = x.regs pT1 ∧ y₂.regs pLab = x.regs pLab ∧ y₂.regs mm = m ∧
      y₂.regs beta = radix w ∧ y₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [k₂ _ (by simp), s₁ _ (by simp)]
    · exact hmm
    · exact hbeta
    · exact hhalf
  obtain ⟨y₂T, y₂L, y₂m, y₂b, y₂h⟩ := y₂v
  have fF : Fits w F := hfit.of_le (by omega)
  wram_exec [hres₂', hfr₂', hmB, y₂T, y₂L, y₂m, y₂b, y₂h]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hAm := ActImagesW.alloc_mono finActCode labEqCode m 0 0 (le_refl T.length) hlb
  obtain ⟨y₄, hy₄, hres₄, hX₄, hfr₄, hmem₄, -, -, -, -, -, -, hframe₄⟩ :=
    ActImagesW.exec_rename finActCode labEqCode (bnk Ca Ce (h5 Ca Ce))
      (bnk_injective Ca Ce (h5 Ca Ce)) hw y₃ (N := m) (f := F + 2 * m + 1) (S := T) (c := lab)
      (pts := firstReps (KL90.labRel lab) (List.finRange m)) (s := 0)
      (by show y₃.regs o6 = F + 2 * m + 1; subst hy₃; wram_simp)
      (by show y₃.regs o3 = m; subst hy₃; wram_simp)
      (by show y₃.regs o4 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs o5 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs o0) T (F + 2 * m + 1)
          have e : y₃.regs o0 = x.regs pT1 := by subst hy₃; wram_simp
          rw [e, em₃]; exact (hT.mono_mem m₂).mono (by omega))
      (by show PtsAt finRep w y₃.mem (y₃.regs o1) _ (F + 2 * m + 1)
          have e : y₃.regs o1 = F := by subst hy₃; wram_simp
          rw [e, em₃]; exact hB₂')
      (by show FunAt y₃.mem (y₃.regs o2) lab (F + 2 * m + 1)
          have e : y₃.regs o2 = x.regs pLab := by subst hy₃; wram_simp
          rw [e, em₃]; exact (hL.mono_mem m₂).mono (by omega))
      (fun _ _ => rfl)
      (by show Fits w (F + 2 * m + 1 + ActImagesW.alloc finActCode labEqCode m T.length
            (firstReps (KL90.labRel lab) (List.finRange m)).length 0 0)
          exact hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun j => bnk_ne Ca Ce (h5 Ca Ce) j q hq
  have hres₄' : y₄.regs o7 = F + 2 * m + 1 := hres₄
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs o6 = v := ⟨_, rfl⟩
  have hF₂e : F₂ = F + 2 * m + 1 + 1 + T.length +
      T.length * (3 * (firstReps (KL90.labRel lab) (List.finRange m)).length + 2) := by
    rw [← hF₂]; exact hfr₄
  have hTA := map_inducedFunA_eq (fun g x => g x) (fun g x => (Equiv.Perm.smul_def g x).symm)
    (KL90.labRel lab) (firstReps (KL90.labRel lab) (List.finRange m)) T
  have hX₄' : PermListAt w y₄.mem (F + 2 * m + 1)
      (KL90.actImages (KL90.labRel lab) (firstReps (KL90.labRel lab) (List.finRange m)) T) F₂ := by
    rw [← hTA, ← hF₂]; exact hX₄
  have hA := actImages_fr_le finActCode labEqCode m T.length
    (firstReps (KL90.labRel lab) (List.finRange m)).length 0 0
  have eT : ActImagesW.time finActCode labEqCode m T.length
      (firstReps (KL90.labRel lab) (List.finRange m)).length (funRep.size lab) 0 =
      ActImagesW.time finActCode labEqCode m T.length
        (firstReps (KL90.labRel lab) (List.finRange m)).length 0 0 := rfl
  have eF : FirstRepsW.time labEqCode m (funRep.size lab) = FirstRepsW.time labEqCode m 0 := rfl
  wram_exec [hres₄', hF₂]
  refine ⟨?_, by wram_simp; exact hX₄', by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun q hq e1 e2 e3 e4 => ?_⟩
  · wram_simp; rw [k₄ mb (by simp)]; subst hy₃; wram_simp
  · wram_simp; rw [hmem₄ a (by omega), em₃, m₂ a ha]
  · have a0 : q ≠ o0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ o1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ o2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ o3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ o4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have a5 : q ≠ o5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have a6 : q ≠ o6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    wram_simp
    rw [k₄ q hq]; subst hy₃; wram_simp
    rw [k₂ q hq, s₁ q hq]

set_option maxHeartbeats 8000000 in
/-- **The action on a minimal block system on the word RAM.** With `S` (`PermListAt`, degree `N`
in `nn`), the start point `x₀` and the context `c` at `pS`, `px0`, `pc` below the frontier `f`,
the fuel and cap `F` in `fc`, an orbit enumeration of at most `F` entries, `radix w` and `w / 2` in
`beta`, `half`, and `f + alloc … F F F` fitting a word: if the orbit has at least two points, the
program sets `flag` to `1`, `mb` to the number of blocks and writes
`S.map (primAct (rel c) S x₀ F _)` (`PermListAt`) at `res`; otherwise it sets `flag` to `0`.
Memory below `f` and the registers `0–5`, `fc` are unchanged. -/
theorem exec [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]
    (hact : ∀ {N : ℕ} (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q)
    (hR0 : ∀ {N : ℕ} (q : X N), R.size q = 0) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB Ca Ce))
    {N f F : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N} (hf : x.regs frontier = f)
    (hn : x.regs nn = N) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hF : x.regs fc = F) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hcap : (KL90.actOrbit (rel c) S [x₀] F).length ≤ F)
    (hfit : Fits w (f + alloc Ca Ce N S.length (RC.size c) F F F)) :
    ∃ y, ExecWithin w (program Ca Ce) x y (time Ca Ce N S.length (RC.size c) F F F) ∧
      (∀ h : 2 ≤ (KL90.orbitPts (rel c) S [x₀] F).length,
        y.regs flag = 1 ∧ y.regs mb = (KL90.primPts (rel c) S x₀ F (by omega)).length ∧
        PermListAt w y.mem (y.regs res) (S.map (KL90.primAct (rel c) S x₀ F (by omega)))
          (y.regs frontier)) ∧
      ((KL90.orbitPts (rel c) S [x₀] F).length < 2 → y.regs flag = 0) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Ca Ce N S.length (RC.size c) F F F ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB Ca Ce), (q.val < 6 ∨ q = fc) → y.regs q = x.regs q := by
  have hlenO : (KL90.orbitPts (rel c) S [x₀] F).length ≤ F := by
    unfold KL90.orbitPts; rw [List.length_map]; exact hcap
  have hal : alloc Ca Ce N S.length (RC.size c) F F F = OrbitPtsW.alloc Ca Ce N (RC.size c) 0 F +
      ActImagesW.alloc Ca Ce N S.length F (RC.size c) 0 + MaxBlockW.alloc F S.length +
      FirstRepsW.alloc labEqCode F 0 + ActImagesW.alloc finActCode labEqCode F S.length F 0 0 := rfl
  have htm : time Ca Ce N S.length (RC.size c) F F F = OrbitPtsW.time Ca Ce N S.length (RC.size c) 0 F +
      ActImagesW.time Ca Ce N S.length F (RC.size c) 0 + MaxBlockW.time F S.length +
      FirstRepsW.time labEqCode F 0 + ActImagesW.time finActCode labEqCode F S.length F 0 0 + 100 :=
    rfl
  rw [hal] at hfit ⊢
  rw [htm]
  unfold program
  wram_exec
  refine WP.name fun y₀ hy₀ => ?_
  have hy₀r : ∀ q, q ≠ t → y₀.regs q = x.regs q := fun q hq => by subst hy₀; wram_simp
  have hy₀m : y₀.mem = x.mem := by subst hy₀; rfl
  obtain ⟨y₁, hy₁, hP₁, hPlo, hF₁hi, hmm₁, hfl₁, hz₁, ht₁, hm₁, hk₁⟩ :=
    partA_exec Ca Ce hact hR0 hw y₀ (by rw [hy₀r _ (Fin.ne_of_val_ne (by simp)), hf])
      (by rw [hy₀r _ (Fin.ne_of_val_ne (by simp)), hn]) (by rw [hy₀r _ (Fin.ne_of_val_ne (by simp)), hbeta])
      (by rw [hy₀r _ (Fin.ne_of_val_ne (by simp)), hhalf]) (by rw [hy₀r _ (Fin.ne_of_val_ne (by simp)), hF])
      (by rw [hy₀r _ (Fin.ne_of_val_ne (by simp)), hy₀m]; exact hS)
      (by rw [hy₀r _ (Fin.ne_of_val_ne (by simp)), hy₀m]; exact hx₀) (by rw [hy₀r _ (Fin.ne_of_val_ne (by simp)), hy₀m]; exact hc)
      hcap (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hP₁ hF₁hi
  have hF₁lo : f ≤ F₁ := by have := hP₁.1; omega
  have hk₁' : ∀ q : Fin (32 + KB Ca Ce), (q.val < 6 ∨ q = fc) → y₁.regs q = x.regs q := by
    intro q hq
    have hqt : q ≠ t := by
      rcases hq with h | rfl
      · exact Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
      · exact Fin.ne_of_val_ne (by simp)
    rw [hk₁ q hq, hy₀r q hqt]
  have hm₁' : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, hy₀m]
  by_cases h2 : 2 ≤ (KL90.orbitPts (rel c) S [x₀] F).length
  swap
  · wram_exec [hmm₁, ht₁]
    refine ⟨fun h => absurd h h2, fun _ => by wram_simp [hfl₁], by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hm₁' a ha, fun q hq => ?_⟩
    have hq' : q.val < 6 ∨ q.val = 8 := by rcases hq with h | rfl; exact Or.inl h; exact Or.inr rfl
    have n1 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    wram_simp; exact hk₁' q hq
  have h0 : 0 < (KL90.orbitPts (rel c) S [x₀] F).length := by omega
  have hAm := ActImagesW.alloc_mono Ca Ce N (RC.size c) 0 (le_refl S.length) hlenO
  have hMm := MaxBlockW.alloc_mono hlenO (le_refl S.length)
  wram_exec [hmm₁, ht₁]
  obtain ⟨y₂, hy₂, hpT₂, hT₂, hpL₂, hL₂, hfr₂, hfl₂, hm₂, hk₂⟩ :=
    partB_exec Ca Ce hact hR0 hw y₁ (S := S) (c := c) h0 hF₁
      (by rw [hk₁' nn (by simp), hn]) (by rw [hk₁' beta (by simp), hbeta])
      (by rw [hk₁' half (by simp), hhalf]) hmm₁ hz₁
      (by rw [hk₁' pS (by simp)]; exact (hS.mono_mem hm₁').mono hF₁lo) hP₁
      (by rw [hk₁' pc (by simp)]; exact RC.mono (RC.mono_mem hc hm₁') hF₁lo)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have hlT : (KL90.actImages (rel c) (KL90.orbitPts (rel c) S [x₀] F) S).length = S.length := by
    unfold KL90.actImages; rw [List.length_map]
  have hA3 : FirstRepsW.alloc labEqCode (KL90.orbitPts (rel c) S [x₀] F).length 0 ≤
      FirstRepsW.alloc labEqCode F 0 := by
    rw [FirstRepsW.alloc_labEqCode, FirstRepsW.alloc_labEqCode]; omega
  have hA4 : ActImagesW.alloc finActCode labEqCode (KL90.orbitPts (rel c) S [x₀] F).length
      S.length (KL90.orbitPts (rel c) S [x₀] F).length 0 0 ≤
      ActImagesW.alloc finActCode labEqCode F S.length F 0 0 :=
    ActImagesW.alloc_mono finActCode labEqCode F 0 0 (le_refl S.length) hlenO
  have hAfr := actImages_fr_le Ca Ce N S.length (KL90.orbitPts (rel c) S [x₀] F).length
    (RC.size c) 0
  have hMfr : 1 + (KL90.orbitPts (rel c) S [x₀] F).length ≤
      MaxBlockW.alloc (KL90.orbitPts (rel c) S [x₀] F).length S.length := by
    unfold MaxBlockW.alloc; omega
  obtain ⟨y₃, hy₃, hmb₃, hX₃, hlo₃, hhi₃, hm₃, hk₃⟩ :=
    partC_exec Ca Ce hw y₂ hfr₂ (by rw [hk₂ mm (by simp) (by simp) (by simp) (by simp) (by simp),
      hmm₁]) (by rw [hk₂ beta (by simp) (by simp) (by simp) (by simp) (by simp),
      hk₁' beta (by simp), hbeta]) (by rw [hk₂ half (by simp) (by simp) (by simp) (by simp)
      (by simp), hk₁' half (by simp), hhalf])
      (by rw [hpT₂]; exact hT₂.mono (by omega))
      (by rw [hpL₂]; exact hL₂)
      (by rw [hlT]; exact hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  have hpp : KL90.primPts (rel c) S x₀ F h0 = firstReps (KL90.labRel
      (KL90.maxBlockLabels (KL90.actImages (rel c) (KL90.orbitPts (rel c) S [x₀] F) S) ⟨0, h0⟩))
      (List.finRange (KL90.orbitPts (rel c) S [x₀] F).length) :=
    primPts_eq_firstReps (rel c) S x₀ F h0
  have hfin : S.map (KL90.primAct (rel c) S x₀ F h0) = KL90.actImages (KL90.labRel
      (KL90.maxBlockLabels (KL90.actImages (rel c) (KL90.orbitPts (rel c) S [x₀] F) S) ⟨0, h0⟩))
      (KL90.primPts (rel c) S x₀ F h0)
      (KL90.actImages (rel c) (KL90.orbitPts (rel c) S [x₀] F) S) :=
    map_primAct_eq (rel c) S x₀ F h0
  rw [← hpp] at hX₃ hmb₃
  rw [← hfin] at hX₃
  have hlb : (KL90.primPts (rel c) S x₀ F h0).length ≤ F := by
    rw [hpp]; exact (length_firstReps_le _ _).trans (by rw [List.length_finRange]; exact hlenO)
  have hTm1 := ActImagesW.time_mono Ca Ce N (RC.size c) 0 (le_refl S.length) hlenO
  have hTm2 := MaxBlockW.time_mono (l := S.length) (l' := S.length) hlenO (le_refl _)
  have hTm3 := FirstRepsW.time_labEqCode_mono (N := (KL90.orbitPts (rel c) S [x₀] F).length)
    (N' := F) 0 0 hlenO
  have hTm4 := ActImagesW.time_mono finActCode labEqCode F 0 0 (le_refl S.length) hlb
  have e4 : ActImagesW.time finActCode labEqCode (KL90.orbitPts (rel c) S [x₀] F).length
      (KL90.actImages (rel c) (KL90.orbitPts (rel c) S [x₀] F) S).length
      (firstReps (KL90.labRel (KL90.maxBlockLabels (KL90.actImages (rel c)
        (KL90.orbitPts (rel c) S [x₀] F) S) ⟨0, h0⟩))
        (List.finRange (KL90.orbitPts (rel c) S [x₀] F).length)).length 0 0 =
      ActImagesW.time finActCode labEqCode F S.length (KL90.primPts (rel c) S x₀ F h0).length 0 0 := by
    rw [hlT, ← hpp]; rfl
  have hA4' : ActImagesW.alloc finActCode labEqCode (KL90.orbitPts (rel c) S [x₀] F).length
      (KL90.actImages (rel c) (KL90.orbitPts (rel c) S [x₀] F) S).length
      (KL90.orbitPts (rel c) S [x₀] F).length 0 0 ≤
      ActImagesW.alloc finActCode labEqCode F S.length F 0 0 := by rw [hlT]; exact hA4
  have hAm' : ActImagesW.alloc Ca Ce N S.length (KL90.orbitPts (rel c) S [x₀] F).length
      (RC.size c) 0 ≤ ActImagesW.alloc Ca Ce N S.length F (RC.size c) 0 := hAm
  refine ⟨by omega, fun _ => ⟨?_, hmb₃, hX₃⟩, fun h => absurd h (by omega), by omega, by omega,
    fun a ha => by rw [hm₃ a (by omega), hm₂ a (by omega), hm₁' a ha], fun q hq => ?_⟩
  · rw [hk₃ flag (by simp) (by simp) (by simp) (by simp) (by simp), hfl₂]
  · have hq' : q.val < 6 ∨ q.val = 8 := by rcases hq with h | rfl; exact Or.inl h; exact Or.inr rfl
    rw [hk₃ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 6; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 7; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 14; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 15; omega)),
      hk₂ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 6; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 9; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 12; omega))
      (Fin.ne_of_val_ne (by show q.val ≠ 13; omega))]
    exact hk₁' q hq

end PrimActW

end ShortestVectorLIP.WordRAM.KL90W
