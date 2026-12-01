import ShortestVectorLIP.WordRAM.IQS.BlowupSel

/-!
# [IQS18] on the word RAM, V: masks and windows of families

Families of the [IQS18]-based shrunk-subspace oracle (`Algorithm.iqsShrunkRun`) that are views of a stored family,
written by the selection program `SelMatW.famCore` of `BlowupSel.lean`: every entry points to an entry of the stored
family or to a shared rational `0`, so no number is read or written. It proves no numbered lemma of the paper.

* `MaskW`: the masked family `iqsMask aR aC B` of the window loop of [IQS18] Lemma 4.1 (`Regularity.lean`), for a
  family `B` (`RatFamAt`) and masks `aR`, `aC` (`MaskAt`).
* `WindowW`: the window family `fun g => (B g).submatrix I J` of `roundFinish`, for index maps `I`, `J` (`IdxAt`).
* `CornerW`: the restriction `fun g => (X g).submatrix Fin.castSucc Fin.castSucc` of `reduceBlowup`, the top left
  `D × D` corner of a family of `(D + 1) × (D + 1)` matrices.

Each program reads the dimensions from the header of its input family and runs `famCore` with its selector (`maskSel`,
`windowSel`, `cornerSel`); `MaskW` first writes a rational `0` (`zeroInit`). The selectors run within `15`, `13` and
`9` instructions. The costs are those of `famCore`: `MaskW.time p m n = famTime p m n 15 + 23`,
`WindowW.time p k l = famTime p k l 13 + 5`, `CornerW.time p D = famTime p D D 9 + 7`, with the allocation
`famAlloc` (plus the six cells of the rational `0` for `MaskW`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace SelMatW

/-- Selector input: the stored family. -/
abbrev pb : Fin 40 := 23
/-- Selector input: the first index array or mask. -/
abbrev pi : Fin 40 := 24
/-- Selector input: the second index array or mask. -/
abbrev pj : Fin 40 := 25
/-- Selector input: the rational `0`. -/
abbrev zp : Fin 40 := 26
/-- Selector input: the number of columns of the stored family. -/
abbrev nb : Fin 40 := 27
/-- Selector scratch. -/
abbrev s0 : Fin 40 := 32
/-- Selector scratch. -/
abbrev s1 : Fin 40 := 33
/-- Selector scratch. -/
abbrev s2 : Fin 40 := 34
/-- Selector scratch. -/
abbrev s3 : Fin 40 := 35

/-- The entry `(i, j)` of matrix `g` of a stored family, read by a selector: the address of its pointer cell lies
below `f`, and the pointer points to the rational `B g i j`. -/
theorem famEntry {w : ℕ} {M₀ : ℕ → ℕ} {PB f p m n : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    (hB : RatFamAt w M₀ PB B f) (g : Fin p) (i : Fin m) (j : Fin n) :
    PB + 3 + g < f ∧ M₀ (PB + 3 + g) + ((i : ℕ) * n + j + 2) < f ∧
      RatAt w M₀ (M₀ (M₀ (PB + 3 + g) + ((i : ℕ) * n + j + 2))) (B g i j) f := by
  have hM := hB.matAt g
  have hidx := idx_lt i.2 j.2
  refine ⟨by have := hB.1; have := g.2; omega, by have := hM.1; omega, ?_⟩
  have e : M₀ (PB + 3 + g) + ((i : ℕ) * n + j + 2) = M₀ (PB + 3 + g) + 2 + (i * n + j) := by omega
  rw [e]
  exact hM.2.2.2 i j

/-! #### The rational `0` -/

/-- The registers written by `zeroInit`. -/
def zeroRegs : List (Fin 40) := [one, two, zp, t, s0, s1, frontier]

/-- The constants `1`, `2` and the rational `0` at the frontier `f` (`[f + 2, f + 4, 0, 0, 1, 1]`), with its address
in `zp` and the frontier at `f + 6`. -/
def zeroInit : Code .standard 40 := ram[
  one ← #1; two ← #2; zp ← frontier; t ← zp + two; *zp ← t; s0 ← t + two; t ← zp + one; *t ← s0;
  s1 ← #0; t ← zp + two; *t ← s1; t ← t + one; *t ← s1; t ← t + one; *t ← one; t ← t + one; *t ← one;
  frontier ← t + one ]

/-- **The rational `0`.** -/
theorem zeroInit_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {f : ℕ} (hf : x.regs frontier = f)
    (hfit : Fits w (f + 6)) :
    ∃ y, ExecWithin w zeroInit x y 18 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zp = f ∧
      y.regs frontier = f + 6 ∧ RatAt w y.mem f 0 (f + 6) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 40, q ∉ zeroRegs → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold zeroInit
  wram_exec [hf]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_, fun a ha => by wram_simp, fun q hq => ?_⟩
  · refine RatVec.ratAt_zero hw ?_ ?_ ?_ ?_ ?_ ?_ (by omega) <;> wram_simp
  · simp only [zeroRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := hq
    wram_simp

/-- The frozen registers seen by a selector of `famCore`, from the data `x` at the start of `famCore`. -/
theorem selRegs {x x₀ y : Data 40} (hx₀ : ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → x₀.regs q = x.regs q)
    (hy : ∀ q : Fin 40, q.val < 32 → q ∉ coreRegs → y.regs q = x₀.regs q) (q : Fin 40) (hq : q.val < 32)
    (hc : q ∉ famRegs) : y.regs q = x.regs q := by
  have hcc : q ∉ coreRegs := fun h => hc (by
    simp only [coreRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [famRegs, List.mem_cons, List.not_mem_nil, or_false]
    rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h])
  rw [hy q hq hcc, hx₀ q hq hc]

end SelMatW

/-! ### Masked families -/

namespace MaskW

open SelMatW

/-- The selector of `iqsMask aR aC B`: the pointer of `B g i j` if `aR i` and `aC j`, the rational `0` otherwise. -/
def maskSel : Code .standard 40 := ram[
  s0 ← pi + ii; s0 ← *s0; s1 ← pj + jj; s1 ← *s1;
  if s0 = one then [
    if s1 = one then [
      s2 ← #3; s2 ← pb + s2; s2 ← s2 + gi; s2 ← *s2; s3 ← ii * nc; s3 ← s3 + jj; s3 ← s3 + two;
      s3 ← s2 + s3; ptr ← *s3 ]
    else [ ptr ← zp ] ]
  else [ ptr ← zp ] ]

/-- **The masked family** `iqsMask aR aC B`, for the family `B` at `pb` and the masks at `pi` and `pj`. -/
def program : Code .standard 40 := ram[
  ⟪zeroInit⟫; np ← *pb; t ← pb + one; nr ← *t; t ← t + one; nc ← *t; ⟪famCore maskSel⟫ ]

/-- The instruction bound. -/
def time (p m n : ℕ) : ℕ := famTime p m n 15 + 23

/-- The cells allocated at the frontier. -/
def alloc (p m n : ℕ) : ℕ := famAlloc p m n + 6

/-- `time` is monotone. -/
theorem time_mono {p p' m m' n n' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') :
    time p m n ≤ time p' m' n' := by
  unfold time
  have := famTime_mono hp hm hn (le_refl 15)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {p p' m m' n n' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') :
    alloc p m n ≤ alloc p' m' n' := by
  unfold alloc
  have := famAlloc_mono hp hm hn
  omega

/-- **The contract of the selector.** -/
theorem maskSel_spec {w : ℕ} (x : Data 40) {M₀ : ℕ → ℕ} {PB AR AC Z f p m n : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {aR : Fin m → Bool} {aC : Fin n → Bool}
    (hpb : x.regs pb = PB) (har : x.regs pi = AR) (hac : x.regs pj = AC) (hzp : x.regs zp = Z)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hnc : x.regs nc = n)
    (hB : RatFamAt w M₀ PB B f) (hR : MaskAt M₀ AR aR f) (hC : MaskAt M₀ AC aC f) (hZ : RatAt w M₀ Z 0 f)
    (hfit : Fits w f) :
    FamSelSpec w maskSel x M₀ f p m n 15 (iqsMask aR aC B) := by
  intro g x₀ hg hx₀ y i j hi hj hii hjj hy hmem
  have r : ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → y.regs q = x.regs q := selRegs hx₀ hy
  have r_pb : y.regs pb = PB := by rw [r pb (by decide) (by decide), hpb]
  have r_pi : y.regs pi = AR := by rw [r pi (by decide) (by decide), har]
  have r_pj : y.regs pj = AC := by rw [r pj (by decide) (by decide), hac]
  have r_zp : y.regs zp = Z := by rw [r zp (by decide) (by decide), hzp]
  have r_one : y.regs one = 1 := by rw [r one (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by rw [r two (by decide) (by decide), htwo]
  have r_nc : y.regs nc = n := by rw [r nc (by decide) (by decide), hnc]
  have r_gi : y.regs gi = g := by
    rw [hy gi (by decide) (by decide), hg]
  have hRi := hR.get ⟨i, hi⟩
  have hCj := hC.get ⟨j, hj⟩
  have hRl : AR + i < f := by have := hR.1; simp at this; omega
  have hCl : AC + j < f := by have := hC.1; simp at this; omega
  have m₁ : y.mem (AR + i) = (aR ⟨i, hi⟩).toNat := by rw [hmem _ hRl, hRi]
  have m₂ : y.mem (AC + j) = (aC ⟨j, hj⟩).toNat := by rw [hmem _ hCl, hCj]
  have hf₁ : Fits w (AR + i) := hfit.of_le (by omega)
  have hf₂ : Fits w (AC + j) := hfit.of_le (by omega)
  obtain ⟨e₁, e₂', e₃'⟩ := famEntry hB g ⟨i, hi⟩ ⟨j, hj⟩
  have e₂ : M₀ (PB + 3 + g) + (i * n + j + 2) < f := e₂'
  have e₃ : RatAt w M₀ (M₀ (M₀ (PB + 3 + g) + (i * n + j + 2))) (B g ⟨i, hi⟩ ⟨j, hj⟩) f := e₃'
  have hidx := idx_lt hi hj
  have m₃ : y.mem (PB + 3 + g) = M₀ (PB + 3 + g) := hmem _ e₁
  have m₄ : y.mem (M₀ (PB + 3 + g) + (i * n + j + 2)) = M₀ (M₀ (PB + 3 + g) + (i * n + j + 2)) :=
    hmem _ e₂
  have hf₃ : Fits w 3 := hfit.of_le (by omega)
  have hf₄ : Fits w (PB + 3) := hfit.of_le (by omega)
  have hf₅ : Fits w (PB + 3 + g) := hfit.of_le (by omega)
  have hf₆ : Fits w (i * n) := hfit.of_le (by omega)
  have hf₇ : Fits w (i * n + j) := hfit.of_le (by omega)
  have hf₈ : Fits w (i * n + j + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (M₀ (PB + 3 + g) + (i * n + j + 2)) := hfit.of_le (by omega)
  unfold maskSel
  by_cases hin : aR ⟨i, hi⟩ = true ∧ aC ⟨j, hj⟩ = true
  · obtain ⟨ha, hb⟩ := hin
    rw [ha] at m₁
    rw [hb] at m₂
    have hv : iqsMask aR aC B g ⟨i, hi⟩ ⟨j, hj⟩ = B g ⟨i, hi⟩ ⟨j, hj⟩ := by
      simp only [iqsMask, Matrix.of_apply]
      rw [ite_eq_left ⟨ha, hb⟩]
    wram_exec [r_pi, r_pj, hii, hjj, m₁, m₂, r_one, r_pb, r_gi, r_nc, r_two, m₃, m₄]
    refine ⟨rfl, fun q hq hp => ?_, ?_⟩
    · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 ∧ q ≠ s3 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
      obtain ⟨n₁, n₂, n₃, n₄⟩ := hq'
      wram_simp
    · wram_simp
      rw [hv]
      exact e₃
  · have hv : iqsMask aR aC B g ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
      simp only [iqsMask, Matrix.of_apply]
      rw [ite_eq_right hin]
    by_cases ha : aR ⟨i, hi⟩ = true
    · have hb : aC ⟨j, hj⟩ = false := by
        cases h : aC ⟨j, hj⟩
        · rfl
        · exact absurd ⟨ha, h⟩ hin
      rw [ha] at m₁
      rw [hb] at m₂
      wram_exec [r_pi, r_pj, hii, hjj, m₁, m₂, r_one, r_zp]
      refine ⟨rfl, fun q hq hp => ?_, ?_⟩
      · have hq' : q ≠ s0 ∧ q ≠ s1 := by
          refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hq)
        obtain ⟨n₁, n₂⟩ := hq'
        wram_simp
      · wram_simp
        rw [hv]
        exact hZ
    · have ha' : aR ⟨i, hi⟩ = false := by simpa using ha
      rw [ha'] at m₁
      wram_exec [r_pi, r_pj, hii, hjj, m₁, m₂, r_one, r_zp]
      refine ⟨rfl, fun q hq hp => ?_, ?_⟩
      · have hq' : q ≠ s0 ∧ q ≠ s1 := by
          refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hq)
        obtain ⟨n₁, n₂⟩ := hq'
        wram_simp
      · wram_simp
        rw [hv]
        exact hZ

/-- **The masked family on the word RAM.** For a family `B` of `p` rational `m × n` matrices at `pb` (`RatFamAt`)
and masks `aR`, `aC` at `pi`, `pj` (`MaskAt`), all below the frontier `f`, the program writes the family
`iqsMask aR aC B` (`RatFamAt`), whose entries point to entries of `B` or to one rational `0`, and leaves its address in
`res`, within `time p m n` instructions and `alloc p m n` cells. Memory below `f`, `pb`, `pi` and `pj` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {PB AR AC f p m n : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {aR : Fin m → Bool} {aC : Fin n → Bool} (hf : x.regs frontier = f) (hpb : x.regs pb = PB)
    (har : x.regs pi = AR) (hac : x.regs pj = AC) (hB : RatFamAt w x.mem PB B f) (hR : MaskAt x.mem AR aR f)
    (hC : MaskAt x.mem AC aC f) (hfit : Fits w (f + alloc p m n)) :
    ∃ y, ExecWithin w program x y (time p m n) ∧
      RatFamAt w y.mem (y.regs res) (iqsMask aR aC B) (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc p m n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pb = PB ∧ y.regs pi = AR ∧ y.regs pj = AC := by
  unfold alloc at hfit
  have hB' := hB
  obtain ⟨hPf, hmp, hmm, hmn, -⟩ := hB'
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (zeroInit_exec hw x hf (hfit.of_le (by omega))) with y₁ ⟨c₁, c₂, c₃, c₄, hz, hm₁, hr₁⟩
  have r_pb : y₁.regs pb = PB := by rw [hr₁ pb (by decide), hpb]
  have hf₁ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (PB + 1 + 1) := hfit.of_le (by omega)
  have m₁ : y₁.mem PB = p := by rw [hm₁ _ (by omega), hmp]
  have m₂ : y₁.mem (PB + 1) = m := by rw [hm₁ _ (by omega), hmm]
  have m₃ : y₁.mem (PB + 1 + 1) = n := by rw [hm₁ _ (by omega), hmn]
  wram_exec [r_pb, c₁, m₁, m₂, m₃]
  refine WP.name fun y₂ hy₂ => ?_
  have d₁ : ∀ q : Fin 40, q ≠ np → q ≠ t → q ≠ nr → q ≠ nc → y₂.regs q = y₁.regs q := fun q h₁ h₂ h₃ h₄ => by
    subst hy₂; wram_simp
  have d₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have d₃ : y₂.regs np = p := by subst hy₂; wram_simp [r_pb, m₁]
  have d₄ : y₂.regs nr = m := by subst hy₂; wram_simp [r_pb, c₁, m₂]
  have d₅ : y₂.regs nc = n := by subst hy₂; wram_simp [r_pb, c₁, m₃]
  have hB₂ : RatFamAt w y₂.mem PB B (f + 6) := by
    rw [d₂]; exact (hB.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hR₂ : MaskAt y₂.mem AR aR (f + 6) := by
    rw [d₂]; exact (hR.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hC₂ : MaskAt y₂.mem AC aC (f + 6) := by
    rw [d₂]; exact (hC.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hz₂ : RatAt w y₂.mem f 0 (f + 6) := by rw [d₂]; exact hz
  have k_pb : y₂.regs pb = PB := by rw [d₁ pb (by decide) (by decide) (by decide) (by decide), r_pb]
  have k_pi : y₂.regs pi = AR := by
    rw [d₁ pi (by decide) (by decide) (by decide) (by decide), hr₁ pi (by decide), har]
  have k_pj : y₂.regs pj = AC := by
    rw [d₁ pj (by decide) (by decide) (by decide) (by decide), hr₁ pj (by decide), hac]
  have k_zp : y₂.regs zp = f := by rw [d₁ zp (by decide) (by decide) (by decide) (by decide), c₃]
  have k_one : y₂.regs one = 1 := by rw [d₁ one (by decide) (by decide) (by decide) (by decide), c₁]
  have k_two : y₂.regs two = 2 := by rw [d₁ two (by decide) (by decide) (by decide) (by decide), c₂]
  have k_fr : y₂.regs frontier = f + 6 := by
    rw [d₁ frontier (by decide) (by decide) (by decide) (by decide), c₄]
  wram_call (famCore_exec maskSel y₂ (M₀ := y₂.mem) (f := f + 6) k_fr le_rfl d₃ d₄ d₅ k_one k_two
    (fun _ _ => rfl) (maskSel_spec y₂ k_pb k_pi k_pj k_zp k_one k_two d₅ hB₂ hR₂ hC₂
      (hz₂.mono le_rfl) (hfit.of_le (by omega))) (hfit.of_le (by omega)))
    with y ⟨k₁, k₂, k₃, k₄, k₅⟩
  refine ⟨by unfold time; omega, k₁, by omega, by unfold alloc; omega,
    fun a ha => by rw [k₄ a (by omega), d₂, hm₁ a ha],
    by rw [k₅ pb (by decide) (by decide), k_pb], by rw [k₅ pi (by decide) (by decide), k_pi],
    by rw [k₅ pj (by decide) (by decide), k_pj]⟩

/-- `MaskW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {PB AR AC f p m n : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {aR : Fin m → Bool} {aC : Fin n → Bool}
    (hf : x.regs (g frontier) = f) (hpb : x.regs (g pb) = PB) (har : x.regs (g pi) = AR)
    (hac : x.regs (g pj) = AC) (hB : RatFamAt w x.mem PB B f) (hR : MaskAt x.mem AR aR f)
    (hC : MaskAt x.mem AC aC f) (hfit : Fits w (f + alloc p m n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p m n) ∧
      RatFamAt w y.mem (y.regs (g res)) (iqsMask aR aC B) (y.regs (g frontier)) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc p m n ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pb) = PB ∧
      y.regs (g pi) = AR ∧ y.regs (g pj) = AC ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpb har hac hB hR hC hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end MaskW

/-! ### Windows -/

namespace WindowW

open SelMatW

/-- The selector of `fun g => (B g).submatrix I J`: the pointer of `B g (I i) (J j)`. -/
def windowSel : Code .standard 40 := ram[
  s0 ← pi + ii; s0 ← *s0; s1 ← pj + jj; s1 ← *s1;
  s2 ← #3; s2 ← pb + s2; s2 ← s2 + gi; s2 ← *s2;
  s3 ← s0 * nb; s3 ← s3 + s1; s3 ← s3 + two; s3 ← s2 + s3; ptr ← *s3 ]

/-- **The window family** `fun g => (B g).submatrix I J`, for the family `B` at `pb`, the index arrays at `pi`, `pj`,
and the numbers `k`, `l` of rows and columns of the window in `nr`, `nc`. -/
def program : Code .standard 40 := ram[
  one ← #1; two ← #2; np ← *pb; t ← pb + two; nb ← *t; ⟪famCore windowSel⟫ ]

/-- The instruction bound. -/
def time (p k l : ℕ) : ℕ := famTime p k l 13 + 5

/-- `time` is monotone. -/
theorem time_mono {p p' k k' l l' : ℕ} (hp : p ≤ p') (hk : k ≤ k') (hl : l ≤ l') :
    time p k l ≤ time p' k' l' := by
  unfold time
  have := famTime_mono hp hk hl (le_refl 13)
  omega

/-- **The contract of the selector.** -/
theorem windowSel_spec {w : ℕ} (x : Data 40) {M₀ : ℕ → ℕ} {PB PI PJ f p m n k l : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {I : Fin k → Fin m} {J : Fin l → Fin n}
    (hpb : x.regs pb = PB) (hpi : x.regs pi = PI) (hpj : x.regs pj = PJ) (htwo : x.regs two = 2)
    (hnb : x.regs nb = n) (hB : RatFamAt w M₀ PB B f) (hI : IdxAt M₀ PI I f) (hJ : IdxAt M₀ PJ J f)
    (hfit : Fits w f) :
    FamSelSpec w windowSel x M₀ f p k l 13 (fun g => (B g).submatrix I J) := by
  intro g x₀ hg hx₀ y i j hi hj hii hjj hy hmem
  have r : ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → y.regs q = x.regs q := selRegs hx₀ hy
  have r_pb : y.regs pb = PB := by rw [r pb (by decide) (by decide), hpb]
  have r_pi : y.regs pi = PI := by rw [r pi (by decide) (by decide), hpi]
  have r_pj : y.regs pj = PJ := by rw [r pj (by decide) (by decide), hpj]
  have r_two : y.regs two = 2 := by rw [r two (by decide) (by decide), htwo]
  have r_nb : y.regs nb = n := by rw [r nb (by decide) (by decide), hnb]
  have r_gi : y.regs gi = g := by rw [hy gi (by decide) (by decide), hg]
  have hIl : PI + i < f := by have := hI.1; simp at this; omega
  have hJl : PJ + j < f := by have := hJ.1; simp at this; omega
  have m₁ : y.mem (PI + i) = I ⟨i, hi⟩ := by rw [hmem _ hIl, hI.get ⟨i, hi⟩]
  have m₂ : y.mem (PJ + j) = J ⟨j, hj⟩ := by rw [hmem _ hJl, hJ.get ⟨j, hj⟩]
  obtain ⟨e₁, e₂', e₃'⟩ := famEntry hB g (I ⟨i, hi⟩) (J ⟨j, hj⟩)
  have hidx := idx_lt (I ⟨i, hi⟩).2 (J ⟨j, hj⟩).2
  have m₃ : y.mem (PB + 3 + g) = M₀ (PB + 3 + g) := hmem _ e₁
  have m₄ : y.mem (M₀ (PB + 3 + g) + ((I ⟨i, hi⟩ : ℕ) * n + J ⟨j, hj⟩ + 2)) =
      M₀ (M₀ (PB + 3 + g) + ((I ⟨i, hi⟩ : ℕ) * n + J ⟨j, hj⟩ + 2)) := hmem _ e₂'
  have hf₀ : Fits w (PI + i) := hfit.of_le (by omega)
  have hf₁ : Fits w (PJ + j) := hfit.of_le (by omega)
  have hf₃ : Fits w 3 := hfit.of_le (by omega)
  have hf₄ : Fits w (PB + 3) := hfit.of_le (by omega)
  have hf₅ : Fits w (PB + 3 + g) := hfit.of_le (by omega)
  have hf₆ : Fits w ((I ⟨i, hi⟩ : ℕ) * n) := hfit.of_le (by omega)
  have hf₇ : Fits w ((I ⟨i, hi⟩ : ℕ) * n + J ⟨j, hj⟩) := hfit.of_le (by omega)
  have hf₈ : Fits w ((I ⟨i, hi⟩ : ℕ) * n + J ⟨j, hj⟩ + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (M₀ (PB + 3 + g) + ((I ⟨i, hi⟩ : ℕ) * n + J ⟨j, hj⟩ + 2)) := hfit.of_le (by omega)
  unfold windowSel
  wram_exec [r_pi, r_pj, hii, hjj, m₁, m₂, r_pb, r_gi, r_nb, r_two, m₃, m₄]
  refine ⟨rfl, fun q hq hp => ?_, ?_⟩
  · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 ∧ q ≠ s3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hq'
    wram_simp
  · wram_simp
    exact e₃'

/-- **The window family on the word RAM.** For a family `B` of `p` rational `m × n` matrices at `pb` (`RatFamAt`),
index arrays `I : Fin k → Fin m`, `J : Fin l → Fin n` at `pi`, `pj` (`IdxAt`), all below the frontier `f`, and `k`, `l`
in `nr`, `nc`, the program writes the family `fun g => (B g).submatrix I J` (`RatFamAt`), whose entries point to
entries of `B`, and leaves its address in `res`, within `time p k l` instructions and `famAlloc p k l` cells. Memory
below `f`, `pb`, `pi`, `pj`, `nr` and `nc` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {PB PI PJ f p m n k l : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {I : Fin k → Fin m} {J : Fin l → Fin n} (hf : x.regs frontier = f)
    (hpb : x.regs pb = PB) (hpi : x.regs pi = PI) (hpj : x.regs pj = PJ) (hk : x.regs nr = k)
    (hl : x.regs nc = l) (hB : RatFamAt w x.mem PB B f) (hI : IdxAt x.mem PI I f) (hJ : IdxAt x.mem PJ J f)
    (hfit : Fits w (f + famAlloc p k l)) :
    ∃ y, ExecWithin w program x y (time p k l) ∧
      RatFamAt w y.mem (y.regs res) (fun g => (B g).submatrix I J) (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + famAlloc p k l ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pb = PB ∧ y.regs pi = PI ∧ y.regs pj = PJ ∧ y.regs nr = k ∧ y.regs nc = l := by
  have hB' := hB
  obtain ⟨hPf, hmp, -, hmn, -⟩ := hB'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (PB + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpb, hmp, hmn]
  refine WP.name fun y₁ hy₁ => ?_
  have d₁ : ∀ q : Fin 40, q ≠ one → q ≠ two → q ≠ np → q ≠ t → q ≠ nb → y₁.regs q = x.regs q :=
    fun q h₁ h₂ h₃ h₄ h₅ => by subst hy₁; wram_simp
  have d₂ : y₁.mem = x.mem := by subst hy₁; rfl
  have d₃ : y₁.regs np = p := by subst hy₁; wram_simp [hpb, hmp]
  have d₄ : y₁.regs nb = n := by subst hy₁; wram_simp [hpb, hmn]
  have d₅ : y₁.regs one = 1 := by subst hy₁; wram_simp
  have d₆ : y₁.regs two = 2 := by subst hy₁; wram_simp
  have k_pb : y₁.regs pb = PB := by rw [d₁ pb (by decide) (by decide) (by decide) (by decide) (by decide), hpb]
  have k_pi : y₁.regs pi = PI := by rw [d₁ pi (by decide) (by decide) (by decide) (by decide) (by decide), hpi]
  have k_pj : y₁.regs pj = PJ := by rw [d₁ pj (by decide) (by decide) (by decide) (by decide) (by decide), hpj]
  have k_nr : y₁.regs nr = k := by rw [d₁ nr (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have k_nc : y₁.regs nc = l := by rw [d₁ nc (by decide) (by decide) (by decide) (by decide) (by decide), hl]
  have k_fr : y₁.regs frontier = f := by
    rw [d₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide), hf]
  have hB₁ : RatFamAt w y₁.mem PB B f := by rw [d₂]; exact hB
  have hI₁ : IdxAt y₁.mem PI I f := by rw [d₂]; exact hI
  have hJ₁ : IdxAt y₁.mem PJ J f := by rw [d₂]; exact hJ
  wram_call (famCore_exec windowSel y₁ (M₀ := y₁.mem) (f := f) k_fr le_rfl d₃ k_nr k_nc d₅ d₆
    (fun _ _ => rfl) (windowSel_spec y₁ k_pb k_pi k_pj d₆ d₄ hB₁ hI₁ hJ₁ (hfit.of_le (by omega)))
    (hfit.of_le (by omega))) with y ⟨k₁, k₂, k₃, k₄, k₅⟩
  refine ⟨by unfold time; omega, k₁, k₂, k₃, fun a ha => by rw [k₄ a ha, d₂],
    by rw [k₅ pb (by decide) (by decide), k_pb], by rw [k₅ pi (by decide) (by decide), k_pi],
    by rw [k₅ pj (by decide) (by decide), k_pj], by rw [k₅ nr (by decide) (by decide), k_nr],
    by rw [k₅ nc (by decide) (by decide), k_nc]⟩

/-- `WindowW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {PB PI PJ f p m n k l : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {I : Fin k → Fin m} {J : Fin l → Fin n}
    (hf : x.regs (g frontier) = f) (hpb : x.regs (g pb) = PB) (hpi : x.regs (g pi) = PI)
    (hpj : x.regs (g pj) = PJ) (hk : x.regs (g nr) = k) (hl : x.regs (g nc) = l)
    (hB : RatFamAt w x.mem PB B f) (hI : IdxAt x.mem PI I f) (hJ : IdxAt x.mem PJ J f)
    (hfit : Fits w (f + famAlloc p k l)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p k l) ∧
      RatFamAt w y.mem (y.regs (g res)) (fun i => (B i).submatrix I J) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + famAlloc p k l ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pb) = PB ∧ y.regs (g pi) = PI ∧ y.regs (g pj) = PJ ∧ y.regs (g nr) = k ∧ y.regs (g nc) = l ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpb hpi hpj hk hl hB hI hJ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end WindowW

/-! ### The top left corner -/

namespace CornerW

open SelMatW

/-- The selector of `fun g => (X g).submatrix Fin.castSucc Fin.castSucc`: the pointer of `X g i j`. -/
def cornerSel : Code .standard 40 := ram[
  s2 ← #3; s2 ← pb + s2; s2 ← s2 + gi; s2 ← *s2;
  s3 ← ii * nb; s3 ← s3 + jj; s3 ← s3 + two; s3 ← s2 + s3; ptr ← *s3 ]

/-- **The top left corner** `fun g => (X g).submatrix Fin.castSucc Fin.castSucc` of a family `X` of
`(D + 1) × (D + 1)` matrices at `pb`. -/
def program : Code .standard 40 := ram[
  one ← #1; two ← #2; np ← *pb; t ← pb + two; nb ← *t; nr ← nb - one; nc ← nr; ⟪famCore cornerSel⟫ ]

/-- The instruction bound. -/
def time (p D : ℕ) : ℕ := famTime p D D 9 + 7

/-- `time` is monotone. -/
theorem time_mono {p p' D D' : ℕ} (hp : p ≤ p') (hD : D ≤ D') : time p D ≤ time p' D' := by
  unfold time
  have := famTime_mono hp hD hD (le_refl 9)
  omega

/-- **The contract of the selector.** -/
theorem cornerSel_spec {w : ℕ} (x : Data 40) {M₀ : ℕ → ℕ} {PB f p D : ℕ}
    {X : Fin p → Matrix (Fin (D + 1)) (Fin (D + 1)) ℚ} (hpb : x.regs pb = PB) (htwo : x.regs two = 2)
    (hnb : x.regs nb = D + 1) (hX : RatFamAt w M₀ PB X f) (hfit : Fits w f) :
    FamSelSpec w cornerSel x M₀ f p D D 9 (fun g => (X g).submatrix Fin.castSucc Fin.castSucc) := by
  intro g x₀ hg hx₀ y i j hi hj hii hjj hy hmem
  have r : ∀ q : Fin 40, q.val < 32 → q ∉ famRegs → y.regs q = x.regs q := selRegs hx₀ hy
  have r_pb : y.regs pb = PB := by rw [r pb (by decide) (by decide), hpb]
  have r_two : y.regs two = 2 := by rw [r two (by decide) (by decide), htwo]
  have r_nb : y.regs nb = D + 1 := by rw [r nb (by decide) (by decide), hnb]
  have r_gi : y.regs gi = g := by rw [hy gi (by decide) (by decide), hg]
  obtain ⟨e₁, e₂', e₃'⟩ := famEntry hX g (Fin.castSucc ⟨i, hi⟩) (Fin.castSucc ⟨j, hj⟩)
  have e₂ : M₀ (PB + 3 + g) + (i * (D + 1) + j + 2) < f := e₂'
  have e₃ : RatAt w M₀ (M₀ (M₀ (PB + 3 + g) + (i * (D + 1) + j + 2)))
      (X g (Fin.castSucc ⟨i, hi⟩) (Fin.castSucc ⟨j, hj⟩)) f := e₃'
  have m₃ : y.mem (PB + 3 + g) = M₀ (PB + 3 + g) := hmem _ e₁
  have m₄ : y.mem (M₀ (PB + 3 + g) + (i * (D + 1) + j + 2)) = M₀ (M₀ (PB + 3 + g) + (i * (D + 1) + j + 2)) :=
    hmem _ e₂
  have hf₃ : Fits w 3 := hfit.of_le (by omega)
  have hf₄ : Fits w (PB + 3) := hfit.of_le (by omega)
  have hf₅ : Fits w (PB + 3 + g) := hfit.of_le (by omega)
  have hf₆ : Fits w (i * (D + 1)) := hfit.of_le (by omega)
  have hf₇ : Fits w (i * (D + 1) + j) := hfit.of_le (by omega)
  have hf₈ : Fits w (i * (D + 1) + j + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (M₀ (PB + 3 + g) + (i * (D + 1) + j + 2)) := hfit.of_le (by omega)
  unfold cornerSel
  wram_exec [hii, hjj, r_pb, r_gi, r_nb, r_two, m₃, m₄]
  refine ⟨rfl, fun q hq hp => ?_, ?_⟩
  · have hq' : q ≠ s2 ∧ q ≠ s3 := by
      refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hq)
    obtain ⟨n₃, n₄⟩ := hq'
    wram_simp
  · wram_simp
    exact e₃

/-- **The top left corner on the word RAM.** For a family `X` of `p` rational `(D + 1) × (D + 1)` matrices at `pb`
(`RatFamAt`) below the frontier `f`, the program writes the family `fun g => (X g).submatrix Fin.castSucc Fin.castSucc`
of `D × D` matrices (`RatFamAt`), whose entries point to entries of `X`, and leaves its address in `res`, within
`time p D` instructions and `famAlloc p D D` cells. Memory below `f` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {PB f p D : ℕ} {X : Fin p → Matrix (Fin (D + 1)) (Fin (D + 1)) ℚ}
    (hf : x.regs frontier = f) (hpb : x.regs pb = PB) (hX : RatFamAt w x.mem PB X f)
    (hfit : Fits w (f + famAlloc p D D)) :
    ∃ y, ExecWithin w program x y (time p D) ∧
      RatFamAt w y.mem (y.regs res) (fun g => (X g).submatrix Fin.castSucc Fin.castSucc) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + famAlloc p D D ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pb = PB := by
  have hX' := hX
  obtain ⟨hPf, hmp, -, hmn, -⟩ := hX'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (PB + 2) := hfit.of_le (by omega)
  have hD1 : D ≤ D * D := Nat.le_mul_self D
  have hD2 : D * D + 2 ≤ (p + 1) * (D * D + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hf₂ : Fits w D := hfit.of_le (by unfold famAlloc; omega)
  unfold program
  wram_exec [hpb, hmp, hmn]
  refine WP.name fun y₁ hy₁ => ?_
  have d₁ : ∀ q : Fin 40, q ≠ one → q ≠ two → q ≠ np → q ≠ t → q ≠ nb → q ≠ nr → q ≠ nc →
      y₁.regs q = x.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by subst hy₁; wram_simp
  have d₂ : y₁.mem = x.mem := by subst hy₁; rfl
  have d₃ : y₁.regs np = p := by subst hy₁; wram_simp [hpb, hmp]
  have d₄ : y₁.regs nb = D + 1 := by subst hy₁; wram_simp [hpb, hmn]
  have d₅ : y₁.regs one = 1 := by subst hy₁; wram_simp
  have d₆ : y₁.regs two = 2 := by subst hy₁; wram_simp
  have d₇ : y₁.regs nr = D := by subst hy₁; wram_simp [hpb, hmn]
  have d₈ : y₁.regs nc = D := by subst hy₁; wram_simp [hpb, hmn]
  have k_pb : y₁.regs pb = PB := by
    rw [d₁ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpb]
  have k_fr : y₁.regs frontier = f := by
    rw [d₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hf]
  have hX₁ : RatFamAt w y₁.mem PB X f := by rw [d₂]; exact hX
  wram_call (famCore_exec cornerSel y₁ (M₀ := y₁.mem) (f := f) k_fr le_rfl d₃ d₇ d₈ d₅ d₆
    (fun _ _ => rfl) (cornerSel_spec y₁ k_pb d₆ d₄ hX₁ (hfit.of_le (by omega)))
    (hfit.of_le (by omega))) with y ⟨k₁, k₂, k₃, k₄, k₅⟩
  refine ⟨by unfold time; omega, k₁, k₂, k₃, fun a ha => by rw [k₄ a ha, d₂],
    by rw [k₅ pb (by decide) (by decide), k_pb]⟩

/-- `CornerW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {PB f p D : ℕ} {X : Fin p → Matrix (Fin (D + 1)) (Fin (D + 1)) ℚ} (hf : x.regs (g frontier) = f)
    (hpb : x.regs (g pb) = PB) (hX : RatFamAt w x.mem PB X f) (hfit : Fits w (f + famAlloc p D D)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p D) ∧
      RatFamAt w y.mem (y.regs (g res)) (fun i => (X i).submatrix Fin.castSucc Fin.castSucc) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + famAlloc p D D ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pb) = PB ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hg (exec hw (x.comap g) hf hpb hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end CornerW

end ShortestVectorLIP.WordRAM.IqsW
