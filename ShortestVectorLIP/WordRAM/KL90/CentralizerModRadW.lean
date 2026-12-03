import ShortestVectorLIP.WordRAM.KL90.RadicalGensW

/-!
# [KL90] stage W3 on the word RAM: P6(i) for `K = Rad G`

Word-RAM (Level W) refinement of `centralizerModRad O gG gA gB` (`Algorithm/KL90/RadicalChain.lean`,
Luk87 §3 via Luk93 Prop. 7.3; `centralizerModRad_oracle_spec`: the specification of
`QuotientCentralizerOracle` under R′):

`centralizerModRad O gG gA gB = preimageGens O gA UA (centralizerGens O UA UB)`, with
`UA = gA.map (slpMap O gG I)`, `UB = gB.map (slpMap O gG I)` and `I = radImages O gG` (the images
under `ψ`, whose kernel is the solvable radical).

## The program `CentralizerModRadW C R Z` (`16 + KC` registers: `pG 0, pA 1, pB 2, nn 3, beta 4,
half 5, frontier 6, res 7, …`; one bank at `16` shared by the radical-chain code `R`,
`SLPMapListW C` (twice), the centralizer code `Z` and `PreimageGensW C`)

No result of the paper is proved here.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace CentralizerModRadW

variable {O : MembershipOracle}

/-- The size of the shared bank. -/
abbrev KC (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O) : ℕ :=
  max (max R.r (16 + SLPMapListW.bk C)) (max Z.r (16 + PreimageGensW.bk C))

section Banks

variable {C : MembershipCode O} {R : RadImagesCodeW O} {Z : CentralizerCodeW O}

theorem le_KC_r : R.r ≤ KC C R Z := le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_KC_s : 16 + SLPMapListW.bk C ≤ KC C R Z := le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_KC_z : Z.r ≤ KC C R Z := le_trans (le_max_left _ _) (le_max_right _ _)
theorem le_KC_q : 16 + PreimageGensW.bk C ≤ KC C R Z :=
  le_trans (le_max_right _ _) (le_max_right _ _)

end Banks

variable (C : MembershipCode O) (R : RadImagesCodeW O) (Z : CentralizerCodeW O)

/-- The bank of the radical-chain code. -/
def rb (j : Fin R.r) : Fin (16 + KC C R Z) :=
  ⟨16 + j.val, by have := j.2; have := le_KC_r (C := C) (R := R) (Z := Z); omega⟩
/-- The bank of `SLPMapListW`. -/
def sb (j : Fin (16 + SLPMapListW.bk C)) : Fin (16 + KC C R Z) :=
  ⟨16 + j.val, by have := j.2; have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- The bank of the centralizer code. -/
def zb (j : Fin Z.r) : Fin (16 + KC C R Z) :=
  ⟨16 + j.val, by have := j.2; have := le_KC_z (C := C) (R := R) (Z := Z); omega⟩
/-- The bank of `PreimageGensW`. -/
def qb (j : Fin (16 + PreimageGensW.bk C)) : Fin (16 + KC C R Z) :=
  ⟨16 + j.val, by have := j.2; have := le_KC_q (C := C) (R := R) (Z := Z); omega⟩

theorem rb_injective : (rb C R Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [rb] at this; exact Fin.ext (by omega)
theorem sb_injective : (sb C R Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sb] at this; exact Fin.ext (by omega)
theorem zb_injective : (zb C R Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [zb] at this; exact Fin.ext (by omega)
theorem qb_injective : (qb C R Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [qb] at this; exact Fin.ext (by omega)
theorem rb_ne (j : Fin R.r) (i : Fin (16 + KC C R Z)) (hi : i.val < 16) : rb C R Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [rb] at this; omega
theorem sb_ne (j : Fin (16 + SLPMapListW.bk C)) (i : Fin (16 + KC C R Z)) (hi : i.val < 16) :
    sb C R Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sb] at this; omega
theorem zb_ne (j : Fin Z.r) (i : Fin (16 + KC C R Z)) (hi : i.val < 16) : zb C R Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [zb] at this; omega
theorem qb_ne (j : Fin (16 + PreimageGensW.bk C)) (i : Fin (16 + KC C R Z)) (hi : i.val < 16) :
    qb C R Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [qb] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators of `G` (kept). -/
abbrev pG : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the generators of `A` (kept). -/
abbrev pA : Fin (16 + M) := ⟨1, by omega⟩
/-- Input: the generators of `B` (kept). -/
abbrev pB : Fin (16 + M) := ⟨2, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (16 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (16 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (16 + M) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨6, by omega⟩
/-- Output: the address of `centralizerModRad O gG gA gB`. -/
abbrev res : Fin (16 + M) := ⟨7, by omega⟩
/-- The images `radImages O gG`. -/
abbrev pI : Fin (16 + M) := ⟨8, by omega⟩
/-- The list `UA`. -/
abbrev pUA : Fin (16 + M) := ⟨9, by omega⟩
/-- The list `UB`. -/
abbrev pUB : Fin (16 + M) := ⟨10, by omega⟩
/-- The centralizer `C_{UA}(UB)`. -/
abbrev pC : Fin (16 + M) := ⟨11, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O} {R : RadImagesCodeW O} {Z : CentralizerCodeW O}

/-- Bank register `R.pS`. -/
abbrev rpS : Fin (16 + KC C R Z) := rb C R Z R.pS
/-- Bank register `R.nn`. -/
abbrev rnn : Fin (16 + KC C R Z) := rb C R Z R.nn
/-- Bank register `R.beta`. -/
abbrev rbeta : Fin (16 + KC C R Z) := rb C R Z R.beta
/-- Bank register `R.half`. -/
abbrev rhalf : Fin (16 + KC C R Z) := rb C R Z R.half
/-- Bank register `R.frontier`. -/
abbrev rfr : Fin (16 + KC C R Z) := rb C R Z R.frontier
/-- Bank register `R.res`. -/
abbrev rres : Fin (16 + KC C R Z) := rb C R Z R.res
/-- Bank register `Z.pS`. -/
abbrev zpS : Fin (16 + KC C R Z) := zb C R Z Z.pS
/-- Bank register `Z.pH`. -/
abbrev zpH : Fin (16 + KC C R Z) := zb C R Z Z.pH
/-- Bank register `Z.nn`. -/
abbrev znn : Fin (16 + KC C R Z) := zb C R Z Z.nn
/-- Bank register `Z.beta`. -/
abbrev zbeta : Fin (16 + KC C R Z) := zb C R Z Z.beta
/-- Bank register `Z.half`. -/
abbrev zhalf : Fin (16 + KC C R Z) := zb C R Z Z.half
/-- Bank register `Z.frontier`. -/
abbrev zfr : Fin (16 + KC C R Z) := zb C R Z Z.frontier
/-- Bank register `Z.res`. -/
abbrev zres : Fin (16 + KC C R Z) := zb C R Z Z.res
/-- Bank register 0. -/
abbrev c0 : Fin (16 + KC C R Z) := ⟨16, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- Bank register 1. -/
abbrev c1 : Fin (16 + KC C R Z) := ⟨17, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- Bank register 2. -/
abbrev c2 : Fin (16 + KC C R Z) := ⟨18, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- Bank register 3. -/
abbrev c3 : Fin (16 + KC C R Z) := ⟨19, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- Bank register 4. -/
abbrev c4 : Fin (16 + KC C R Z) := ⟨20, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- Bank register 5. -/
abbrev c5 : Fin (16 + KC C R Z) := ⟨21, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- Bank register 6. -/
abbrev c6 : Fin (16 + KC C R Z) := ⟨22, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- Bank register 7. -/
abbrev c7 : Fin (16 + KC C R Z) := ⟨23, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩
/-- Bank register 8. -/
abbrev c8 : Fin (16 + KC C R Z) := ⟨24, by have := le_KC_s (C := C) (R := R) (Z := Z); omega⟩

end BRegs

/-- **P6(i), `K = Rad G`**: `ψ`, the images of `A` and `B`, the centralizer in the image, and the
preimage. -/
def program : Code .standard (16 + KC C R Z) := ram[
  rpS ← pG; rnn ← nn; rbeta ← beta; rhalf ← half; rfr ← frontier;
  ⟪R.code.rename (rb C R Z)⟫; pI ← rres; frontier ← rfr;
  c0 ← pG; c1 ← pI; c2 ← pA; c3 ← nn; c4 ← beta; c5 ← half; c6 ← frontier;
  ⟪(SLPMapListW.program C).rename (sb C R Z)⟫; pUA ← c7; frontier ← c6;
  c0 ← pG; c1 ← pI; c2 ← pB; c3 ← nn; c4 ← beta; c5 ← half; c6 ← frontier;
  ⟪(SLPMapListW.program C).rename (sb C R Z)⟫; pUB ← c7; frontier ← c6;
  zpS ← pUA; zpH ← pUB; znn ← nn; zbeta ← beta; zhalf ← half; zfr ← frontier;
  ⟪Z.code.rename (zb C R Z)⟫; pC ← zres; frontier ← zfr;
  c0 ← pA; c1 ← pUA; c2 ← pC; c3 ← nn; c4 ← nn; c5 ← beta; c6 ← half; c7 ← frontier;
  ⟪(PreimageGensW.program C).rename (qb C R Z)⟫; res ← c8; frontier ← c7 ]

/-- The bound on the centralizer generators: `(2n)²`. -/
abbrev cz (n : ℕ) : ℕ := (n + n) * (n + n)

/-- The instruction bound for degree `n`, `g = |gG|`, `a = |gA|`, `b = |gB|`. -/
def time (n g a b : ℕ) : ℕ :=
  R.time n g + SLPMapListW.time C n n g a + SLPMapListW.time C n n g b + Z.time n a b +
    PreimageGensW.time C n n a a (cz n) + 80

/-- The cells allocated. -/
def alloc (n g a b : ℕ) : ℕ :=
  R.time n g + SLPMapListW.alloc C n n g a + SLPMapListW.alloc C n n g b + Z.time n a b +
    PreimageGensW.alloc C n n a a (cz n)

theorem preimage_time_mono (n m s t : ℕ) {u u' : ℕ} (h : u ≤ u') :
    PreimageGensW.time C n m s t u ≤ PreimageGensW.time C n m s t u' := by
  unfold PreimageGensW.time SLPMapListW.time PermListAppendW.time
  have := Nat.mul_le_mul_right (SLPMapListW.stepTime C m n t + 6) h
  omega

theorem preimage_alloc_mono (n m s t : ℕ) {u u' : ℕ} (h : u ≤ u') :
    PreimageGensW.alloc C n m s t u ≤ PreimageGensW.alloc C n m s t u' := by
  unfold PreimageGensW.alloc SLPMapListW.alloc
  have := Nat.mul_le_mul_right (SLPMapW.alloc C m n t) h
  omega

set_option maxHeartbeats 16000000 in
/-- **P6(i), `K = Rad G`, on the word RAM.** With `gG`, `gA`, `gB` (`PermListAt`, degree `n` in
`nn`) at `pG`, `pA`, `pB` below the frontier `f`, `radix w` and `w / 2` in `beta`, `half`, and
`f + alloc C R Z n |gG| |gA| |gB|` fitting a word, the program writes
`centralizerModRad O gG gA gB` (`PermListAt`) at the address in `res`, within
`time C R Z n |gG| |gA| |gB|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + KC C R Z)) {n f : ℕ}
    {gG gA gB : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hA : PermListAt w x.mem (x.regs pA) gA f)
    (hB : PermListAt w x.mem (x.regs pB) gB f)
    (hfit : Fits w (f + alloc C R Z n gG.length gA.length gB.length)) :
    ∃ y, ExecWithin w (program C R Z) x y (time C R Z n gG.length gA.length gB.length) ∧
      PermListAt w y.mem (y.regs res) (centralizerModRad O gG gA gB) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C R Z n gG.length gA.length gB.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pG = x.regs pG ∧ y.regs pA = x.regs pA ∧
      y.regs pB = x.regs pB ∧ y.regs nn = n ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ :=
    RadicalGensW.radCode_roles_ne R
  have hRi := rb_injective C R Z
  have l1 : rpS (C := C) (R := R) (Z := Z) ≠ rnn := fun e => d1 (hRi e)
  have l2 : rpS (C := C) (R := R) (Z := Z) ≠ rbeta := fun e => d2 (hRi e)
  have l3 : rpS (C := C) (R := R) (Z := Z) ≠ rhalf := fun e => d3 (hRi e)
  have l4 : rpS (C := C) (R := R) (Z := Z) ≠ rfr := fun e => d4 (hRi e)
  have l6 : rnn (C := C) (R := R) (Z := Z) ≠ rbeta := fun e => d6 (hRi e)
  have l7 : rnn (C := C) (R := R) (Z := Z) ≠ rhalf := fun e => d7 (hRi e)
  have l8 : rnn (C := C) (R := R) (Z := Z) ≠ rfr := fun e => d8 (hRi e)
  have l10 : rbeta (C := C) (R := R) (Z := Z) ≠ rhalf := fun e => d10 (hRi e)
  have l11 : rbeta (C := C) (R := R) (Z := Z) ≠ rfr := fun e => d11 (hRi e)
  have l13 : rhalf (C := C) (R := R) (Z := Z) ≠ rfr := fun e => d13 (hRi e)
  have o1 : ∀ k, rb C R Z k ≠ nn := fun k => rb_ne C R Z k nn (by simp)
  have o2 : ∀ k, rb C R Z k ≠ beta := fun k => rb_ne C R Z k beta (by simp)
  have o3 : ∀ k, rb C R Z k ≠ half := fun k => rb_ne C R Z k half (by simp)
  have o4 : ∀ k, rb C R Z k ≠ frontier := fun k => rb_ne C R Z k frontier (by simp)
  have hal : alloc C R Z n gG.length gA.length gB.length = R.time n gG.length +
      SLPMapListW.alloc C n n gG.length gA.length + SLPMapListW.alloc C n n gG.length gB.length +
      Z.time n gA.length gB.length + PreimageGensW.alloc C n n gA.length gA.length (cz n) := rfl
  unfold program time
  -- the radical chain
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    R.exec_rename hRi y₁ (S := gG) hw
      (by show y₁.regs rbeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs rhalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs rfr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs rnn = n; subst hy₁; wram_simp [hnn])
      (by show PermListAt w y₁.mem (y₁.regs rpS) gG f; rw [em₁]; subst hy₁; wram_simp; exact hG)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → y₂.regs q = x.regs q := by
    intro q hq
    rw [hframe₂ q fun k => rb_ne C R Z k q hq]
    have e : ∀ k, rb C R Z k ≠ q := fun k => rb_ne C R Z k q hq
    subst hy₁; wram_simp
  obtain ⟨PI, hPI⟩ : ∃ v, y₂.regs rres = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs rfr = v := ⟨_, rfl⟩
  have hI : PermListAt w y₂.mem PI (radImages O gG) F₁ := by rw [← hPI, ← hF₁]; exact hout₂
  have hlo₂' : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ f + R.time n gG.length := by rw [← hF₁]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  -- UA
  wram_exec [hPI, hF₁, k₂ pG (by simp), k₂ pA (by simp), k₂ nn (by simp), k₂ beta (by simp),
    k₂ half (by simp), hnn, hbeta, hhalf]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (SLPMapListW.exec C hw (y₃.comap (sb C R Z)) (a := n) (b := n) (f := F₁) (S := gG)
      (T := radImages O gG) (U := gA)
      (by show y₃.regs c6 = F₁; subst hy₃; wram_simp)
      (by show y₃.regs c3 = n; subst hy₃; wram_simp)
      (by show y₃.regs c4 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs c5 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs c0) gG F₁; rw [em₃]; subst hy₃; wram_simp
          exact (hG.mono_mem m₂).mono hlo₂')
      (by show PermListAt w y₃.mem (y₃.regs c1) _ F₁; rw [em₃]; subst hy₃; wram_simp; exact hI)
      (by show PermListAt w y₃.mem (y₃.regs c2) gA F₁; rw [em₃]; subst hy₃; wram_simp
          exact (hA.mono_mem m₂).mono hlo₂')
      (hfit.of_le (by omega)))
    renamed (sb_injective C R Z) with y₄ ⟨⟨hres₄, hUA₄, hhi₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => sb_ne C R Z k q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs c6 = v := ⟨_, rfl⟩
  have hres₄' : y₄.regs c7 = F₁ := hres₄
  set UA := gA.map (slpMap O gG (radImages O gG)) with hUAdef
  have hUA : PermListAt w y₄.mem F₁ UA F₂ := by rw [← hF₂]; exact hUA₄
  have hhi₄' : F₂ ≤ F₁ + SLPMapListW.alloc C n n gG.length gA.length := by rw [← hF₂]; exact hhi₄
  have hlo₄ : F₁ ≤ F₂ := by have := hUA.1; omega
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have r₃ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → q ≠ pI → q ≠ frontier →
      y₃.regs q = x.regs q := by
    intro q hq e1 e2
    have e3 : q ≠ c0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e4 : q ≠ c1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e5 : q ≠ c2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e6 : q ≠ c3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e7 : q ≠ c4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e8 : q ≠ c5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have e9 : q ≠ c6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    rw [← k₂ q hq]; subst hy₃; wram_simp
  have r₄ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → q ≠ pI → q ≠ frontier →
      y₄.regs q = x.regs q := fun q hq e1 e2 => (k₄ q hq).trans (r₃ q hq e1 e2)
  have y₄pI : y₄.regs pI = PI := by rw [k₄ pI (by simp)]; subst hy₃; wram_simp [hPI]
  -- UB
  wram_exec [hres₄', hF₂, y₄pI, r₄ pG (by simp) (by simp) (by simp),
    r₄ pB (by simp) (by simp) (by simp), r₄ nn (by simp) (by simp) (by simp),
    r₄ beta (by simp) (by simp) (by simp), r₄ half (by simp) (by simp) (by simp),
    hnn, hbeta, hhalf]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have m₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [em₅, m₄ a (by omega), m₂ a ha]
  wram_call (SLPMapListW.exec C hw (y₅.comap (sb C R Z)) (a := n) (b := n) (f := F₂) (S := gG)
      (T := radImages O gG) (U := gB)
      (by show y₅.regs c6 = F₂; subst hy₅; wram_simp)
      (by show y₅.regs c3 = n; subst hy₅; wram_simp)
      (by show y₅.regs c4 = radix w; subst hy₅; wram_simp)
      (by show y₅.regs c5 = w / 2; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs c0) gG F₂; subst hy₅; wram_simp
          exact (hG.mono_mem fun a ha => by rw [m₄ a (by omega), m₂ a ha]).mono (by omega))
      (by show PermListAt w y₅.mem (y₅.regs c1) _ F₂; subst hy₅; wram_simp
          exact (hI.mono_mem m₄).mono hlo₄)
      (by show PermListAt w y₅.mem (y₅.regs c2) gB F₂; subst hy₅; wram_simp
          exact (hB.mono_mem fun a ha => by rw [m₄ a (by omega), m₂ a ha]).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (sb_injective C R Z) with y₆ ⟨⟨hres₆, hUB₆, hhi₆, hmem₆, -, -, -, -, -, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => sb_ne C R Z k q hq
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₆.regs c6 = v := ⟨_, rfl⟩
  have hres₆' : y₆.regs c7 = F₂ := hres₆
  set UB := gB.map (slpMap O gG (radImages O gG)) with hUBdef
  have hUB : PermListAt w y₆.mem F₂ UB F₃ := by rw [← hF₃]; exact hUB₆
  have hhi₆' : F₃ ≤ F₂ + SLPMapListW.alloc C n n gG.length gB.length := by rw [← hF₃]; exact hhi₆
  have hlo₆ : F₂ ≤ F₃ := by have := hUB.1; omega
  have m₆ : ∀ a < F₂, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  have r₅ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → q ≠ pI → q ≠ frontier → q ≠ pUA →
      y₅.regs q = x.regs q := by
    intro q hq e1 e2 e3
    have e4 : q ≠ c0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e5 : q ≠ c1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e6 : q ≠ c2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e7 : q ≠ c3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e8 : q ≠ c4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e9 : q ≠ c5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have e10 : q ≠ c6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    rw [← r₄ q hq e1 e2]; subst hy₅; wram_simp
  have r₆ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → q ≠ pI → q ≠ frontier → q ≠ pUA →
      y₆.regs q = x.regs q := fun q hq e1 e2 e3 => (k₆ q hq).trans (r₅ q hq e1 e2 e3)
  have y₆UA : y₆.regs pUA = F₁ := by rw [k₆ pUA (by simp)]; subst hy₅; wram_simp [hres₄']
  -- the centralizer in the image
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19,
    z20, z21⟩ := SolW.centralizerCodeW_roles_ne Z
  have hZi := zb_injective C R Z
  have w1 : zpS (C := C) (R := R) (Z := Z) ≠ zpH := fun e => z1 (hZi e)
  have w2 : zpS (C := C) (R := R) (Z := Z) ≠ znn := fun e => z2 (hZi e)
  have w3 : zpS (C := C) (R := R) (Z := Z) ≠ zbeta := fun e => z3 (hZi e)
  have w4 : zpS (C := C) (R := R) (Z := Z) ≠ zhalf := fun e => z4 (hZi e)
  have w5 : zpS (C := C) (R := R) (Z := Z) ≠ zfr := fun e => z5 (hZi e)
  have w7 : zpH (C := C) (R := R) (Z := Z) ≠ znn := fun e => z7 (hZi e)
  have w8 : zpH (C := C) (R := R) (Z := Z) ≠ zbeta := fun e => z8 (hZi e)
  have w9 : zpH (C := C) (R := R) (Z := Z) ≠ zhalf := fun e => z9 (hZi e)
  have w10 : zpH (C := C) (R := R) (Z := Z) ≠ zfr := fun e => z10 (hZi e)
  have w12 : znn (C := C) (R := R) (Z := Z) ≠ zbeta := fun e => z12 (hZi e)
  have w13 : znn (C := C) (R := R) (Z := Z) ≠ zhalf := fun e => z13 (hZi e)
  have w14 : znn (C := C) (R := R) (Z := Z) ≠ zfr := fun e => z14 (hZi e)
  have w16 : zbeta (C := C) (R := R) (Z := Z) ≠ zhalf := fun e => z16 (hZi e)
  have w17 : zbeta (C := C) (R := R) (Z := Z) ≠ zfr := fun e => z17 (hZi e)
  have w19 : zhalf (C := C) (R := R) (Z := Z) ≠ zfr := fun e => z19 (hZi e)
  have p1 : ∀ k, zb C R Z k ≠ pUB := fun k => zb_ne C R Z k pUB (by simp)
  have p2 : ∀ k, zb C R Z k ≠ nn := fun k => zb_ne C R Z k nn (by simp)
  have p3 : ∀ k, zb C R Z k ≠ beta := fun k => zb_ne C R Z k beta (by simp)
  have p4 : ∀ k, zb C R Z k ≠ half := fun k => zb_ne C R Z k half (by simp)
  have p5 : ∀ k, zb C R Z k ≠ frontier := fun k => zb_ne C R Z k frontier (by simp)
  wram_exec [hres₆', hF₃, y₆UA, r₆ nn (by simp) (by simp) (by simp) (by simp),
    r₆ beta (by simp) (by simp) (by simp) (by simp), r₆ half (by simp) (by simp) (by simp)
    (by simp), hnn, hbeta, hhalf]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have hUAlen : UA.length = gA.length := List.length_map _
  have hUBlen : UB.length = gB.length := List.length_map _
  obtain ⟨y₈, hy₈, hout₈, hlo₈, hhi₈, hmem₈, -, hframe₈⟩ :=
    Z.exec_rename hZi y₇ (S := UA) (H := UB) hw
      (by show y₇.regs zbeta = radix w; subst hy₇; wram_simp)
      (by show y₇.regs zhalf = w / 2; subst hy₇; wram_simp)
      (by show y₇.regs zfr = F₃; subst hy₇; wram_simp)
      (by show y₇.regs znn = n; subst hy₇; wram_simp)
      (by show PermListAt w y₇.mem (y₇.regs zpS) UA F₃; rw [em₇]; subst hy₇; wram_simp
          exact (hUA.mono_mem fun a ha => m₆ a (by omega)).mono (by omega))
      (by show PermListAt w y₇.mem (y₇.regs zpH) UB F₃; rw [em₇]; subst hy₇; wram_simp
          exact hUB)
      (hfit.of_le (by rw [hUAlen, hUBlen]; omega))
  refine WP.of_execWithin hy₈ ?_
  have k₈ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → y₈.regs q = y₇.regs q :=
    fun q hq => hframe₈ q fun k => zb_ne C R Z k q hq
  obtain ⟨PC, hPC⟩ : ∃ v, y₈.regs zres = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₈.regs zfr = v := ⟨_, rfl⟩
  have hCz : PermListAt w y₈.mem PC (centralizerGens O UA UB) F₄ := by
    rw [← hPC, ← hF₄]; exact hout₈
  have hlo₈' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₈
  have hhi₈' : F₄ ≤ F₃ + Z.time n gA.length gB.length := by
    rw [← hF₄, ← hUAlen, ← hUBlen]; exact hhi₈
  have m₈ : ∀ a < F₃, y₈.mem a = y₆.mem a := fun a ha => by rw [hmem₈ a ha, em₇]
  have r₇ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → q ≠ pI → q ≠ frontier → q ≠ pUA →
      q ≠ pUB → y₇.regs q = x.regs q := by
    intro q hq e1 e2 e3 e4
    have e : ∀ k, zb C R Z k ≠ q := fun k => zb_ne C R Z k q hq
    rw [← r₆ q hq e1 e2 e3]; subst hy₇; wram_simp
  have r₈ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → q ≠ pI → q ≠ frontier → q ≠ pUA →
      q ≠ pUB → y₈.regs q = x.regs q :=
    fun q hq e1 e2 e3 e4 => (k₈ q hq).trans (r₇ q hq e1 e2 e3 e4)
  have y₈UA : y₈.regs pUA = F₁ := by rw [k₈ pUA (by simp)]; subst hy₇; wram_simp [y₆UA]
  have hCzlen : (centralizerGens O UA UB).length ≤ cz n := length_centralizerGens_le O UA UB
  have hPt : PreimageGensW.time C n n gA.length UA.length (centralizerGens O UA UB).length ≤
      PreimageGensW.time C n n gA.length gA.length (cz n) := by
    rw [hUAlen]; exact preimage_time_mono C n n _ _ hCzlen
  have hPa : PreimageGensW.alloc C n n gA.length UA.length (centralizerGens O UA UB).length ≤
      PreimageGensW.alloc C n n gA.length gA.length (cz n) := by
    rw [hUAlen]; exact preimage_alloc_mono C n n _ _ hCzlen
  -- the preimage
  wram_exec [hPC, hF₄, y₈UA, r₈ pA (by simp) (by simp) (by simp) (by simp) (by simp),
    r₈ nn (by simp) (by simp) (by simp) (by simp) (by simp),
    r₈ beta (by simp) (by simp) (by simp) (by simp) (by simp),
    r₈ half (by simp) (by simp) (by simp) (by simp) (by simp), hnn, hbeta, hhalf]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  wram_call (PreimageGensW.exec C hw (y₉.comap (qb C R Z)) (n := n) (m := n) (f := F₄) (S := gA)
      (T := UA) (U := centralizerGens O UA UB)
      (by show y₉.regs c7 = F₄; subst hy₉; wram_simp)
      (by show y₉.regs c3 = n; subst hy₉; wram_simp)
      (by show y₉.regs c4 = n; subst hy₉; wram_simp)
      (by show y₉.regs c5 = radix w; subst hy₉; wram_simp)
      (by show y₉.regs c6 = w / 2; subst hy₉; wram_simp)
      (by show PermListAt w y₉.mem (y₉.regs c0) gA F₄; rw [em₉]; subst hy₉; wram_simp
          exact (hA.mono_mem fun a ha => by
            rw [m₈ a (by omega), m₆ a (by omega), m₄ a (by omega), m₂ a ha]).mono (by omega))
      (by show PermListAt w y₉.mem (y₉.regs c1) UA F₄; rw [em₉]; subst hy₉; wram_simp
          exact (hUA.mono_mem fun a ha => by rw [m₈ a (by omega), m₆ a (by omega)]).mono
            (by omega))
      (by show PermListAt w y₉.mem (y₉.regs c2) _ F₄; rw [em₉]; subst hy₉; wram_simp
          exact hCz)
      (hfit.of_le (by omega)))
    renamed (qb_injective C R Z) with y₁₀ ⟨⟨hP₁₀, hlo₁₀, hhi₁₀, hmem₁₀, -, -, -, -, -, -, -⟩,
      hout₁₀⟩
  have k₁₀ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → y₁₀.regs q = y₉.regs q :=
    fun q hq => hout₁₀ q fun k => qb_ne C R Z k q hq
  obtain ⟨PR, hPR⟩ : ∃ v, y₁₀.regs c8 = v := ⟨_, rfl⟩
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₁₀.regs c7 = v := ⟨_, rfl⟩
  have hOut : PermListAt w y₁₀.mem PR (centralizerModRad O gG gA gB) F₅ := by
    rw [← hPR, ← hF₅]; exact hP₁₀
  have hlo₁₀' : F₄ ≤ PR := by rw [← hPR]; exact hlo₁₀
  have hhi₁₀' : F₅ ≤ F₄ + PreimageGensW.alloc C n n gA.length UA.length
      (centralizerGens O UA UB).length := by rw [← hF₅]; exact hhi₁₀
  have hF₅lo : F₄ ≤ F₅ := by have := hOut.1; omega
  have r₉ : ∀ q : Fin (16 + KC C R Z), q.val < 16 → q ≠ pI → q ≠ frontier → q ≠ pUA →
      q ≠ pUB → q ≠ pC → y₁₀.regs q = x.regs q := by
    intro q hq e1 e2 e3 e4 e5
    rw [k₁₀ q hq, ← r₈ q hq e1 e2 e3 e4]
    have e6 : q ≠ c0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e7 : q ≠ c1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e8 : q ≠ c2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e9 : q ≠ c3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e10 : q ≠ c4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e11 : q ≠ c5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have e12 : q ≠ c6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    have e13 : q ≠ c7 := Fin.ne_of_val_ne (by show q.val ≠ 23; omega)
    subst hy₉; wram_simp
  have hZt : Z.time n UA.length UB.length = Z.time n gA.length gB.length := by
    rw [hUAlen, hUBlen]
  wram_exec [hPR, hF₅]
  refine ⟨by wram_simp; exact hOut, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hmem₁₀ a (by omega), em₉, m₈ a (by omega), m₆ a (by omega), m₄ a (by omega), m₂ a ha]
  · wram_simp; exact r₉ pG (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · wram_simp; exact r₉ pA (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · wram_simp; exact r₉ pB (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · wram_simp; exact (r₉ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hnn
  · wram_simp
    exact (r₉ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
  · wram_simp
    exact (r₉ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf

set_option maxHeartbeats 2000000 in
/-- **P6(i), `K = Rad G`, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (gr : Fin (16 + KC C R Z) → Fin r)
    (hgr : gr.Injective) (x : Data r) {n f : ℕ} {gG gA gB : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hG : PermListAt w x.mem (x.regs (gr pG)) gG f) (hA : PermListAt w x.mem (x.regs (gr pA)) gA f)
    (hB : PermListAt w x.mem (x.regs (gr pB)) gB f)
    (hfit : Fits w (f + alloc C R Z n gG.length gA.length gB.length)) :
    ∃ y, ExecWithin w ((program C R Z).rename gr) x y
        (time C R Z n gG.length gA.length gB.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (centralizerModRad O gG gA gB) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc C R Z n gG.length gA.length gB.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pG) = x.regs (gr pG) ∧
      y.regs (gr pA) = x.regs (gr pA) ∧ y.regs (gr pB) = x.regs (gr pB) ∧ y.regs (gr nn) = n ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C R Z hw (x.comap gr) hf hnn hbeta hhalf hG hA hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end CentralizerModRadW

end ShortestVectorLIP.WordRAM.KL90W
