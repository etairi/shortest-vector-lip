import SingleExponentialLIP.WordRAM.Machine.AsmPhase5

/-!
# Lemma 18 on the word RAM: translations and linear maps of one vector

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here. The pending
maps of the labels (`asmKeys`) translate labels (`z ↦ a + z`), and the target tables are read
through linear maps (`z ↦ (linApplyF s r z).getD 0`).

* **`VecAddW`** (`VecAddW.exec`): `a + z`, by `LinComb` with the vectors `[a, z]` and the
  coefficients `[1, 1]` (the rational `1` laid out as in `GramRealizeW.ratAt_one`).
* **`LinApplyW`** (`LinApplyW.exec`): `(linApplyF s r z).getD 0`, by `Step4CoW.BwdW` on the
  singleton `[z]` and the coset record `⟨d, r, s, []⟩` (`linApplyF_getD_eq_step4BwdF`).

The size parameters of the called routines are the actual bit lengths of the data.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

/-! ### Translations -/

namespace VecAddW

/-- Input: the vector `a` (preserved). -/
abbrev pa : Fin 124 := 106
/-- Input: the vector `z` (preserved). -/
abbrev pz : Fin 124 := 107
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 124 := 108
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 124 := 109
/-- The first free address. -/
abbrev frontier : Fin 124 := 110
/-- Output: the address of `a + z`. -/
abbrev res : Fin 124 := 111
/-- Constant zero. -/
abbrev zero : Fin 124 := 112
/-- Constant one. -/
abbrev one : Fin 124 := 113
/-- Constant two. -/
abbrev two : Fin 124 := 114
/-- Constant three. -/
abbrev three : Fin 124 := 115
/-- The record of the rational `1`. -/
abbrev rr : Fin 124 := 116
/-- The coefficients `[1, 1]`. -/
abbrev cc : Fin 124 := 117
/-- The vectors `[a, z]`. -/
abbrev vv : Fin 124 := 118
/-- Scratch. -/
abbrev u : Fin 124 := 119
/-- Scratch. -/
abbrev t : Fin 124 := 120
/-- The dimension. -/
abbrev nn : Fin 124 := 121

/-- Bank register `LinComb.pv`. -/
abbrev lPv : Fin 124 := 90
/-- Bank register `LinComb.pc`. -/
abbrev lPc : Fin 124 := 91
/-- Bank register `LinComb.beta`. -/
abbrev lBeta : Fin 124 := 92
/-- Bank register `LinComb.half`. -/
abbrev lHalf : Fin 124 := 93
/-- Bank register `LinComb.frontier`. -/
abbrev lFrontier : Fin 124 := 94
/-- Bank register `LinComb.res`. -/
abbrev lRes : Fin 124 := 95

/-- The bank of `LinComb`. -/
abbrev bL : Fin 106 → Fin 124 := natBank (by norm_num)

/-- **The translation**: the records of `1`, of the coefficients `[1, 1]` and of the vectors
`[a, z]` at the frontier, then `LinComb`. -/
def program : Code .standard 124 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3;
  rr ← frontier;
  t ← rr + two; *rr ← t;
  u ← rr + one; t ← rr + three; *u ← t;
  u ← rr + two; *u ← zero;
  u ← rr + three; *u ← one;
  t ← #4; u ← rr + t; *u ← one;
  t ← #5; cc ← rr + t; *cc ← two;
  t ← #6; u ← rr + t; *u ← rr;
  t ← #7; u ← rr + t; *u ← rr;
  t ← #8; vv ← rr + t; *vv ← two;
  t ← #9; u ← rr + t; nn ← *pa; *u ← nn;
  t ← #10; u ← rr + t; *u ← pa;
  t ← #11; u ← rr + t; *u ← pz;
  t ← #12; frontier ← rr + t;
  lPv ← vv; lPc ← cc; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename bL⟫;
  res ← lRes; frontier ← lFrontier ]

/-- The bit bound of the combination: the entries of `a`, `z` and the coefficient `1`. -/
def addB {k : ℕ} (a z : Vec k) : ℕ := max (max (vecBits a) (vecBits z)) 2

/-- **The instruction bound** (also a bound on the cells). -/
def time {k : ℕ} (a z : Vec k) : ℕ :=
  LinComb.time k 2 (addB a z) (addB a z) + LinComb.alloc k 2 (addB a z) (addB a z) + 60

/-- The vectors and coefficients of the translation give `a + z`. -/
theorem sum_eq {k : ℕ} (a z : Vec k) :
    ∑ j, (![1, 1] : Fin 2 → ℚ) j • (![a, z] : Fin 2 → Vec k) j = a + z := by
  simp [Fin.sum_univ_two]

set_option maxHeartbeats 4000000 in
/-- **The translation on the word RAM.** For `w ≥ 2` and vectors `a`, `z` at `pa`, `pz`
(`VecAt`) below the frontier `f`, with `f + time a z` fitting a word, the program leaves `a + z`
(`VecAt`) at `res`, within `time a z` instructions; in the shape `CitedRun` (`pa`, `pz`, `beta`,
`half` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 124) {k : ℕ} {a z : Vec k} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (ha : VecAt w x.mem (x.regs pa) a f) (hz : VecAt w x.mem (x.regs pz) z f)
    (hfit : Fits w (f + time a z)) :
    CitedRun w program x frontier [pa, pz, beta, half] f (time a z) fun y =>
      VecAt w y.mem (y.regs res) (a + z) (y.regs frontier) := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hPA] at ha
  rw [hPZ] at hz
  have hak : x.mem PA = k := ha.2.1
  have htm : time a z =
      LinComb.time k 2 (addB a z) (addB a z) + LinComb.alloc k 2 (addB a z) (addB a z) + 60 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have h0 : Fits w 0 := h1.of_le (by omega)
  have fc : ∀ c, c ≤ 12 → Fits w (f + c) := fun c hc => hfit.of_le (by omega)
  have f1 := fc 1 (by omega)
  have f2 := fc 2 (by omega)
  have f3 := fc 3 (by omega)
  have f4 := fc 4 (by omega)
  have f5 := fc 5 (by omega)
  have f6 := fc 6 (by omega)
  have f7 := fc 7 (by omega)
  have f8 := fc 8 (by omega)
  have f9 := fc 9 (by omega)
  have f10 := fc 10 (by omega)
  have f11 := fc 11 (by omega)
  have f12 := fc 12 (by omega)
  have hc12 : ∀ c, c ≤ 12 → Fits w c := fun c hc => hfit.of_le (by omega)
  have i4 := hc12 4 (by omega)
  have i5 := hc12 5 (by omega)
  have i6 := hc12 6 (by omega)
  have i7 := hc12 7 (by omega)
  have i8 := hc12 8 (by omega)
  have i9 := hc12 9 (by omega)
  have i10 := hc12 10 (by omega)
  have i11 := hc12 11 (by omega)
  have i12 := hc12 12 (by omega)
  have hkf : Fits w k := hfit.of_le (by have := ha.1; omega)
  have hPAf : PA < f := by have := ha.1; omega
  unfold CitedRun program
  wram_exec [hPA, hPZ, hak, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have hR : RatAt w x₁.mem f 1 (f + 12) := GramRealizeW.ratAt_one hw (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp) (by omega)
  have e6 : x₁.mem (f + 6) = f := by subst hx₁; wram_simp
  have e7 : x₁.mem (f + 7) = f := by subst hx₁; wram_simp
  have e10 : x₁.mem (f + 10) = PA := by subst hx₁; wram_simp
  have e11 : x₁.mem (f + 11) = PZ := by subst hx₁; wram_simp
  have hC : VecAt w x₁.mem (f + 5) (![1, 1] : Fin 2 → ℚ) (f + 12) := by
    refine ⟨by omega, by subst hx₁; wram_simp, ?_⟩
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · show RatAt w x₁.mem (x₁.mem (f + 6)) 1 (f + 12)
      rw [e6]; exact hR
    · show RatAt w x₁.mem (x₁.mem (f + 7)) 1 (f + 12)
      rw [e7]; exact hR
  have hV : VecListAt w x₁.mem (f + 8) (![a, z] : Fin 2 → Vec k) (f + 12) := by
    refine ⟨by omega, by subst hx₁; wram_simp, by subst hx₁; wram_simp, ?_⟩
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · show VecAt w x₁.mem (x₁.mem (f + 10)) a (f + 12)
      rw [e10]
      exact RatVec.vecAt_mono (ha.mono_mem em₁) (by omega)
    · show VecAt w x₁.mem (x₁.mem (f + 11)) z (f + 12)
      rw [e11]
      exact RatVec.vecAt_mono (hz.mono_mem em₁) (by omega)
  have a₁ : x₁.regs (bL LinComb.pv) = f + 8 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bL LinComb.pc) = f + 5 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bL LinComb.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bL LinComb.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bL LinComb.frontier) = f + 12 := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 124, 106 ≤ q.val → q ≠ zero → q ≠ one → q ≠ two → q ≠ three → q ≠ rr →
      q ≠ cc → q ≠ vv → q ≠ u → q ≠ t → q ≠ nn → q ≠ frontier → x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
    have n₁ : q ≠ lPv := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ lPc := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ lBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ lHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ lFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hVb : ∀ (j : Fin 2) (i : Fin k), ratBits ((![a, z] : Fin 2 → Vec k) j i) ≤ addB a z := by
    intro j i
    fin_cases j
    · exact (ratBits_le_vecBits a i).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (ratBits_le_vecBits z i).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hcb : ∀ j : Fin 2, ratBits ((![1, 1] : Fin 2 → ℚ) j) ≤ addB a z := by
    intro j
    have h₁ : ratBits (1 : ℚ) = 2 := by decide
    fin_cases j
    · show ratBits 1 ≤ _; rw [h₁]; exact le_max_right _ _
    · show ratBits 1 ≤ _; rw [h₁]; exact le_max_right _ _
  wram_call (LinComb.exec_rename bL (natBank_injective _) hw x₁ (k := k) (n := 2)
    (V := (![a, z] : Fin 2 → Vec k))
    (c := (![1, 1] : Fin 2 → ℚ)) (f := f + 12) (β := addB a z) (ℓ := addB a z)
    a₃ a₄ a₅ (by rw [a₁]; exact hV) (by rw [a₂]; exact hC) hVb
    (fun j i => (DichotomyW.ratDigits_le_ratBits hw _).trans (hVb j i)) hcb
    (fun j => (DichotomyW.ratDigits_le_ratBits hw _).trans (hcb j)) (hfit.of_le (by omega)))
    with y₁ ⟨hres₁, hV₁, -, hhi₁, hmem₁, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs lFrontier = F := ⟨_, rfl⟩
  have hres₁' : y₁.regs lRes = f + 12 := hres₁
  have hV₁' : VecAt w y₁.mem (f + 12) (a + z) F₁ := by
    rw [← sum_eq, ← hF₁]; exact hV₁
  have hhi₁' : F₁ ≤ f + 12 + LinComb.alloc k 2 (addB a z) (addB a z) := by
    rw [← hF₁]; exact hhi₁
  have hlo₁ : f + 12 < F₁ := by have := hV₁'.1; omega
  have k₁ : ∀ q : Fin 124, 106 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hmx : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [hmem₁ a (by omega), em₁ a ha]
  wram_exec [hres₁', hF₁]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hmx a ha,
    fun q hq => ?_⟩
  · wram_simp; exact hV₁'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · wram_simp
      rw [k₁ pa (by decide), g₁ pa (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · wram_simp
      rw [k₁ pz (by decide), g₁ pz (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · wram_simp
      rw [k₁ beta (by decide), g₁ beta (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    · wram_simp
      rw [k₁ half (by decide), g₁ half (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]

end VecAddW

/-! ### Linear maps of one vector -/

namespace LinApplyW

open Step4CoW

/-- Input: the source family `s` (preserved). -/
abbrev ps : Fin 160 := 142
/-- Input: the target family `r` (preserved). -/
abbrev pr : Fin 160 := 143
/-- Input: the vector `z` (preserved). -/
abbrev pz : Fin 160 := 144
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 160 := 145
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 160 := 146
/-- The first free address. -/
abbrev frontier : Fin 160 := 147
/-- Output: the address of the image. -/
abbrev res : Fin 160 := 148
/-- Constant zero. -/
abbrev zero : Fin 160 := 149
/-- Constant one. -/
abbrev one : Fin 160 := 150
/-- Constant two. -/
abbrev two : Fin 160 := 151
/-- Constant three. -/
abbrev three : Fin 160 := 152
/-- Scratch. -/
abbrev t : Fin 160 := 153
/-- The coset record. -/
abbrev c1 : Fin 160 := 155
/-- The singleton list. -/
abbrev sl : Fin 160 := 156
/-- The rank `d`. -/
abbrev dd : Fin 160 := 157
/-- The dimension of `z`. -/
abbrev nn : Fin 160 := 158
/-- The base of the records. -/
abbrev base : Fin 160 := 159

/-- Bank register `BwdW.pc`. -/
abbrev wPc : Fin 160 := 124
/-- Bank register `BwdW.pl`. -/
abbrev wPl : Fin 160 := 125
/-- Bank register `BwdW.beta`. -/
abbrev wBeta : Fin 160 := 126
/-- Bank register `BwdW.half`. -/
abbrev wHalf : Fin 160 := 127
/-- Bank register `BwdW.frontier`. -/
abbrev wFrontier : Fin 160 := 128
/-- Bank register `BwdW.res`. -/
abbrev wRes : Fin 160 := 129

/-- The bank of `BwdW`. -/
abbrev bW : Fin 142 → Fin 160 := natBank (by norm_num)

/-- **The linear map of one vector**: the records `[0]` (no generators), `⟨d, →r, →s, →[0]⟩` and
`[1, m, →z]` at the frontier, then `BwdW` and the entry of its singleton result. -/
def program : Code .standard 160 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; dd ← *ps;
  base ← frontier;
  *base ← zero;
  c1 ← base + one; *c1 ← dd;
  t ← base + two; *t ← pr;
  t ← base + three; *t ← ps;
  t ← #4; t ← base + t; *t ← base;
  t ← #5; sl ← base + t; *sl ← one;
  t ← #6; t ← base + t; nn ← *pz; *t ← nn;
  t ← #7; t ← base + t; *t ← pz;
  t ← #8; frontier ← base + t;
  wPc ← c1; wPl ← sl; wBeta ← beta; wHalf ← half; wFrontier ← frontier;
  ⟪BwdW.program.rename bW⟫;
  t ← wRes; t ← t + two; res ← *t; frontier ← wFrontier ]

variable {m m' d : ℕ}

/-- The bit bound of the inputs of `BwdW`: the source family and the vector. -/
def linB (s : Fin d → Vec m) (z : Vec m) : ℕ := max (famBits s) (vecBits z)

/-- The bit bound of the coefficients of `BwdW`: the target family and the solutions. -/
def linβ (s : Fin d → Vec m) (r : Fin d → Vec m') (z : Vec m) : ℕ :=
  max (famBits r) (2 * relK m d (linB s z))

/-- **The instruction bound** (also a bound on the cells). -/
def time (s : Fin d → Vec m) (r : Fin d → Vec m') (z : Vec m) : ℕ :=
  BwdW.time m' m d (linB s z) (linβ s r z) 1 + BwdW.alloc m' m d (linB s z) (linβ s r z) 1 + 40

set_option maxHeartbeats 4000000 in
/-- **The linear map of one vector on the word RAM.** For `w ≥ 2`, families `s : Fin d → Vec m`
at `ps` and `r : Fin d → Vec m'` at `pr` (`VecListAt`) and `z` at `pz` (`VecAt`), below the frontier
`f`, with `f + time s r z` fitting a word, the program leaves `(linApplyF s r z).getD 0`
(`VecAt`) at `res`, within `time s r z` instructions; in the shape `CitedRun` (the inputs, `beta`,
`half` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {s : Fin d → Vec m} {r : Fin d → Vec m'}
    {z : Vec m} {f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hs : VecListAt w x.mem (x.regs ps) s f)
    (hr : VecListAt w x.mem (x.regs pr) r f) (hz : VecAt w x.mem (x.regs pz) z f)
    (hfit : Fits w (f + time s r z)) :
    CitedRun w program x frontier [ps, pr, pz, beta, half] f (time s r z) fun y =>
      VecAt w y.mem (y.regs res) ((linApplyF s r z).getD 0) (y.regs frontier) := by
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs pr = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hPS] at hs
  rw [hPR] at hr
  rw [hPZ] at hz
  have hsd : x.mem PS = d := hs.2.1
  have hzm : x.mem PZ = m := hz.2.1
  have htm : time s r z = BwdW.time m' m d (linB s z) (linβ s r z) 1 +
      BwdW.alloc m' m d (linB s z) (linβ s r z) 1 + 40 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have h0 : Fits w 0 := h1.of_le (by omega)
  have fc : ∀ c, c ≤ 8 → Fits w (f + c) := fun c hc => hfit.of_le (by omega)
  have hc8 : ∀ c, c ≤ 8 → Fits w c := fun c hc => hfit.of_le (by omega)
  have f1 := fc 1 (by omega)
  have f2 := fc 2 (by omega)
  have f3 := fc 3 (by omega)
  have f4 := fc 4 (by omega)
  have f5 := fc 5 (by omega)
  have f6 := fc 6 (by omega)
  have f7 := fc 7 (by omega)
  have f8 := fc 8 (by omega)
  have i4 := hc8 4 (by omega)
  have i5 := hc8 5 (by omega)
  have i6 := hc8 6 (by omega)
  have i7 := hc8 7 (by omega)
  have i8 := hc8 8 (by omega)
  have hdf : Fits w d := hfit.of_le (by have := hs.1; omega)
  have hmf : Fits w m := hfit.of_le (by have := hz.1; omega)
  have hPZf : PZ < f := by have := hz.1; omega
  unfold CitedRun program
  wram_exec [hPS, hPR, hPZ, hsd, hzm, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have hC : CosetAt w x₁.mem (f + 1) (⟨d, r, s, []⟩ : CosetF m' m) (f + 8) := by
    refine ⟨by omega, by subst hx₁; wram_simp, ?_, ?_, ⟨?_, ?_, fun k hk => absurd hk (by simp)⟩⟩
    · have e : x₁.mem (f + 1 + 1) = PR := by subst hx₁; wram_simp
      rw [e]; exact Proj.vecListAt_mono (hr.mono_mem em₁) (by omega)
    · have e : x₁.mem (f + 1 + 2) = PS := by subst hx₁; wram_simp
      rw [e]; exact Proj.vecListAt_mono (hs.mono_mem em₁) (by omega)
    · have e : x₁.mem (f + 1 + 3) = f := by subst hx₁; wram_simp
      rw [e]; simp
    · have e : x₁.mem (f + 1 + 3) = f := by subst hx₁; wram_simp
      rw [e]; subst hx₁; wram_simp; rfl
  have hL : VecListAt w x₁.mem (f + 5) [z].get (f + 8) := by
    refine ⟨by simp, by subst hx₁; wram_simp; rfl, by subst hx₁; wram_simp, fun j => ?_⟩
    have hj : (j : ℕ) = 0 := by
      have h := j.2
      simp only [List.length_singleton] at h
      omega
    have e : x₁.mem (f + 5 + 2 + ↑j) = PZ := by rw [hj]; subst hx₁; wram_simp
    rw [e]
    have hz' : [z].get j = z := by
      rcases j with ⟨_ | _, h⟩
      · rfl
      · simp at h
    rw [hz']
    exact RatVec.vecAt_mono (hz.mono_mem em₁) (by omega)
  have a₁ : x₁.regs (bW BwdW.pc) = f + 1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bW BwdW.pl) = f + 5 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bW BwdW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bW BwdW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bW BwdW.frontier) = f + 8 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 160, 142 ≤ q.val → q ≠ zero → q ≠ one → q ≠ two → q ≠ three → q ≠ dd →
      q ≠ base → q ≠ c1 → q ≠ t → q ≠ sl → q ≠ nn → q ≠ frontier → x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
    have n₁ : q ≠ wPc := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ wPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ wBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ wHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ wFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hBb : ∀ (k : Fin d) (l : Fin m), (s k l).num.natAbs ≤ 2 ^ linB s z ∧
      (s k l).den ≤ 2 ^ linB s z := fun k l =>
    num_den_le_of_ratBits_le ((ratBits_le_famBits s k l).trans (le_max_left _ _))
  have hYb : ∀ y ∈ [z], ∀ l : Fin m, (y l).num.natAbs ≤ 2 ^ linB s z ∧
      (y l).den ≤ 2 ^ linB s z := by
    intro y hy l
    rw [List.mem_singleton] at hy
    subst hy
    exact num_den_le_of_ratBits_le ((ratBits_le_vecBits _ l).trans (le_max_right _ _))
  have hSb : ∀ (k : Fin d) (l : Fin m'), ratBits (r k l) ≤ linβ s r z := fun k l =>
    (ratBits_le_famBits r k l).trans (le_max_left _ _)
  have hAl : BwdW.alloc m' m d (linB s z) (linβ s r z) [z].length =
      BwdW.alloc m' m d (linB s z) (linβ s r z) 1 := rfl
  have hTl : BwdW.time m' m d (linB s z) (linβ s r z) [z].length =
      BwdW.time m' m d (linB s z) (linβ s r z) 1 := rfl
  have hAl' : BwdW.alloc m' m (⟨d, r, s, []⟩ : CosetF m' m).d (linB s z) (linβ s r z) [z].length =
      BwdW.alloc m' m d (linB s z) (linβ s r z) 1 := rfl
  have hTl' : BwdW.time m' m (⟨d, r, s, []⟩ : CosetF m' m).d (linB s z) (linβ s r z) [z].length =
      BwdW.time m' m d (linB s z) (linβ s r z) 1 := rfl
  wram_call (BwdW.exec hw (x₁.comap bW) (C := (⟨d, r, s, []⟩ : CosetF m' m)) (L := [z])
    (f := f + 8) (b := linB s z) (β := linβ s r z) a₃ a₄ a₅
    (by show CosetAt w x₁.mem (x₁.regs (bW BwdW.pc)) _ _; rw [a₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bW BwdW.pl)) _ _; rw [a₂]; exact hL)
    hBb hYb hSb (fun k l => (DichotomyW.ratDigits_le_ratBits hw _).trans (hSb k l))
    (le_max_right _ _) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs wFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ p, y₁.regs wRes = p := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem R₁ ([z].map (step4BwdF (⟨d, r, s, []⟩ : CosetF m' m))).get F₁ := by
    rw [← hR₁, ← hF₁]; exact hV₁
  have hlo₁' : f + 8 ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + 8 + BwdW.alloc m' m d (linB s z) (linβ s r z) 1 := by
    rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 160, 142 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hmx : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [hmem₁ a (by omega), em₁ a ha]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have hR2 : R₁ + 1 + 1 < F₁ := by have := hV₁'.1; simp at this; omega
  obtain ⟨Q, hQ⟩ : ∃ q, y₁.mem (R₁ + 2) = q := ⟨_, rfl⟩
  have hVQ : VecAt w y₁.mem Q ((linApplyF s r z).getD 0) F₁ := by
    have h := hV₁'.2.2.2 ⟨0, by simp⟩
    rw [linApplyF_getD_eq_step4BwdF]
    rw [← hQ]
    simpa using h
  have fR : Fits w (R₁ + 2) := hfit.of_le (by omega)
  wram_exec [hR₁, y₁two, hQ, hF₁]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hmx a ha,
    fun q hq => ?_⟩
  · wram_simp; exact hVQ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals (wram_simp; rw [k₁ _ (by decide), g₁ _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)])

end LinApplyW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
