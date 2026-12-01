import ShortestVectorLIP.WordRAM.Factoring.PolyW6
import ShortestVectorLIP.Factoring.Hensel

/-!
# The Hensel lift of [LLL82, (3.3)] on the word RAM, I: the corrections modulo `p`

One linear step of the Hensel lift `henselLift` (`Factoring/Hensel.lean`, used by algorithm (3.3)
of Lenstra–Lenstra–Lovász [LLL82]) computes, from the error `ē` (a list over `𝔽ₚ`), the
corrections `a = (t ē) mod h̄` (`henselA`) and `b = (ē − a ḡ) / h̄` (`henselB`, the quotient of the
long division by the monic `h̄`). This file implements that part on residue lists
(`HenselABW`: `MulRes`, `ModMonicRes`, `MulRes`, `AxpyRes` with the scalar `−1`,
`DivModMonicRes`), with closed-form bounds in the lengths of `ē`, `t`, `h̄` and `ḡ`. The functions
`henselAOf`, `henselBOf` are `henselA`, `henselB` as functions of `ē` (`henselA_eq_of`,
`henselB_eq_of`).
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace HenselW

variable {p : ℕ}

/-- The correction `a = (t e) mod h̄` as a function of the error `e`. -/
def henselAOf (hb t e : List (ZMod p)) : List (ZMod p) := modMonic (mul t e) hb

/-- The correction `b = (e − a ḡ) / h̄` as a function of the error `e`. -/
def henselBOf (hb gb t e : List (ZMod p)) : List (ZMod p) :=
  (divModMonic (sub e (mul (henselAOf hb t e) gb)) hb).1

/-- `henselA` through `henselAOf`. -/
theorem henselA_eq_of (f : List ℤ) (hb t : List (ZMod p)) (s : ℤ × List ℤ × List ℤ) :
    henselA p f hb t s = henselAOf hb t (henselE p f s) := rfl

/-- `henselB` through `henselBOf`. -/
theorem henselB_eq_of (f : List ℤ) (hb gb t : List (ZMod p)) (s : ℤ × List ℤ × List ℤ) :
    henselB p f hb gb t s = henselBOf hb gb t (henselE p f s) := rfl

/-- The remainder is not longer than the dividend. -/
theorem length_modMonic_le_length {R : Type*} [CommRing R] [DecidableEq R] (a b : List R) :
    (modMonic a b).length ≤ a.length :=
  (length_trim_le _).trans (length_divModMonic_snd_le a b)

end HenselW

/-- The cost of long division is monotone in the lengths. -/
theorem DivModMonicRes.time_mono {La Lb Na Nb : ℕ} (ha : La ≤ Na) (hb : Lb ≤ Nb) :
    DivModMonicRes.time La Lb ≤ DivModMonicRes.time Na Nb := by
  unfold DivModMonicRes.time DivModMonicRes.stepTime TrimRes.time
  have := Nat.mul_le_mul ha (show 70 * La + 110 + 2 ≤ 70 * Na + 110 + 2 by omega)
  omega

/-- The allocation of long division is monotone in the length. -/
theorem DivModMonicRes.alloc_mono {La Na : ℕ} (ha : La ≤ Na) :
    DivModMonicRes.alloc La ≤ DivModMonicRes.alloc Na := by
  unfold DivModMonicRes.alloc DivModMonicRes.stepAlloc
  have := Nat.mul_le_mul ha (show 2 * La + 2 ≤ 2 * Na + 2 by omega)
  omega

/-! ### The corrections of a Hensel step -/

namespace HenselABW

/-- Input: the error `e` (a view; preserved). -/
abbrev pe : Fin 86 := 62
/-- Input: the length of `e` (preserved). -/
abbrev le : Fin 86 := 63
/-- Input: the inverse `t` (a view; preserved). -/
abbrev pt : Fin 86 := 64
/-- Input: the length of `t` (preserved). -/
abbrev lt : Fin 86 := 65
/-- Input: the modulus `h̄` (a view; preserved). -/
abbrev phb : Fin 86 := 66
/-- Input: the length of `h̄` (preserved). -/
abbrev lhb : Fin 86 := 67
/-- Input: the cofactor `ḡ` (a view; preserved). -/
abbrev pgb : Fin 86 := 68
/-- Input: the length of `ḡ` (preserved). -/
abbrev lgb : Fin 86 := 69
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 86 := 70
/-- The frontier. -/
abbrev frontier : Fin 86 := 71
/-- Output: the correction `a`. -/
abbrev ra : Fin 86 := 72
/-- Output: the correction `b`. -/
abbrev rb : Fin 86 := 73
/-- Constant one. -/
abbrev one : Fin 86 := 74
/-- Constant zero. -/
abbrev zero : Fin 86 := 75
/-- The representative `p − 1` of `−1`. -/
abbrev neg1 : Fin 86 := 76
/-- The product `t e`. -/
abbrev pm1 : Fin 86 := 77
/-- Its length. -/
abbrev lm1 : Fin 86 := 78
/-- The length of `a`. -/
abbrev la : Fin 86 := 79
/-- The product `a ḡ`. -/
abbrev pm2 : Fin 86 := 80
/-- Its length. -/
abbrev lm2 : Fin 86 := 81
/-- The difference `e − a ḡ`. -/
abbrev ps : Fin 86 := 82
/-- Its length. -/
abbrev ls : Fin 86 := 83
/-- The remainder of the last division (unused). -/
abbrev rr0 : Fin 86 := 84
/-- Scratch (unused). -/
abbrev tmp : Fin 86 := 85

theorem h18 : 18 ≤ 86 := by norm_num
theorem h35 : 35 ≤ 86 := by norm_num
theorem h47 : 47 ≤ 86 := by norm_num
theorem h62 : 62 ≤ 86 := by norm_num

/-- A register of the program outside the banks. -/
theorem nb18 (j : Fin 86) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb35 (j : Fin 86) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h35 i ≠ j :=
  fun i => natBank_ne h35 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb47 (j : Fin 86) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h47 i ≠ j :=
  fun i => natBank_ne h47 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb62 (j : Fin 86) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 hj i

/-- **The corrections** `a = (t e) mod h̄` and `b = (e − a ḡ) div h̄` of a Hensel step. -/
def program : Code .standard 86 := ram[
  one ← #1; zero ← #0; neg1 ← pp - one;
  ⟪MulRes.call h35 pt lt pe le pp frontier pm1⟫; lm1 ← *pm1;
  ⟪ModMonicRes.call h62 pm1 lm1 phb lhb pp frontier ra⟫; la ← *ra;
  ⟪MulRes.call h35 ra la pgb lgb pp frontier pm2⟫; lm2 ← *pm2;
  ⟪AxpyRes.call h18 pe le pm2 lm2 neg1 zero pp frontier ps⟫; ls ← *ps;
  ⟪DivModMonicRes.call h47 ps ls phb lhb pp frontier rb rr0⟫ ]

/-- The bound on the length of the difference `e − a ḡ`. -/
def sLen (Le Lt Lgb : ℕ) : ℕ := Le + (Lt + Le) + Lgb

/-- The instruction bound. -/
def time (Le Lt Lhb Lgb : ℕ) : ℕ :=
  MulRes.time Lt Le + ModMonicRes.time (Lt + Le) Lhb + MulRes.time (Lt + Le) Lgb +
    29 * sLen Le Lt Lgb + DivModMonicRes.time (sLen Le Lt Lgb) Lhb + 70

/-- The cells allocated. -/
def alloc (Le Lt Lgb : ℕ) : ℕ :=
  MulRes.alloc Lt Le + ModMonicRes.alloc (Lt + Le) + MulRes.alloc (Lt + Le) Lgb +
    (sLen Le Lt Lgb + 1) + DivModMonicRes.alloc (sLen Le Lt Lgb)

set_option maxHeartbeats 2000000 in
/-- **The corrections of a Hensel step on residue lists.** For views of `e` at `pe`, `t` at `pt`,
`h̄` at `phb` and `ḡ` at `pgb` below the frontier `f`, with their lengths in `le`, `lt`, `lhb`,
`lgb`, and `1 < p < radix w` in `pp`, the program writes `henselAOf h̄ t e` and
`henselBOf h̄ ḡ t e` at addresses `≥ f` left in `ra` and `rb`, below the new frontier, within
`time |e| |t| |h̄| |ḡ|` instructions and `alloc |e| |t| |ḡ|` cells. Memory below `f` and the input
registers are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 86)
    {e t hb gb : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (he : ResView x.mem (x.regs pe) e f) (hle : x.regs le = e.length)
    (ht : ResView x.mem (x.regs pt) t f) (hlt : x.regs lt = t.length)
    (hhb : ResView x.mem (x.regs phb) hb f) (hlhb : x.regs lhb = hb.length)
    (hgb : ResView x.mem (x.regs pgb) gb f) (hlgb : x.regs lgb = gb.length)
    (hfit : Fits w (f + alloc e.length t.length gb.length)) :
    ∃ y, ExecWithin w program x y (time e.length t.length hb.length gb.length) ∧
      f ≤ y.regs ra ∧ ResListAt y.mem (y.regs ra) (HenselW.henselAOf hb t e) (y.regs frontier) ∧
      f ≤ y.regs rb ∧
      ResListAt y.mem (y.regs rb) (HenselW.henselBOf hb gb t e) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc e.length t.length gb.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pe = x.regs pe ∧ y.regs le = e.length ∧ y.regs pt = x.regs pt ∧
      y.regs lt = t.length ∧ y.regs phb = x.regs phb ∧ y.regs lhb = hb.length ∧
      y.regs pgb = x.regs pgb ∧ y.regs lgb = gb.length ∧ y.regs pp = p := by
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hfp : Fits w p := (radix_fits hw).of_le hp.le
  obtain ⟨PE, hPE⟩ : ∃ a, x.regs pe = a := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ a, x.regs pt = a := ⟨_, rfl⟩
  obtain ⟨PH, hPH⟩ : ∃ a, x.regs phb = a := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ a, x.regs pgb = a := ⟨_, rfl⟩
  rw [hPE] at he ⊢
  rw [hPT] at ht ⊢
  rw [hPH] at hhb ⊢
  rw [hPG] at hgb ⊢
  set M1 := mul t e with hM1
  set A := HenselW.henselAOf hb t e with hA
  set M2 := mul A gb with hM2
  set S := PolyW.axpyL e (-1) M2 0 with hS
  have hAeq : A = modMonic M1 hb := rfl
  have hBeq : HenselW.henselBOf hb gb t e = (divModMonic S hb).1 := by
    rw [HenselW.henselBOf, PolyW.sub_eq_axpyL]
  have lM1 : M1.length ≤ t.length + e.length := length_mul_le t e
  have lA : A.length ≤ M1.length := HenselW.length_modMonic_le_length M1 hb
  have lM2 : M2.length ≤ A.length + gb.length := length_mul_le A gb
  have lS : S.length ≤ sLen e.length t.length gb.length := by
    rw [hS, PolyW.length_axpyL]; unfold sLen; omega
  have tm1 := MulRes.time_mono (le_refl t.length) (le_refl e.length)
  have am2 := MulRes.alloc_mono (show A.length ≤ t.length + e.length by omega)
    (le_refl gb.length)
  have tm2 := MulRes.time_mono (show A.length ≤ t.length + e.length by omega)
    (le_refl gb.length)
  have tmm := ModMonicRes.time_mono (show M1.length ≤ t.length + e.length from lM1)
    (le_refl hb.length)
  have amm := ModMonicRes.alloc_mono (show M1.length ≤ t.length + e.length from lM1)
  have tdm := DivModMonicRes.time_mono lS (le_refl hb.length)
  have adm := DivModMonicRes.alloc_mono lS
  have hallocv : alloc e.length t.length gb.length = MulRes.alloc t.length e.length +
      ModMonicRes.alloc (t.length + e.length) + MulRes.alloc (t.length + e.length) gb.length +
      (sLen e.length t.length gb.length + 1) +
      DivModMonicRes.alloc (sLen e.length t.length gb.length) := rfl
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hpp]
  refine WP.name fun x₁ hx₁ => ?_
  have k₁ : x₁.regs pt = PT ∧ x₁.regs lt = t.length ∧ x₁.regs pe = PE ∧
      x₁.regs le = e.length ∧ x₁.regs pp = p ∧ x₁.regs frontier = f ∧ x₁.mem = x.mem := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> wram_simp [hPT, hlt, hPE, hle, hpp, hf]
  obtain ⟨k₁pt, k₁lt, k₁pe, k₁le, k₁pp, k₁F, k₁m⟩ := k₁
  wram_call (MulRes.call_exec h35 (nb35 lt) (nb35 pe) (nb35 le) (nb35 pp) (nb35 frontier)
    (nb35 pm1) (by decide) hp hp1 x₁ (a := t) (b := e) (f := f) k₁F k₁pp
    (by rw [k₁pt, k₁m]; exact ht) k₁lt (by rw [k₁pe, k₁m]; exact he) k₁le
    (hfit.of_le (by omega)))
    with x₂ ⟨h₂f, h₂L, h₂F, h₂m, h₂fr⟩
  have g₂ : ∀ j : Fin 86, 62 ≤ j.val → j ≠ pm1 → j ≠ frontier → x₂.regs j = x₁.regs j :=
    fun j hj b₁ b₂ => h₂fr j (nb35 j hj) b₁ b₂
  obtain ⟨P1, hP1⟩ : ∃ a, x₂.regs pm1 = a := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ a, x₂.regs frontier = a := ⟨_, rfl⟩
  rw [hP1, hF₂] at h₂L
  rw [hP1] at h₂f
  rw [hF₂] at h₂F
  have hlM1 : x₂.mem P1 = M1.length := h₂L.2.1
  wram_exec [hP1, hlM1]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have hm₂ : ∀ q < f, x₂.mem q = x.mem q := fun q hq => by rw [h₂m q hq, k₁m]
  have hF₂f : f ≤ F₂ := by have := h₂L.1; omega
  have k₃ : x₃.regs pm1 = P1 ∧ x₃.regs lm1 = M1.length ∧ x₃.regs phb = PH ∧
      x₃.regs lhb = hb.length ∧ x₃.regs pp = p ∧ x₃.regs frontier = F₂ := by
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hP1, hlM1, hF₂]
    · rw [g₂ phb (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hPH]
    · rw [g₂ lhb (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hlhb]
    · rw [g₂ pp (by decide) (by decide) (by decide), k₁pp]
  obtain ⟨k₃p1, k₃l1, k₃ph, k₃lh, k₃pp, k₃F⟩ := k₃
  wram_call (ModMonicRes.call_exec h62 (nb62 lm1) (nb62 phb) (nb62 lhb) (nb62 pp)
    (nb62 frontier) (nb62 ra) (by decide) hp hp1 x₃ (a := M1) (b := hb) (f := F₂) k₃F k₃pp
    (by rw [k₃p1, em₃]; exact h₂L.toView) k₃l1
    (by rw [k₃ph, em₃]; exact (hhb.mono_mem fun q hq => hm₂ q hq).mono hF₂f) k₃lh
    (hfit.of_le (by omega)))
    with x₄ ⟨h₄f, h₄L, h₄F, h₄m, h₄fr⟩
  rw [← hAeq] at h₄L
  have g₄ : ∀ j : Fin 86, 62 ≤ j.val → j ≠ ra → j ≠ frontier → x₄.regs j = x₃.regs j :=
    fun j hj b₁ b₂ => h₄fr j (nb62 j hj) b₁ b₂
  obtain ⟨PA, hPA⟩ : ∃ a, x₄.regs ra = a := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ a, x₄.regs frontier = a := ⟨_, rfl⟩
  rw [hPA, hF₄] at h₄L
  rw [hPA] at h₄f
  rw [hF₄] at h₄F
  have hlA : x₄.mem PA = A.length := h₄L.2.1
  wram_exec [hPA, hlA]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = x₄.mem := by subst hx₅; rfl
  have hm₄ : ∀ q < f, x₄.mem q = x.mem q := fun q hq => by
    rw [h₄m q (by omega), em₃, hm₂ q hq]
  have hF₄f : F₂ ≤ F₄ := by have := h₄L.1; omega
  have k₅ : x₅.regs ra = PA ∧ x₅.regs la = A.length ∧ x₅.regs pgb = PG ∧
      x₅.regs lgb = gb.length ∧ x₅.regs pp = p ∧ x₅.regs frontier = F₄ := by
    subst hx₅
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPA, hlA, hF₄]
    · rw [g₄ pgb (by decide) (by decide) (by decide)]; subst hx₃
      wram_simp; rw [g₂ pgb (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hPG]
    · rw [g₄ lgb (by decide) (by decide) (by decide)]; subst hx₃
      wram_simp; rw [g₂ lgb (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hlgb]
    · rw [g₄ pp (by decide) (by decide) (by decide), k₃pp]
  obtain ⟨k₅a, k₅la, k₅pg, k₅lg, k₅pp, k₅F⟩ := k₅
  wram_call (MulRes.call_exec h35 (nb35 la) (nb35 pgb) (nb35 lgb) (nb35 pp) (nb35 frontier)
    (nb35 pm2) (by decide) hp hp1 x₅ (a := A) (b := gb) (f := F₄) k₅F k₅pp
    (by rw [k₅a, em₅]; exact h₄L.toView) k₅la
    (by rw [k₅pg, em₅]; exact (hgb.mono_mem fun q hq => hm₄ q hq).mono (by omega)) k₅lg
    (hfit.of_le (by omega)))
    with x₆ ⟨h₆f, h₆L, h₆F, h₆m, h₆fr⟩
  have g₆ : ∀ j : Fin 86, 62 ≤ j.val → j ≠ pm2 → j ≠ frontier → x₆.regs j = x₅.regs j :=
    fun j hj b₁ b₂ => h₆fr j (nb35 j hj) b₁ b₂
  obtain ⟨P2, hP2⟩ : ∃ a, x₆.regs pm2 = a := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆⟩ : ∃ a, x₆.regs frontier = a := ⟨_, rfl⟩
  rw [hP2, hF₆] at h₆L
  rw [hP2] at h₆f
  rw [hF₆] at h₆F
  have hlM2 : x₆.mem P2 = M2.length := h₆L.2.1
  wram_exec [hP2, hlM2]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = x₆.mem := by subst hx₇; rfl
  have hm₆ : ∀ q < f, x₆.mem q = x.mem q := fun q hq => by
    rw [h₆m q (by omega), em₅, hm₄ q hq]
  have hF₆f : F₄ ≤ F₆ := by have := h₆L.1; omega
  have thru₅ : ∀ j : Fin 86, 62 ≤ j.val → j ≠ pm2 → j ≠ frontier → j ≠ la → j ≠ ra →
      j ≠ lm1 → j ≠ pm1 → x₆.regs j = x₁.regs j := by
    intro j hj b₁ b₂ b₃ b₄ b₅ b₆
    rw [g₆ j hj b₁ b₂]
    subst hx₅
    wram_simp
    rw [g₄ j hj b₄ b₂]
    subst hx₃
    wram_simp
    exact g₂ j hj b₆ b₂
  have k₇ : x₇.regs pe = PE ∧ x₇.regs le = e.length ∧ x₇.regs pm2 = P2 ∧
      x₇.regs lm2 = M2.length ∧ x₇.regs neg1 = p - 1 ∧ x₇.regs zero = 0 ∧ x₇.regs pp = p ∧
      x₇.regs frontier = F₆ := by
    subst hx₇
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hP2, hlM2, hF₆]
    · rw [thru₅ pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), k₁pe]
    · rw [thru₅ le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), k₁le]
    · rw [thru₅ neg1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; subst hx₁; wram_simp [hpp]
    · rw [thru₅ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; subst hx₁; wram_simp
    · rw [thru₅ pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), k₁pp]
  obtain ⟨k₇pe, k₇le, k₇p2, k₇l2, k₇n1, k₇z, k₇pp, k₇F⟩ := k₇
  have hSlen' : (PolyW.axpyL e (-1) M2 0).length = S.length := rfl
  wram_call (AxpyRes.call_exec h18 (nb18 le) (nb18 pm2) (nb18 lm2) (nb18 neg1) (nb18 zero)
    (nb18 pp) (nb18 frontier) (nb18 ps) (by decide) hp x₇ (a := e) (b := M2) (c := -1)
    (k := 0) (f := F₆) k₇F k₇pp (by rw [k₇n1, InvModFRes.val_neg_one_eq hp1]) k₇z
    (by rw [k₇pe, em₇]; exact (he.mono_mem fun q hq => hm₆ q hq).mono (by omega)) k₇le
    (by rw [k₇p2, em₇]; exact h₆L.toView) k₇l2 (hfit.of_le (by rw [hSlen']; omega)))
    with x₈ ⟨h₈s, h₈L, h₈F, h₈m, h₈fr⟩
  rw [← hS] at h₈L h₈F
  have g₈ : ∀ j : Fin 86, 62 ≤ j.val → j ≠ ps → j ≠ frontier → x₈.regs j = x₇.regs j :=
    fun j hj b₁ b₂ => h₈fr j (nb18 j hj) b₁ b₂
  have hlS : x₈.mem F₆ = S.length := h₈L.2.1
  wram_exec [h₈s, hlS]
  refine WP.name fun x₉ hx₉ => ?_
  have em₉ : x₉.mem = x₈.mem := by subst hx₉; rfl
  have hm₈ : ∀ q < f, x₈.mem q = x.mem q := fun q hq => by
    rw [h₈m q (by omega), em₇, hm₆ q hq]
  have k₉ : x₉.regs ps = F₆ ∧ x₉.regs ls = S.length ∧ x₉.regs phb = PH ∧
      x₉.regs lhb = hb.length ∧ x₉.regs pp = p ∧ x₉.regs frontier = F₆ + S.length + 1 := by
    subst hx₉
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [h₈s, hlS, h₈F]
    · rw [g₈ phb (by decide) (by decide) (by decide)]; subst hx₇; wram_simp
      rw [thru₅ phb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; subst hx₁; wram_simp [hPH]
    · rw [g₈ lhb (by decide) (by decide) (by decide)]; subst hx₇; wram_simp
      rw [thru₅ lhb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; subst hx₁; wram_simp [hlhb]
    · rw [g₈ pp (by decide) (by decide) (by decide), k₇pp]
  obtain ⟨k₉s, k₉ls, k₉ph, k₉lh, k₉pp, k₉F⟩ := k₉
  wram_call (DivModMonicRes.call_exec h47 (nb47 ls) (nb47 phb) (nb47 lhb) (nb47 pp)
    (nb47 frontier) (nb47 rb) (nb47 rr0) (by decide) (by decide) (by decide) hp hp1 x₉ (a := S)
    (b := hb) (f := F₆ + S.length + 1) k₉F k₉pp (by rw [k₉s, em₉]; exact h₈L.toView) k₉ls
    (by rw [k₉ph, em₉]; exact (hhb.mono_mem fun q hq => hm₈ q hq).mono (by omega)) k₉lh
    (hfit.of_le (by omega)))
    with x₁₀ ⟨h₁₀f, h₁₀Q, -, -, h₁₀F, h₁₀m, h₁₀fr⟩
  rw [← hBeq] at h₁₀Q
  have g₁₀ : ∀ j : Fin 86, 62 ≤ j.val → j ≠ rb → j ≠ rr0 → j ≠ frontier →
      x₁₀.regs j = x₉.regs j := fun j hj b₁ b₂ b₃ => h₁₀fr j (nb47 j hj) b₁ b₂ b₃
  have thru : ∀ j : Fin 86, 62 ≤ j.val → j ≠ rb → j ≠ rr0 → j ≠ frontier → j ≠ ls →
      j ≠ ps → j ≠ lm2 → j ≠ pm2 → j ≠ la → j ≠ ra → j ≠ lm1 → j ≠ pm1 →
      x₁₀.regs j = x₁.regs j := by
    intro j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁
    rw [g₁₀ j hj b₁ b₂ b₃]
    subst hx₉
    wram_simp
    rw [g₈ j hj b₅ b₃]
    subst hx₇
    wram_simp
    exact thru₅ j hj b₇ b₃ b₈ b₉ b₁₀ b₁₁
  have hra : x₁₀.regs ra = PA := by
    rw [g₁₀ ra (by decide) (by decide) (by decide) (by decide)]
    subst hx₉
    wram_simp
    rw [g₈ ra (by decide) (by decide) (by decide)]
    subst hx₇
    wram_simp
    rw [g₆ ra (by decide) (by decide) (by decide)]
    subst hx₅
    wram_simp [hPA]
  have hm₁₀ : ∀ q < F₄, x₁₀.mem q = x₄.mem q := fun q hq => by
    rw [h₁₀m q (by omega), em₉, h₈m q (by omega), em₇, h₆m q (by omega), em₅]
  have hPAf : f ≤ PA := by omega
  have hF₁₀ : F₄ ≤ x₁₀.regs frontier := by have := h₁₀Q.1; omega
  have k₁x : x₁.regs phb = PH ∧ x₁.regs lhb = hb.length ∧ x₁.regs pgb = PG ∧
      x₁.regs lgb = gb.length := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp [hPH, hlhb, hPG, hlgb]
  clear hx₁ hx₃ hx₅ hx₇ hx₉
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e₁ : (PolyW.axpyL e (-1) M2 0).length = S.length := rfl
    unfold time AxpyRes.time
    omega
  · rw [hra]; exact hPAf
  · rw [hra]; exact (h₄L.mono_mem fun q hq => hm₁₀ q hq).mono hF₁₀
  · omega
  · exact h₁₀Q
  · omega
  · rw [hm₁₀ q (by omega), hm₄ q hq]
  · rw [thru pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁pe]
  · rw [thru le (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁le]
  · rw [thru pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁pt]
  · rw [thru lt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁lt]
  · rw [thru phb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁x.1]
  · rw [thru lhb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁x.2.1]
  · rw [thru pgb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁x.2.2.1]
  · rw [thru lgb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁x.2.2.2]
  · rw [thru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁pp]

/-- Call `HenselABW.program` in the bank `0, …, 85` of a file of `n ≥ 86` registers. -/
def call {n : ℕ} (h : 86 ≤ n) (rpe rle rpt rlt rph rlh rpg rlg rp rfr rra rrb : Fin n) :
    Code .standard n :=
  let gg := natBank h
  let bpe := gg pe; let ble := gg le; let bpt := gg pt; let blt := gg lt; let bph := gg phb
  let blh := gg lhb; let bpg := gg pgb; let blg := gg lgb; let bp := gg pp
  let bfr := gg frontier; let bra := gg ra; let brb := gg rb
  ram[ bpe ← rpe; ble ← rle; bpt ← rpt; blt ← rlt; bph ← rph; blh ← rlh; bpg ← rpg;
    blg ← rlg; bp ← rp; bfr ← rfr; ⟪program.rename gg⟫; rra ← bra; rrb ← brb; rfr ← bfr ]

/-- **Calling the corrections.** `HenselABW.exec` through `call`, for caller registers outside
the bank: `henselAOf h̄ t e` and `henselBOf h̄ ḡ t e` at addresses `≥ f` in `rra` and `rrb`, the
new frontier in `rfr`; every register outside the bank other than `rra`, `rrb`, `rfr` is
unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 86 ≤ n)
    {rpe rle rpt rlt rph rlh rpg rlg rp rfr rra rrb : Fin n}
    (hrle : ∀ i, natBank h i ≠ rle) (hrpt : ∀ i, natBank h i ≠ rpt)
    (hrlt : ∀ i, natBank h i ≠ rlt) (hrph : ∀ i, natBank h i ≠ rph)
    (hrlh : ∀ i, natBank h i ≠ rlh) (hrpg : ∀ i, natBank h i ≠ rpg)
    (hrlg : ∀ i, natBank h i ≠ rlg) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrra : ∀ i, natBank h i ≠ rra)
    (hrrb : ∀ i, natBank h i ≠ rrb) (h₁ : rra ≠ rrb) (h₂ : rra ≠ rfr) (h₃ : rrb ≠ rfr)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {e t hb gb : List (ZMod p)} {f : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (he : ResView x.mem (x.regs rpe) e f) (hle : x.regs rle = e.length)
    (ht : ResView x.mem (x.regs rpt) t f) (hlt : x.regs rlt = t.length)
    (hhb : ResView x.mem (x.regs rph) hb f) (hlhb : x.regs rlh = hb.length)
    (hgb : ResView x.mem (x.regs rpg) gb f) (hlgb : x.regs rlg = gb.length)
    (hfit : Fits w (f + alloc e.length t.length gb.length)) :
    ∃ y, ExecWithin w (call h rpe rle rpt rlt rph rlh rpg rlg rp rfr rra rrb) x y
        (time e.length t.length hb.length gb.length + 13) ∧
      f ≤ y.regs rra ∧ ResListAt y.mem (y.regs rra) (HenselW.henselAOf hb t e) (y.regs rfr) ∧
      f ≤ y.regs rrb ∧ ResListAt y.mem (y.regs rrb) (HenselW.henselBOf hb gb t e) (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc e.length t.length gb.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rra → j ≠ rrb → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank h pe) = x.regs rpe := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h le) = e.length := by subst hx₁; wram_simp [hle]
  have e₅ : x₁.regs (natBank h pt) = x.regs rpt := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h lt) = t.length := by subst hx₁; wram_simp [hlt]
  have e₇ : x₁.regs (natBank h phb) = x.regs rph := by subst hx₁; wram_simp
  have e₈ : x₁.regs (natBank h lhb) = hb.length := by subst hx₁; wram_simp [hlhb]
  have e₉ : x₁.regs (natBank h pgb) = x.regs rpg := by subst hx₁; wram_simp
  have e₁₀ : x₁.regs (natBank h lgb) = gb.length := by subst hx₁; wram_simp [hlgb]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (HenselABW.exec hp hp1 (x₁.comap (natBank h)) (e := e) (t := t) (hb := hb)
    (gb := gb) (f := f) e₁ e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pe)) e f; rw [em₁, e₃]; exact he) e₄
    (by show ResView x₁.mem (x₁.regs (natBank h pt)) t f; rw [em₁, e₅]; exact ht) e₆
    (by show ResView x₁.mem (x₁.regs (natBank h phb)) hb f; rw [em₁, e₇]; exact hhb) e₈
    (by show ResView x₁.mem (x₁.regs (natBank h pgb)) gb f; rw [em₁, e₉]; exact hgb) e₁₀ hfit)
    renamed (natBank_injective h)
    with y ⟨⟨ha, hA, hb', hB, hfr, hmem, -, -, -, -, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact ha, by wram_simp; exact hA, by wram_simp; exact hb',
    by wram_simp; exact hB, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj b₁ b₂ b₃ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end HenselABW

end ShortestVectorLIP.WordRAM
