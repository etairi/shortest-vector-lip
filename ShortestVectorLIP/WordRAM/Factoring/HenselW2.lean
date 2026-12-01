import ShortestVectorLIP.WordRAM.Factoring.HenselW1
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW4

/-!
# The Hensel lift of [LLL82, (3.3)] on the word RAM, II: the error term

One linear step of the Hensel lift `henselLift` (`Factoring/Hensel.lean`) starts from the error
`ē = ((f − h_j g_j) / p^j) mod p` (`henselE`). This file implements it (`HenselEW`) with the
integer routines of `IntPolyW*.lean`: the product `h_j g_j` (`MulZ`), the difference
`f − h_j g_j = axpyL f (−1) (h_j g_j) 0` (`AxpyZ`, `henselE_eq`), the coefficientwise quotient by
`p^j` (`DivMapZ` in mode `0`, `henselDivZ`) and the reduction modulo `p` (`IntToRes`).

The bounds are closed forms in the lengths `|f|`, `|h_j|`, `|g_j|` and the bit bounds `K_f` of
`f` and `K` of `h_j`, `g_j` and `p^j`: the product has entries below `2^{2K + |h_j|}`
(`IntPolyW.mul_bound`), the difference below `2^{K_D}` with
`K_D = max K_f (2K + |h_j| + 1) + 1` (`IntPolyW.axpyL_bound`), and so has the quotient.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace HenselW

/-- The error term through the linear operation. -/
theorem henselE_eq (p : ℕ) (f : List ℤ) (s : ℤ × List ℤ × List ℤ) :
    henselE p f s = toZMod p (henselDivZ s.1 (PolyW.axpyL f (-1) (mul s.2.1 s.2.2) 0)) := by
  rw [henselE, PolyW.sub_eq_axpyL]

end HenselW

/-- The cost of the division map is monotone in the length. -/
theorem HenselW.divMapZ_time_mono {L N K Km : ℕ} (h : L ≤ N) :
    DivMapZ.time L K Km ≤ DivMapZ.time N K Km := by
  unfold DivMapZ.time
  have := Nat.mul_le_mul_right (DivMapZ.stepTime K Km + 2) h
  omega

/-- The allocation of the division map is monotone in the length. -/
theorem HenselW.divMapZ_alloc_mono {L N K Km : ℕ} (h : L ≤ N) :
    DivMapZ.alloc L K Km ≤ DivMapZ.alloc N K Km := by
  unfold DivMapZ.alloc
  have := Nat.mul_le_mul_right (DivMapZ.stepAlloc K Km) h
  omega

/-- The cost of the reduction modulo `p` is monotone in the length. -/
theorem HenselW.intToRes_time_mono {L N K : ℕ} (h : L ≤ N) : IntToRes.time L K ≤ IntToRes.time N K := by
  unfold IntToRes.time
  have := Nat.mul_le_mul_right (IntToRes.stepTime K + 2) h
  omega

/-- The allocation of the reduction modulo `p` is monotone in the length. -/
theorem HenselW.intToRes_alloc_mono {L N K : ℕ} (h : L ≤ N) : IntToRes.alloc L K ≤ IntToRes.alloc N K := by
  unfold IntToRes.alloc
  omega

/-! ### The error term -/

namespace HenselEW

/-- Input: the polynomial `f` (an integer view; preserved). -/
abbrev pf : Fin 96 := 74
/-- Input: the length of `f` (preserved). -/
abbrev lf : Fin 96 := 75
/-- Input: `h_j` (an integer view; preserved). -/
abbrev ph : Fin 96 := 76
/-- Input: the length of `h_j` (preserved). -/
abbrev lh : Fin 96 := 77
/-- Input: `g_j` (an integer view; preserved). -/
abbrev pg : Fin 96 := 78
/-- Input: the length of `g_j` (preserved). -/
abbrev lg : Fin 96 := 79
/-- Input: the integer `p^j` (preserved). -/
abbrev pP : Fin 96 := 80
/-- Input: the integer `−1` (preserved). -/
abbrev pm1 : Fin 96 := 81
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 96 := 82
/-- The radix (preserved). -/
abbrev beta : Fin 96 := 83
/-- The half width (preserved). -/
abbrev half : Fin 96 := 84
/-- The frontier. -/
abbrev frontier : Fin 96 := 85
/-- Output: the error `ē` (a residue list). -/
abbrev res : Fin 96 := 86
/-- Constant zero. -/
abbrev zero : Fin 96 := 87
/-- The mode `0` of the division map. -/
abbrev md : Fin 96 := 88
/-- The product `h_j g_j`. -/
abbrev pM : Fin 96 := 89
/-- Its length. -/
abbrev lM : Fin 96 := 90
/-- The difference `f − h_j g_j`. -/
abbrev pD : Fin 96 := 91
/-- Its length. -/
abbrev lD : Fin 96 := 92
/-- The quotient by `p^j`. -/
abbrev pQ : Fin 96 := 93
/-- Its length. -/
abbrev lQ : Fin 96 := 94
/-- Scratch (unused). -/
abbrev tmp : Fin 96 := 95

theorem h56 : 56 ≤ 96 := by norm_num
theorem h60 : 60 ≤ 96 := by norm_num
theorem h62 : 62 ≤ 96 := by norm_num
theorem h74 : 74 ≤ 96 := by norm_num

/-- A register of the program outside the banks. -/
theorem nb56 (j : Fin 96) (hj : 74 ≤ j.val := by decide) : ∀ i, natBank h56 i ≠ j :=
  fun i => natBank_ne h56 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb60 (j : Fin 96) (hj : 74 ≤ j.val := by decide) : ∀ i, natBank h60 i ≠ j :=
  fun i => natBank_ne h60 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb62 (j : Fin 96) (hj : 74 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb74 (j : Fin 96) (hj : 74 ≤ j.val := by decide) : ∀ i, natBank h74 i ≠ j :=
  fun i => natBank_ne h74 hj i

/-- **The error term** `toZMod p (henselDivZ p^j (f − h_j g_j))`. -/
def program : Code .standard 96 := ram[
  zero ← #0; md ← #0;
  ⟪MulZ.call h74 ph lh pg lg beta frontier pM⟫; lM ← *pM;
  ⟪AxpyZ.call h56 pf lf pM lM pm1 zero beta frontier pD⟫; lD ← *pD;
  ⟪DivMapZ.call h60 pD lD pP md beta half frontier pQ⟫; lQ ← *pQ;
  ⟪IntToRes.call h62 pQ lQ pp beta half frontier res⟫ ]

/-- The bound on the length of the difference. -/
def lenD (Lf Lh Lg : ℕ) : ℕ := Lf + Lh + Lg

/-- The bit bound of the product. -/
def bitsM (Lh K : ℕ) : ℕ := K + K + Lh

/-- The bit bound of the difference and of the quotient. -/
def bitsD (Kf Lh K : ℕ) : ℕ := max Kf (1 + bitsM Lh K) + 1

/-- The instruction bound. -/
def time (Lf Lh Lg Kf K : ℕ) : ℕ :=
  MulZ.time Lh Lg K K + AxpyZ.time (lenD Lf Lh Lg) Kf (bitsM Lh K) 1 +
    DivMapZ.time (lenD Lf Lh Lg) (bitsD Kf Lh K) K + IntToRes.time (lenD Lf Lh Lg) (bitsD Kf Lh K) +
    50

/-- The cells allocated. -/
def alloc (Lf Lh Lg Kf K : ℕ) : ℕ :=
  MulZ.alloc Lh Lg K K + AxpyZ.alloc (lenD Lf Lh Lg) Kf (bitsM Lh K) 1 +
    DivMapZ.alloc (lenD Lf Lh Lg) (bitsD Kf Lh K) K + IntToRes.alloc (lenD Lf Lh Lg) (bitsD Kf Lh K)

set_option maxHeartbeats 2000000 in
/-- **The error term on the word RAM.** For integer views of `f` at `pf`, `h_j` at `ph`, `g_j` at
`pg` below the frontier `F`, with their lengths in `lf`, `lh`, `lg`, entries below `2^{K_f}`,
`2^K`, `2^K`, the integers `P ≠ 0` (`|P| < 2^K`) at `pP` and `−1` at `pm1`, and `p < radix w`
in `pp`, the program writes the residue list `toZMod p (henselDivZ P (axpyL f (−1) (h_j g_j) 0))`
(the error `henselE`, `HenselW.henselE_eq`) at an address `≥ F` left in `res`, within
`time |f| |h_j| |g_j| K_f K` instructions and `alloc |f| |h_j| |g_j| K_f K` cells. Memory below `F`
and the input registers are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 96)
    {f H G : List ℤ} {P : ℤ} {F Kf K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hpp : x.regs pp = p)
    (hf : IntView w x.mem (x.regs pf) f F) (hlf : x.regs lf = f.length)
    (hH : IntView w x.mem (x.regs ph) H F) (hlh : x.regs lh = H.length)
    (hG : IntView w x.mem (x.regs pg) G F) (hlg : x.regs lg = G.length)
    (hP : IntAt w x.mem (x.regs pP) P F) (hP0 : P ≠ 0) (hKP : P.natAbs < 2 ^ K)
    (hm1 : IntAt w x.mem (x.regs pm1) (-1) F)
    (hKf : IntListBound f Kf) (hKH : IntListBound H K) (hKG : IntListBound G K)
    (hfit : Fits w (F + alloc f.length H.length G.length Kf K)) :
    ∃ y, ExecWithin w program x y (time f.length H.length G.length Kf K) ∧
      F ≤ y.regs res ∧
      ResListAt y.mem (y.regs res) (toZMod p (henselDivZ P (PolyW.axpyL f (-1) (mul H G) 0)))
        (y.regs frontier) ∧
      y.regs frontier ≤ F + alloc f.length H.length G.length Kf K ∧
      (∀ q < F, y.mem q = x.mem q) ∧
      y.regs pf = x.regs pf ∧ y.regs lf = f.length ∧ y.regs ph = x.regs ph ∧
      y.regs lh = H.length ∧ y.regs pg = x.regs pg ∧ y.regs lg = G.length ∧
      y.regs pP = x.regs pP ∧ y.regs pm1 = x.regs pm1 ∧ y.regs pp = p ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PF, hPF⟩ : ∃ a, x.regs pf = a := ⟨_, rfl⟩
  obtain ⟨PH, hPH⟩ : ∃ a, x.regs ph = a := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ a, x.regs pg = a := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ a, x.regs pP = a := ⟨_, rfl⟩
  obtain ⟨PM1, hPM1⟩ : ∃ a, x.regs pm1 = a := ⟨_, rfl⟩
  rw [hPF] at hf ⊢
  rw [hPH] at hH ⊢
  rw [hPG] at hG ⊢
  rw [hPP] at hP ⊢
  rw [hPM1] at hm1 ⊢
  set M := mul H G with hM
  set D := PolyW.axpyL f (-1) M 0 with hD
  set Q := henselDivZ P D with hQ
  have hlenM : M.length ≤ H.length + G.length := length_mul_le H G
  have hlenD : D.length ≤ lenD f.length H.length G.length := by
    rw [hD, PolyW.length_axpyL]; unfold lenD; omega
  have hlenQ : Q.length = D.length := length_henselDivZ P D
  have bM : IntListBound M (bitsM H.length K) := IntPolyW.mul_bound hKH hKG
  have bD : IntListBound D (bitsD Kf H.length K) :=
    IntPolyW.axpyL_bound hKf bM (by norm_num)
  have bQ : IntListBound Q (bitsD Kf H.length K) := IntPolyW.henselDivZ_bound bD
  have ta := AxpyZ.time_mono (a := Kf) (b := bitsM H.length K) (c := 1) hlenD le_rfl le_rfl
    le_rfl
  have aa := AxpyZ.alloc_mono (a := Kf) (b := bitsM H.length K) (c := 1) hlenD le_rfl le_rfl
    le_rfl
  have td := HenselW.divMapZ_time_mono (K := bitsD Kf H.length K) (Km := K) hlenD
  have ad := HenselW.divMapZ_alloc_mono (K := bitsD Kf H.length K) (Km := K) hlenD
  have tr := HenselW.intToRes_time_mono (K := bitsD Kf H.length K)
    (show Q.length ≤ lenD f.length H.length G.length by omega)
  have ar := HenselW.intToRes_alloc_mono (K := bitsD Kf H.length K)
    (show Q.length ≤ lenD f.length H.length G.length by omega)
  have hallocv : alloc f.length H.length G.length Kf K = MulZ.alloc H.length G.length K K +
      AxpyZ.alloc (lenD f.length H.length G.length) Kf (bitsM H.length K) 1 +
      DivMapZ.alloc (lenD f.length H.length G.length) (bitsD Kf H.length K) K +
      IntToRes.alloc (lenD f.length H.length G.length) (bitsD Kf H.length K) := rfl
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have k₁ : x₁.regs ph = PH ∧ x₁.regs lh = H.length ∧ x₁.regs pg = PG ∧
      x₁.regs lg = G.length ∧ x₁.regs beta = radix w ∧ x₁.regs frontier = F ∧
      x₁.mem = x.mem := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> wram_simp [hPH, hlh, hPG, hlg, hbeta, hF]
  obtain ⟨k₁h, k₁lh, k₁g, k₁lg, k₁b, k₁F, k₁m⟩ := k₁
  wram_call (MulZ.call_exec h74 (nb74 lh) (nb74 pg) (nb74 lg) (nb74 beta) (nb74 frontier)
    (nb74 pM) (by decide) hw x₁ (a := H) (b := G) (f := F) (Ka := K) (Kb := K) k₁b k₁F
    (by rw [k₁h, k₁m]; exact hH) k₁lh (by rw [k₁g, k₁m]; exact hG) k₁lg hKH hKG
    (hfit.of_le (by omega)))
    with x₂ ⟨h₂f, h₂L, -, h₂F, h₂m, h₂fr⟩
  have g₂ : ∀ j : Fin 96, 74 ≤ j.val → j ≠ pM → j ≠ frontier → x₂.regs j = x₁.regs j :=
    fun j hj b₁ b₂ => h₂fr j (nb74 j hj) b₁ b₂
  obtain ⟨PMp, hPMp⟩ : ∃ a, x₂.regs pM = a := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ a, x₂.regs frontier = a := ⟨_, rfl⟩
  rw [hPMp, hF₂] at h₂L
  rw [hPMp] at h₂f
  rw [hF₂] at h₂F
  have hlM : x₂.mem PMp = M.length := h₂L.2.1
  wram_exec [hPMp, hlM]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have hm₂ : ∀ q < F, x₂.mem q = x.mem q := fun q hq => by rw [h₂m q hq, k₁m]
  have hF₂lo : F ≤ F₂ := by have := h₂L.1; omega
  have k₃ : x₃.regs pf = PF ∧ x₃.regs lf = f.length ∧ x₃.regs pM = PMp ∧
      x₃.regs lM = M.length ∧ x₃.regs pm1 = PM1 ∧ x₃.regs zero = 0 ∧
      x₃.regs beta = radix w ∧ x₃.regs frontier = F₂ := by
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPMp, hlM, hF₂]
    · rw [g₂ pf (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hPF]
    · rw [g₂ lf (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hlf]
    · rw [g₂ pm1 (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hPM1]
    · rw [g₂ zero (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
    · rw [g₂ beta (by decide) (by decide) (by decide), k₁b]
  obtain ⟨k₃f, k₃lf, k₃M, k₃lM, k₃m1, k₃z, k₃b, k₃F⟩ := k₃
  have hDlen' : (PolyW.axpyL f (-1) M 0).length = D.length := rfl
  wram_call (AxpyZ.call_exec h56 (nb56 lf) (nb56 pM) (nb56 lM) (nb56 pm1) (nb56 zero)
    (nb56 beta) (nb56 frontier) (nb56 pD) (by decide) hw x₃ (a := f) (b := M) (c := -1) (k := 0)
    (f := F₂) (Ka := Kf) (Kb := bitsM H.length K) (Kc := 1) k₃b k₃F k₃z
    (by rw [k₃f, em₃]; exact (hf.mono_mem fun q hq => hm₂ q hq).mono hF₂lo) k₃lf
    (by rw [k₃M, em₃]; exact h₂L.toView) k₃lM
    (by rw [k₃m1, em₃]; exact (hm1.mono_mem fun q hq => hm₂ q hq).mono hF₂lo) hKf bM
    (by norm_num) (hfit.of_le (by rw [hDlen']; omega)))
    with x₄ ⟨h₄D, h₄L, -, h₄F, h₄m, h₄fr⟩
  rw [← hD] at h₄L h₄F
  have g₄ : ∀ j : Fin 96, 74 ≤ j.val → j ≠ pD → j ≠ frontier → x₄.regs j = x₃.regs j :=
    fun j hj b₁ b₂ => h₄fr j (nb56 j hj) b₁ b₂
  obtain ⟨F₄, hF₄⟩ : ∃ a, x₄.regs frontier = a := ⟨_, rfl⟩
  rw [hF₄] at h₄L h₄F
  have hlD : x₄.mem F₂ = D.length := h₄L.2.1
  wram_exec [h₄D, hlD]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = x₄.mem := by subst hx₅; rfl
  have hm₄ : ∀ q < F, x₄.mem q = x.mem q := fun q hq => by
    rw [h₄m q (by omega), em₃, hm₂ q hq]
  have hF₄lo : F₂ ≤ F₄ := by have := h₄L.1; omega
  have thru₃ : ∀ j : Fin 96, 74 ≤ j.val → j ≠ pD → j ≠ frontier → j ≠ lM → j ≠ pM →
      x₄.regs j = x₁.regs j := by
    intro j hj b₁ b₂ b₃ b₄
    rw [g₄ j hj b₁ b₂]
    subst hx₃
    wram_simp
    exact g₂ j hj b₄ b₂
  have k₅ : x₅.regs pD = F₂ ∧ x₅.regs lD = D.length ∧ x₅.regs pP = PP ∧ x₅.regs md = 0 ∧
      x₅.regs beta = radix w ∧ x₅.regs half = w / 2 ∧ x₅.regs frontier = F₄ := by
    subst hx₅
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [h₄D, hlD, hF₄]
    · rw [thru₃ pP (by decide) (by decide) (by decide) (by decide) (by decide)]
      subst hx₁; wram_simp [hPP]
    · rw [thru₃ md (by decide) (by decide) (by decide) (by decide) (by decide)]
      subst hx₁; wram_simp
    · rw [g₄ beta (by decide) (by decide) (by decide), k₃b]
    · rw [thru₃ half (by decide) (by decide) (by decide) (by decide) (by decide)]
      subst hx₁; wram_simp [hhalf]
  obtain ⟨k₅D, k₅lD, k₅P, k₅md, k₅b, k₅h, k₅F⟩ := k₅
  wram_call (DivMapZ.call_exec h60 (nb60 lD) (nb60 pP) (nb60 md) (nb60 beta) (nb60 half)
    (nb60 frontier) (nb60 pQ) (by decide) hw x₅ (l := D) (m := P) (d := 0) (f := F₄)
    (K := bitsD Kf H.length K) (Km := K) k₅b k₅h k₅F k₅md (by norm_num)
    (by rw [k₅D, em₅]; exact h₄L.toView) k₅lD
    (by rw [k₅P, em₅]; exact (hP.mono_mem fun q hq => hm₄ q hq).mono (by omega)) hP0 bD hKP
    (hfit.of_le (by omega)))
    with x₆ ⟨h₆Q, h₆L, -, h₆F, h₆m, h₆fr⟩
  rw [IntPolyW.map_divMapF_zero, ← hQ] at h₆L
  have g₆ : ∀ j : Fin 96, 74 ≤ j.val → j ≠ pQ → j ≠ frontier → x₆.regs j = x₅.regs j :=
    fun j hj b₁ b₂ => h₆fr j (nb60 j hj) b₁ b₂
  obtain ⟨F₆, hF₆⟩ : ∃ a, x₆.regs frontier = a := ⟨_, rfl⟩
  rw [hF₆] at h₆L h₆F
  have hlQ : x₆.mem F₄ = Q.length := h₆L.2.1
  wram_exec [h₆Q, hlQ]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = x₆.mem := by subst hx₇; rfl
  have hm₆ : ∀ q < F, x₆.mem q = x.mem q := fun q hq => by
    rw [h₆m q (by omega), em₅, hm₄ q hq]
  have hF₆lo : F₄ ≤ F₆ := by have := h₆L.1; omega
  have thru₅ : ∀ j : Fin 96, 74 ≤ j.val → j ≠ pQ → j ≠ frontier → j ≠ lD → j ≠ pD →
      j ≠ lM → j ≠ pM → x₆.regs j = x₁.regs j := by
    intro j hj b₁ b₂ b₃ b₄ b₅ b₆
    rw [g₆ j hj b₁ b₂]
    subst hx₅
    wram_simp
    exact thru₃ j hj b₄ b₂ b₅ b₆
  have k₇ : x₇.regs pQ = F₄ ∧ x₇.regs lQ = Q.length ∧ x₇.regs pp = p ∧
      x₇.regs beta = radix w ∧ x₇.regs half = w / 2 ∧ x₇.regs frontier = F₆ := by
    subst hx₇
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [h₆Q, hlQ, hF₆]
    · rw [thru₅ pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; subst hx₁; wram_simp [hpp]
    · rw [g₆ beta (by decide) (by decide) (by decide), k₅b]
    · rw [g₆ half (by decide) (by decide) (by decide), k₅h]
  obtain ⟨k₇Q, k₇lQ, k₇pp, k₇b, k₇h, k₇F⟩ := k₇
  wram_call (IntToRes.call_exec h62 (nb62 lQ) (nb62 pp) (nb62 beta) (nb62 half) (nb62 frontier)
    (nb62 res) (by decide) hp x₇ (l := Q) (f := F₆) (K := bitsD Kf H.length K) k₇b k₇h k₇F
    k₇pp (by rw [k₇Q, em₇]; exact h₆L.toView) k₇lQ bQ (hfit.of_le (by omega)))
    with x₈ ⟨h₈r, h₈L, h₈F, h₈m, h₈fr⟩
  have g₈ : ∀ j : Fin 96, 74 ≤ j.val → j ≠ res → j ≠ frontier → x₈.regs j = x₇.regs j :=
    fun j hj b₁ b₂ => h₈fr j (nb62 j hj) b₁ b₂
  have thru : ∀ j : Fin 96, 74 ≤ j.val → j ≠ res → j ≠ frontier → j ≠ lQ → j ≠ pQ →
      j ≠ lD → j ≠ pD → j ≠ lM → j ≠ pM → x₈.regs j = x₁.regs j := by
    intro j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
    rw [g₈ j hj b₁ b₂]
    subst hx₇
    wram_simp
    exact thru₅ j hj b₄ b₂ b₅ b₆ b₇ b₈
  have k₁x : x₁.regs pf = PF ∧ x₁.regs lf = f.length ∧ x₁.regs pP = PP ∧
      x₁.regs pm1 = PM1 ∧ x₁.regs pp = p ∧ x₁.regs half = w / 2 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPF, hlf, hPP, hPM1, hpp, hhalf]
  clear hx₁ hx₃ hx₅ hx₇
  refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e₁ : AxpyZ.time (PolyW.axpyL f (-1) M 0).length Kf (bitsM H.length K) 1 =
        AxpyZ.time D.length Kf (bitsM H.length K) 1 := rfl
    unfold time
    omega
  · rw [h₈r]; omega
  · rw [h₈r, h₈F]; exact h₈L
  · have : Q.length + 1 ≤ IntToRes.alloc Q.length (bitsD Kf H.length K) := by
      unfold IntToRes.alloc; omega
    rw [h₈F]; omega
  · rw [h₈m q (by omega), em₇, hm₆ q hq]
  · rw [thru pf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁x.1]
  · rw [thru lf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁x.2.1]
  · rw [thru ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁h]
  · rw [thru lh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁lh]
  · rw [thru pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁g]
  · rw [thru lg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁lg]
  · rw [thru pP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁x.2.2.1]
  · rw [thru pm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁x.2.2.2.1]
  · rw [thru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁x.2.2.2.2.1]
  · rw [thru beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁b]
  · rw [thru half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), k₁x.2.2.2.2.2]

/-- Call `HenselEW.program` in the bank `0, …, 95` of a file of `n ≥ 96` registers. -/
def call {n : ℕ} (h : 96 ≤ n) (rpf rlf rph rlh rpg rlg rpP rpm1 rp rbeta rhalf rfr rres : Fin n) :
    Code .standard n :=
  let gg := natBank h
  let bpf := gg pf; let blf := gg lf; let bph := gg ph; let blh := gg lh; let bpg := gg pg
  let blg := gg lg; let bpP := gg pP; let bpm1 := gg pm1; let bp := gg pp; let bbeta := gg beta
  let bhalf := gg half; let bfr := gg frontier; let bres := gg res
  ram[ bpf ← rpf; blf ← rlf; bph ← rph; blh ← rlh; bpg ← rpg; blg ← rlg; bpP ← rpP;
    bpm1 ← rpm1; bp ← rp; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename gg⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the error term.** `HenselEW.exec` through `call`, for caller registers outside the
bank: the error at an address `≥ F` in `rres`, the new frontier in `rfr`; every register outside
the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 96 ≤ n)
    {rpf rlf rph rlh rpg rlg rpP rpm1 rp rbeta rhalf rfr rres : Fin n}
    (hrlf : ∀ i, natBank h i ≠ rlf) (hrph : ∀ i, natBank h i ≠ rph)
    (hrlh : ∀ i, natBank h i ≠ rlh) (hrpg : ∀ i, natBank h i ≠ rpg)
    (hrlg : ∀ i, natBank h i ≠ rlg) (hrpP : ∀ i, natBank h i ≠ rpP)
    (hrpm1 : ∀ i, natBank h i ≠ rpm1) (hrp : ∀ i, natBank h i ≠ rp)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data n) {f H G : List ℤ} {P : ℤ} {F Kf K : ℕ}
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hF : x.regs rfr = F)
    (hpp : x.regs rp = p)
    (hf : IntView w x.mem (x.regs rpf) f F) (hlf : x.regs rlf = f.length)
    (hH : IntView w x.mem (x.regs rph) H F) (hlh : x.regs rlh = H.length)
    (hG : IntView w x.mem (x.regs rpg) G F) (hlg : x.regs rlg = G.length)
    (hP : IntAt w x.mem (x.regs rpP) P F) (hP0 : P ≠ 0) (hKP : P.natAbs < 2 ^ K)
    (hm1 : IntAt w x.mem (x.regs rpm1) (-1) F)
    (hKf : IntListBound f Kf) (hKH : IntListBound H K) (hKG : IntListBound G K)
    (hfit : Fits w (F + alloc f.length H.length G.length Kf K)) :
    ∃ y, ExecWithin w (call h rpf rlf rph rlh rpg rlg rpP rpm1 rp rbeta rhalf rfr rres) x y
        (time f.length H.length G.length Kf K + 14) ∧
      F ≤ y.regs rres ∧
      ResListAt y.mem (y.regs rres) (toZMod p (henselDivZ P (PolyW.axpyL f (-1) (mul H G) 0)))
        (y.regs rfr) ∧
      y.regs rfr ≤ F + alloc f.length H.length G.length Kf K ∧ (∀ q < F, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (HenselEW.exec hp (x₁.comap (natBank h)) (f := f) (H := H) (G := G) (P := P) (F := F)
    (Kf := Kf) (K := K)
    (by show x₁.regs (natBank h beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (natBank h half) = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs (natBank h frontier) = F; subst hx₁; wram_simp [hF])
    (by show x₁.regs (natBank h pp) = p; subst hx₁; wram_simp [hpp])
    (by show IntView w x₁.mem (x₁.regs (natBank h pf)) f F; rw [em₁]; subst hx₁; wram_simp
        exact hf)
    (by show x₁.regs (natBank h lf) = f.length; subst hx₁; wram_simp [hlf])
    (by show IntView w x₁.mem (x₁.regs (natBank h ph)) H F; rw [em₁]; subst hx₁; wram_simp
        exact hH)
    (by show x₁.regs (natBank h lh) = H.length; subst hx₁; wram_simp [hlh])
    (by show IntView w x₁.mem (x₁.regs (natBank h pg)) G F; rw [em₁]; subst hx₁; wram_simp
        exact hG)
    (by show x₁.regs (natBank h lg) = G.length; subst hx₁; wram_simp [hlg])
    (by show IntAt w x₁.mem (x₁.regs (natBank h pP)) P F; rw [em₁]; subst hx₁; wram_simp
        exact hP) hP0 hKP
    (by show IntAt w x₁.mem (x₁.regs (natBank h pm1)) (-1) F; rw [em₁]; subst hx₁; wram_simp
        exact hm1) hKf hKH hKG hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hlist, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end HenselEW

end ShortestVectorLIP.WordRAM
