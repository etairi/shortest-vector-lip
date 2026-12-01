import ShortestVectorLIP.WordRAM.MV13.VRelevantF

/-!
# [MV13] on the word RAM, XIII: the first level

The list `V₁ = [b, −b]` of records of the first row `b` of the reduced basis, the first level of
`VoronoiCell` ([MV13, Algorithm 3]; `MV13.voronoiLevels B 1`): the record of `b` (`NormRecW`),
the vector `0 − 1 · b = −b` (`AxpyW`) and its record, and the two-entry list (`AppendW` twice). It
proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

variable {m : ℕ}

/-- An entry is below `2 ^ K` when the squared norm is at most `X` and `2 X < 2 ^ K`. -/
theorem natAbs_entry_lt {v : Fin m → ℤ} {X K : ℕ} (h : v ⬝ᵥ v ≤ (X : ℤ)) (hK : 2 * X < 2 ^ K)
    (c : Fin m) : (v c).natAbs < 2 ^ K := by
  have h1 := natAbs_entry_le v c
  have h3 : ((2 * X : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast hK
  have h4 : ((2 * X : ℕ) : ℤ) = 2 * (X : ℤ) := by push_cast; ring
  have h5 : (0 : ℤ) ≤ (X : ℤ) := by positivity
  have : ((v c).natAbs : ℤ) < ((2 ^ K : ℕ) : ℤ) := by linarith
  exact_mod_cast this

namespace V1W

/-! ### Registers -/

/-- `NormRecW.pv` in the bank. -/
abbrev nPv : Fin 120 := 80
/-- `NormRecW.pz` in the bank. -/
abbrev nPz : Fin 120 := 81
/-- `NormRecW.len` in the bank. -/
abbrev nLen : Fin 120 := 82
/-- `NormRecW.beta` in the bank. -/
abbrev nBeta : Fin 120 := 83
/-- `NormRecW.frontier` in the bank. -/
abbrev nFrontier : Fin 120 := 84
/-- `NormRecW.res` in the bank. -/
abbrev nRes : Fin 120 := 85
/-- `AxpyW.pu` in the bank. -/
abbrev xPu : Fin 120 := 80
/-- `AxpyW.pv` in the bank. -/
abbrev xPv : Fin 120 := 81
/-- `AxpyW.pr` in the bank. -/
abbrev xPr : Fin 120 := 82
/-- `AxpyW.len` in the bank. -/
abbrev xLen : Fin 120 := 83
/-- `AxpyW.beta` in the bank. -/
abbrev xBeta : Fin 120 := 84
/-- `AxpyW.frontier` in the bank. -/
abbrev xFrontier : Fin 120 := 85
/-- `AxpyW.res` in the bank. -/
abbrev xRes : Fin 120 := 86
/-- `AppendW.pl` in the bank. -/
abbrev aPl : Fin 120 := 7
/-- `AppendW.n` in the bank. -/
abbrev aN : Fin 120 := 8
/-- `AppendW.val` in the bank. -/
abbrev aVal : Fin 120 := 9
/-- `AppendW.frontier` in the bank. -/
abbrev aFrontier : Fin 120 := 10
/-- `AppendW.res` in the bank. -/
abbrev aRes : Fin 120 := 11
/-- Input: the address of the row `b` (`PVecAt`; preserved). -/
abbrev pb : Fin 120 := 100
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 120 := 101
/-- Input: the zero vector (preserved). -/
abbrev pzv : Fin 120 := 102
/-- Input: the integer `1` (preserved). -/
abbrev p1 : Fin 120 := 103
/-- Input: the length `m` of the vectors (preserved). -/
abbrev len : Fin 120 := 104
/-- The radix (preserved). -/
abbrev beta : Fin 120 := 105
/-- The frontier. -/
abbrev frontier : Fin 120 := 106
/-- The record of `b`. -/
abbrev rec0 : Fin 120 := 107
/-- The vector `−b`. -/
abbrev neg : Fin 120 := 108
/-- The record of `−b`. -/
abbrev rec1 : Fin 120 := 109
/-- The list `[b]`. -/
abbrev l1 : Fin 120 := 110
/-- Output: the list `[b, −b]`. -/
abbrev pv : Fin 120 := 111
/-- Constant one. -/
abbrev one : Fin 120 := 112
/-- Constant zero. -/
abbrev zero : Fin 120 := 113

/-- A register of the program (`≥ 100`) is not in the bank. -/
theorem bank_ne {q : Fin 120} (hq : 100 ≤ q.val) :
    q ≠ nPv ∧ q ≠ nPz ∧ q ≠ nLen ∧ q ≠ nBeta ∧ q ≠ nFrontier ∧ q ≠ xPu ∧ q ≠ xPv ∧ q ≠ xPr ∧
      q ≠ xLen ∧ q ≠ xBeta ∧ q ≠ xFrontier ∧ q ≠ aPl ∧ q ≠ aN ∧ q ≠ aVal ∧ q ≠ aFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! ### The program -/

/-- **The first level** `V₁ = [b, −b]`. -/
def program : Code .standard 120 := ram[
  one ← #1; zero ← #0;
  nPv ← pb; nPz ← pz; nLen ← len; nBeta ← beta; nFrontier ← frontier;
  ⟪NormRecW.program.rename (natBank (by norm_num))⟫;
  frontier ← nFrontier; rec0 ← nRes;
  xPu ← pzv; xPv ← pb; xPr ← p1; xLen ← len; xBeta ← beta; xFrontier ← frontier;
  ⟪AxpyW.program.rename (natBank (by norm_num))⟫;
  frontier ← xFrontier; neg ← xRes;
  nPv ← neg; nPz ← pz; nLen ← len; nBeta ← beta; nFrontier ← frontier;
  ⟪NormRecW.program.rename (natBank (by norm_num))⟫;
  frontier ← nFrontier; rec1 ← nRes;
  aPl ← frontier; aN ← zero; aVal ← rec0; aFrontier ← frontier;
  ⟪AppendW.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; l1 ← aRes;
  aPl ← l1; aN ← one; aVal ← rec1; aFrontier ← frontier;
  ⟪AppendW.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; pv ← aRes ]

/-- The registers written by the program (besides the bank). -/
def allRegs : List (Fin 120) := [one, zero, frontier, rec0, neg, rec1, l1, pv]

/-- The instruction bound. -/
def time (m K : ℕ) : ℕ :=
  2 * NormRecW.time m K + AxpyW.time m K + AppendW.time 0 + AppendW.time 1 + 40

/-- The cells allocated. -/
def alloc (m K : ℕ) : ℕ := 2 * NormRecW.alloc m K + AxpyW.alloc m K + 3

set_option maxHeartbeats 1000000 in
/-- **The first level on the word RAM.** For the vector `b` at `Pb` (`PVecAt`), the integers `0`,
`1` and the zero vector, with `‖b‖² ≤ X`, `2 X < 2 ^ K` and `K ≥ 1`, the program leaves in `pv` a
list of records of `[b, −b]`, within `time m K` instructions and `alloc m K` cells. Memory below the
frontier and the registers `≥ 100` outside `allRegs` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {F K X Pb Pz Pzv P1 : ℕ} {v : Fin m → ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpb : x.regs pb = Pb)
    (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv) (hp1 : x.regs p1 = P1)
    (hlen : x.regs len = m) (hv : PVecAt w x.mem Pb v F) (hzA : IntAt w x.mem Pz 0 F)
    (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (h1A : IntAt w x.mem P1 1 F)
    (hvX : v ⬝ᵥ v ≤ (X : ℤ)) (hK : 2 * X < 2 ^ K) (hK1 : 1 ≤ K)
    (hfit : Fits w (F + alloc m K)) :
    ∃ y, ExecWithin w program x y (time m K) ∧
      VNListAt w y.mem (y.regs pv) [v, -v] (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc m K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 120, 100 ≤ q.val → q ∉ allRegs → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hal : alloc m K = 2 * NormRecW.alloc m K + AxpyW.alloc m K + 3 := rfl
  have hneg : (fun c => (0 : Fin m → ℤ) c - (1 : ℤ) * v c) = -v := by
    funext c; simp
  have hnX : (-v) ⬝ᵥ (-v) ≤ (X : ℤ) := by rw [neg_dotProduct_neg]; exact hvX
  have hK1' : (1 : ℤ).natAbs < 2 ^ K := by
    show 1 < 2 ^ K; exact Nat.one_lt_two_pow (by omega)
  unfold program
  wram_exec [hpb, hpz, hlen, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  -- the record of `b`
  wram_call (NormRecW.exec_rename (natBank (k := 96) (n := 120) (by norm_num))
    (natBank_injective _) hw y₁ (F := F) (K := K) (X := X) (Pv := Pb) (Pz := Pz) (v := v)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by rw [em₁]; exact hv) (by rw [em₁]; exact hzA) hvX hK (hfit.of_le (by omega)))
    with y₂ ⟨hR₂lo, hR₂, hF₂e, hF₂', hm₂, -, -, -, -, hout₂⟩
  obtain ⟨R₀, hR₀⟩ : ∃ p, y₂.regs nRes = p := ⟨_, rfl⟩
  have hF₂e' : y₂.regs nFrontier = y₂.regs nRes + 2 := hF₂e
  have hR₂' : VNAt w y₂.mem (y₂.regs nRes) v (y₂.regs nFrontier) := hR₂
  have hR₂lo' : F ≤ y₂.regs nRes := hR₂lo
  have hF₂'' : y₂.regs nFrontier ≤ F + NormRecW.alloc m K := hF₂'
  rw [hF₂e', hR₀] at hR₂' hF₂''
  rw [hR₀] at hF₂e' hR₂lo'
  clear hR₂ hF₂e hR₂lo hF₂'
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 120, 100 ≤ q.val → q ≠ one → q ≠ zero → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅⟩ := bank_ne hq
      wram_simp
  have k₂one : y₂.regs one = 1 := by
    rw [hout₂ one (natBank_ne _ (by decide))]; subst hy₁; wram_simp
  have k₂zero : y₂.regs zero = 0 := by
    rw [hout₂ zero (natBank_ne _ (by decide))]; subst hy₁; wram_simp
  wram_exec [hF₂e', hR₀, k₂ pzv (by decide) (by decide) (by decide), hpzv,
    k₂ pb (by decide) (by decide) (by decide), hpb, k₂ p1 (by decide) (by decide) (by decide), hp1,
    k₂ len (by decide) (by decide) (by decide), hlen,
    k₂ beta (by decide) (by decide) (by decide), hbeta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- the vector `−b`
  wram_call (AxpyW.exec_rename (natBank (k := 96) (n := 120) (by norm_num))
    (natBank_injective _) hw y₃ (F := R₀ + 2) (K := K) (Pu := Pzv) (Pv := Pb) (Pr := P1)
    (u := (0 : Fin m → ℤ)) (v := v) (r := 1)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by rw [em₃]; exact (hzvA.mono_mem hm₂').mono (by omega))
    (by rw [em₃]; exact (hv.mono_mem hm₂').mono (by omega))
    (by rw [em₃]; exact (h1A.mono_mem hm₂').mono (by omega))
    (fun c => by rw [Pi.zero_apply, Int.natAbs_zero]; exact Nat.two_pow_pos K)
    (natAbs_entry_lt hvX hK) hK1' (hfit.of_le (by omega)))
    with y₄ ⟨hres₄, hN₄, hF₄, hF₄', hm₄, -, -, -, -, -, hout₄⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs xFrontier = F' := ⟨_, rfl⟩
  replace hres₄ : y₄.regs xRes = R₀ + 2 := hres₄
  rw [hneg] at hN₄
  replace hN₄ : PVecAt w y₄.mem (R₀ + 2) (-v) F₄ := hF₄e ▸ hN₄
  replace hF₄ : R₀ + 2 + m ≤ F₄ := hF₄e ▸ hF₄
  replace hF₄' : F₄ ≤ R₀ + 2 + AxpyW.alloc m K := hF₄e ▸ hF₄'
  have hm₄' : ∀ a < R₀ + 2, y₄.mem a = y₂.mem a := fun a ha => by rw [hm₄ a ha, em₃]
  have k₄ : ∀ q : Fin 120, 100 ≤ q.val → q ≠ frontier → q ≠ rec0 → y₄.regs q = y₂.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₄ q (natBank_ne _ (by omega))]; subst hy₃
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅⟩ := bank_ne hq
      wram_simp
  have k₄rec0 : y₄.regs rec0 = R₀ := by
    rw [hout₄ rec0 (natBank_ne _ (by decide))]; subst hy₃; wram_simp [hR₀]
  wram_exec [hF₄e, hres₄, k₄ pz (by decide) (by decide) (by decide),
    k₂ pz (by decide) (by decide) (by decide), hpz, k₄ len (by decide) (by decide) (by decide),
    k₂ len (by decide) (by decide) (by decide), hlen, k₄ beta (by decide) (by decide) (by decide),
    k₂ beta (by decide) (by decide) (by decide), hbeta]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hm₅F : ∀ a < F, y₅.mem a = x.mem a := fun a ha => by
    rw [em₅, hm₄' a (by omega), hm₂' a ha]
  -- the record of `−b`
  wram_call (NormRecW.exec_rename (natBank (k := 96) (n := 120) (by norm_num))
    (natBank_injective _) hw y₅ (F := F₄) (K := K) (X := X) (Pv := R₀ + 2) (Pz := Pz) (v := -v)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by rw [em₅]; exact hN₄) ((hzA.mono_mem hm₅F).mono (by omega)) hnX hK
    (hfit.of_le (by omega)))
    with y₆ ⟨hR₆lo, hR₆, hF₆e, hF₆', hm₆, -, -, -, -, hout₆⟩
  obtain ⟨R₁, hR₁⟩ : ∃ p, y₆.regs nRes = p := ⟨_, rfl⟩
  have hF₆e' : y₆.regs nFrontier = y₆.regs nRes + 2 := hF₆e
  have hR₆' : VNAt w y₆.mem (y₆.regs nRes) (-v) (y₆.regs nFrontier) := hR₆
  have hR₆lo' : F₄ ≤ y₆.regs nRes := hR₆lo
  have hF₆'' : y₆.regs nFrontier ≤ F₄ + NormRecW.alloc m K := hF₆'
  rw [hF₆e', hR₁] at hR₆' hF₆''
  rw [hR₁] at hF₆e' hR₆lo'
  clear hR₆ hF₆e hR₆lo hF₆'
  have hm₆' : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a ha, em₅]
  have k₆ : ∀ q : Fin 120, 100 ≤ q.val → q ≠ frontier → q ≠ neg → y₆.regs q = y₄.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₆ q (natBank_ne _ (by omega))]; subst hy₅
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅⟩ := bank_ne hq
      wram_simp
  have k₆neg : y₆.regs neg = R₀ + 2 := by
    rw [hout₆ neg (natBank_ne _ (by decide))]; subst hy₅; wram_simp [hres₄]
  have k₆zero : y₆.regs zero = 0 := by
    rw [k₆ zero (by decide) (by decide) (by decide), k₄ zero (by decide) (by decide) (by decide),
      k₂zero]
  have k₆one : y₆.regs one = 1 := by
    rw [k₆ one (by decide) (by decide) (by decide), k₄ one (by decide) (by decide) (by decide),
      k₂one]
  have k₆rec0 : y₆.regs rec0 = R₀ := by
    rw [k₆ rec0 (by decide) (by decide) (by decide), k₄rec0]
  wram_exec [hF₆e', hR₁, k₆zero, k₆rec0]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have hfa : Fits w (R₁ + 2 + 0 + 1) := hfit.of_le (by omega)
  -- the list `[b]`
  wram_call (AppendW.exec_rename (natBank (k := 16) (n := 120) (by norm_num))
    (natBank_injective _) y₇ (L := R₁ + 2) (N := 0) (V := R₀) (F := R₁ + 2)
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by subst hy₇; wram_simp) (by omega) hfa)
    with y₈ ⟨hres₈, hc₈, hlast₈, hF₈, hm₈, -, -, -, hout₈⟩
  replace hres₈ : y₈.regs aRes = R₁ + 2 := hres₈
  replace hF₈ : y₈.regs aFrontier = R₁ + 2 + 0 + 1 := hF₈
  have hmem₂ : ∀ a < R₀ + 2, y₇.mem a = y₂.mem a := fun a ha => by
    rw [em₇, hm₆' a (by omega), hm₄' a ha]
  have hL₈ : VNListAt w y₈.mem (R₁ + 2) ([] ++ [v]) (R₁ + 2 + ([] : List (Fin m → ℤ)).length + 1) :=
    VNListAt.append (mem := y₇.mem) (L := R₁ + 2) (VNListAt.nil le_rfl)
      ((hR₂'.mono_mem hmem₂).mono (by omega)) (fun i hi => absurd hi (by simp))
      (by simpa using hlast₈) hm₈
  have k₈ : ∀ q : Fin 120, 100 ≤ q.val → q ≠ frontier → q ≠ rec1 → y₈.regs q = y₆.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₈ q (natBank_ne _ (by omega))]; subst hy₇
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅⟩ := bank_ne hq
      wram_simp
  have k₈rec1 : y₈.regs rec1 = R₁ := by
    rw [hout₈ rec1 (natBank_ne _ (by decide))]; subst hy₇; wram_simp
  have k₈one : y₈.regs one = 1 := by
    rw [k₈ one (by decide) (by decide) (by decide), k₆one]
  wram_exec [hF₈, hres₈, k₈one, k₈rec1]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have hfb : Fits w (R₁ + 2 + 0 + 1 + 1 + 1) := hfit.of_le (by omega)
  -- the list `[b, −b]`
  wram_call (AppendW.exec_rename (natBank (k := 16) (n := 120) (by norm_num))
    (natBank_injective _) y₉ (L := R₁ + 2) (N := 1) (V := R₁) (F := R₁ + 2 + 0 + 1)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp) (by omega) hfb)
    with y₁₀ ⟨hres₁₀, hc₁₀, hlast₁₀, hF₁₀, hm₁₀, -, -, -, hout₁₀⟩
  replace hres₁₀ : y₁₀.regs aRes = R₁ + 2 + 0 + 1 := hres₁₀
  replace hF₁₀ : y₁₀.regs aFrontier = R₁ + 2 + 0 + 1 + 1 + 1 := hF₁₀
  have hmem₆ : ∀ a < R₁ + 2, y₉.mem a = y₆.mem a := fun a ha => by
    rw [em₉, hm₈ a ha, em₇]
  have hL₁₀ : VNListAt w y₁₀.mem (R₁ + 2 + 0 + 1) (([] ++ [v]) ++ [-v])
      (R₁ + 2 + 0 + 1 + ([] ++ [v]).length + 1) :=
    VNListAt.append (mem := y₉.mem) (by rw [em₉]; exact hL₈)
      ((hR₆'.mono_mem hmem₆).mono (by omega))
      (fun i hi => by
        simp only [List.nil_append, List.length_singleton] at hi
        rw [hc₁₀ i hi])
      (by simpa using hlast₁₀) hm₁₀
  have k₁₀ : ∀ q : Fin 120, 100 ≤ q.val → q ≠ frontier → q ≠ l1 → y₁₀.regs q = y₈.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₁₀ q (natBank_ne _ (by omega))]; subst hy₉
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅⟩ := bank_ne hq
      wram_simp
  wram_exec [hF₁₀, hres₁₀]
  refine ⟨by unfold time AppendW.time; omega, ?_, by wram_simp; omega, ?_, fun a ha => ?_,
    fun q hq hn => ?_⟩
  · wram_simp
    simpa using hL₁₀
  · wram_simp; rw [hal]; omega
  · wram_simp
    rw [hm₁₀ a (by omega), em₉, hm₈ a (by omega), em₇, hm₆' a (by omega), hm₄' a (by omega),
      hm₂' a ha]
  · have hn' := hn
    simp only [allRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hn'
    wram_simp
    rw [k₁₀ q hq n₃ n₇, k₈ q hq n₃ n₆, k₆ q hq n₃ n₅, k₄ q hq n₃ n₄, k₂ q hq n₁ n₂]

/-- `V1W.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 120 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {F K X Pb Pz Pzv P1 : ℕ} {v : Fin m → ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (hpb : x.regs (g pb) = Pb) (hpz : x.regs (g pz) = Pz) (hpzv : x.regs (g pzv) = Pzv)
    (hp1 : x.regs (g p1) = P1) (hlen : x.regs (g len) = m) (hv : PVecAt w x.mem Pb v F)
    (hzA : IntAt w x.mem Pz 0 F) (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (h1A : IntAt w x.mem P1 1 F) (hvX : v ⬝ᵥ v ≤ (X : ℤ)) (hK : 2 * X < 2 ^ K) (hK1 : 1 ≤ K)
    (hfit : Fits w (F + alloc m K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m K) ∧
      VNListAt w y.mem (y.regs (g pv)) [v, -v] (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc m K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      (∀ q : Fin 120, 100 ≤ q.val → q ∉ allRegs → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpb hpz hpzv hp1 hlen hv hzA hzvA h1A
      hvX hK hK1 hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end V1W

end ShortestVectorLIP.WordRAM.MV13W
