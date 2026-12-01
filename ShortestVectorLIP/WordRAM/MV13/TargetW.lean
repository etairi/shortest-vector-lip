import ShortestVectorLIP.WordRAM.MV13.Basic
import ShortestVectorLIP.WordRAM.MV13.LevelF

/-!
# [MV13] on the word RAM, V: the targets of `VRelevant`

`VRelevant` ([MV13, Algorithm 2]) runs `RankReduce` on the lattice points `B_n c`,
`c ∈ {0,1}ⁿ`; by `MV13W.vRelevantZ_eq` the `idx`-th of them is `∑_{i<n} bitZ idx i • bᵢ`. The
program `TargetW` computes it from the rows of a basis table: the bits of `idx` are read one at a
time (`q % 2`, `q / 2`), and each row with bit `1` is added (`AxpyW` with the multiplier `−1`).
It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

variable {m : ℕ}

/-- The partial sums `∑_{i<j} bitZ idx i • rows i`. -/
def tsum (rows : ℕ → Fin m → ℤ) (idx j : ℕ) : Fin m → ℤ :=
  ∑ i ∈ Finset.range j, bitZ idx i • rows i

/-- The target sum one row longer. -/
theorem tsum_succ (rows : ℕ → Fin m → ℤ) (idx j : ℕ) :
    tsum rows idx (j + 1) = tsum rows idx j + bitZ idx j • rows j := by
  rw [tsum, tsum, Finset.sum_range_succ]

namespace TargetW

/-- Input `u` of `AxpyW` (bank register `AxpyW.pu`). -/
abbrev xPu : Fin 112 := 80
/-- Input `v` of `AxpyW` (bank register `AxpyW.pv`). -/
abbrev xPv : Fin 112 := 81
/-- Input `r` of `AxpyW` (bank register `AxpyW.pr`). -/
abbrev xPr : Fin 112 := 82
/-- Length of `AxpyW` (bank register `AxpyW.len`). -/
abbrev xLen : Fin 112 := 83
/-- Radix of `AxpyW` (bank register `AxpyW.beta`). -/
abbrev xBeta : Fin 112 := 84
/-- Frontier of `AxpyW` (bank register `AxpyW.frontier`). -/
abbrev xFrontier : Fin 112 := 85
/-- Result of `AxpyW` (bank register `AxpyW.res`). -/
abbrev xRes : Fin 112 := 86
/-- Input: the address of row `0` (row `i` at `pb + i m`; preserved). -/
abbrev pb : Fin 112 := 96
/-- Input: the number `n` of rows (preserved). -/
abbrev nr : Fin 112 := 97
/-- Input: the index `idx` (preserved). -/
abbrev idx : Fin 112 := 98
/-- Input: the zero vector (preserved). -/
abbrev pzv : Fin 112 := 99
/-- Input: the integer `−1` (preserved). -/
abbrev pm1 : Fin 112 := 100
/-- Input: the length `m` (preserved). -/
abbrev len : Fin 112 := 101
/-- The radix (preserved). -/
abbrev beta : Fin 112 := 102
/-- The frontier. -/
abbrev frontier : Fin 112 := 103
/-- Output: the vector. -/
abbrev res : Fin 112 := 104
/-- The row index. -/
abbrev i : Fin 112 := 105
/-- The remaining bits `idx / 2 ^ i`. -/
abbrev q : Fin 112 := 106
/-- The current bit. -/
abbrev bit : Fin 112 := 107
/-- The address of the current row. -/
abbrev row : Fin 112 := 108
/-- Constant one. -/
abbrev one : Fin 112 := 109
/-- Constant two. -/
abbrev two : Fin 112 := 110
/-- Scratch. -/
abbrev t : Fin 112 := 111

/-- One row: read a bit, and add the row if it is `1`. -/
def body : Code .standard 112 := ram[
  bit ← q % two; q ← q / two;
  if bit = one then [
    row ← i * len; row ← pb + row;
    xPu ← res; xPv ← row; xPr ← pm1; xLen ← len; xBeta ← beta; xFrontier ← frontier;
    ⟪AxpyW.program.rename (natBank (by norm_num))⟫;
    frontier ← xFrontier; res ← xRes ] else [ t ← t ];
  i ← i + one ]

/-- The loop over the rows. -/
def loop : Code .standard 112 := .loop (.lt i nr) body

/-- **The target** `∑_{i<n} bitZ idx i • bᵢ`. -/
def program : Code .standard 112 := ram[ one ← #1; two ← #2; i ← #0; q ← idx; res ← pzv;
  ⟪loop⟫ ]

/-- The instruction bound of one row. -/
def bodyTime (m K : ℕ) : ℕ := AxpyW.time m K + 20

/-- The instruction bound. -/
def time (n m K : ℕ) : ℕ := n * (bodyTime m K + 2) + 10

/-- The cells allocated. -/
def alloc (n m K : ℕ) : ℕ := n * AxpyW.alloc m K

/-- The invariant after `j` rows. -/
def Inv (w : ℕ) (x : Data 112) (F n I E : ℕ) (rows : ℕ → Fin m → ℤ) (j : ℕ) (y : Data 112) :
    Prop :=
  y.regs pb = x.regs pb ∧ y.regs nr = n ∧ y.regs idx = I ∧ y.regs pzv = x.regs pzv ∧
    y.regs pm1 = x.regs pm1 ∧ y.regs len = m ∧ y.regs beta = x.regs beta ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs q = I / 2 ^ j ∧ F ≤ y.regs frontier ∧
    y.regs frontier ≤ F + j * E ∧ (∀ a < F, y.mem a = x.mem a) ∧
    PVecAt w y.mem (y.regs res) (tsum rows I j) (y.regs frontier)

/-- A register at or above the bank is none of the bank registers set by the body. -/
theorem bank_ne {r : Fin 112} (hr : 96 ≤ r.val) :
    r ≠ xPu ∧ r ≠ xPv ∧ r ≠ xPr ∧ r ≠ xLen ∧ r ≠ xBeta ∧ r ≠ xFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hr; exact absurd hr (by decide))

/-- **One row.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 112) {F n I K P Pm : ℕ}
    {rows : ℕ → Fin m → ℤ} (hbeta : x.regs beta = radix w) (hpb : x.regs pb = P)
    (hpm1 : x.regs pm1 = Pm) (hrows : ∀ l < n, PVecAt w x.mem (P + l * m) (rows l) F)
    (hm1 : IntAt w x.mem Pm (-1) F) (hfI : Fits w I) (hfn : Fits w n)
    (hsK : ∀ j ≤ n, ∀ c, (tsum rows I j c).natAbs < 2 ^ K)
    (hrK : ∀ l < n, ∀ c, (rows l c).natAbs < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + alloc n m K)) (y : Data 112)
    (hy : Inv w x F n I (AxpyW.alloc m K) rows (y.regs i) y) (hlt : y.regs i < n) :
    ∃ y', ExecWithin w body y y' (bodyTime m K) ∧
      Inv w x F n I (AxpyW.alloc m K) rows (y.regs i + 1) y' ∧ y'.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, hF₀, hF₁, hmem, hres⟩ := hy
  obtain ⟨Fy, hFy⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ p, y.regs res = p := ⟨_, rfl⟩
  rw [hFy] at hF₀ hF₁ hres
  rw [hPr] at hres
  have hal : alloc n m K = n * AxpyW.alloc m K := rfl
  have hjE : (j + 1) * AxpyW.alloc m K ≤ n * AxpyW.alloc m K := Nat.mul_le_mul_right _ hlt
  have hsE : (j + 1) * AxpyW.alloc m K = j * AxpyW.alloc m K + AxpyW.alloc m K := by ring
  have hq2 : I / 2 ^ j / 2 = I / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have hqI : I / 2 ^ j ≤ I := Nat.div_le_self _ _
  have hfq : Fits w (I / 2 ^ j % 2) := hfI.of_le (by
    have := Nat.mod_le (I / 2 ^ j) 2; omega)
  have hfq2 : Fits w (I / 2 ^ j / 2) := hfI.of_le (by
    have := Nat.div_le_self (I / 2 ^ j) 2; omega)
  have hfj : Fits w (j + 1) := hfn.of_le (by omega)
  have hmF : ∀ a < F, y.mem a = x.mem a := hmem
  have hbit : bitZ I j = ((I / 2 ^ j % 2 : ℕ) : ℤ) := rfl
  by_cases hb : I / 2 ^ j % 2 = 1
  · -- add the row
    have hrow := hrows j hlt
    have hfr : Fits w (P + j * m) := hfit.of_le (by have := hrow.1; omega)
    have hfjm : Fits w (j * m) := hfr.of_le (by omega)
    unfold body
    wram_exec [e₁₀, e₉, hb, e₈, hj, e₆, hpb, e₁, hPr, e₅, hpm1, e₇, hbeta, hFy]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (AxpyW.exec_rename (natBank (k := 96) (n := 112) (by norm_num))
      (natBank_injective _) hw y₁ (Pu := Pr) (Pv := P + j * m) (Pr := Pm) (F := Fy) (K := K)
      (u := tsum rows I j) (v := rows j) (r := -1)
      (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp [e₆])
      (by rw [em₁]; exact hres)
      ((hrow.mono_mem fun a ha => by rw [em₁, hmF a ha]).mono hF₀)
      ((hm1.mono_mem fun a ha => by rw [em₁, hmF a ha]).mono hF₀)
      (hsK j hlt.le) (hrK j hlt) (by
        show (1 : ℕ) < 2 ^ K
        exact Nat.one_lt_two_pow (by omega))
      (hfit.of_le (by omega)))
      with y₂ ⟨hres₂, hT₂, hF₂, hF₂', hm₂, -, -, -, -, -, hout₂⟩
    obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs xFrontier = F' := ⟨_, rfl⟩
    replace hres₂ : y₂.regs xRes = Fy := hres₂
    replace hT₂ : PVecAt w y₂.mem Fy (fun c => tsum rows I j c - -1 * rows j c) F₂ :=
      hF₂e ▸ hT₂
    replace hF₂ : Fy + m ≤ F₂ := hF₂e ▸ hF₂
    replace hF₂' : F₂ ≤ Fy + AxpyW.alloc m K := hF₂e ▸ hF₂'
    have g₂ : ∀ r : Fin 112, 96 ≤ r.val → y₂.regs r = y₁.regs r := fun r hr =>
      hout₂ r (natBank_ne _ hr)
    have k₂ : ∀ r : Fin 112, 96 ≤ r.val → r ≠ bit → r ≠ q → r ≠ row → y₂.regs r = y.regs r := by
      intro r hr h₁ h₂ h₃
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := bank_ne hr
      rw [g₂ r hr]; subst hy₁; wram_simp
    have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
    have k₂i : y₂.regs i = j := by
      rw [k₂ i (by decide) (by decide) (by decide) (by decide), hj]
    have k₂one : y₂.regs one = 1 := by
      rw [k₂ one (by decide) (by decide) (by decide) (by decide), e₈]
    have k₂q : y₂.regs q = I / 2 ^ j / 2 := by
      rw [g₂ q (by decide)]; subst hy₁; wram_simp
    wram_exec [hF₂e, hres₂, k₂i, k₂one]
    refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp⟩
    · wram_simp; rw [k₂ pb (by decide) (by decide) (by decide) (by decide), e₁]
    · wram_simp; rw [k₂ nr (by decide) (by decide) (by decide) (by decide), e₂]
    · wram_simp; rw [k₂ idx (by decide) (by decide) (by decide) (by decide), e₃]
    · wram_simp; rw [k₂ pzv (by decide) (by decide) (by decide) (by decide), e₄]
    · wram_simp; rw [k₂ pm1 (by decide) (by decide) (by decide) (by decide), e₅]
    · wram_simp; rw [k₂ len (by decide) (by decide) (by decide) (by decide), e₆]
    · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide) (by decide), e₇]
    · wram_simp; exact k₂one
    · wram_simp; rw [k₂ two (by decide) (by decide) (by decide) (by decide), e₉]
    · wram_simp; rw [k₂q, hq2]
    · wram_simp; omega
    · wram_simp; omega
    · intro a ha; wram_simp; rw [hm₂' a (by omega), hmem a ha]
    · wram_simp
      rw [tsum_succ, hbit, hb]
      have e : (fun c => tsum rows I j c - -1 * rows j c) =
          tsum rows I j + ((1 : ℕ) : ℤ) • rows j := by
        funext c; simp [Pi.add_apply]
      rw [← e]
      exact hT₂
  · -- skip the row
    have hb0 : I / 2 ^ j % 2 = 0 := by have := Nat.mod_two_eq_zero_or_one (I / 2 ^ j); omega
    have hne : I / 2 ^ j % 2 ≠ 1 := hb
    unfold body
    wram_exec [e₁₀, e₉, hb0, e₈, hj]
    refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp⟩
    · wram_simp [e₁]
    · wram_simp [e₂]
    · wram_simp [e₃]
    · wram_simp [e₄]
    · wram_simp [e₅]
    · wram_simp [e₆]
    · wram_simp [e₇]
    · wram_simp [e₈]
    · wram_simp [e₉]
    · wram_simp [e₁₀]; rw [hq2]
    · wram_simp [hFy]; omega
    · wram_simp [hFy]; omega
    · intro a ha; wram_simp; exact hmem a ha
    · wram_simp [hFy, hPr]
      rw [tsum_succ, hbit, hb0]
      simpa using hres

/-- **The target on the word RAM.** For `n` rows `rows l` at `P + l m` (`PVecAt`), the zero vector
at `pzv`, the integer `−1` at `pm1`, below the frontier `F`, an index `I` fitting a word, and all
entries of the rows and of the partial sums below `2 ^ K`, the program leaves in `res` the vector
`tsum rows I n = ∑_{l<n} bitZ I l • rows l`, within `time n m K` instructions and `alloc n m K`
cells. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 112) {F n I K P Pzv Pm : ℕ}
    {rows : ℕ → Fin m → ℤ} (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F)
    (hpb : x.regs pb = P) (hnr : x.regs nr = n) (hidx : x.regs idx = I)
    (hpzv : x.regs pzv = Pzv) (hpm1 : x.regs pm1 = Pm) (hlen : x.regs len = m)
    (hrows : ∀ l < n, PVecAt w x.mem (P + l * m) (rows l) F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (hm1 : IntAt w x.mem Pm (-1) F)
    (hfI : Fits w I) (hfn : Fits w n)
    (hsK : ∀ j ≤ n, ∀ c, (tsum rows I j c).natAbs < 2 ^ K)
    (hrK : ∀ l < n, ∀ c, (rows l c).natAbs < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + alloc n m K)) :
    ∃ y, ExecWithin w program x y (time n m K) ∧
      PVecAt w y.mem (y.regs res) (tsum rows I n) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc n m K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pb = P ∧ y.regs nr = n ∧
      y.regs idx = I ∧ y.regs pzv = Pzv ∧ y.regs pm1 = Pm ∧ y.regs len = m := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  wram_exec [hidx, hpzv]
  refine WP.name fun x₁ hx₁ => ?_
  have hi₀ : x₁.regs i = 0 := by subst hx₁; wram_simp
  have hI : Inv w x F n I (AxpyW.alloc m K) rows (x₁.regs i) x₁ := by
    rw [hi₀]
    subst hx₁
    refine ⟨by wram_simp, by wram_simp [hnr], by wram_simp [hidx], by wram_simp, by wram_simp,
      by wram_simp [hlen], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hidx]; simp, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega,
      fun a _ => by wram_simp, ?_⟩
    wram_simp [hf, hpzv]
    have e : tsum rows I 0 = 0 := by simp [tsum]
    rw [e]
    exact hzv
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := i) (limit := nr) (N := n)
    (T := bodyTime m K) (body := body) (Inv w x F n I (AxpyW.alloc m K) rows)
    (fun y hy => hy.2.1)
    (fun y hy hlt => body_step hw x hbeta hpb hpm1 hrows hm1 hfI hfn hsK hrK hK hfit y hy hlt)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, -, -, -, hF₀, hF₁, hmem, hres⟩ := hyI
  exact ⟨by unfold time; omega, hres, hF₀, by unfold alloc; exact hF₁, hmem, by rw [e₇, hbeta],
    by rw [e₁, hpb], e₂, e₃, by rw [e₄, hpzv], by rw [e₅, hpm1], e₆⟩

/-- `TargetW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 112 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {F n I K P Pzv Pm : ℕ} {rows : ℕ → Fin m → ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (hpb : x.regs (g pb) = P) (hnr : x.regs (g nr) = n) (hidx : x.regs (g idx) = I)
    (hpzv : x.regs (g pzv) = Pzv) (hpm1 : x.regs (g pm1) = Pm) (hlen : x.regs (g len) = m)
    (hrows : ∀ l < n, PVecAt w x.mem (P + l * m) (rows l) F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (hm1 : IntAt w x.mem Pm (-1) F)
    (hfI : Fits w I) (hfn : Fits w n)
    (hsK : ∀ j ≤ n, ∀ c, (tsum rows I j c).natAbs < 2 ^ K)
    (hrK : ∀ l < n, ∀ c, (rows l c).natAbs < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + alloc n m K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n m K) ∧
      PVecAt w y.mem (y.regs (g res)) (tsum rows I n) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc n m K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g pb) = P ∧
      y.regs (g nr) = n ∧ y.regs (g idx) = I ∧ y.regs (g pzv) = Pzv ∧ y.regs (g pm1) = Pm ∧
      y.regs (g len) = m ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpb hnr hidx hpzv hpm1 hlen hrows
      hzv hm1 hfI hfn hsK hrK hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end TargetW

end ShortestVectorLIP.WordRAM.MV13W
