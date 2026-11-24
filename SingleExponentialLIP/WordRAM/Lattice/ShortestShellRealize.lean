import SingleExponentialLIP.WordRAM.Lattice.ShortestShellSqrt
import SingleExponentialLIP.WordRAM.OracleContracts

/-!
# The integer Gram realization on the word RAM

`GramRealizeW` computes `Algorithm.gramRealize Q` for a positive definite rational matrix `Q`
(stored as a `MatAt`): the integer matrix `M` (as an `IntMatTableAt` and as a rational `MatAt`) and
the scale `s` (as a `RatAt`), exactly as at Level F. The program runs `LDLW` (the `LDLᵀ`
decomposition `ldl Q`), `SqrtsW` (the lists `sqrtList (D i)`), `ColsW` (the columns), `DenProdW` and
`IntOfNat` (the scale `ldlDen U D`), and `FillW` (the entries `s · e · U i j` of `intBasis U D`).

Its instruction bound `GramRealizeW.time r H` and allocation `GramRealizeW.alloc r H` are explicit
compositions of the routines' polynomial bounds, at the size `r` and the height bound `H` of the
entries of `Q`, through the height lemmas of `SingleExponentialLIP.Cost.LDLHeights` and
`SingleExponentialLIP.Cost.Heights` (`ldlHtBound`, `ht_sqrtList_le`, `ht_gramRealize_s_le`,
`gramRealize_N_le_mul`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The entries of the realization -/

namespace FillW

open RatVec GramRealizeW Algorithm

/-- The first operand of `RatMul` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 97 := 57
/-- The second operand of `RatMul` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 97 := 58
/-- The radix of `RatMul` (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 97 := 59
/-- The half width of `RatMul` (bank register `RatArith.half`). -/
abbrev rHalf : Fin 97 := 60
/-- The frontier of `RatMul` (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 97 := 61
/-- The result of `RatMul` (bank register `RatArith.res`). -/
abbrev rRes : Fin 97 := 62
/-- The address of the matrix `U` (preserved). -/
abbrev pu : Fin 97 := 77
/-- The address of the entry pointers `E` (preserved). -/
abbrev pe : Fin 97 := 78
/-- The address of the list indices `I` (preserved). -/
abbrev pi : Fin 97 := 79
/-- The address of the rational `s` (preserved). -/
abbrev ps : Fin 97 := 80
/-- The radix (preserved). -/
abbrev beta : Fin 97 := 81
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 97 := 82
/-- The frontier. -/
abbrev frontier : Fin 97 := 83
/-- The result: the address of the integer table, the initial frontier `f`. -/
abbrev resM : Fin 97 := 84
/-- The result: the address `f + 2 + r N` of the rational table. -/
abbrev resQ : Fin 97 := 85
/-- Constant one. -/
abbrev one : Fin 97 := 86
/-- Constant two. -/
abbrev two : Fin 97 := 87
/-- The size `r` of `U`. -/
abbrev dim : Fin 97 := 88
/-- The number `N` of columns (preserved). -/
abbrev nn : Fin 97 := 89
/-- The number `r N` of entries. -/
abbrev cnt : Fin 97 := 90
/-- The index `e = j N + n` of the entry `(j, n)`. -/
abbrev idx : Fin 97 := 91
/-- The row `j = e / N`. -/
abbrev jj : Fin 97 := 92
/-- The column `n = e % N`. -/
abbrev ncol : Fin 97 := 93
/-- The address of the product `E n · U (I n) j`. -/
abbrev p₁ : Fin 97 := 94
/-- Scratch. -/
abbrev t : Fin 97 := 95
/-- Scratch. -/
abbrev s : Fin 97 := 96

/-- The headers of the two tables at the frontier `f` and at `f + 2 + r N`, and the frontier
after them. -/
def header : Code .standard 97 := ram[
  one ← #1; two ← #2; dim ← *pu; cnt ← dim * nn;
  resM ← frontier; *resM ← dim; t ← resM + one; *t ← nn;
  t ← resM + two; resQ ← t + cnt; *resQ ← dim; t ← resQ + one; *t ← nn;
  t ← resQ + two; frontier ← t + cnt; idx ← #0 ]

/-- The entry `e = j N + n`: the product `E n · U (I n) j` and the product of `s` with it
(`RatMul`), whose address goes into the cell `e` of the rational table and whose numerator's
address into the cell `e` of the integer table. -/
def body : Code .standard 97 := ram[
  jj ← idx / nn; ncol ← idx % nn;
  t ← pe + ncol; t ← *t; rPa ← t;
  s ← pi + ncol; s ← *s; s ← s * dim; s ← s + jj; s ← s + pu; s ← s + two; s ← *s; rPb ← s;
  rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  p₁ ← rRes; frontier ← rFrontier;
  rPa ← ps; rPb ← p₁; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  t ← rRes; frontier ← rFrontier;
  s ← resQ + two; s ← s + idx; *s ← t; t ← *t; s ← resM + two; s ← s + idx; *s ← t;
  idx ← idx + one ]

/-- **The entries of the realization**: the headers, then `body` for the entries
`e = 0, …, r N - 1` in row-major order. -/
def program : Code .standard 97 := ram[ ⟪header⟫; while idx < cnt do [ ⟪body⟫ ] ]

/-- The instruction bound of an entry, for `ratBits` at most `b` for `E` and `U` and at most `c`
for `s`. -/
def bodyTime (b c : ℕ) : ℕ := RatMul.time (2 * b) (2 * b) + RatMul.time (c + 2 * b) (c + 2 * b) + 40

/-- The cells allocated by an entry. -/
def bodyAlloc (b c : ℕ) : ℕ := RatMul.alloc (2 * b) (2 * b) + RatMul.alloc (c + 2 * b) (c + 2 * b)

/-- The instruction bound. -/
def time (r N b c : ℕ) : ℕ := r * N * (bodyTime b c + 2) + 25

/-- The cells allocated at the frontier: the two tables and the products. -/
def alloc (r N b c : ℕ) : ℕ := 2 * (r * N) + 4 + r * N * bodyAlloc b c

/-- The value of the entry `(j, n)`: `s · (E n · U (I n) j)`. -/
def val {r : ℕ} (U : Matrix (Fin r) (Fin r) ℚ) (Ev : ℕ → ℚ) (Iv : ℕ → ℕ) (sv : ℚ) (j n : ℕ) :
    ℚ :=
  sv * (Ev n * natMat U (Iv n) j)

/-- The invariant of the loop after `e` entries. -/
def Inv (w : ℕ) (x : Data 97) {r : ℕ} (U : Matrix (Fin r) (Fin r) ℚ) (Ev : ℕ → ℚ)
    (Iv : ℕ → ℕ) (sv : ℚ) (f N A e : ℕ) (y : Data 97) : Prop :=
  y.regs pu = x.regs pu ∧ y.regs pe = x.regs pe ∧ y.regs pi = x.regs pi ∧
    y.regs ps = x.regs ps ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧
    y.regs resM = f ∧ y.regs resQ = f + 2 + r * N ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs dim = r ∧ y.regs nn = N ∧ y.regs cnt = r * N ∧
    f + 4 + 2 * (r * N) ≤ y.regs frontier ∧ y.regs frontier ≤ f + 4 + 2 * (r * N) + e * A ∧
    y.mem f = r ∧ y.mem (f + 1) = N ∧ y.mem (f + 2 + r * N) = r ∧
    y.mem (f + 2 + r * N + 1) = N ∧
    (∀ e' < e, RatAbove w y.mem (y.mem (f + 2 + r * N + 2 + e'))
        (val U Ev Iv sv (e' / N) (e' % N)) (f + 4 + 2 * (r * N)) (y.regs frontier) ∧
      y.mem (f + 2 + e') = y.mem (y.mem (f + 2 + r * N + 2 + e'))) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 1000000 in
/-- One round of the loop: one entry `sv * (Ev n * U (Iv n) j)` of the realization. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 97) {r N f b c : ℕ}
    {U : Matrix (Fin r) (Fin r) ℚ} {Ev : ℕ → ℚ} {Iv : ℕ → ℕ} {sv : ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hpu : MatAt w x.mem (x.regs pu) U f)
    (hpe : ∀ n < N, RatAt w x.mem (x.mem (x.regs pe + n)) (Ev n) f) (hpef : x.regs pe + N ≤ f)
    (hpi : ∀ n < N, x.mem (x.regs pi + n) = Iv n ∧ Iv n < r) (hpif : x.regs pi + N ≤ f)
    (hps : RatAt w x.mem (x.regs ps) sv f)
    (hEb : ∀ n < N, ratBits (Ev n) ≤ b) (hUb : ∀ i j, ratBits (U i j) ≤ b) (hsb : ratBits sv ≤ c)
    (hfit : Fits w (f + alloc r N b c)) (y : Data 97)
    (hy : Inv w x U Ev Iv sv f N (bodyAlloc b c) (y.regs idx) y) (hlt : y.regs idx < r * N) :
    ∃ z, ExecWithin w body y z (bodyTime b c) ∧
      Inv w x U Ev Iv sv f N (bodyAlloc b c) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pu, g_pe, g_pi, g_ps, g_beta, g_half, g_M, g_Q, g_one, g_two, g_dim, g_nn, g_cnt,
    hF0, hF, hm0, hm1, hm2, hm3, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨PU, hPU⟩ : ∃ p, x.regs pu = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pi = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  rw [hPU] at hpu g_pu
  rw [hPE] at hpe hpef g_pe
  rw [hPI] at hpi hpif g_pi
  rw [hPS] at hps g_ps
  have hNpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
  obtain ⟨j, hj⟩ : ∃ j, e / N = j := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, e % N = n := ⟨_, rfl⟩
  have hjr : j < r := hj ▸ Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
  have hnN : n < N := hn ▸ Nat.mod_lt _ hNpos
  obtain ⟨hIn, hIr⟩ := hpi n hnN
  have hal : alloc r N b c = 2 * (r * N) + 4 + r * N * bodyAlloc b c := rfl
  have hba : bodyAlloc b c =
      RatMul.alloc (2 * b) (2 * b) + RatMul.alloc (c + 2 * b) (c + 2 * b) := rfl
  have heA : (e + 1) * bodyAlloc b c ≤ r * N * bodyAlloc b c := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * bodyAlloc b c = e * bodyAlloc b c + bodyAlloc b c := Nat.succ_mul _ _
  have hpk : PU + 1 + r * r < f := hpu.1
  have hidx : Iv n * r + j < r * r := SchurW.rowMajor_lt hIr hjr
  have hfits : ∀ v, v ≤ f + alloc r N b c → Fits w v := fun v hv => hfit.of_le hv
  -- the operands, in the current memory
  have hU : MatAt w y.mem PU U F := matAt_mono (hpu.mono_mem hmem) (by omega)
  have hRe : RatAt w y.mem (y.mem (PE + n)) (Ev n) F := by
    rw [hmem (PE + n) (by omega)]
    exact ((hpe n hnN).mono_mem hmem).mono (by omega)
  have hRu : RatAt w y.mem (y.mem (PU + 2 + (Iv n * r + j))) (natMat U (Iv n) j) F := by
    have h := hU.2.2.2 ⟨Iv n, hIr⟩ ⟨j, hjr⟩
    rwa [show natMat U (Iv n) j = U ⟨Iv n, hIr⟩ ⟨j, hjr⟩ from natMat_fin U ⟨Iv n, hIr⟩ ⟨j, hjr⟩]
  have hRs : RatAt w y.mem PS sv F := (hps.mono_mem hmem).mono (by omega)
  have hIy : y.mem (PI + n) = Iv n := by rw [hmem _ (by omega), hIn]
  -- the sizes
  have hbe := hEb n hnN
  have hbu : ratBits (natMat U (Iv n) j) ≤ b := by
    rw [natMat_fin U ⟨Iv n, hIr⟩ ⟨j, hjr⟩]; exact hUb _ _
  have hde : ratDigits w (Ev n) ≤ b := (ratDigits_le_ratBits hw _).trans hbe
  have hdu : ratDigits w (natMat U (Iv n) j) ≤ b := (ratDigits_le_ratBits hw _).trans hbu
  have hds : ratDigits w sv ≤ c := (ratDigits_le_ratBits hw _).trans hsb
  obtain ⟨hpb, hpd⟩ := sizes_rat_mul hw (Ev n) (natMat U (Iv n) j)
  have htm₁ := ratMul_time_mono
    (show ratBits (Ev n) + ratBits (natMat U (Iv n) j) ≤ 2 * b by omega)
    (show ratDigits w (Ev n) + ratDigits w (natMat U (Iv n) j) ≤ 2 * b by omega)
  have ham₁ := ratMul_alloc_mono
    (show ratBits (Ev n) + ratBits (natMat U (Iv n) j) ≤ 2 * b by omega)
    (show ratDigits w (Ev n) + ratDigits w (natMat U (Iv n) j) ≤ 2 * b by omega)
  have htm₂ := ratMul_time_mono
    (show ratBits sv + ratBits (Ev n * natMat U (Iv n) j) ≤ c + 2 * b by omega)
    (show ratDigits w sv + ratDigits w (Ev n * natMat U (Iv n) j) ≤ c + 2 * b by omega)
  have ham₂ := ratMul_alloc_mono
    (show ratBits sv + ratBits (Ev n * natMat U (Iv n) j) ≤ c + 2 * b by omega)
    (show ratDigits w sv + ratDigits w (Ev n * natMat U (Iv n) j) ≤ c + 2 * b by omega)
  -- the fitting conditions
  have hfj : Fits w (e / N) := hfits _ (by have := Nat.div_le_self e N; omega)
  have hfn : Fits w (e % N) := hfits _ (by have := Nat.mod_le e N; omega)
  have h₁ : Fits w (PE + n) := hfits _ (by omega)
  have h₂ : Fits w (PI + n) := hfits _ (by omega)
  have h₃ : Fits w (Iv n * r) := hfits _ (by omega)
  have h₄ : Fits w (Iv n * r + j) := hfits _ (by omega)
  have h₅ : Fits w (Iv n * r + j + PU) := hfits _ (by omega)
  have h₆ : Fits w (Iv n * r + j + PU + 2) := hfits _ (by omega)
  have haddr : Iv n * r + j + PU + 2 = PU + 2 + (Iv n * r + j) := by ring
  rw [← haddr] at hRu
  unfold body
  wram_exec [he, g_nn, hj, hn, g_pe, g_pi, hIy, g_dim, g_pu, g_two, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the product `E n · U (I n) j` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = y.mem (PE + n) := by subst hx₁; wram_simp
  have e₂ : x₁.regs rPb = y.mem (Iv n * r + j + PU + 2) := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₅ : x₁.regs rFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 97, 77 ≤ q.val → q ≠ t → q ≠ s → q ≠ jj → q ≠ ncol →
      x₁.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    have n₁ : q ≠ rPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (RatMul.exec hw (x₁.comap (natBank (k := 77) (n := 97) (by norm_num)))
    (q₁ := Ev n) (q₂ := natMat U (Iv n) j) (f := F) e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs rPa) _ F; rw [e₁, em₁]; exact hRe)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ F; rw [e₂, em₁]; exact hRu)
    (hfits _ (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (Ev n * natMat U (Iv n) j) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatMul.alloc (ratBits (Ev n) + ratBits (natMat U (Iv n) j))
      (ratDigits w (Ev n) + ratDigits w (natMat U (Iv n) j)) := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₁ : ∀ q : Fin 97, 77 ≤ q.val → q ≠ t → q ≠ s → q ≠ jj → q ≠ ncol →
      y₁.regs q = y.regs q :=
    fun q hq h₁ h₂ h₃ h₄ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁ h₂ h₃ h₄]
  have y₁ps : y₁.regs ps = PS := by
    rw [k₁ ps (by decide) (by decide) (by decide) (by decide) (by decide), g_ps]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta, hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by decide) (by decide) (by decide) (by decide) (by decide), g_half, hhalf]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hres₁', hF₁, y₁ps, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the product `s · (E n · U (I n) j)` at `F₁`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have f₁ : x₂.regs rPa = PS := by subst hx₂; wram_simp
  have f₂ : x₂.regs rPb = F := by subst hx₂; wram_simp
  have f₃ : x₂.regs rBeta = radix w := by subst hx₂; wram_simp
  have f₄ : x₂.regs rHalf = w / 2 := by subst hx₂; wram_simp
  have f₅ : x₂.regs rFrontier = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 97, 77 ≤ q.val → q ≠ p₁ → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ rPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rFrontier := fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hRs₂ : RatAt w x₂.mem PS sv F₁ := by
    rw [em₂]; exact (hRs.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hRp₂ : RatAt w x₂.mem F (Ev n * natMat U (Iv n) j) F₁ := by rw [em₂]; exact hR₁'
  wram_call (RatMul.exec hw (x₂.comap (natBank (k := 77) (n := 97) (by norm_num)))
    (q₁ := sv) (q₂ := Ev n * natMat U (Iv n) j) (f := F₁) f₃ f₄ f₅
    (by show RatAt w x₂.mem (x₂.regs rPa) _ F₁; rw [f₁]; exact hRs₂)
    (by show RatAt w x₂.mem (x₂.regs rPb) _ F₁; rw [f₂]; exact hRp₂)
    (hfits _ (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs rRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem F₁ (sv * (Ev n * natMat U (Iv n) j)) F₂ := hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F₁ + RatMul.alloc (ratBits sv + ratBits (Ev n * natMat U (Iv n) j))
      (ratDigits w sv + ratDigits w (Ev n * natMat U (Iv n) j)) := hF₂ ▸ hhi₂
  have hF₁F₂ : F₁ + 1 < F₂ := hR₂'.1
  have k₂ : ∀ q : Fin 97, 77 ≤ q.val → q ≠ t → q ≠ s → q ≠ jj → q ≠ ncol → q ≠ p₁ →
      q ≠ frontier → y₂.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [hout₂ q (natBank_ne _ hq), g₂ q hq h₅ h₆, k₁ q hq h₁ h₂ h₃ h₄]
  have y₂Q : y₂.regs resQ = f + 2 + r * N := by
    rw [k₂ resQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_Q]
  have y₂M : y₂.regs resM = f := by
    rw [k₂ resM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_M]
  have y₂two : y₂.regs two = 2 := by
    rw [k₂ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_two]
  have y₂idx : y₂.regs idx = e := by
    rw [k₂ idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), he]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_one]
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  have hnum₂ : y₂.mem F₁ + 0 = y₂.mem F₁ := rfl
  have hfq : Fits w (f + 2 + r * N + 2) := hfits _ (by omega)
  have hfq' : Fits w (f + 2 + r * N + 2 + e) := hfits _ (by omega)
  have hfm : Fits w (f + 2) := hfits _ (by omega)
  have hfm' : Fits w (f + 2 + e) := hfits _ (by omega)
  have hfe : Fits w (e + 1) := hfits _ (by omega)
  have hFne : F₁ ≠ f + 2 + r * N + 2 + e := by omega
  wram_exec [hres₂', hF₂, y₂Q, y₂two, y₂idx, y₂M, y₂one]
  -- the new entry
  have hRab : RatAbove w y₂.mem F₁ (val U Ev Iv sv (e / N) (e % N)) (f + 4 + 2 * (r * N)) F₂ := by
    rw [hj, hn]
    exact ⟨by omega, by omega, by omega, hR₂'⟩
  have hL₁ : f + 2 + r * N + 2 + e < f + 4 + 2 * (r * N) := by omega
  have hL₂ : f + 2 + e < f + 4 + 2 * (r * N) := by omega
  have hnum : y₂.mem F₁ = y₂.mem F₁ := rfl
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_pu, hPU]
  · wram_simp; rw [k₂ pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_pe, hPE]
  · wram_simp; rw [k₂ pi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_pi, hPI]
  · wram_simp; rw [k₂ ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_ps, hPS]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_half]
  · wram_simp; exact y₂M
  · wram_simp; exact y₂Q
  · wram_simp; exact y₂one
  · wram_simp; exact y₂two
  · wram_simp; rw [k₂ dim (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_dim]
  · wram_simp; rw [k₂ nn (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_nn]
  · wram_simp; rw [k₂ cnt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_cnt]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₂ f (by omega), hm0]
  · wram_simp; rw [hm₂ (f + 1) (by omega), hm1]
  · wram_simp; rw [hm₂ _ (by omega), hm2]
  · wram_simp; rw [hm₂ _ (by omega), hm3]
  · by_cases hee : e' = e
    · subst hee
      constructor
      · wram_simp
        exact (hRab.update_of_lt hL₁).update_of_lt hL₂
      · wram_simp
    · have he'' : e' < e := by omega
      obtain ⟨hR, hc⟩ := hent e' he''
      have hpL := hR.1
      have hpF := hR.2.2.2.1
      have r₀ : y₂.mem (f + 2 + r * N + 2 + e') = y.mem (f + 2 + r * N + 2 + e') :=
        hm₂ _ (by omega)
      have r₁ : y₂.mem (f + 2 + e') = y.mem (f + 2 + e') := hm₂ _ (by omega)
      have r₂ : y₂.mem (y.mem (f + 2 + r * N + 2 + e')) =
          y.mem (y.mem (f + 2 + r * N + 2 + e')) := hm₂ _ (by omega)
      constructor
      · wram_simp
        rw [r₀]
        exact ((((hR.mono_mem fun a ha => hm₂ a ha).mono (by omega)).update_of_lt
          hL₁).update_of_lt hL₂)
      · wram_simp
        rw [r₀, r₁, r₂, hc]
  · wram_simp
    rw [hm₂ a (by omega), hmem a ha]

/-- **The entries of the realization.** For `w ≥ 2`, a matrix `U` of size `r` at `pu` (`MatAt`),
`N` entry pointers `E n` at `pe` (rationals `Ev n`), `N` list indices `Iv n < r` at `pi` and a
rational `sv` at `ps`, all below the frontier `f`, `ratBits` at most `b` for `E` and `U` and at
most `c` for `sv`, the radix in `beta`, the half width in `half`, and the largest address
`f + alloc r N b c` fitting a word, the program writes the integer table of the numerators of
`val j n = sv · (E n · U (I n) j)` at `f` (`resM`; header `r, N`, the cell `f + 2 + (j N + n)`
pointing to the numerator) and the rational table of the values at `f + 2 + r N` (`resQ`,
`MatAt`), all values above `f + 4 + 2 r N`, within `time r N b c` instructions. Memory below `f`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 97) {r N f b c : ℕ}
    {U : Matrix (Fin r) (Fin r) ℚ} {Ev : ℕ → ℚ} {Iv : ℕ → ℕ} {sv : ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnn : x.regs nn = N) (hpu : MatAt w x.mem (x.regs pu) U f)
    (hpe : ∀ n < N, RatAt w x.mem (x.mem (x.regs pe + n)) (Ev n) f) (hpef : x.regs pe + N ≤ f)
    (hpi : ∀ n < N, x.mem (x.regs pi + n) = Iv n ∧ Iv n < r) (hpif : x.regs pi + N ≤ f)
    (hps : RatAt w x.mem (x.regs ps) sv f)
    (hEb : ∀ n < N, ratBits (Ev n) ≤ b) (hUb : ∀ i j, ratBits (U i j) ≤ b) (hsb : ratBits sv ≤ c)
    (hfit : Fits w (f + alloc r N b c)) :
    ∃ y, ExecWithin w program x y (time r N b c) ∧ y.regs resM = f ∧
      y.regs resQ = f + 2 + r * N ∧
      MatAt w y.mem (f + 2 + r * N)
        (Matrix.of fun (j : Fin r) (n : Fin N) => val U Ev Iv sv j n) (y.regs frontier) ∧
      y.mem f = r ∧ y.mem (f + 1) = N ∧
      (∀ (j : Fin r) (n : Fin N), IntAt w y.mem (y.mem (f + 2 + (j * N + n)))
        (val U Ev Iv sv j n).num (y.regs frontier)) ∧
      f + 4 + 2 * (r * N) ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc r N b c ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pu = x.regs pu ∧ y.regs pe = x.regs pe ∧ y.regs pi = x.regs pi ∧
      y.regs ps = x.regs ps := by
  obtain ⟨PU, hPU⟩ : ∃ p, x.regs pu = p := ⟨_, rfl⟩
  have hpu' := hpu
  rw [hPU] at hpu'
  obtain ⟨hpk, hk, -⟩ := hpu'
  have hal : alloc r N b c = 2 * (r * N) + 4 + r * N * bodyAlloc b c := rfl
  have hfits : ∀ v, v ≤ f + alloc r N b c → Fits w v := fun v hv => hfit.of_le hv
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := hfits 0 (by omega)
  have hrN : Fits w (r * N) := hfits _ (by omega)
  have hf1 : Fits w (f + 1) := hfits _ (by omega)
  have hf2 : Fits w (f + 2) := hfits _ (by omega)
  have hfQ : Fits w (f + 2 + r * N) := hfits _ (by omega)
  have hfQ1 : Fits w (f + 2 + r * N + 1) := hfits _ (by omega)
  have hfQ2 : Fits w (f + 2 + r * N + 2) := hfits _ (by omega)
  have hfQ3 : Fits w (f + 2 + r * N + 2 + r * N) := hfits _ (by omega)
  unfold program header
  wram_exec [hPU, hk, hnn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x U Ev Iv sv f N (bodyAlloc b c) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp [hPU], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hnn],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, fun e' he' => absurd he' (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt) (N := r * N)
    (body := body) (Inv w x U Ev Iv sv f N (bodyAlloc b c))
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hbeta hhalf hpu hpe hpef hpi hpif hps hEb hUb hsb hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pu, g_pe, g_pi, g_ps, g_beta, g_half, g_M, g_Q, -, -, -, -, -, hF0, hF, hm0, hm1, hm2,
    hm3, hent, hmem⟩ := hPy
  have hT : r * N * (bodyTime b c + 2) + 2 + 16 ≤ time r N b c := by unfold time; omega
  refine WP.of_execWithin hrun ⟨by omega, g_M, g_Q, ⟨by omega, hm2, hm3, fun j n => ?_⟩, hm0, hm1,
    fun j n => ?_, hF0, by omega, hmem, by rw [g_beta, hbeta], by rw [g_half, hhalf], g_pu, g_pe,
    g_pi, g_ps⟩
  · have hjn' : (j : ℕ) * N + n < r * N := by
      have := Nat.mul_le_mul_right N (show (j : ℕ) + 1 ≤ r from j.2)
      rw [Nat.succ_mul] at this; omega
    obtain ⟨hd, hm⟩ := GramTableW.rowMajor_div_mod (i := (j : ℕ)) n.2
    have h := (hent _ hjn').1.2.2.2
    rw [hd, hm] at h
    rw [Matrix.of_apply, show f + 2 + r * N + 2 + (↑j * N + ↑n) = f + 2 + r * N + 2 + (↑j * N + ↑n)
      from rfl]
    exact h
  · have hjn' : (j : ℕ) * N + n < r * N := by
      have := Nat.mul_le_mul_right N (show (j : ℕ) + 1 ≤ r from j.2)
      rw [Nat.succ_mul] at this; omega
    obtain ⟨hd, hm⟩ := GramTableW.rowMajor_div_mod (i := (j : ℕ)) n.2
    obtain ⟨hR, hc⟩ := hent _ hjn'
    rw [hd, hm] at hR
    rw [hc]
    exact hR.2.2.2.2.1

/-- `FillW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 97 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {r N f b c : ℕ}
    {U : Matrix (Fin r) (Fin r) ℚ} {Ev : ℕ → ℚ} {Iv : ℕ → ℕ} {sv : ℚ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = N)
    (hpu : MatAt w x.mem (x.regs (g pu)) U f)
    (hpe : ∀ n < N, RatAt w x.mem (x.mem (x.regs (g pe) + n)) (Ev n) f)
    (hpef : x.regs (g pe) + N ≤ f)
    (hpi : ∀ n < N, x.mem (x.regs (g pi) + n) = Iv n ∧ Iv n < r) (hpif : x.regs (g pi) + N ≤ f)
    (hps : RatAt w x.mem (x.regs (g ps)) sv f)
    (hEb : ∀ n < N, ratBits (Ev n) ≤ b) (hUb : ∀ i j, ratBits (U i j) ≤ b) (hsb : ratBits sv ≤ c)
    (hfit : Fits w (f + alloc r N b c)) :
    ∃ y, ExecWithin w (program.rename g) x y (time r N b c) ∧ y.regs (g resM) = f ∧
      y.regs (g resQ) = f + 2 + r * N ∧
      MatAt w y.mem (f + 2 + r * N)
        (Matrix.of fun (j : Fin r) (n : Fin N) => val U Ev Iv sv j n) (y.regs (g frontier)) ∧
      y.mem f = r ∧ y.mem (f + 1) = N ∧
      (∀ (j : Fin r) (n : Fin N), IntAt w y.mem (y.mem (f + 2 + (j * N + n)))
        (val U Ev Iv sv j n).num (y.regs (g frontier))) ∧
      f + 4 + 2 * (r * N) ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc r N b c ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pu) = x.regs (g pu) ∧ y.regs (g pe) = x.regs (g pe) ∧
      y.regs (g pi) = x.regs (g pi) ∧ y.regs (g ps) = x.regs (g ps) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hnn hpu hpe hpef hpi hpif hps hEb hUb hsb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, hframe⟩

end FillW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace GramRealizeW

open Algorithm

/-! ### The realization in terms of the routines -/

/-- A product over the row-major indices of an `m × r` array. -/
theorem prod_range_mul_eq (m r : ℕ) (F : ℕ → ℕ) :
    ∏ e ∈ Finset.range (m * r), F e =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range r, F (i * r + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]

/-- The product of the denominators of `D`, by natural indices. -/
theorem prodDen_vget {r : ℕ} (D : Fin r → ℚ) :
    DenProdW.prodDen (RatVec.vget D) r = ∏ i, (D i).den := by
  unfold DenProdW.prodDen
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [SqrtsW.vget_of_lt D i.2]

/-- The product of the denominators of `U`, by row-major indices. -/
theorem prodDen_natMat {r : ℕ} (U : Matrix (Fin r) (Fin r) ℚ) :
    DenProdW.prodDen (fun e => natMat U (e / r) (e % r)) (r * r) = ∏ i, ∏ j, (U i j).den := by
  unfold DenProdW.prodDen
  rw [prod_range_mul_eq, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨hd, hm⟩ := GramTableW.rowMajor_div_mod (i := (i : ℕ)) j.2
  simp only [hd, hm, natMat_fin]

/-- The common denominator from the two products of `DenProdW`. -/
theorem ldlDen_eq_prodDen {r : ℕ} (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) :
    1 * DenProdW.prodDen (RatVec.vget D) r *
      DenProdW.prodDen (fun e => natMat U (e / r) (e % r)) (r * r) = ldlDen U D := by
  rw [prodDen_vget, prodDen_natMat, Nat.one_mul]; rfl

/-- The lengths of the blocks, by natural indices. -/
def lens {r : ℕ} (D : Fin r → ℚ) (i : ℕ) : ℕ := (sqrtList (RatVec.vget D i)).length

/-- The column of the coordinate `(i, k)` of the block factor. -/
theorem finSigmaFinEquiv_eq_colStart {r : ℕ} (D : Fin r → ℚ)
    (σ : (i : Fin r) × Fin (sqrtList (D i)).length) :
    ((finSigmaFinEquiv σ : Fin (blockDim D)) : ℕ) = ColsW.colStart (lens D) σ.1 + σ.2 := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  unfold ColsW.colStart
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold lens
  rw [SqrtsW.vget_of_lt D (by have := i.2; have := σ.1.2; simp; omega)]
  rfl

/-- The total length. -/
theorem colStart_lens {r : ℕ} (D : Fin r → ℚ) : ColsW.colStart (lens D) r = blockDim D :=
  SqrtsW.lenSum_eq_blockDim D

/-- The entry of the block factor at the column `n`. -/
def evF {r : ℕ} (D : Fin r → ℚ) (n : ℕ) : ℚ :=
  if h : n < blockDim D then blockEntry D (finSigmaFinEquiv.symm ⟨n, h⟩) else 0

/-- The block of the column `n`. -/
def ivF {r : ℕ} (D : Fin r → ℚ) (n : ℕ) : ℕ :=
  if h : n < blockDim D then (finSigmaFinEquiv.symm ⟨n, h⟩).1 else 0

/-- The column of the entry `k` of the block `i`. -/
theorem evF_ivF_colStart {r : ℕ} (D : Fin r → ℚ) {i k : ℕ} (hi : i < r) (hk : k < lens D i) :
    ColsW.colStart (lens D) i + k < blockDim D ∧
      evF D (ColsW.colStart (lens D) i + k) = (sqrtList (D ⟨i, hi⟩)).getD k 0 ∧
      ivF D (ColsW.colStart (lens D) i + k) = i := by
  have hk' : k < (sqrtList (D ⟨i, hi⟩)).length := by
    unfold lens at hk; rwa [SqrtsW.vget_of_lt D hi] at hk
  set σ : (i : Fin r) × Fin (sqrtList (D i)).length := ⟨⟨i, hi⟩, ⟨k, hk'⟩⟩ with hσ
  have hval := finSigmaFinEquiv_eq_colStart D σ
  have hlt : ColsW.colStart (lens D) i + k < blockDim D := by
    have := (finSigmaFinEquiv σ).2; rw [hval] at this; exact this
  have hsymm : finSigmaFinEquiv.symm ⟨ColsW.colStart (lens D) i + k, hlt⟩ = σ := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hval.symm
  refine ⟨hlt, ?_, ?_⟩
  · unfold evF
    rw [dite_eq_left hlt, hsymm, blockEntry]
    exact (List.getD_eq_getElem _ _ hk').symm
  · unfold ivF
    rw [dite_eq_left hlt, hsymm]

/-- **The entries of the realization** from `FillW.val`. -/
theorem val_eq_intBasis {r : ℕ} (U : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ) (j : Fin r)
    (n : Fin (blockDim D)) :
    FillW.val U (evF D) (ivF D) (ldlDen U D : ℚ) j n = (intBasis U D j n : ℚ) := by
  rw [intBasis_cast, ratBasis_apply]
  unfold FillW.val evF ivF
  rw [dite_eq_left n.2, dite_eq_left n.2, natMat_fin]

/-- Every column is the entry `k` of a block `i`. -/
theorem exists_colStart {r : ℕ} (D : Fin r → ℚ) {n : ℕ} (hn : n < blockDim D) :
    ∃ i k, ∃ (_ : i < r), k < lens D i ∧ n = ColsW.colStart (lens D) i + k := by
  have h := finSigmaFinEquiv_eq_colStart D (finSigmaFinEquiv.symm (⟨n, hn⟩ : Fin (blockDim D)))
  rw [Equiv.apply_symm_apply] at h
  refine ⟨_, _, (finSigmaFinEquiv.symm (⟨n, hn⟩ : Fin (blockDim D))).1.2, ?_, h⟩
  unfold lens
  rw [SqrtsW.vget_of_lt D (finSigmaFinEquiv.symm (⟨n, hn⟩ : Fin (blockDim D))).1.2]
  exact (finSigmaFinEquiv.symm (⟨n, hn⟩ : Fin (blockDim D))).2.2

/-- The length of `sqrtList d` from the height of `d`: at most `3 (ht d + 1)`. -/
theorem length_sqrtList_le_ht (d : ℚ) : (sqrtList d).length ≤ 3 * (ht d + 1) := by
  refine (length_sqrtList_le d).trans ?_
  have hle : d.num.natAbs * d.den ≤ 4 ^ ht d := by
    calc d.num.natAbs * d.den ≤ 2 ^ ht d * 2 ^ ht d :=
          Nat.mul_le_mul (natAbs_num_le_two_pow_ht d) (den_le_two_pow_ht d)
      _ = 4 ^ ht d := by rw [← mul_pow]; norm_num
  have := (Nat.log_mono_right hle).trans (Nat.log_pow (by norm_num) _).le
  omega

/-! ### The program -/

/-- The matrix of `LDLW` (bank register `LDLW.pq`). -/
abbrev lPq : Fin 139 := 96
/-- The radix of `LDLW`. -/
abbrev lBeta : Fin 139 := 97
/-- The half width of `LDLW`. -/
abbrev lHalf : Fin 139 := 98
/-- The frontier of `LDLW`. -/
abbrev lFrontier : Fin 139 := 99
/-- The factor `U` of `LDLW`. -/
abbrev lResU : Fin 139 := 100
/-- The pivots `D` of `LDLW`. -/
abbrev lResD : Fin 139 := 101
/-- The vector of `SqrtsW` (bank register `SqrtsW.pd`). -/
abbrev qPd : Fin 139 := 78
/-- The radix of `SqrtsW`. -/
abbrev qBeta : Fin 139 := 79
/-- The half width of `SqrtsW`. -/
abbrev qHalf : Fin 139 := 80
/-- The frontier of `SqrtsW`. -/
abbrev qFrontier : Fin 139 := 81
/-- The pointer array of `SqrtsW`. -/
abbrev qRes : Fin 139 := 82
/-- The total length of `SqrtsW`. -/
abbrev qNn : Fin 139 := 86
/-- The pointer array of `ColsW` (bank register `ColsW.psp`). -/
abbrev cPsp : Fin 139 := 0
/-- The number of lists of `ColsW`. -/
abbrev cDim : Fin 139 := 1
/-- The total length of `ColsW`. -/
abbrev cNn : Fin 139 := 2
/-- The frontier of `ColsW`. -/
abbrev cFrontier : Fin 139 := 3
/-- The entry pointers of `ColsW`. -/
abbrev cResE : Fin 139 := 4
/-- The list indices of `ColsW`. -/
abbrev cResI : Fin 139 := 5
/-- The pointer array of `DenProdW` (bank register `DenProdW.pb`). -/
abbrev dPb : Fin 139 := 25
/-- The count of `DenProdW`. -/
abbrev dCnt : Fin 139 := 26
/-- The initial factor of `DenProdW`. -/
abbrev dPa : Fin 139 := 27
/-- The radix of `DenProdW`. -/
abbrev dBeta : Fin 139 := 28
/-- The frontier of `DenProdW`. -/
abbrev dFrontier : Fin 139 := 29
/-- The product of `DenProdW`. -/
abbrev dRes : Fin 139 := 30
/-- The block of `IntOfNat` (bank register `IntOfNat.pa`). -/
abbrev iPa : Fin 139 := 11
/-- The radix of `IntOfNat`. -/
abbrev iBeta : Fin 139 := 12
/-- The frontier of `IntOfNat`. -/
abbrev iFrontier : Fin 139 := 13
/-- The integer of `IntOfNat`. -/
abbrev iRes : Fin 139 := 14
/-- The matrix `U` of `FillW` (bank register `FillW.pu`). -/
abbrev fPu : Fin 139 := 77
/-- The entry pointers of `FillW`. -/
abbrev fPe : Fin 139 := 78
/-- The list indices of `FillW`. -/
abbrev fPi : Fin 139 := 79
/-- The scale of `FillW`. -/
abbrev fPs : Fin 139 := 80
/-- The radix of `FillW`. -/
abbrev fBeta : Fin 139 := 81
/-- The half width of `FillW`. -/
abbrev fHalf : Fin 139 := 82
/-- The frontier of `FillW`. -/
abbrev fFrontier : Fin 139 := 83
/-- The integer table of `FillW`. -/
abbrev fResM : Fin 139 := 84
/-- The rational table of `FillW`. -/
abbrev fResQ : Fin 139 := 85
/-- The number of columns of `FillW`. -/
abbrev fNn : Fin 139 := 89
/-- Address of the matrix `Q` (preserved). -/
abbrev pq : Fin 139 := 118
/-- The radix (preserved). -/
abbrev beta : Fin 139 := 119
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 139 := 120
/-- The frontier. -/
abbrev frontier : Fin 139 := 121
/-- The result: the integer table of `M`. -/
abbrev resM : Fin 139 := 122
/-- The result: the rational table of `M`. -/
abbrev resQ : Fin 139 := 123
/-- The result: the rational `s`. -/
abbrev resS : Fin 139 := 124
/-- Constant one. -/
abbrev one : Fin 139 := 125
/-- Constant two. -/
abbrev two : Fin 139 := 126
/-- The size `r`. -/
abbrev dim : Fin 139 := 127
/-- The address of `U`. -/
abbrev pU : Fin 139 := 128
/-- The address of `D`. -/
abbrev pD : Fin 139 := 129
/-- The address of the pointer array of the lists. -/
abbrev pSP : Fin 139 := 130
/-- The number `N` of columns. -/
abbrev nN : Fin 139 := 131
/-- The address of the entry pointers. -/
abbrev pE : Fin 139 := 132
/-- The address of the list indices. -/
abbrev pI : Fin 139 := 133
/-- The address of the block of `1`. -/
abbrev pOne : Fin 139 := 134
/-- The address of a product of denominators. -/
abbrev acc : Fin 139 := 135
/-- The address of the rational `s`. -/
abbrev pS : Fin 139 := 136
/-- Scratch. -/
abbrev t : Fin 139 := 137
/-- Scratch. -/
abbrev s : Fin 139 := 138

/-- The front: `ldl Q = (U, D)` (`LDLW`), the lists `sqrtList (D i)` (`SqrtsW`) and the columns
(`ColsW`). -/
def front : Code .standard 139 := ram[
  lPq ← pq; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LDLW.program.rename (natBank (by norm_num))⟫;
  pU ← lResU; pD ← lResD; frontier ← lFrontier;
  qPd ← pD; qBeta ← beta; qHalf ← half; qFrontier ← frontier;
  ⟪SqrtsW.program.rename (natBank (by norm_num))⟫;
  pSP ← qRes; nN ← qNn; frontier ← qFrontier; dim ← *pD;
  cPsp ← pSP; cDim ← dim; cNn ← nN; cFrontier ← frontier;
  ⟪ColsW.program.rename (natBank (by norm_num))⟫;
  pE ← cResE; pI ← cResI; frontier ← cFrontier ]

/-- The height bound `h` of the entries of `U` and `D`. -/
abbrev hB (r H : ℕ) : ℕ := ldlHtBound r H

/-- The instruction bound of the front. -/
def frontTime (r H : ℕ) : ℕ :=
  LDLW.time r H + SqrtsW.time r (2 * hB r H) + ColsW.time r (3 * (hB r H + 1)) + 25

/-- The cells allocated by the front. -/
def frontAlloc (r H : ℕ) : ℕ :=
  LDLW.alloc r H + SqrtsW.alloc r (2 * hB r H) + 2 * (r * SqrtListW.alloc (2 * hB r H))

set_option maxHeartbeats 2000000 in
/-- The front: `ldl Q` (`LDLW`), the lists `sqrtList (D i)` (`SqrtsW`) and the columns
(`ColsW`). -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 139) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hQ : Q.PosDef) {H f : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpq : MatAt w x.mem (x.regs pq) Q f) (hfit : Fits w (f + frontAlloc r H)) :
    ∃ y, ExecWithin w front x y (frontTime r H) ∧
      y.regs pU = f ∧ MatAt w y.mem f (ldl Q).1 (y.regs frontier) ∧
      y.regs pD = f + 2 + r * r ∧ VecAt w y.mem (f + 2 + r * r) (ldl Q).2 (y.regs frontier) ∧
      y.regs dim = r ∧ y.regs nN = blockDim (ldl Q).2 ∧
      blockDim (ldl Q).2 ≤ r * SqrtListW.alloc (2 * hB r H) ∧
      (∀ n < blockDim (ldl Q).2, RatAt w y.mem (y.mem (y.regs pE + n)) (evF (ldl Q).2 n)
          (y.regs frontier) ∧ y.mem (y.regs pI + n) = ivF (ldl Q).2 n ∧ ivF (ldl Q).2 n < r) ∧
      y.regs pE + blockDim (ldl Q).2 ≤ y.regs frontier ∧
      y.regs pI + blockDim (ldl Q).2 ≤ y.regs frontier ∧
      y.regs frontier ≤ f + frontAlloc r H ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pq = x.regs pq := by
  have hDh : ∀ i, ht ((ldl Q).2 i) ≤ hB r H := fun i => ht_ldl_snd_le hQ hH i
  have hDb : ∀ i, ratBits ((ldl Q).2 i) ≤ 2 * hB r H := fun i =>
    (ratBits_le_two_mul_ht _).trans (by have := hDh i; omega)
  have hal : frontAlloc r H = LDLW.alloc r H + SqrtsW.alloc r (2 * hB r H) +
      2 * (r * SqrtListW.alloc (2 * hB r H)) := rfl
  have hfits : ∀ v, v ≤ f + frontAlloc r H → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  rw [hPQ] at hpq ⊢
  unfold front
  wram_exec [hPQ, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. `ldl Q`
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank (k := 118) (n := 139) (by norm_num) LDLW.pq) = PQ := by
    subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank (k := 118) (n := 139) (by norm_num) LDLW.beta) = radix w := by
    subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank (k := 118) (n := 139) (by norm_num) LDLW.half) = w / 2 := by
    subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank (k := 118) (n := 139) (by norm_num) LDLW.frontier) = f := by
    subst hx₁; wram_simp
  wram_call (LDLW.exec hw (x₁.comap (natBank (k := 118) (n := 139) (by norm_num))) hQ hH e₂ e₃ e₄
    (by show MatAt w x₁.mem (x₁.regs (natBank _ LDLW.pq)) Q f; rw [e₁, em₁]; exact hpq)
    (hfits _ (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hU₁, hUm₁, hD₁, hDv₁, hF₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F', y₁.regs (natBank (k := 118) (n := 139) (by norm_num) LDLW.frontier)
      = F' := ⟨_, rfl⟩
  rw [hF₁r] at hUm₁ hDv₁ hF₁
  have hU₁' : y₁.regs lResU = f := hU₁
  have hD₁' : y₁.regs lResD = f + 2 + r * r := hD₁
  have hF₁' : y₁.regs lFrontier = F₁ := hF₁r
  have k₁ : ∀ q : Fin 139, 118 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have hfD : f + 2 + r * r + r < F₁ := hDv₁.1
  wram_exec [hU₁', hD₁', hF₁', y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the lists `sqrtList (D i)`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have f₁ : x₂.regs (natBank (k := 89) (n := 139) (by norm_num) SqrtsW.pd) = f + 2 + r * r := by
    subst hx₂; wram_simp
  have f₂ : x₂.regs (natBank (k := 89) (n := 139) (by norm_num) SqrtsW.beta) = radix w := by
    subst hx₂; wram_simp
  have f₃ : x₂.regs (natBank (k := 89) (n := 139) (by norm_num) SqrtsW.half) = w / 2 := by
    subst hx₂; wram_simp
  have f₄ : x₂.regs (natBank (k := 89) (n := 139) (by norm_num) SqrtsW.frontier) = F₁ := by
    subst hx₂; wram_simp
  wram_call (SqrtsW.exec hw (x₂.comap (natBank (k := 89) (n := 139) (by norm_num)))
    (D := (ldl Q).2) (b := 2 * hB r H) f₂ f₃ f₄
    (by show VecAt w x₂.mem (x₂.regs (natBank _ SqrtsW.pd)) _ F₁; rw [f₁, em₂]; exact hDv₁)
    hDb (hfits _ (by omega)))
    renamed (natBank_injective _) with
      y₂ ⟨⟨hres₂, hnn₂, hNle, hS₂, hF0₂, hF₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂r⟩ : ∃ F', y₂.regs (natBank (k := 89) (n := 139) (by norm_num) SqrtsW.frontier)
      = F' := ⟨_, rfl⟩
  rw [hF₂r] at hS₂ hF0₂ hF₂
  have hres₂' : y₂.regs qRes = F₁ := hres₂
  have hnn₂' : y₂.regs qNn = blockDim (ldl Q).2 := hnn₂
  have hF₂' : y₂.regs qFrontier = F₂ := hF₂r
  have k₂ : ∀ q : Fin 139, 118 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have y₂pD : y₂.regs pD = f + 2 + r * r := by rw [k₂ pD (by decide)]; subst hx₂; wram_simp
  have hdimv : y₂.mem (f + 2 + r * r) = r := by
    rw [hmem₂ _ (by omega), em₂]; exact hDv₁.2.1
  have hNA : blockDim (ldl Q).2 ≤ r * SqrtListW.alloc (2 * hB r H) := hNle
  wram_exec [hres₂', hnn₂', hF₂', y₂pD, hdimv]
  refine WP.name fun x₃ hx₃ => ?_
  -- 3. the columns
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₁ : x₃.regs (natBank (k := 14) (n := 139) (by norm_num) ColsW.frontier) = F₂ := by
    subst hx₃; wram_simp
  have g₂ : x₃.regs (natBank (k := 14) (n := 139) (by norm_num) ColsW.dim) = r := by
    subst hx₃; wram_simp
  have g₃ : x₃.regs (natBank (k := 14) (n := 139) (by norm_num) ColsW.nn) =
      blockDim (ldl Q).2 := by subst hx₃; wram_simp
  have g₄ : x₃.regs (natBank (k := 14) (n := 139) (by norm_num) ColsW.psp) = F₁ := by
    subst hx₃; wram_simp
  have hlenS : ∀ i (hi : i < r), y₂.mem (y₂.mem (F₁ + i)) = lens (ldl Q).2 i ∧
      y₂.mem (F₁ + i) + lens (ldl Q).2 i < F₂ := by
    intro i hi
    obtain ⟨-, ⟨hp, hk, -⟩, -⟩ := hS₂ ⟨i, hi⟩
    have e : lens (ldl Q).2 i = (sqrtList ((ldl Q).2 ⟨i, hi⟩)).length := by
      unfold lens; rw [SqrtsW.vget_of_lt _ hi]
    exact ⟨by rw [e]; exact hk, by rw [e]; exact hp⟩
  have hLb : ∀ i < r, lens (ldl Q).2 i ≤ 3 * (hB r H + 1) := by
    intro i hi
    unfold lens; rw [SqrtsW.vget_of_lt _ hi]
    have := length_sqrtList_le_ht ((ldl Q).2 ⟨i, hi⟩)
    have := hDh ⟨i, hi⟩
    omega
  wram_call (ColsW.exec hw (x₃.comap (natBank (k := 14) (n := 139) (by norm_num)))
    (lens := lens (ldl Q).2) (L := 3 * (hB r H + 1)) g₁ g₂ g₃
    (by show x₃.regs (natBank _ ColsW.psp) + r ≤ F₂; rw [g₄]; omega)
    (fun i hi => by
      show x₃.mem (x₃.mem (x₃.regs (natBank _ ColsW.psp) + i)) = _
      rw [g₄, em₃]; exact (hlenS i hi).1)
    (fun i hi => by
      show x₃.mem (x₃.regs (natBank _ ColsW.psp) + i) + _ < F₂
      rw [g₄, em₃]; exact (hlenS i hi).2) (colStart_lens _) hLb
    (hfits _ (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hE₃, hI₃, hF₃, hcols₃, hmem₃, -, -, -⟩, hout₃⟩
  have hE₃' : y₃.regs cResE = F₂ := hE₃
  have hI₃' : y₃.regs cResI = F₂ + blockDim (ldl Q).2 := hI₃
  have hF₃' : y₃.regs cFrontier = F₂ + 2 * blockDim (ldl Q).2 := hF₃
  have k₃ : ∀ q : Fin 139, 118 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  wram_exec [hE₃', hI₃', hF₃']
  -- the final facts
  have hmem₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by
    rw [hmem₃ a (by omega), em₃, hmem₂ a ha, em₂]
  refine ⟨by unfold frontTime; omega, ?_, ?_, ?_, ?_, ?_, ?_, hNA, fun n hn => ?_, ?_, ?_, ?_,
    fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [k₃ pU (by decide), show x₃.regs pU = y₂.regs pU by subst hx₃; wram_simp, k₂ pU (by decide)]
    subst hx₂; wram_simp
  · wram_simp
    exact RatVec.matAt_mono (hUm₁.mono_mem fun a ha => hmem₃₁ a ha) (by omega)
  · wram_simp
    rw [k₃ pD (by decide), show x₃.regs pD = y₂.regs pD by subst hx₃; wram_simp, y₂pD]
  · wram_simp
    exact RatVec.vecAt_mono (hDv₁.mono_mem fun a ha => hmem₃₁ a ha) (by omega)
  · wram_simp
    rw [k₃ dim (by decide)]; subst hx₃; wram_simp
  · wram_simp
    rw [k₃ nN (by decide)]; subst hx₃; wram_simp
  · obtain ⟨i, k, hi, hk, rfl⟩ := exists_colStart (ldl Q).2 hn
    obtain ⟨-, hev, hiv⟩ := evF_ivF_colStart (ldl Q).2 hi hk
    obtain ⟨hc₁, hc₂⟩ := hcols₃ i hi k hk
    rw [g₄, em₃] at hc₁
    have hk' : k < (sqrtList ((ldl Q).2 ⟨i, hi⟩)).length := by
      unfold lens at hk; rwa [SqrtsW.vget_of_lt _ hi] at hk
    obtain ⟨-, ⟨-, -, hent⟩, -⟩ := hS₂ ⟨i, hi⟩
    have hR := hent ⟨k, hk'⟩
    refine ⟨?_, ?_, ?_⟩
    · wram_simp
      rw [show F₂ + (ColsW.colStart (lens (ldl Q).2) i + k) =
        F₂ + ColsW.colStart (lens (ldl Q).2) i + k by ring, hc₁, hev]
      have e : SqrtListW.sqrtVec ((ldl Q).2 ⟨i, hi⟩) ⟨k, hk'⟩ =
          (sqrtList ((ldl Q).2 ⟨i, hi⟩)).getD k 0 := (List.getD_eq_getElem _ _ hk').symm
      rw [← e]
      exact (hR.mono_mem fun a ha => by rw [hmem₃ a ha, em₃]).mono (by omega)
    · wram_simp
      rw [show F₂ + blockDim (ldl Q).2 + (ColsW.colStart (lens (ldl Q).2) i + k) =
        F₂ + blockDim (ldl Q).2 + ColsW.colStart (lens (ldl Q).2) i + k by ring, hc₂, hiv]
    · rw [hiv]; exact hi
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hmem₃ a (by omega), em₃, hmem₂ a (by omega), em₂, hmem₁ a ha, em₁]
  · wram_simp
    rw [k₃ beta (by decide), show x₃.regs beta = y₂.regs beta by subst hx₃; wram_simp,
      k₂ beta (by decide), show x₂.regs beta = y₁.regs beta by subst hx₂; wram_simp, y₁beta]
  · wram_simp
    rw [k₃ half (by decide), show x₃.regs half = y₂.regs half by subst hx₃; wram_simp,
      k₂ half (by decide), show x₂.regs half = y₁.regs half by subst hx₂; wram_simp, y₁half]
  · wram_simp
    rw [k₃ pq (by decide), show x₃.regs pq = y₂.regs pq by subst hx₃; wram_simp,
      k₂ pq (by decide), show x₂.regs pq = y₁.regs pq by subst hx₂; wram_simp,
      k₁ pq (by decide)]
    subst hx₁; wram_simp [hPQ]

end GramRealizeW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace GramRealizeW

open Algorithm

/-- The scale: the block of `1`, the product of the denominators of `D` and of `U`
(`DenProdW`, twice), the integer `s` (`IntOfNat`) and the rational `s` (two pointer cells: to the
integer and to the block of `1`). -/
def scale : Code .standard 139 := ram[
  one ← #1; two ← #2; pOne ← frontier; *pOne ← one; t ← pOne + one; *t ← one;
  frontier ← frontier + two;
  t ← pD + one; dPb ← t; dCnt ← dim; dPa ← pOne; dBeta ← beta; dFrontier ← frontier;
  ⟪DenProdW.program.rename (natBank (by norm_num))⟫;
  acc ← dRes; frontier ← dFrontier;
  t ← pU + two; dPb ← t; t ← dim * dim; dCnt ← t; dPa ← acc; dBeta ← beta; dFrontier ← frontier;
  ⟪DenProdW.program.rename (natBank (by norm_num))⟫;
  acc ← dRes; frontier ← dFrontier;
  iPa ← acc; iBeta ← beta; iFrontier ← frontier;
  ⟪IntOfNat.program.rename (natBank (by norm_num))⟫;
  t ← iRes; frontier ← iFrontier;
  pS ← frontier; *pS ← t; s ← pS + one; *s ← pOne; frontier ← frontier + two ]

/-- The instruction bound of the scale, for digit counts at most `ℓ`. -/
def scaleTime (r ℓ : ℕ) : ℕ := DenProdW.time r ℓ + DenProdW.time (r * r) ℓ + IntOfNat.time ℓ + 40

/-- The cells allocated by the scale. -/
def scaleAlloc (r ℓ : ℕ) : ℕ :=
  4 + DenProdW.alloc r ℓ + DenProdW.alloc (r * r) ℓ + IntOfNat.alloc ℓ

set_option maxHeartbeats 2000000 in
/-- The scale: `ldlDen U D` as a rational (`DenProdW` twice, then `IntOfNat`). -/
theorem scale_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 139) {r : ℕ} {U : Matrix (Fin r) (Fin r) ℚ}
    {D : Fin r → ℚ} {F ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hdim : x.regs dim = r)
    (hU : MatAt w x.mem (x.regs pU) U F) (hD : VecAt w x.mem (x.regs pD) D F)
    (hℓ : digitLen w (ldlDen U D) ≤ ℓ) (hℓD : ∀ i, digitLen w (D i).den ≤ ℓ)
    (hℓU : ∀ i j, digitLen w (U i j).den ≤ ℓ) (hfit : Fits w (F + scaleAlloc r ℓ)) :
    ∃ y, ExecWithin w scale x y (scaleTime r ℓ) ∧
      RatAt w y.mem (y.regs pS) (ldlDen U D : ℚ) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + scaleAlloc r ℓ ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 139, 118 ≤ q.val → q ≠ one → q ≠ two → q ≠ pOne → q ≠ t → q ≠ s → q ≠ acc →
        q ≠ pS → q ≠ frontier → y.regs q = x.regs q := by
  have hal : scaleAlloc r ℓ =
      4 + DenProdW.alloc r ℓ + DenProdW.alloc (r * r) ℓ + IntOfNat.alloc ℓ := rfl
  have hfits : ∀ v, v ≤ F + scaleAlloc r ℓ → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨PU, hPU⟩ : ∃ p, x.regs pU = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs pD = p := ⟨_, rfl⟩
  rw [hPU] at hU
  rw [hPD] at hD
  have hUc := hU.1
  have hDc := hD.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfF1 : Fits w (F + 1) := hfits _ (by omega)
  have hfF2 : Fits w (F + 2) := hfits _ (by omega)
  have hfPD : Fits w (PD + 1) := hfits _ (by omega)
  have hone_blk : ∀ m : ℕ → ℕ, m F = 1 → m (F + 1) = 1 → NatAt w m F 1 (F + 2) := by
    intro m h₀ h₁
    refine ⟨NatAddBit.holds_one hw h₀ h₁, ?_⟩
    unfold blockEnd; rw [NatAddBit.digitLen_one hw]
  -- the products
  have hP₁le : DenProdW.prodDen (RatVec.vget D) r ≤ ldlDen U D := by
    rw [prodDen_vget]; unfold ldlDen
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (U i j).den_pos)
  have hℓ₁ : digitLen w (1 * DenProdW.prodDen (RatVec.vget D) r) ≤ ℓ := by
    rw [Nat.one_mul]; exact (digitLen_mono hP₁le).trans hℓ
  have hℓ₁' : ∀ i < r, digitLen w (RatVec.vget D i).den ≤ ℓ := fun i hi => by
    rw [SqrtsW.vget_of_lt D hi]; exact hℓD _
  have hℓ₂ : digitLen w (1 * DenProdW.prodDen (RatVec.vget D) r *
      DenProdW.prodDen (fun e => natMat U (e / r) (e % r)) (r * r)) ≤ ℓ := by
    rw [ldlDen_eq_prodDen]; exact hℓ
  have hℓ₂' : ∀ e < r * r, digitLen w (natMat U (e / r) (e % r)).den ≤ ℓ := fun e he => by
    have hi : e / r < r := Nat.div_lt_of_lt_mul he
    have hj : e % r < r := Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at he))
    rw [show natMat U (e / r) (e % r) = U ⟨e / r, hi⟩ ⟨e % r, hj⟩ from natMat_fin U ⟨_, hi⟩ ⟨_, hj⟩]
    exact hℓU _ _
  unfold scale
  wram_exec [hF, hPD, hdim, hbeta]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the denominators of `D`
  have em₁ : x₁.mem = Function.update (Function.update x.mem F 1) (F + 1) 1 := by
    subst hx₁; simp only [Data.write_mem, Data.set_mem]
  have hm₁ : ∀ a < F, x₁.mem a = x.mem a := fun a ha => by
    rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hone₁ : NatAt w x₁.mem F 1 (F + 2) :=
    hone_blk _ (by rw [em₁, Function.update_of_ne (by omega), Function.update_self])
      (by rw [em₁, Function.update_self])
  have e₁ : x₁.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.pb) = PD + 1 := by
    subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.cnt) = r := by
    subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.pa) = F := by
    subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.beta) = radix w := by
    subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.frontier) = F + 2 := by
    subst hx₁; wram_simp
  wram_call (DenProdW.exec hw (x₁.comap (natBank (k := 35) (n := 139) (by norm_num)))
    (X := RatVec.vget D) (k := r) (A₀ := 1) (f := F + 2) (ℓ := ℓ) e₄ e₅ e₂
    (by show NatAt w x₁.mem (x₁.regs (natBank _ DenProdW.pa)) 1 (F + 2); rw [e₃]; exact hone₁)
    (fun i hi => by
      show RatAt w x₁.mem (x₁.mem (x₁.regs (natBank _ DenProdW.pb) + i)) _ (F + 2)
      rw [e₁, hm₁ _ (by omega), show PD + 1 + i = PD + 1 + ↑(⟨i, hi⟩ : Fin r) from rfl,
        SqrtsW.vget_of_lt D hi]
      exact ((hD.2.2 ⟨i, hi⟩).mono_mem hm₁).mono (by omega))
    (by show x₁.regs (natBank _ DenProdW.pb) + r ≤ F + 2; rw [e₁]; omega) hℓ₁ hℓ₁'
    (hfits _ (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hP₁, hF0₁, hF₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F', y₁.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.frontier)
      = F' := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁r⟩ : ∃ a, y₁.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.res)
      = a := ⟨_, rfl⟩
  rw [hF₁r, hA₁r] at hP₁
  rw [hF₁r] at hF0₁ hF₁
  have hF₁' : y₁.regs dFrontier = F₁ := hF₁r
  have hA₁' : y₁.regs dRes = A₁ := hA₁r
  have k₁ : ∀ q : Fin 139, 118 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have y₁pU : y₁.regs pU = PU := by rw [k₁ pU (by decide)]; subst hx₁; wram_simp [hPU]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide)]; subst hx₁; wram_simp
  have y₁dim : y₁.regs dim = r := by rw [k₁ dim (by decide)]; subst hx₁; wram_simp [hdim]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have hfrr : Fits w (r * r) := hfits _ (by omega)
  have hfPU : Fits w (PU + 2) := hfits _ (by omega)
  wram_exec [hA₁', hF₁', y₁pU, y₁two, y₁dim, y₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the denominators of `U`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hm₂ : ∀ a < F, x₂.mem a = x.mem a := fun a ha => by
    rw [em₂, hmem₁ a (by omega), hm₁ a ha]
  have f₁ : x₂.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.pb) = PU + 2 := by
    subst hx₂; wram_simp
  have f₂ : x₂.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.cnt) = r * r := by
    subst hx₂; wram_simp
  have f₃ : x₂.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.pa) = A₁ := by
    subst hx₂; wram_simp
  have f₄ : x₂.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.beta) = radix w := by
    subst hx₂; wram_simp
  have f₅ : x₂.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.frontier) = F₁ := by
    subst hx₂; wram_simp
  wram_call (DenProdW.exec hw (x₂.comap (natBank (k := 35) (n := 139) (by norm_num)))
    (X := fun e => natMat U (e / r) (e % r)) (k := r * r)
    (A₀ := 1 * DenProdW.prodDen (RatVec.vget D) r) (f := F₁) (ℓ := ℓ) f₄ f₅ f₂
    (by show NatAt w x₂.mem (x₂.regs (natBank _ DenProdW.pa)) _ F₁; rw [f₃, em₂]; exact hP₁)
    (fun e he => by
      show RatAt w x₂.mem (x₂.mem (x₂.regs (natBank _ DenProdW.pb) + e)) _ F₁
      have hi : e / r < r := Nat.div_lt_of_lt_mul he
      have hj : e % r < r := Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at he))
      have hdm := Nat.div_add_mod e r
      rw [f₁, hm₂ _ (by omega), show natMat U (e / r) (e % r) = U ⟨e / r, hi⟩ ⟨e % r, hj⟩ from
        natMat_fin U ⟨_, hi⟩ ⟨_, hj⟩]
      have h := hU.2.2.2 ⟨e / r, hi⟩ ⟨e % r, hj⟩
      rw [show PU + 2 + (↑(⟨e / r, hi⟩ : Fin r) * r + ↑(⟨e % r, hj⟩ : Fin r)) = PU + 2 + e by
        simp only; rw [Nat.mul_comm]; omega] at h
      exact ((h.mono_mem fun a ha => hm₂ a ha).mono (by omega)))
    (by show x₂.regs (natBank _ DenProdW.pb) + r * r ≤ F₁; rw [f₁]; omega) hℓ₂ hℓ₂'
    (hfits _ (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hP₂, hF0₂, hF₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂r⟩ : ∃ F', y₂.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.frontier)
      = F' := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂r⟩ : ∃ a, y₂.regs (natBank (k := 35) (n := 139) (by norm_num) DenProdW.res)
      = a := ⟨_, rfl⟩
  rw [hF₂r, hA₂r, ldlDen_eq_prodDen] at hP₂
  rw [hF₂r] at hF0₂ hF₂
  have hF₂' : y₂.regs dFrontier = F₂ := hF₂r
  have hA₂' : y₂.regs dRes = A₂ := hA₂r
  have k₂ : ∀ q : Fin 139, 118 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide)]; subst hx₂; wram_simp [y₁beta]
  wram_exec [hA₂', hF₂', y₂beta]
  refine WP.name fun x₃ hx₃ => ?_
  -- 3. the integer `s`
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₁ : x₃.regs (natBank (k := 17) (n := 139) (by norm_num) IntOfNat.pa) = A₂ := by
    subst hx₃; wram_simp
  have g₂ : x₃.regs (natBank (k := 17) (n := 139) (by norm_num) IntOfNat.beta) = radix w := by
    subst hx₃; wram_simp
  have g₃ : x₃.regs (natBank (k := 17) (n := 139) (by norm_num) IntOfNat.frontier) = F₂ := by
    subst hx₃; wram_simp
  wram_call (IntOfNat.exec hw (x₃.comap (natBank (k := 17) (n := 139) (by norm_num)))
    (A := ldlDen U D) (f := F₂) g₂ g₃
    (by show NatAt w x₃.mem (x₃.regs (natBank _ IntOfNat.pa)) _ F₂; rw [g₁, em₃]; exact hP₂)
    (hfits _ (by unfold IntOfNat.alloc at *; have := IntOfNat.alloc; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hI₃, hF₃, hmem₃, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃r⟩ : ∃ F', y₃.regs (natBank (k := 17) (n := 139) (by norm_num) IntOfNat.frontier)
      = F' := ⟨_, rfl⟩
  rw [hF₃r] at hI₃ hF₃
  have hres₃' : y₃.regs iRes = F₂ := hres₃
  have hF₃' : y₃.regs iFrontier = F₃ := hF₃r
  have hF₂F₃ : F₂ + 1 ≤ F₃ := by have := hI₃.2.lt; omega
  have k₃ : ∀ q : Fin 139, 118 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by decide), show x₃.regs one = y₂.regs one by subst hx₃; wram_simp,
      k₂ one (by decide), show x₂.regs one = y₁.regs one by subst hx₂; wram_simp,
      k₁ one (by decide)]
    subst hx₁; wram_simp
  have y₃two : y₃.regs two = 2 := by
    rw [k₃ two (by decide), show x₃.regs two = y₂.regs two by subst hx₃; wram_simp,
      k₂ two (by decide), show x₂.regs two = y₁.regs two by subst hx₂; wram_simp, y₁two]
  have y₃pOne : y₃.regs pOne = F := by
    rw [k₃ pOne (by decide), show x₃.regs pOne = y₂.regs pOne by subst hx₃; wram_simp,
      k₂ pOne (by decide), show x₂.regs pOne = y₁.regs pOne by subst hx₂; wram_simp,
      k₁ pOne (by decide)]
    subst hx₁; wram_simp
  have hfF₃ : Fits w (F₃ + 1) := hfits _ (by unfold IntOfNat.alloc at *; omega)
  have hfF₃' : Fits w (F₃ + 2) := hfits _ (by unfold IntOfNat.alloc at *; omega)
  -- the memory below `F₂`
  have hm₃ : ∀ a < F + 2, y₃.mem a = x₁.mem a := fun a ha => by
    rw [hmem₃ a (by omega), em₃, hmem₂ a (by omega), em₂, hmem₁ a ha]
  wram_exec [hres₃', hF₃', y₃one, y₃two, y₃pOne]
  refine ⟨by unfold scaleTime IntOfNat.time; omega, ?_, by wram_simp; omega,
    by wram_simp; unfold IntOfNat.alloc at *; omega, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Rat.num_natCast, Function.update_of_ne (by omega), Function.update_self]
      refine IntAt.mono ?_ (show F₃ ≤ F₃ + 2 by omega)
      exact IntAt.mono_mem hI₃ fun a ha => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Rat.den_natCast, Function.update_self]
      refine NatAt.mono ?_ (show F + 2 ≤ F₃ + 2 by omega)
      refine NatAt.mono_mem hone₁ fun a ha => ?_
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hm₃ a ha
  · wram_simp
    rw [hm₃ a (by omega), hm₁ a ha]
  · have n₁ : q ≠ iPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ iBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ iFrontier := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ dPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ dCnt := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ dPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₇ : q ≠ dBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₈ : q ≠ dFrontier := RatVec.fin_ne_of_lt hq (by decide)
    wram_simp
    rw [k₃ q hq, show x₃.regs q = y₂.regs q by subst hx₃; wram_simp, k₂ q hq,
      show x₂.regs q = y₁.regs q by subst hx₂; wram_simp, k₁ q hq]
    subst hx₁; wram_simp

end GramRealizeW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

namespace GramRealizeW

open Algorithm

/-! ### Integer matrices in tables -/

/-- The integer table of the rows of a matrix. -/
def intTableOf {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) : IntTable :=
  ⟨k, l, List.ofFn fun i => List.ofFn fun j => M i j⟩

/-- `intTableOf M` is well formed. -/
theorem intTableOf_wellFormed {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) :
    (intTableOf M).WellFormed := by
  refine ⟨by simp [intTableOf], fun row hrow => ?_⟩
  simp only [intTableOf, List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  simp [intTableOf]

/-- The entries of `intTableOf M` are those of `M`. -/
theorem intTableOf_entry {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (i : Fin k) (j : Fin l) :
    (intTableOf M).entry i j = M i j := by
  simp [intTableOf, IntTable.entry, Cslib.rowEntry, List.getD_eq_getElem?_getD]

/-- **An integer matrix in a table, from its cells**: the header `k, l` and `k l` pointers to the
integers, below `f`. -/
theorem intMatTableAt_of_cells {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {k l : ℕ}
    {M : Matrix (Fin k) (Fin l) ℤ} {f : ℕ} (hsz : p + 2 + k * l ≤ f) (hr : m p = k)
    (hc : m (p + 1) = l)
    (hent : ∀ (i : Fin k) (j : Fin l), IntAt w m (m (p + 2 + (i * l + j))) (M i j) f) :
    IntMatTableAt w m p M f := by
  refine ⟨intTableOf M, ⟨intTableOf_wellFormed M, hsz, hr, hc, fun i hi j hj => ?_⟩, rfl, rfl,
    intTableOf_entry M⟩
  change IntAt w m (m (p + 2 + (i * l + j))) ((intTableOf M).entry i j) f
  rw [intTableOf_entry M ⟨i, hi⟩ ⟨j, hj⟩]
  exact hent ⟨i, hi⟩ ⟨j, hj⟩

/-! ### Sizes -/

/-- The bound on the digit counts of the scale and of the denominators. -/
abbrev ℓB (r H : ℕ) : ℕ := (r + r * r) * hB r H + hB r H + 3

/-- The bound on the number `N` of coordinates. -/
abbrev NB (r H : ℕ) : ℕ := 3 * r * (hB r H + 1)

/-- The bound on the bits of the scale. -/
abbrev cB (r H : ℕ) : ℕ := 2 * ((r + r * r) * hB r H + 2)

/-- A number at most `2 ^ e` has at most `e + 1` digits. -/
theorem digitLen_le_of_le_two_pow {w : ℕ} (hw : 2 ≤ w) {N e : ℕ} (h : N ≤ 2 ^ e) :
    digitLen w N ≤ e + 1 := by
  have := digitLen_le_log hw N
  have := log_le_of_le_two_pow h
  omega

/-! ### The program -/

/-- **The integer realization** `gramRealize Q` of a positive definite rational matrix: the front
(`ldl Q`, the lists `sqrtList (D i)` and the columns), the scale `s` and the entries (`FillW`). -/
def program : Code .standard 139 := ram[
  ⟪front⟫; ⟪scale⟫;
  fPu ← pU; fPe ← pE; fPi ← pI; fPs ← pS; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  fNn ← nN;
  ⟪FillW.program.rename (natBank (by norm_num))⟫;
  resM ← fResM; resQ ← fResQ; frontier ← fFrontier; resS ← pS ]

/-- The instruction bound, for size `r` and entries of height at most `H`. -/
def time (r H : ℕ) : ℕ :=
  frontTime r H + scaleTime r (ℓB r H) + FillW.time r (NB r H) (2 * hB r H) (cB r H) + 20

/-- The cells allocated at the frontier. -/
def alloc (r H : ℕ) : ℕ :=
  frontAlloc r H + scaleAlloc r (ℓB r H) + FillW.alloc r (NB r H) (2 * hB r H) (cB r H)

/-- `FillW.time` is monotone in the number of columns. -/
theorem fillW_time_mono {r N N' b c : ℕ} (h : N ≤ N') :
    FillW.time r N b c ≤ FillW.time r N' b c := by
  unfold FillW.time; gcongr

/-- `FillW.alloc` is monotone in the number of columns. -/
theorem fillW_alloc_mono {r N N' b c : ℕ} (h : N ≤ N') :
    FillW.alloc r N b c ≤ FillW.alloc r N' b c := by
  unfold FillW.alloc; gcongr

/-- The entries of the block factor have height at most that of their pivot. -/
theorem ht_evF_le {r : ℕ} (D : Fin r → ℚ) {h : ℕ} (hD : ∀ i, ht (D i) ≤ h) {n : ℕ}
    (hn : n < blockDim D) : ht (evF D n) ≤ h := by
  unfold evF
  rw [dite_eq_left hn]
  exact (ht_sqrtList_le (blockEntry_mem D _)).trans (hD _)

set_option maxHeartbeats 4000000 in
/-- **The integer realization on the word RAM** (`gramRealize`, proof of Theorem 2). For `w ≥ 2`,
a positive definite `Q : Matrix (Fin r) (Fin r) ℚ` at `pq` below the frontier `f` (`MatAt`) with
entries of height at most `H`, the radix in `beta`, the half width `w / 2` in `half`, and the
largest address `f + alloc r H` fitting a word, the program leaves in `resM` the address of the
integer table of `M = (gramRealize Q).M` (`IntMatTableAt`; its header holds `r` and
`N = (gramRealize Q).N`), in `resQ` the address of the rational table of `M` (`MatAt`), and in
`resS` the address of the rational `s = (gramRealize Q).s`, all at or above `f`, within
`time r H` instructions; the frontier ends in `[f, f + alloc r H]`. Memory below `f`, the radix,
`half` and `pq` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 139) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hQ : Q.PosDef) {H f : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpq : MatAt w x.mem (x.regs pq) Q f) (hfit : Fits w (f + alloc r H)) :
    ∃ y, ExecWithin w program x y (time r H) ∧
      IntMatTableAt w y.mem (y.regs resM) (gramRealize Q).M (y.regs frontier) ∧
      MatAt w y.mem (y.regs resQ) ((gramRealize Q).M.map (Int.cast : ℤ → ℚ))
        (y.regs frontier) ∧
      RatAt w y.mem (y.regs resS) ((gramRealize Q).s : ℚ) (y.regs frontier) ∧
      f ≤ y.regs resM ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc r H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pq = x.regs pq := by
  have hal : alloc r H = frontAlloc r H + scaleAlloc r (ℓB r H) +
      FillW.alloc r (NB r H) (2 * hB r H) (cB r H) := rfl
  have hfits : ∀ v, v ≤ f + alloc r H → Fits w v := fun v hv => hfit.of_le hv
  -- the sizes
  have hUh : ∀ i j, ht ((ldl Q).1 i j) ≤ hB r H := fun i j => ht_ldl_fst_le hQ hH i j
  have hDh : ∀ i, ht ((ldl Q).2 i) ≤ hB r H := fun i => ht_ldl_snd_le hQ hH i
  have hs2 : ldlDen (ldl Q).1 (ldl Q).2 ≤ 2 ^ ((r + r * r) * hB r H) :=
    gramRealize_s_le_two_pow hQ hH
  have hℓs : digitLen w (ldlDen (ldl Q).1 (ldl Q).2) ≤ ℓB r H :=
    (digitLen_le_of_le_two_pow hw hs2).trans (by unfold ℓB; omega)
  have hℓD : ∀ i, digitLen w ((ldl Q).2 i).den ≤ ℓB r H := fun i =>
    (digitLen_le_of_le_two_pow hw ((den_le_two_pow_ht _).trans
      (Nat.pow_le_pow_right (by norm_num) (hDh i)))).trans (by unfold ℓB; omega)
  have hℓU : ∀ i j, digitLen w ((ldl Q).1 i j).den ≤ ℓB r H := fun i j =>
    (digitLen_le_of_le_two_pow hw ((den_le_two_pow_ht _).trans
      (Nat.pow_le_pow_right (by norm_num) (hUh i j)))).trans (by unfold ℓB; omega)
  have hNle : blockDim (ldl Q).2 ≤ NB r H := gramRealize_N_le_mul hQ hH
  have hcs : ratBits ((ldlDen (ldl Q).1 (ldl Q).2 : ℕ) : ℚ) ≤ cB r H := by
    have h₁ := ht_gramRealize_s_le hQ hH
    have h₂ := ratBits_le_two_mul_ht ((ldlDen (ldl Q).1 (ldl Q).2 : ℕ) : ℚ)
    change ht ((ldlDen (ldl Q).1 (ldl Q).2 : ℕ) : ℚ) ≤ _ at h₁
    have e : (r + r * r) * hB r H = (r + r * r) * (r * r + r * ((r * r + 1) * H) + 2) := rfl
    unfold cB; omega
  have hEb : ∀ n < blockDim (ldl Q).2, ratBits (evF (ldl Q).2 n) ≤ 2 * hB r H := fun n hn =>
    (ratBits_le_two_mul_ht _).trans (by have := ht_evF_le _ hDh hn; omega)
  have hUb : ∀ i j, ratBits ((ldl Q).1 i j) ≤ 2 * hB r H := fun i j =>
    (ratBits_le_two_mul_ht _).trans (by have := hUh i j; omega)
  have hTF := fillW_time_mono (r := r) (b := 2 * hB r H) (c := cB r H) hNle
  have hAF := fillW_alloc_mono (r := r) (b := 2 * hB r H) (c := cB r H) hNle
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (front_exec hw x hQ hH hbeta hhalf hf hpq (hfits _ (by omega))) with x₁
    ⟨a_pU, a_U, a_pD, a_D, a_dim, a_nN, -, a_EI, a_pE, a_pI, a_F, a_mem, a_beta, a_half, a_pq⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, x₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at a_U a_D a_EI a_pE a_pI a_F
  have hfF₁ : f ≤ F₁ := by have := a_U.1; omega
  refine WP.seq ?_
  wram_call (scale_exec hw x₁ (U := (ldl Q).1) (D := (ldl Q).2) (ℓ := ℓB r H) a_beta hF₁ a_dim
    (by rw [a_pU]; exact a_U) (by rw [a_pD]; exact a_D) hℓs hℓD hℓU (hfits _ (by omega))) with x₂
    ⟨b_S, b_F0, b_F, b_mem, b_regs⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, x₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at b_S b_F0 b_F
  have kx₂ : ∀ q : Fin 139, 118 ≤ q.val → q ≠ one → q ≠ two → q ≠ pOne → q ≠ t → q ≠ s →
      q ≠ acc → q ≠ pS → q ≠ frontier → x₂.regs q = x₁.regs q := b_regs
  have c_pU : x₂.regs pU = f := by
    rw [kx₂ pU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), a_pU]
  obtain ⟨PE, hPE⟩ : ∃ p, x₁.regs pE = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x₁.regs pI = p := ⟨_, rfl⟩
  rw [hPE] at a_EI a_pE
  rw [hPI] at a_EI a_pI
  have c_pE : x₂.regs pE = PE := by
    rw [kx₂ pE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hPE]
  have c_pI : x₂.regs pI = PI := by
    rw [kx₂ pI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hPI]
  have c_nN : x₂.regs nN = blockDim (ldl Q).2 := by
    rw [kx₂ nN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), a_nN]
  have c_beta : x₂.regs beta = radix w := by
    rw [kx₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), a_beta]
  have c_half : x₂.regs half = w / 2 := by
    rw [kx₂ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), a_half]
  obtain ⟨PS, hPS⟩ : ∃ p, x₂.regs pS = p := ⟨_, rfl⟩
  rw [hPS] at b_S
  wram_exec [c_pU, c_pE, c_pI, hPS, c_beta, c_half, hF₂, c_nN]
  refine WP.name fun x₃ hx₃ => ?_
  -- the entries
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have hm₃ : ∀ a < F₁, x₃.mem a = x₁.mem a := fun a ha => by rw [em₃, b_mem a ha]
  have g₁ : x₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.pu) = f := by
    subst hx₃; wram_simp
  have g₂ : x₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.pe) = PE := by
    subst hx₃; wram_simp
  have g₃ : x₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.pi) = PI := by
    subst hx₃; wram_simp
  have g₄ : x₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.ps) = PS := by
    subst hx₃; wram_simp
  have g₅ : x₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.beta) = radix w := by
    subst hx₃; wram_simp
  have g₆ : x₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.half) = w / 2 := by
    subst hx₃; wram_simp
  have g₇ : x₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.frontier) = F₂ := by
    subst hx₃; wram_simp
  have g₈ : x₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.nn) =
      blockDim (ldl Q).2 := by subst hx₃; wram_simp
  wram_call (FillW.exec hw (x₃.comap (natBank (k := 97) (n := 139) (by norm_num)))
    (U := (ldl Q).1) (Ev := evF (ldl Q).2) (Iv := ivF (ldl Q).2)
    (sv := ((ldlDen (ldl Q).1 (ldl Q).2 : ℕ) : ℚ)) (b := 2 * hB r H) (c := cB r H)
    g₅ g₆ g₇ g₈
    (by show MatAt w x₃.mem (x₃.regs (natBank _ FillW.pu)) _ F₂; rw [g₁]
        exact RatVec.matAt_mono (a_U.mono_mem hm₃) (by omega))
    (fun n hn => by
      show RatAt w x₃.mem (x₃.mem (x₃.regs (natBank _ FillW.pe) + n)) _ F₂
      rw [g₂, hm₃ _ (by have := a_pE; omega)]
      exact ((a_EI n hn).1.mono_mem hm₃).mono (by omega))
    (by show x₃.regs (natBank _ FillW.pe) + _ ≤ F₂; rw [g₂]; omega)
    (fun n hn => by
      show x₃.mem (x₃.regs (natBank _ FillW.pi) + n) = _ ∧ _
      rw [g₃, hm₃ _ (by have := a_pI; omega)]
      exact ⟨(a_EI n hn).2.1, (a_EI n hn).2.2⟩)
    (by show x₃.regs (natBank _ FillW.pi) + _ ≤ F₂; rw [g₃]; omega)
    (by show RatAt w x₃.mem (x₃.regs (natBank _ FillW.ps)) _ F₂; rw [g₄, em₃]; exact b_S)
    hEb hUb hcs (hfits _ (by omega)))
    renamed (natBank_injective _) with y₃
      ⟨⟨hM₃, hQ₃, hMQ₃, hh₀, hh₁, hent₃, hF0₃, hF₃, hmem₃, -, -, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃r⟩ : ∃ F', y₃.regs (natBank (k := 97) (n := 139) (by norm_num) FillW.frontier)
      = F' := ⟨_, rfl⟩
  rw [hF₃r] at hMQ₃ hent₃ hF0₃ hF₃
  have hM₃' : y₃.regs fResM = F₂ := hM₃
  have hQ₃' : y₃.regs fResQ = F₂ + 2 + r * blockDim (ldl Q).2 := hQ₃
  have hF₃' : y₃.regs fFrontier = F₃ := hF₃r
  have k₃ : ∀ q : Fin 139, 118 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  have y₃pS : y₃.regs pS = PS := by rw [k₃ pS (by decide)]; subst hx₃; wram_simp [hPS]
  wram_exec [hM₃', hQ₃', hF₃', y₃pS]
  have hmat : (Matrix.of fun (j : Fin r) (n : Fin (blockDim (ldl Q).2)) =>
      FillW.val (ldl Q).1 (evF (ldl Q).2) (ivF (ldl Q).2)
        ((ldlDen (ldl Q).1 (ldl Q).2 : ℕ) : ℚ) j n) =
      (gramRealize Q).M.map (Int.cast : ℤ → ℚ) := by
    ext j n
    exact val_eq_intBasis (ldl Q).1 (ldl Q).2 j n
  have hm₃₂ : ∀ a < F₂, y₃.mem a = x₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  refine ⟨by unfold time; omega, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp
    have hN : (gramRealize Q).N = blockDim (ldl Q).2 := rfl
    refine intMatTableAt_of_cells (by rw [hN]; omega) hh₀ hh₁ fun j n => ?_
    have h := hent₃ j n
    have e := val_eq_intBasis (ldl Q).1 (ldl Q).2 j n
    rw [e, Rat.num_intCast] at h
    exact h
  · wram_simp
    rw [← hmat]; exact hMQ₃
  · wram_simp
    exact (b_S.mono_mem hm₃₂).mono (by omega)
  · wram_simp
    rw [hmem₃ a (by omega), em₃, b_mem a (by omega), a_mem a ha]
  · wram_simp
    rw [k₃ beta (by decide)]; subst hx₃; wram_simp [c_beta]
  · wram_simp
    rw [k₃ half (by decide)]; subst hx₃; wram_simp [c_half]
  · wram_simp
    rw [k₃ pq (by decide), show x₃.regs pq = x₂.regs pq by subst hx₃; wram_simp,
      kx₂ pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), a_pq]

/-- **The integer realization on renamed registers.** `GramRealizeW.exec` for the program run on
the registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {rr w : ℕ} (g : Fin 139 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H f : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hpq : MatAt w x.mem (x.regs (g pq)) Q f) (hfit : Fits w (f + alloc r H)) :
    ∃ y, ExecWithin w (program.rename g) x y (time r H) ∧
      IntMatTableAt w y.mem (y.regs (g resM)) (gramRealize Q).M (y.regs (g frontier)) ∧
      MatAt w y.mem (y.regs (g resQ)) ((gramRealize Q).M.map (Int.cast : ℤ → ℚ))
        (y.regs (g frontier)) ∧
      RatAt w y.mem (y.regs (g resS)) ((gramRealize Q).s : ℚ) (y.regs (g frontier)) ∧
      f ≤ y.regs (g resM) ∧ f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc r H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pq) = x.regs (g pq) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hQ hH hbeta hhalf hf hpq hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end GramRealizeW

end SingleExponentialLIP.WordRAM
