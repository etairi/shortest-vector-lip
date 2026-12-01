import ShortestVectorLIP.WordRAM.LLL.LLLW1

/-!
# The integral reduction algorithm on the word RAM, II: vector routines

Word-RAM routines on arrays of pointer cells, used by the integral version of the basis reduction
algorithm of [LLL82, §1] (`ShortestVectorLIP.LLL.lllInt`). They prove no numbered lemma of the
paper. All four programs have `80` registers: the bank `0, …, 56` for the integer routines, and
their own registers from `57` on, with the radix in `57`, the half width in `58` and the frontier
in `59`.

* `LLLAxpyW.program`: for `N` target cells `T + i` and `N` source cells `S + i`, replace the target
  `u_i` by `u_i − r v_i` (`IntMul`, `IntSub`), writing the pointer of the new integer into the
  target cell. This is `(*)` on a row of the basis or of `λ`.
* `LLLSwapW.program`: exchange the contents of `N` cells at `A` with those of `N` cells at `B` (rows
  of the basis and of `λ` in the exchange).
* `LLLDotW.program`: `∑_{c < N} a_c b_c` (`IntMul`, `IntAdd`) from an accumulator holding `0`
  (the inner products of the initialization and of `maxNormSq`).
* `LLLFillW.program`: write the same pointer into `N` cells (the initial `λ` and `d`).

Targets lie in the table region `[lo, hi)` and every integer avoids it (`IntOut`), so writing a
target never changes an integer, and the frame conditions say which cells below the frontier may
change.

## Costs

For integers below `2 ^ K` in absolute value, one entry of `LLLAxpyW` or `LLLDotW` costs at most
`cellTime K = 150 (K + 1)²` instructions and `cellAlloc K = 5 (K + 1)` cells (one product with at
most `2 K` digits and one sum or difference), so `N` entries cost `N (cellTime K + 5) + 5`
instructions and `N cellAlloc K` cells. `LLLSwapW` costs `9 N + 4` and `LLLFillW` `5 N + 4`
instructions, without allocating.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Costs of one entry -/

namespace LLLVec

/-- The instruction bound of one entry (a product and a sum or difference), for integers below
`2 ^ K`. -/
def cellTime (K : ℕ) : ℕ := 150 * (K + 1) ^ 2

/-- The cells allocated by one entry. -/
def cellAlloc (K : ℕ) : ℕ := 5 * (K + 1)

/-- The instruction bound of `N` entries. -/
def time (N K : ℕ) : ℕ := N * (cellTime K + 5) + 5

/-- The cells allocated by `N` entries. -/
def alloc (N K : ℕ) : ℕ := N * cellAlloc K

/-- One entry (a product and a difference) fits the instruction bound of an entry. -/
theorem cell_time_le {K la lb lc ld : ℕ} (h₁ : la ≤ K) (h₂ : lb ≤ K) (h₃ : lc ≤ K)
    (h₄ : ld ≤ 2 * K) : IntMul.time la lb + IntSub.time lc ld + 20 ≤ cellTime K := by
  unfold IntMul.time IntSub.time cellTime
  have e₁ : 13 * la * lb = 13 * (la * lb) := by ring
  have e₂ : la * lb ≤ K * K := Nat.mul_le_mul h₁ h₂
  have e₅ : 150 * (K + 1) ^ 2 = 150 * (K * K) + 300 * K + 150 := by ring
  omega

/-- One entry fits the cell bound of an entry. -/
theorem cell_alloc_le {K la lb lc ld : ℕ} (h₁ : la ≤ K) (h₂ : lb ≤ K) (h₃ : lc ≤ K)
    (h₄ : ld ≤ 2 * K) : IntMul.alloc la lb + IntSub.alloc lc ld ≤ cellAlloc K := by
  unfold IntMul.alloc IntSub.alloc cellAlloc
  have : max lc ld ≤ 2 * K := max_le (by omega) h₄
  omega

/-- The digit counts of one entry. -/
theorem cell_digits {w : ℕ} (hw : 2 ≤ w) {K : ℕ} {r a b : ℤ} (hrK : r.natAbs < 2 ^ K)
    (haK : a.natAbs < 2 ^ K) (hbK : b.natAbs < 2 ^ K) :
    digitLen w r.natAbs ≤ K ∧ digitLen w b.natAbs ≤ K ∧ digitLen w a.natAbs ≤ K ∧
      digitLen w (r * b).natAbs ≤ 2 * K := by
  have h₁ := lll_digitLen_le hw hrK
  have h₂ := lll_digitLen_le hw hbK
  refine ⟨h₁, h₂, lll_digitLen_le hw haK, ?_⟩
  rw [Int.natAbs_mul]
  have := NatMul.digitLen_mul_le hw r.natAbs b.natAbs
  omega

end LLLVec

/-! ### `u − r v` on an array of cells -/

namespace LLLAxpyW

open LLLVec

/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mPa : Fin 80 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mPb : Fin 80 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mBeta : Fin 80 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mFrontier : Fin 80 := 28
/-- The product of `IntMul` (bank register `IntMul.res`). -/
abbrev mRes : Fin 80 := 29
/-- The minuend of `IntSub` (bank register `IntSub.pa`). -/
abbrev sPa : Fin 80 := 16
/-- The subtrahend of `IntSub` (bank register `IntSub.pb`). -/
abbrev sPb : Fin 80 := 17
/-- The radix of `IntSub` (bank register `IntSub.beta`). -/
abbrev sBeta : Fin 80 := 18
/-- The frontier of `IntSub` (bank register `IntSub.frontier`). -/
abbrev sFrontier : Fin 80 := 19
/-- The difference of `IntSub` (bank register `IntSub.res`). -/
abbrev sRes : Fin 80 := 20
/-- The radix (preserved). -/
abbrev beta : Fin 80 := 57
/-- The frontier. -/
abbrev frontier : Fin 80 := 59
/-- Constant one. -/
abbrev one : Fin 80 := 61
/-- The index `i`. -/
abbrev idx : Fin 80 := 62
/-- Address scratch. -/
abbrev addr : Fin 80 := 63
/-- Input: the first target cell `T` (preserved). -/
abbrev tgt : Fin 80 := 64
/-- Input: the first source cell `S` (preserved). -/
abbrev src : Fin 80 := 65
/-- Input: the number `N` of cells (preserved). -/
abbrev len : Fin 80 := 66
/-- Input: the pointer to the multiplier `r` (preserved). -/
abbrev pr : Fin 80 := 67
/-- The pointer to the source `v_i`. -/
abbrev ps : Fin 80 := 68
/-- The pointer to the target `u_i`. -/
abbrev pt : Fin 80 := 69
/-- The pointer to `r v_i`. -/
abbrev prod : Fin 80 := 70
/-- The pointer to the new target `u_i − r v_i`. -/
abbrev val : Fin 80 := 71

/-- The new target `u_i − r v_i` (`IntMul`, `IntSub`). -/
def cellCompute : Code .standard 80 := ram[
  addr ← src + idx; ps ← *addr;
  mPa ← pr; mPb ← ps; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  prod ← mRes; frontier ← mFrontier;
  addr ← tgt + idx; pt ← *addr;
  sPa ← pt; sPb ← prod; sBeta ← beta; sFrontier ← frontier;
  ⟪IntSub.program.rename (natBank (by norm_num))⟫;
  val ← sRes; frontier ← sFrontier ]

/-- One entry: the new target and its pointer cell. -/
def cellBody : Code .standard 80 := ram[ ⟪cellCompute⟫; addr ← tgt + idx; *addr ← val; idx ← idx + one ]

/-- The loop over the entries. -/
def loop : Code .standard 80 := .loop (.lt idx len) cellBody

/-- **`u − r v`**: replace every target `u_i` by `u_i − r v_i`, `i < N`. -/
def program : Code .standard 80 := ram[ one ← #1; idx ← #0; ⟪loop⟫ ]

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 80} (hq : 57 ≤ q.val) :
    q ≠ mPa ∧ q ≠ mPb ∧ q ≠ mBeta ∧ q ≠ mFrontier ∧ q ≠ sPa ∧ q ≠ sPb ∧ q ≠ sBeta ∧
      q ≠ sFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **One new target.** -/
private theorem cellCompute_exec {w : ℕ} (hw : 2 ≤ w) {K F : ℕ} {r a b : ℤ} (y : Data 80)
    (hybeta : y.regs beta = radix w) (hyF : y.regs frontier = F) {Pa Pb : ℕ}
    (hPa : y.mem (y.regs tgt + y.regs idx) = Pa) (hPb : y.mem (y.regs src + y.regs idx) = Pb)
    (hTF : y.regs tgt + y.regs idx < F) (hSF : y.regs src + y.regs idx < F)
    (ha : IntAt w y.mem Pa a F) (hb : IntAt w y.mem Pb b F)
    (hr : IntAt w y.mem (y.regs pr) r F)
    (haK : a.natAbs < 2 ^ K) (hbK : b.natAbs < 2 ^ K) (hrK : r.natAbs < 2 ^ K)
    (hfit : Fits w (F + cellAlloc K)) :
    ∃ z, ExecWithin w cellCompute y z (cellTime K) ∧ F ≤ z.regs val ∧
      IntAt w z.mem (z.regs val) (a - r * b) (z.regs frontier) ∧
      z.regs frontier ≤ F + cellAlloc K ∧ (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ q : Fin 80, 57 ≤ q.val → q ≠ addr → q ≠ ps → q ≠ pt → q ≠ prod → q ≠ val →
        q ≠ frontier → z.regs q = y.regs q := by
  obtain ⟨hla, hlb, hlc, hld⟩ := cell_digits hw hrK haK hbK
  have hA := cell_alloc_le hla hlb hlc hld
  have hT := cell_time_le hla hlb hlc hld
  obtain ⟨Pr, hPr⟩ : ∃ p, y.regs pr = p := ⟨_, rfl⟩
  obtain ⟨Tg, hTg⟩ : ∃ p, y.regs tgt = p := ⟨_, rfl⟩
  obtain ⟨Sr, hSr⟩ : ∃ p, y.regs src = p := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hTg, hj] at hPa hTF
  rw [hSr, hj] at hPb hSF
  rw [hPr] at hr
  have hfa : Fits w (Tg + j) := hfit.of_le (by omega)
  have hfb : Fits w (Sr + j) := hfit.of_le (by omega)
  unfold cellCompute
  wram_exec [hSr, hj, hPb, hPr, hybeta, hyF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntMul.exec hw (y₁.comap (natBank (k := 36) (n := 80) (by norm_num)))
    (z₁ := r) (z₂ := b) (f := F)
    (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs mFrontier = F; subst hy₁; wram_simp [hyF])
    (by show IntAt w y₁.mem (y₁.regs mPa) r F; rw [em₁]; subst hy₁; wram_simp [hPr]; exact hr)
    (by show IntAt w y₁.mem (y₁.regs mPb) b F; rw [em₁]; subst hy₁; wram_simp; exact hb)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs mRes = F := hres₂
  replace hint₂ : IntAt w y₂.mem F (r * b) F₂ := hF₂ ▸ hint₂
  replace hhi₂ : F₂ ≤ F + IntMul.alloc (digitLen w r.natAbs) (digitLen w b.natAbs) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < F, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 80, 36 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hFF₂ : F < F₂ := hint₂.lt
  have k₂ : y₂.regs tgt = Tg ∧ y₂.regs idx = j ∧ y₂.regs beta = radix w := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hTg, hj, hybeta])
  obtain ⟨k₂t, k₂j, k₂beta⟩ := k₂
  have hPa₂ : y₂.mem (Tg + j) = Pa := by rw [hm₂ _ hTF, hPa]
  wram_exec [hres₂, hF₂, k₂t, k₂j, hPa₂, k₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have a₁ : y₃.regs sBeta = radix w := by subst hy₃; wram_simp [k₂beta]
  have a₂ : y₃.regs sFrontier = F₂ := by subst hy₃; wram_simp
  have a₃ : IntAt w y₃.mem (y₃.regs sPa) a F₂ := by
    rw [em₃]; subst hy₃; wram_simp
    exact (ha.mono_mem fun a' ha' => hm₂ a' ha').mono hFF₂.le
  have a₄ : IntAt w y₃.mem (y₃.regs sPb) (r * b) F₂ := by
    rw [em₃]; subst hy₃; wram_simp; exact hint₂
  wram_call (IntSub.exec hw (y₃.comap (natBank (k := 30) (n := 80) (by norm_num)))
    (z₁ := a) (z₂ := r * b) (f := F₂) a₁ a₂ a₃ a₄ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs sFrontier = F' := ⟨_, rfl⟩
  replace hres₄ : y₄.regs sRes = F₂ := hres₄
  replace hint₄ : IntAt w y₄.mem F₂ (a - r * b) F₄ := hF₄ ▸ hint₄
  replace hhi₄ : F₄ ≤ F₂ + IntSub.alloc (digitLen w a.natAbs) (digitLen w (r * b).natAbs) :=
    hF₄ ▸ hhi₄
  have hm₄ : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hmem₄ a' ha', em₃]
  have g₄ : ∀ q : Fin 80, 30 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have hthru : ∀ q : Fin 80, 57 ≤ q.val → q ≠ addr → q ≠ ps → q ≠ pt → q ≠ prod →
      q ≠ frontier → y₄.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := bank_ne hq
    rw [g₄ q (by omega)]; subst hy₃; wram_simp
    rw [g₂ q (by omega)]; subst hy₁; wram_simp
  wram_exec [hres₄, hF₄]
  refine ⟨by wram_simp; omega, by wram_simp [hF₄]; exact hint₄, by wram_simp; omega,
    fun a' ha' => ?_, fun q hq b₁ b₂ b₃ b₄ b₅ b₆ => ?_⟩
  · simp only [Data.set_mem]
    rw [hm₄ a' (by omega), hm₂ a' ha']
  · wram_simp
    exact hthru q hq b₁ b₂ b₃ b₄ b₆

/-- The registers written by the loop. -/
def loopRegs : List (Fin 80) := [idx, addr, ps, pt, prod, val, frontier]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 80) : Prop :=
  ∀ q : Fin 80, 57 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant after `j` entries: the targets `i < j` hold `u_i − r v_i`, the others and all
memory below `F₀` outside the targets are those of `M₀`. -/
def LoopInv (w : ℕ) (T N : ℕ) (u v : ℕ → ℤ) (r : ℤ) (lo hi F₀ E : ℕ) (M₀ : ℕ → ℕ)
    (x₀ : Data 80) (j : ℕ) (y : Data 80) : Prop :=
  Frozen x₀ y ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * E ∧
    (∀ a < F₀, (a < T ∨ T + N ≤ a) → y.mem a = M₀ a) ∧
    (∀ i < N, j ≤ i → y.mem (T + i) = M₀ (T + i)) ∧
    ∀ i < j, IntOut w y.mem (y.mem (T + i)) (u i - r * v i) lo hi (y.regs frontier)

/-- **One entry** keeps the invariant. -/
private theorem cell_step {w : ℕ} (hw : 2 ≤ w) {T Sr N K lo hi F₀ Pr : ℕ} {u v : ℕ → ℤ} {r : ℤ}
    {M₀ : ℕ → ℕ} {x₀ : Data 80}
    (hx₀t : x₀.regs tgt = T) (hx₀s : x₀.regs src = Sr) (hx₀r : x₀.regs pr = Pr)
    (hx₀beta : x₀.regs beta = radix w) (hx₀one : x₀.regs one = 1)
    (hlo : lo ≤ T) (hThi : T + N ≤ hi) (hShi : Sr + N ≤ hi) (hdisj : Sr + N ≤ T ∨ T + N ≤ Sr)
    (hhiF : hi ≤ F₀)
    (hu : ∀ i < N, IntOut w M₀ (M₀ (T + i)) (u i) lo hi F₀)
    (hv : ∀ i < N, IntOut w M₀ (M₀ (Sr + i)) (v i) lo hi F₀)
    (hr : IntOut w M₀ Pr r lo hi F₀)
    (huK : ∀ i < N, (u i).natAbs < 2 ^ K) (hvK : ∀ i < N, (v i).natAbs < 2 ^ K)
    (hrK : r.natAbs < 2 ^ K) (hfit : Fits w (F₀ + N * cellAlloc K)) (y : Data 80)
    (hy : LoopInv w T N u v r lo hi F₀ (cellAlloc K) M₀ x₀ (y.regs idx) y)
    (hj : y.regs idx < N) :
    ∃ z, ExecWithin w cellBody y z (cellTime K + 3) ∧
      LoopInv w T N u v r lo hi F₀ (cellAlloc K) M₀ x₀ (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hyU, hyD⟩ := hy
  obtain ⟨j, hjv⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hjv] at hj hyF hyU hyD ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hyD
  have hyt : y.regs tgt = T := (hfz tgt (by decide) (by decide)).trans hx₀t
  have hys : y.regs src = Sr := (hfz src (by decide) (by decide)).trans hx₀s
  have hyr : y.regs pr = Pr := (hfz pr (by decide) (by decide)).trans hx₀r
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hTF : ∀ a < F₀, (a < lo ∨ hi ≤ a) → y.mem a = M₀ a := fun a ha h =>
    hyM a ha (by omega)
  have hout : ∀ {P : ℕ} {z : ℤ}, IntOut w M₀ P z lo hi F₀ → IntAt w y.mem P z Fy := fun h =>
    ((h.frame hTF (by omega)).mono hF₀y).intAt (by omega)
  have hPa : y.mem (T + j) = M₀ (T + j) := hyU j hj le_rfl
  have hPb : y.mem (Sr + j) = M₀ (Sr + j) := hyM _ (by omega) (by omega)
  have hnext : (j + 1) * cellAlloc K ≤ N * cellAlloc K := Nat.mul_le_mul_right _ hj
  have hstep : (j + 1) * cellAlloc K = j * cellAlloc K + cellAlloc K := by ring
  have hfT : Fits w (T + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  unfold cellBody
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (cellCompute_exec hw (K := K) (F := Fy) (r := r) (a := u j) (b := v j) y hybeta hFy
    (Pa := M₀ (T + j)) (Pb := M₀ (Sr + j)) (by rw [hyt, hjv, hPa]) (by rw [hys, hjv, hPb])
    (by rw [hyt, hjv]; omega) (by rw [hys, hjv]; omega)
    (hout (hu j hj)) (hout (hv j hj)) (by rw [hyr]; exact hout hr)
    (huK j hj) (hvK j hj) hrK (hfit.of_le (by omega)))
    with z₁ ⟨hval₁, hint₁, hF₁', hm₁, hr₁⟩
  obtain ⟨P₁, hP₁⟩ : ∃ p, z₁.regs val = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F, z₁.regs frontier = F := ⟨_, rfl⟩
  rw [hP₁, hF₁e] at hint₁
  rw [hP₁] at hval₁
  rw [hF₁e] at hF₁'
  have hPF : P₁ < F₁ := hint₁.lt
  have hthr : ∀ q : Fin 80, 57 ≤ q.val → q ∉ loopRegs → z₁.regs q = y.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨-, b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    exact hr₁ q hq b₁ b₂ b₃ b₄ b₅ b₆
  have k₁t : z₁.regs tgt = T := by rw [hthr tgt (by decide) (by decide), hyt]
  have k₁j : z₁.regs idx = j := by
    rw [hr₁ idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hjv]
  have k₁one : z₁.regs one = 1 := by rw [hthr one (by decide) (by decide), hyone]
  wram_exec [k₁t, k₁j, hP₁, k₁one]
  have hzm : ∀ a, a ≠ T + j → (((z₁.set addr (T + j)).write (T + j) P₁).set idx (j + 1)).mem a =
      z₁.mem a := fun a ha => by
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne ha]
  have hzT : (((z₁.set addr (T + j)).write (T + j) P₁).set idx (j + 1)).mem (T + j) = P₁ := by
    simp only [Data.set_mem, Data.write_mem, Function.update_self]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha h => ?_, fun i hi hji => ?_, fun i hi => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₀, b₁, -, -, -, -, -⟩ := hS'
    wram_simp
    rw [hthr q hq hS, hfz q hq hS]
  · rw [hzm a (by omega), hm₁ a (by omega), hyM a ha h]
  · rw [hzm (T + i) (by omega), hm₁ _ (by omega), hyU i hi (by omega)]
  · have hzF : (((z₁.set addr (T + j)).write (T + j) P₁).set idx (j + 1)).regs frontier = F₁ := by
      wram_simp [hF₁e]
    rw [hzF]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hzm (T + i) (by omega), hm₁ _ (by omega)]
      have h := hyD i hlt
      refine (h.frame (fun a ha ha' => ?_) (by omega)).mono (by omega)
      rw [hzm a (by omega), hm₁ a ha]
    · rw [hzT]
      exact IntOut.new (hint₁.frame fun a ha _ => hzm a (by omega)) (by omega)

/-- **`u − r v` on the word RAM.** For `N` target cells at `T` holding pointers to `u_i` and `N`
source cells at `S` holding pointers to `v_i`, all in the table region `[lo, hi)` and disjoint,
and the multiplier `r` at `pr`, all integers avoiding the table region and below `2 ^ K` in
absolute value, the program replaces every `u_i` by a new integer `u_i − r v_i` at or above the
frontier `F ≥ hi` and writes its pointer into the target cell, within `time N K` instructions and
`alloc N K` cells. Memory below `F` outside the targets is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {T Sr N K lo hi F : ℕ} {u v : ℕ → ℤ} {r : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (ht : x.regs tgt = T)
    (hs : x.regs src = Sr) (hN : x.regs len = N)
    (hlo : lo ≤ T) (hThi : T + N ≤ hi) (hShi : Sr + N ≤ hi) (hdisj : Sr + N ≤ T ∨ T + N ≤ Sr)
    (hhiF : hi ≤ F)
    (hu : ∀ i < N, IntOut w x.mem (x.mem (T + i)) (u i) lo hi F)
    (hv : ∀ i < N, IntOut w x.mem (x.mem (Sr + i)) (v i) lo hi F)
    (hr : IntOut w x.mem (x.regs pr) r lo hi F)
    (huK : ∀ i < N, (u i).natAbs < 2 ^ K) (hvK : ∀ i < N, (v i).natAbs < 2 ^ K)
    (hrK : r.natAbs < 2 ^ K) (hfit : Fits w (F + alloc N K)) :
    ∃ y, ExecWithin w program x y (time N K) ∧
      (∀ i < N, IntOut w y.mem (y.mem (T + i)) (u i - r * v i) lo hi (y.regs frontier)) ∧
      (∀ a < F, (a < T ∨ T + N ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc N K := by
  unfold LLLVec.alloc at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs one = 1 ∧ x₀.regs idx = 0 ∧ x₀.regs tgt = T ∧ x₀.regs src = Sr ∧
      x₀.regs len = N ∧ x₀.regs beta = radix w ∧ x₀.regs frontier = F ∧ x₀.regs pr = x.regs pr := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [ht, hs, hN, hbeta, hf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := e
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hI : LoopInv w T N u v r lo hi F (cellAlloc K) x.mem x₀ (x₀.regs idx) x₀ := by
    rw [e₂]
    refine ⟨fun _ _ _ => rfl, by rw [e₇], by rw [e₇]; omega, fun a _ _ => by rw [em₀],
      fun i _ _ => by rw [em₀], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := N)
    (T := cellTime K + 3) (body := cellBody)
    (fun j y => LoopInv w T N u v r lo hi F (cellAlloc K) x.mem x₀ j y)
    (fun y hy => (hy.1 len (by decide) (by decide)).trans e₅)
    (fun y hy hj => cell_step hw e₃ e₄ e₈ e₆ e₁ hlo hThi hShi hdisj hhiF hu hv hr huK hvK hrK
      hfit y hy hj)
    (by omega) hI
  rw [e₂, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, hyF₁, hyF₂, hyM, -, hyD⟩ := hyI
  have ht' : N * (cellTime K + 3 + 2) = N * (cellTime K + 5) := by ring
  exact ⟨by unfold time; omega, hyD, hyM, hyF₁, hyF₂⟩

/-- `LLLAxpyW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 80 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {T Sr N K lo hi F : ℕ} {u v : ℕ → ℤ} {r : ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (ht : x.regs (g tgt) = T) (hs : x.regs (g src) = Sr) (hN : x.regs (g len) = N)
    (hlo : lo ≤ T) (hThi : T + N ≤ hi) (hShi : Sr + N ≤ hi) (hdisj : Sr + N ≤ T ∨ T + N ≤ Sr)
    (hhiF : hi ≤ F)
    (hu : ∀ i < N, IntOut w x.mem (x.mem (T + i)) (u i) lo hi F)
    (hv : ∀ i < N, IntOut w x.mem (x.mem (Sr + i)) (v i) lo hi F)
    (hr : IntOut w x.mem (x.regs (g pr)) r lo hi F)
    (huK : ∀ i < N, (u i).natAbs < 2 ^ K) (hvK : ∀ i < N, (v i).natAbs < 2 ^ K)
    (hrK : r.natAbs < 2 ^ K) (hfit : Fits w (F + alloc N K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N K) ∧
      (∀ i < N, IntOut w y.mem (y.mem (T + i)) (u i - r * v i) lo hi (y.regs (g frontier))) ∧
      (∀ a < F, (a < T ∨ T + N ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc N K ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf ht hs hN hlo hThi hShi hdisj hhiF hu
      hv hr huK hvK hrK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end LLLAxpyW

/-! ### Exchanging two arrays of cells -/

namespace LLLSwapW

/-- Constant one. -/
abbrev one : Fin 80 := 61
/-- The index `i`. -/
abbrev idx : Fin 80 := 62
/-- The address `A + i`. -/
abbrev addr : Fin 80 := 63
/-- Input: the first array `A` (preserved). -/
abbrev pa : Fin 80 := 64
/-- Input: the second array `B` (preserved). -/
abbrev pb : Fin 80 := 65
/-- Input: the number `N` of cells (preserved). -/
abbrev len : Fin 80 := 66
/-- The cell `A + i`. -/
abbrev va : Fin 80 := 67
/-- The cell `B + i`. -/
abbrev vb : Fin 80 := 68
/-- The address `B + i`. -/
abbrev addr2 : Fin 80 := 69

/-- Exchange the cells `A + i` and `B + i`. -/
def body : Code .standard 80 := ram[
  addr ← pa + idx; va ← *addr; addr2 ← pb + idx; vb ← *addr2;
  *addr ← vb; *addr2 ← va; idx ← idx + one ]

/-- The loop over the cells. -/
def loop : Code .standard 80 := .loop (.lt idx len) body

/-- **Exchange** the `N` cells at `A` with the `N` cells at `B`. -/
def program : Code .standard 80 := ram[ one ← #1; idx ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := 9 * N + 4

/-- The invariant after `j` cells. -/
def LoopInv (A B N : ℕ) (M₀ : ℕ → ℕ) (j : ℕ) (y : Data 80) : Prop :=
  y.regs pa = A ∧ y.regs pb = B ∧ y.regs len = N ∧ y.regs one = 1 ∧
    (∀ i < j, y.mem (A + i) = M₀ (B + i) ∧ y.mem (B + i) = M₀ (A + i)) ∧
    ∀ a, (a < A ∨ A + j ≤ a) → (a < B ∨ B + j ≤ a) → y.mem a = M₀ a

/-- **Exchange on the word RAM.** For disjoint arrays of `N` cells at `A` and `B`, the program
exchanges their contents within `9 N + 4` instructions; no other cell changes. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {A B N : ℕ} (ha : x.regs pa = A)
    (hb : x.regs pb = B) (hN : x.regs len = N) (hdisj : A + N ≤ B ∨ B + N ≤ A)
    (hfa : Fits w (A + N)) (hfb : Fits w (B + N)) :
    ∃ y, ExecWithin w program x y (time N) ∧
      (∀ i < N, y.mem (A + i) = x.mem (B + i) ∧ y.mem (B + i) = x.mem (A + i)) ∧
      ∀ a, (a < A ∨ A + N ≤ a) → (a < B ∨ B + N ≤ a) → y.mem a = x.mem a := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have hI : LoopInv A B N x.mem (x₀.regs idx) x₀ := by
    subst hx₀
    refine ⟨by wram_simp [ha], by wram_simp [hb], by wram_simp [hN], by wram_simp, ?_, ?_⟩
    · intro i hi
      wram_simp at hi
    · intro a _ _
      wram_simp
  have hidx : x₀.regs idx = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := N)
    (T := 7) (body := body) (LoopInv A B N x.mem) (fun y hy => hy.2.2.1)
    (fun y hy hj => by
      obtain ⟨hya, hyb, hyN, hyo, hyD, hyR⟩ := hy
      obtain ⟨j, hjv⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
      rw [hjv] at hj hyD hyR ⊢
      have hfA : Fits w (A + j) := hfa.of_le (by omega)
      have hfB : Fits w (B + j) := hfb.of_le (by omega)
      have hfj : Fits w (j + 1) := hfa.of_le (by omega)
      have hAj : y.mem (A + j) = x.mem (A + j) := hyR _ (by omega) (by omega)
      have hBj : y.mem (B + j) = x.mem (B + j) := hyR _ (by omega) (by omega)
      have hAB : A + j ≠ B + j := by omega
      unfold body
      wram_exec [hya, hyb, hjv, hyo, hAj, hBj]
      have hz : ∀ a, (((((((y.set addr (A + j)).set va (x.mem (A + j))).set addr2 (B + j)).set vb
          (x.mem (B + j))).write (A + j) (x.mem (B + j))).write (B + j) (x.mem (A + j))).set idx
          (j + 1)).mem a = Function.update (Function.update y.mem (A + j) (x.mem (B + j)))
            (B + j) (x.mem (A + j)) a := fun a => rfl
      refine ⟨⟨by wram_simp [hya], by wram_simp [hyb], by wram_simp [hyN], by wram_simp [hyo],
        fun i hi => ?_, fun a h₁ h₂ => ?_⟩, by wram_simp⟩
      · rw [hz, hz]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [Function.update_of_ne (show A + i ≠ B + j by omega),
            Function.update_of_ne (show A + i ≠ A + j by omega),
            Function.update_of_ne (show B + i ≠ B + j by omega),
            Function.update_of_ne (show B + i ≠ A + j by omega)]
          exact hyD i hlt
        · rw [Function.update_of_ne hAB, Function.update_self, Function.update_self]
          exact ⟨rfl, rfl⟩
      · rw [hz, Function.update_of_ne (show a ≠ B + j by omega),
          Function.update_of_ne (show a ≠ A + j by omega)]
        exact hyR a (by omega) (by omega))
    (by omega) hI
  rw [hidx, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, -, -, -, hyD, hyR⟩ := hyI
  exact ⟨by unfold time; omega, hyD, fun a h₁ h₂ => hyR a h₁ h₂⟩

/-- `LLLSwapW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 80 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {A B N : ℕ} (ha : x.regs (g pa) = A) (hb : x.regs (g pb) = B)
    (hN : x.regs (g len) = N) (hdisj : A + N ≤ B ∨ B + N ≤ A) (hfa : Fits w (A + N))
    (hfb : Fits w (B + N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧
      (∀ i < N, y.mem (A + i) = x.mem (B + i) ∧ y.mem (B + i) = x.mem (A + i)) ∧
      (∀ a, (a < A ∨ A + N ≤ a) → (a < B ∨ B + N ≤ a) → y.mem a = x.mem a) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) ha hb hN hdisj hfa hfb)
  exact ⟨y, hy, h₁, h₂, hframe⟩

end LLLSwapW

/-! ### Filling an array of cells -/

namespace LLLFillW

/-- Constant one. -/
abbrev one : Fin 80 := 61
/-- The index `i`. -/
abbrev idx : Fin 80 := 62
/-- The address `D + i`. -/
abbrev addr : Fin 80 := 63
/-- Input: the first cell `D` (preserved). -/
abbrev dst : Fin 80 := 64
/-- Input: the number `N` of cells (preserved). -/
abbrev len : Fin 80 := 65
/-- Input: the value `V` (preserved). -/
abbrev val : Fin 80 := 66

/-- Write `V` into the cell `D + i`. -/
def body : Code .standard 80 := ram[ addr ← dst + idx; *addr ← val; idx ← idx + one ]

/-- The loop over the cells. -/
def loop : Code .standard 80 := .loop (.lt idx len) body

/-- **Fill** the `N` cells at `D` with `V`. -/
def program : Code .standard 80 := ram[ one ← #1; idx ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := 5 * N + 4

/-- The invariant after `j` cells. -/
def LoopInv (D N V : ℕ) (M₀ : ℕ → ℕ) (j : ℕ) (y : Data 80) : Prop :=
  y.regs dst = D ∧ y.regs len = N ∧ y.regs val = V ∧ y.regs one = 1 ∧
    (∀ i < j, y.mem (D + i) = V) ∧ ∀ a, (a < D ∨ D + j ≤ a) → y.mem a = M₀ a

/-- **Fill on the word RAM.** The program writes `V` into the `N` cells at `D` within `5 N + 4`
instructions; no other cell changes. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {D N V : ℕ} (hd : x.regs dst = D)
    (hN : x.regs len = N) (hV : x.regs val = V) (hfd : Fits w (D + N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ (∀ i < N, y.mem (D + i) = V) ∧
      ∀ a, (a < D ∨ D + N ≤ a) → y.mem a = x.mem a := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have hI : LoopInv D N V x.mem (x₀.regs idx) x₀ := by
    subst hx₀
    refine ⟨by wram_simp [hd], by wram_simp [hN], by wram_simp [hV], by wram_simp, ?_, ?_⟩
    · intro i hi
      wram_simp at hi
    · intro a _
      wram_simp
  have hidx : x₀.regs idx = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := N)
    (T := 3) (body := body) (LoopInv D N V x.mem) (fun y hy => hy.2.1)
    (fun y hy hj => by
      obtain ⟨hyd, hyN, hyV, hyo, hyD, hyR⟩ := hy
      obtain ⟨j, hjv⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
      rw [hjv] at hj hyD hyR ⊢
      have hfD : Fits w (D + j) := hfd.of_le (by omega)
      have hfj : Fits w (j + 1) := hfd.of_le (by omega)
      unfold body
      wram_exec [hyd, hjv, hyV, hyo]
      have hz : ∀ a, (((y.set addr (D + j)).write (D + j) V).set idx (j + 1)).mem a =
          Function.update y.mem (D + j) V a := fun a => rfl
      refine ⟨⟨by wram_simp [hyd], by wram_simp [hyN], by wram_simp [hyV], by wram_simp [hyo],
        fun i hi => ?_, fun a h => ?_⟩, by wram_simp⟩
      · rw [hz]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [Function.update_of_ne (show D + i ≠ D + j by omega)]
          exact hyD i hlt
        · rw [Function.update_self]
      · rw [hz, Function.update_of_ne (show a ≠ D + j by omega)]
        exact hyR a (by omega))
    (by omega) hI
  rw [hidx, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, -, -, -, hyD, hyR⟩ := hyI
  exact ⟨by unfold time; omega, hyD, hyR⟩

/-- `LLLFillW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 80 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {D N V : ℕ} (hd : x.regs (g dst) = D) (hN : x.regs (g len) = N)
    (hV : x.regs (g val) = V) (hfd : Fits w (D + N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ (∀ i < N, y.mem (D + i) = V) ∧
      (∀ a, (a < D ∨ D + N ≤ a) → y.mem a = x.mem a) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd hN hV hfd)
  exact ⟨y, hy, h₁, h₂, hframe⟩

end LLLFillW

/-! ### Inner products -/

namespace LLLDotW

open LLLVec

/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mPa : Fin 80 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mPb : Fin 80 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mBeta : Fin 80 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mFrontier : Fin 80 := 28
/-- The product of `IntMul` (bank register `IntMul.res`). -/
abbrev mRes : Fin 80 := 29
/-- The first summand of `IntAdd` (bank register `IntAdd.pa`). -/
abbrev sPa : Fin 80 := 16
/-- The second summand of `IntAdd` (bank register `IntAdd.pb`). -/
abbrev sPb : Fin 80 := 17
/-- The radix of `IntAdd` (bank register `IntAdd.beta`). -/
abbrev sBeta : Fin 80 := 18
/-- The frontier of `IntAdd` (bank register `IntAdd.frontier`). -/
abbrev sFrontier : Fin 80 := 19
/-- The sum of `IntAdd` (bank register `IntAdd.res`). -/
abbrev sRes : Fin 80 := 20
/-- The radix (preserved). -/
abbrev beta : Fin 80 := 57
/-- The frontier. -/
abbrev frontier : Fin 80 := 59
/-- Output: the pointer to the inner product. -/
abbrev res : Fin 80 := 60
/-- Constant one. -/
abbrev one : Fin 80 := 61
/-- The index `c`. -/
abbrev idx : Fin 80 := 62
/-- Address scratch. -/
abbrev addr : Fin 80 := 63
/-- Input: the first array `A` (preserved). -/
abbrev pa : Fin 80 := 64
/-- Input: the second array `B` (preserved). -/
abbrev pb : Fin 80 := 65
/-- Input: the number `N` of terms (preserved). -/
abbrev len : Fin 80 := 66
/-- Input: the pointer to `0`; then the pointer to the partial sum. -/
abbrev acc : Fin 80 := 67
/-- The pointer to `a_c`. -/
abbrev xa : Fin 80 := 68
/-- The pointer to `b_c`. -/
abbrev xb : Fin 80 := 69
/-- The pointer to `a_c b_c`. -/
abbrev prod : Fin 80 := 70

/-- One term: `acc ← acc + a_c b_c` (`IntMul`, `IntAdd`). -/
def body : Code .standard 80 := ram[
  addr ← pa + idx; xa ← *addr; addr ← pb + idx; xb ← *addr;
  mPa ← xa; mPb ← xb; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  prod ← mRes; frontier ← mFrontier;
  sPa ← acc; sPb ← prod; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  acc ← sRes; frontier ← sFrontier; idx ← idx + one ]

/-- The loop over the terms. -/
def loop : Code .standard 80 := .loop (.lt idx len) body

/-- **The inner product** `∑_{c < N} a_c b_c`. -/
def program : Code .standard 80 := ram[ one ← #1; idx ← #0; ⟪loop⟫; res ← acc ]

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 80} (hq : 57 ≤ q.val) :
    q ≠ mPa ∧ q ≠ mPb ∧ q ≠ mBeta ∧ q ≠ mFrontier ∧ q ≠ sPa ∧ q ≠ sPb ∧ q ≠ sBeta ∧
      q ≠ sFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop. -/
def loopRegs : List (Fin 80) := [idx, addr, xa, xb, prod, acc, frontier]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 80) : Prop :=
  ∀ q : Fin 80, 57 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant after `j` terms. -/
def LoopInv (w : ℕ) (a b : ℕ → ℤ) (lo hi F₀ E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 80) (j : ℕ)
    (y : Data 80) : Prop :=
  Frozen x₀ y ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * E ∧
    (∀ a' < F₀, y.mem a' = M₀ a') ∧
    IntOut w y.mem (y.regs acc) (∑ c ∈ Finset.range j, a c * b c) lo hi (y.regs frontier)

/-- **One term** keeps the invariant. -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {A B N K lo hi F₀ : ℕ} {a b : ℕ → ℤ}
    {M₀ : ℕ → ℕ} {x₀ : Data 80}
    (hx₀a : x₀.regs pa = A) (hx₀b : x₀.regs pb = B) (hx₀beta : x₀.regs beta = radix w)
    (hx₀one : x₀.regs one = 1) (hAF : A + N ≤ F₀) (hBF : B + N ≤ F₀) (hlohi : lo ≤ hi)
    (hhiF : hi ≤ F₀)
    (hav : ∀ c < N, IntOut w M₀ (M₀ (A + c)) (a c) lo hi F₀)
    (hbv : ∀ c < N, IntOut w M₀ (M₀ (B + c)) (b c) lo hi F₀)
    (haK : ∀ c < N, (a c).natAbs < 2 ^ K) (hbK : ∀ c < N, (b c).natAbs < 2 ^ K)
    (hsK : ∀ t ≤ N, (∑ c ∈ Finset.range t, a c * b c).natAbs < 2 ^ K)
    (hfit : Fits w (F₀ + N * cellAlloc K)) (y : Data 80)
    (hy : LoopInv w a b lo hi F₀ (cellAlloc K) M₀ x₀ (y.regs idx) y) (hj : y.regs idx < N) :
    ∃ z, ExecWithin w body y z (cellTime K) ∧
      LoopInv w a b lo hi F₀ (cellAlloc K) M₀ x₀ (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hyacc⟩ := hy
  obtain ⟨j, hjv⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hjv] at hj hyF hyacc ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hyacc
  obtain ⟨Pc, hPc⟩ : ∃ p, y.regs acc = p := ⟨_, rfl⟩
  rw [hPc] at hyacc
  have hya : y.regs pa = A := (hfz pa (by decide) (by decide)).trans hx₀a
  have hyb : y.regs pb = B := (hfz pb (by decide) (by decide)).trans hx₀b
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hout : ∀ {P : ℕ} {z : ℤ}, IntOut w M₀ P z lo hi F₀ → IntAt w y.mem P z Fy := fun h =>
    ((h.of_mem hyM (by omega)).mono hF₀y).intAt (by omega)
  have hPa : y.mem (A + j) = M₀ (A + j) := hyM _ (by omega)
  have hPb : y.mem (B + j) = M₀ (B + j) := hyM _ (by omega)
  have hS := hsK j hj.le
  obtain ⟨hla, hlb, hlc, hld⟩ := cell_digits hw (a := ∑ c ∈ Finset.range j, a c * b c) (haK j hj)
    hS (hbK j hj)
  have hA := cell_alloc_le hla hlb hlc hld
  have hT := cell_time_le hla hlb hlc hld
  have hTa : IntMul.time (digitLen w (a j).natAbs) (digitLen w (b j).natAbs) +
      IntAdd.time (digitLen w (∑ c ∈ Finset.range j, a c * b c).natAbs)
        (digitLen w (a j * b j).natAbs) + 20 ≤ cellTime K := by
    unfold IntAdd.time; unfold IntSub.time at hT; omega
  have hnext : (j + 1) * cellAlloc K ≤ N * cellAlloc K := Nat.mul_le_mul_right _ hj
  have hstep : (j + 1) * cellAlloc K = j * cellAlloc K + cellAlloc K := by ring
  have hfA : Fits w (A + j) := hfit.of_le (by omega)
  have hfB : Fits w (B + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hya, hjv, hPa, hyb, hPb, hybeta, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntMul.exec hw (y₁.comap (natBank (k := 36) (n := 80) (by norm_num)))
    (z₁ := a j) (z₂ := b j) (f := Fy)
    (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs mFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show IntAt w y₁.mem (y₁.regs mPa) (a j) Fy; rw [em₁]; subst hy₁; wram_simp
        exact hout (hav j hj))
    (by show IntAt w y₁.mem (y₁.regs mPb) (b j) Fy; rw [em₁]; subst hy₁; wram_simp
        exact hout (hbv j hj))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs mRes = Fy := hres₂
  replace hint₂ : IntAt w y₂.mem Fy (a j * b j) F₂ := hF₂ ▸ hint₂
  replace hhi₂ : F₂ ≤ Fy + IntMul.alloc (digitLen w (a j).natAbs) (digitLen w (b j).natAbs) :=
    hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < Fy, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 80, 36 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hFF₂ : Fy < F₂ := hint₂.lt
  have k₂ : y₂.regs acc = Pc ∧ y₂.regs beta = radix w := by
    refine ⟨?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hPc, hybeta])
  obtain ⟨k₂acc, k₂beta⟩ := k₂
  wram_exec [hres₂, hF₂, k₂acc, k₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have a₁ : y₃.regs sBeta = radix w := by subst hy₃; wram_simp [k₂beta]
  have a₂ : y₃.regs sFrontier = F₂ := by subst hy₃; wram_simp
  have a₃ : IntAt w y₃.mem (y₃.regs sPa) (∑ c ∈ Finset.range j, a c * b c) F₂ := by
    rw [em₃]; subst hy₃; wram_simp
    exact ((hyacc.intAt (by omega)).mono_mem fun a' ha' => hm₂ a' ha').mono hFF₂.le
  have a₄ : IntAt w y₃.mem (y₃.regs sPb) (a j * b j) F₂ := by
    rw [em₃]; subst hy₃; wram_simp; exact hint₂
  wram_call (IntAdd.exec hw (y₃.comap (natBank (k := 30) (n := 80) (by norm_num)))
    (z₁ := ∑ c ∈ Finset.range j, a c * b c) (z₂ := a j * b j) (f := F₂) a₁ a₂ a₃ a₄
    (hfit.of_le (by unfold IntAdd.alloc; unfold IntSub.alloc at hA; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs sFrontier = F' := ⟨_, rfl⟩
  replace hres₄ : y₄.regs sRes = F₂ := hres₄
  replace hint₄ : IntAt w y₄.mem F₂ ((∑ c ∈ Finset.range j, a c * b c) + a j * b j) F₄ :=
    hF₄ ▸ hint₄
  replace hhi₄ : F₄ ≤ F₂ + IntAdd.alloc (digitLen w (∑ c ∈ Finset.range j, a c * b c).natAbs)
      (digitLen w (a j * b j).natAbs) := hF₄ ▸ hhi₄
  have hm₄ : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hmem₄ a' ha', em₃]
  have g₄ : ∀ q : Fin 80, 30 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have hthru : ∀ q : Fin 80, 57 ≤ q.val → q ∉ loopRegs → y₄.regs q = y.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := bank_ne hq
    rw [g₄ q (by omega)]; subst hy₃; wram_simp
    rw [g₂ q (by omega)]; subst hy₁; wram_simp
  have k₄j : y₄.regs idx = j := by
    rw [g₄ idx (by decide)]; subst hy₃; wram_simp
    rw [g₂ idx (by decide)]; subst hy₁; wram_simp [hjv]
  have k₄one : y₄.regs one = 1 := by rw [hthru one (by decide) (by decide), hyone]
  have hF₂F₄ : F₂ < F₄ := hint₄.lt
  unfold IntAdd.alloc at hhi₄
  unfold IntMul.alloc at hhi₂
  unfold IntSub.alloc at hA
  unfold IntMul.alloc at hA
  wram_exec [hres₄, hF₄, k₄j, k₄one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega, fun a' ha' => ?_, ?_⟩,
    by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, -, -, -, -, b₆, b₇⟩ := hS'
    wram_simp
    rw [hthru q hq hS, hfz q hq hS]
  · simp only [Data.set_mem]
    rw [hm₄ a' (by omega), hm₂ a' (by omega), hyM a' ha']
  · wram_simp [hF₄]
    rw [Finset.sum_range_succ]
    exact IntOut.new hint₄ (by omega)

/-- **The inner product on the word RAM.** For `N` cells at `A` and `N` cells at `B` holding
pointers to `a_c` and `b_c`, and a pointer to `0` in `acc`, all integers avoiding `[lo, hi)`, and
the factors and the partial sums below `2 ^ K` in absolute value, the program leaves in `res` a
pointer to `∑_{c < N} a_c b_c`, within `time N K` instructions and `alloc N K` cells. Memory below
the frontier `F` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {A B N K lo hi F : ℕ} {a b : ℕ → ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (ha : x.regs pa = A)
    (hb : x.regs pb = B) (hN : x.regs len = N) (hAF : A + N ≤ F) (hBF : B + N ≤ F)
    (hlohi : lo ≤ hi) (hhiF : hi ≤ F)
    (hav : ∀ c < N, IntOut w x.mem (x.mem (A + c)) (a c) lo hi F)
    (hbv : ∀ c < N, IntOut w x.mem (x.mem (B + c)) (b c) lo hi F)
    (hacc : IntOut w x.mem (x.regs acc) 0 lo hi F)
    (haK : ∀ c < N, (a c).natAbs < 2 ^ K) (hbK : ∀ c < N, (b c).natAbs < 2 ^ K)
    (hsK : ∀ t ≤ N, (∑ c ∈ Finset.range t, a c * b c).natAbs < 2 ^ K)
    (hfit : Fits w (F + alloc N K)) :
    ∃ y, ExecWithin w program x y (time N K) ∧
      IntOut w y.mem (y.regs res) (∑ c ∈ Finset.range N, a c * b c) lo hi (y.regs frontier) ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧ F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc N K := by
  unfold LLLVec.alloc at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs one = 1 ∧ x₀.regs idx = 0 ∧ x₀.regs pa = A ∧ x₀.regs pb = B ∧
      x₀.regs len = N ∧ x₀.regs beta = radix w ∧ x₀.regs frontier = F ∧
      x₀.regs acc = x.regs acc := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [ha, hb, hN, hbeta, hf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := e
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hI : LoopInv w a b lo hi F (cellAlloc K) x.mem x₀ (x₀.regs idx) x₀ := by
    rw [e₂]
    refine ⟨fun _ _ _ => rfl, by rw [e₇], by rw [e₇]; omega, fun a _ => by rw [em₀], ?_⟩
    rw [e₈, e₇, em₀, Finset.sum_range_zero]
    exact hacc
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := N)
    (T := cellTime K) (body := body)
    (fun j y => LoopInv w a b lo hi F (cellAlloc K) x.mem x₀ j y)
    (fun y hy => (hy.1 len (by decide) (by decide)).trans e₅)
    (fun y hy hj => body_step hw e₃ e₄ e₆ e₁ hAF hBF hlohi hhiF hav hbv haK hbK hsK hfit y hy hj)
    (by omega) hI
  rw [e₂, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, hyF₁, hyF₂, hyM, hyacc⟩ := hyI
  have ht' : N * (cellTime K + 2) ≤ N * (cellTime K + 5) := Nat.mul_le_mul_left _ (by omega)
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hyacc,
    fun a' ha' => by wram_simp; exact hyM a' ha', by wram_simp; exact hyF₁,
    by wram_simp; exact hyF₂⟩

/-- `LLLDotW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 80 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {A B N K lo hi F : ℕ} {a b : ℕ → ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (ha : x.regs (g pa) = A) (hb : x.regs (g pb) = B) (hN : x.regs (g len) = N)
    (hAF : A + N ≤ F) (hBF : B + N ≤ F) (hlohi : lo ≤ hi) (hhiF : hi ≤ F)
    (hav : ∀ c < N, IntOut w x.mem (x.mem (A + c)) (a c) lo hi F)
    (hbv : ∀ c < N, IntOut w x.mem (x.mem (B + c)) (b c) lo hi F)
    (hacc : IntOut w x.mem (x.regs (g acc)) 0 lo hi F)
    (haK : ∀ c < N, (a c).natAbs < 2 ^ K) (hbK : ∀ c < N, (b c).natAbs < 2 ^ K)
    (hsK : ∀ t ≤ N, (∑ c ∈ Finset.range t, a c * b c).natAbs < 2 ^ K)
    (hfit : Fits w (F + alloc N K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N K) ∧
      IntOut w y.mem (y.regs (g res)) (∑ c ∈ Finset.range N, a c * b c) lo hi
        (y.regs (g frontier)) ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧ F ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ F + alloc N K ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf ha hb hN hAF hBF hlohi hhiF hav hbv
      hacc haK hbK hsK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end LLLDotW

end ShortestVectorLIP.WordRAM
