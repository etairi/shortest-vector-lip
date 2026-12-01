import ShortestVectorLIP.WordRAM.LLL.LLLW2

/-!
# The integral reduction algorithm on the word RAM, III: recurrences and the Lovász test

Three more routines of the integral version of the basis reduction algorithm of [LLL82, §1]
(`ShortestVectorLIP.LLL.lllInt`), on the `80`-register file of `LLLW2.lean` (radix in `57`, half
width in `58`, frontier in `59`, result in `60`). They prove no numbered lemma of the paper.

* `LLLRecW.program`: the recurrence `u_{l+1} = (d_{l+1} u_l − a_l b_l) / d_l`, `l < N`, from `u_0`
  (`lllRec`), with `LLLEntryW` (`BareissEntry.program`) for each step. With `a, b` two rows of
  `λ`, it is the recurrence `initU` of the initialization ([LLL82, remark after (1.29)]).
* `LLLTailW.program`: the part of the exchange ([LLL82, (1.22)]) on the rows `i > κ` of `λ`:
  `λ_iκ := (d_{κ+1} λ_ip − λ_κp λ_iκ) / d_{p+1}` and
  `λ_ip := (B λ_iκ − (−λ_κp) λ'_iκ) / d_{κ+1}` (`tailT1`, `tailT2`), two `LLLEntryW` per row.
* `LLLLovaszW.program`: the test (1.19) in integers, `4 (d_k d_{k−2} + λ²) < 3 d_{k−1}²`, from
  three products (`IntMul`), five sums (`IntAdd`) and a comparison (`IntCmp`).

## Costs

With all operands below `2 ^ K`: `LLLRecW` costs `N (BareissEntry.time K + 21) + 5` instructions
and `N BareissEntry.alloc K` cells; `LLLTailW` on the `N` rows below `κ` costs
`N (2 BareissEntry.time K + 33) + 4` instructions and `N (2 BareissEntry.alloc K)` cells;
`LLLLovaszW` costs `1500 (K + 1)²` instructions and `40 (K + 1)` cells.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-- Distinct rows of a row-major table have distinct cells. -/
theorem lll_cell_ne {n i c j j' : ℕ} (hic : i ≠ c) (hj : j < n) (hj' : j' < n) :
    i * n + j ≠ c * n + j' := by
  rcases Nat.lt_or_gt_of_ne hic with h | h
  · have := lll_row_lt_row h hj
    omega
  · have := lll_row_lt_row h hj'
    omega

/-! ### The recurrence of the initialization -/

/-- The recurrence `u_0 = u₀`, `u_{l+1} = (d_{l+1} u_l − a_l b_l) / d_l`. -/
def lllRec (d a b : ℕ → ℤ) (u₀ : ℤ) : ℕ → ℤ
  | 0 => u₀
  | l + 1 => (d (l + 1) * lllRec d a b u₀ l - a l * b l) / d l

namespace LLLRecW

/-- The factor `a` of `LLLEntryW` (bank register `BareissEntry.pa`). -/
abbrev ePa : Fin 80 := 45
/-- The factor `b` of `LLLEntryW` (bank register `BareissEntry.pb`). -/
abbrev ePb : Fin 80 := 46
/-- The factor `c` of `LLLEntryW` (bank register `BareissEntry.pc`). -/
abbrev ePc : Fin 80 := 47
/-- The factor `d` of `LLLEntryW` (bank register `BareissEntry.pd`). -/
abbrev ePd : Fin 80 := 48
/-- The divisor `e` of `LLLEntryW` (bank register `BareissEntry.pe`). -/
abbrev ePe : Fin 80 := 49
/-- The radix of `LLLEntryW` (bank register `BareissEntry.beta`). -/
abbrev eBeta : Fin 80 := 50
/-- The half width of `LLLEntryW` (bank register `BareissEntry.half`). -/
abbrev eHalf : Fin 80 := 51
/-- The frontier of `LLLEntryW` (bank register `BareissEntry.frontier`). -/
abbrev eFrontier : Fin 80 := 52
/-- The result of `LLLEntryW` (bank register `BareissEntry.res`). -/
abbrev eRes : Fin 80 := 53
/-- The radix (preserved). -/
abbrev beta : Fin 80 := 57
/-- The half width (preserved). -/
abbrev half : Fin 80 := 58
/-- The frontier. -/
abbrev frontier : Fin 80 := 59
/-- Output: the pointer to `u_N`. -/
abbrev res : Fin 80 := 60
/-- Constant one. -/
abbrev one : Fin 80 := 61
/-- The index `l`. -/
abbrev idx : Fin 80 := 62
/-- Address scratch. -/
abbrev addr : Fin 80 := 63
/-- Input: the cell of `d_0` (preserved). -/
abbrev pdv : Fin 80 := 64
/-- Input: the cell of `a_0` (preserved). -/
abbrev pa : Fin 80 := 65
/-- Input: the cell of `b_0` (preserved). -/
abbrev pb : Fin 80 := 66
/-- Input: the number `N` of steps (preserved). -/
abbrev len : Fin 80 := 67
/-- Input: the pointer to `u_0`; then the pointer to `u_l`. -/
abbrev acc : Fin 80 := 68
/-- The pointer to `d_{l+1}`. -/
abbrev x1 : Fin 80 := 69
/-- The pointer to `a_l`. -/
abbrev x2 : Fin 80 := 70
/-- The pointer to `b_l`. -/
abbrev x3 : Fin 80 := 71
/-- The pointer to `d_l`. -/
abbrev x4 : Fin 80 := 72

/-- One step `u ← (d_{l+1} u − a_l b_l) / d_l`. -/
def body : Code .standard 80 := ram[
  addr ← pdv + idx; x4 ← *addr; addr ← addr + one; x1 ← *addr;
  addr ← pa + idx; x2 ← *addr; addr ← pb + idx; x3 ← *addr;
  ePa ← x1; ePb ← acc; ePc ← x2; ePd ← x3; ePe ← x4; eBeta ← beta; eHalf ← half;
  eFrontier ← frontier;
  ⟪BareissEntry.program.rename (natBank (by norm_num))⟫;
  acc ← eRes; frontier ← eFrontier; idx ← idx + one ]

/-- The loop over the steps. -/
def loop : Code .standard 80 := .loop (.lt idx len) body

/-- **The recurrence** `u_N` from `u_0`. -/
def program : Code .standard 80 := ram[ one ← #1; idx ← #0; ⟪loop⟫; res ← acc ]

/-- The instruction bound of `N` steps, for operands below `2 ^ K`. -/
def time (N K : ℕ) : ℕ := N * (BareissEntry.time K + 21) + 5

/-- The cells allocated by `N` steps. -/
def alloc (N K : ℕ) : ℕ := N * BareissEntry.alloc K

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 80} (hq : 57 ≤ q.val) :
    q ≠ ePa ∧ q ≠ ePb ∧ q ≠ ePc ∧ q ≠ ePd ∧ q ≠ ePe ∧ q ≠ eBeta ∧ q ≠ eHalf ∧ q ≠ eFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop. -/
def loopRegs : List (Fin 80) := [idx, addr, x1, x2, x3, x4, acc, frontier]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 80) : Prop :=
  ∀ q : Fin 80, 57 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant after `j` steps. -/
def LoopInv (w : ℕ) (d a b : ℕ → ℤ) (u₀ : ℤ) (lo hi F₀ E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 80)
    (j : ℕ) (y : Data 80) : Prop :=
  Frozen x₀ y ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * E ∧
    (∀ a' < F₀, y.mem a' = M₀ a') ∧
    IntOut w y.mem (y.regs acc) (lllRec d a b u₀ j) lo hi (y.regs frontier)

/-- **One step** keeps the invariant. -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {Dd A B N K lo hi F₀ : ℕ} {d a b : ℕ → ℤ}
    {u₀ : ℤ} {M₀ : ℕ → ℕ} {x₀ : Data 80}
    (hx₀d : x₀.regs pdv = Dd) (hx₀a : x₀.regs pa = A) (hx₀b : x₀.regs pb = B)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2)
    (hx₀one : x₀.regs one = 1)
    (hDF : Dd + N + 1 ≤ F₀) (hAF : A + N ≤ F₀) (hBF : B + N ≤ F₀) (hlohi : lo ≤ hi)
    (hhiF : hi ≤ F₀)
    (hdv : ∀ l ≤ N, IntOut w M₀ (M₀ (Dd + l)) (d l) lo hi F₀)
    (hav : ∀ l < N, IntOut w M₀ (M₀ (A + l)) (a l) lo hi F₀)
    (hbv : ∀ l < N, IntOut w M₀ (M₀ (B + l)) (b l) lo hi F₀)
    (hd0 : ∀ l < N, d l ≠ 0)
    (hdK : ∀ l ≤ N, (d l).natAbs < 2 ^ K) (haK : ∀ l < N, (a l).natAbs < 2 ^ K)
    (hbK : ∀ l < N, (b l).natAbs < 2 ^ K) (huK : ∀ l ≤ N, (lllRec d a b u₀ l).natAbs < 2 ^ K)
    (hfit : Fits w (F₀ + N * BareissEntry.alloc K)) (y : Data 80)
    (hy : LoopInv w d a b u₀ lo hi F₀ (BareissEntry.alloc K) M₀ x₀ (y.regs idx) y)
    (hj : y.regs idx < N) :
    ∃ z, ExecWithin w body y z (BareissEntry.time K + 19) ∧
      LoopInv w d a b u₀ lo hi F₀ (BareissEntry.alloc K) M₀ x₀ (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hyacc⟩ := hy
  obtain ⟨j, hjv⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hjv] at hj hyF hyacc ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hyacc
  obtain ⟨Pc, hPc⟩ : ∃ p, y.regs acc = p := ⟨_, rfl⟩
  rw [hPc] at hyacc
  have hyd : y.regs pdv = Dd := (hfz pdv (by decide) (by decide)).trans hx₀d
  have hya : y.regs pa = A := (hfz pa (by decide) (by decide)).trans hx₀a
  have hyb : y.regs pb = B := (hfz pb (by decide) (by decide)).trans hx₀b
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hout : ∀ {P : ℕ} {z : ℤ}, IntOut w M₀ P z lo hi F₀ → IntAt w y.mem P z Fy := fun h =>
    ((h.of_mem hyM (by omega)).mono hF₀y).intAt (by omega)
  have hP4 : y.mem (Dd + j) = M₀ (Dd + j) := hyM _ (by omega)
  have hP1 : y.mem (Dd + j + 1) = M₀ (Dd + j + 1) := hyM _ (by omega)
  have hP2 : y.mem (A + j) = M₀ (A + j) := hyM _ (by omega)
  have hP3 : y.mem (B + j) = M₀ (B + j) := hyM _ (by omega)
  have hnext : (j + 1) * BareissEntry.alloc K ≤ N * BareissEntry.alloc K :=
    Nat.mul_le_mul_right _ hj
  have hstep : (j + 1) * BareissEntry.alloc K = j * BareissEntry.alloc K + BareissEntry.alloc K :=
    by ring
  have hf₁ : Fits w (Dd + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (Dd + j + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (A + j) := hfit.of_le (by omega)
  have hf₄ : Fits w (B + j) := hfit.of_le (by omega)
  have hf₅ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hyd, hjv, hP4, hyone, hP1, hya, hP2, hyb, hP3, hPc, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (LLLEntryW.exec hw (y₁.comap (natBank (k := 57) (n := 80) (by norm_num)))
    (a := d (j + 1)) (b := lllRec d a b u₀ j) (c := a j) (d := b j) (e := d j) (K := K) (f := Fy)
    (by show y₁.regs eBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs eHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs eFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show IntAt w y₁.mem (y₁.regs ePa) _ Fy; rw [em₁]; subst hy₁; wram_simp
        exact hout (hdv (j + 1) hj))
    (by show IntAt w y₁.mem (y₁.regs ePb) _ Fy; rw [em₁]; subst hy₁; wram_simp [hPc]
        exact hyacc.intAt (by omega))
    (by show IntAt w y₁.mem (y₁.regs ePc) _ Fy; rw [em₁]; subst hy₁; wram_simp
        exact hout (hav j hj))
    (by show IntAt w y₁.mem (y₁.regs ePd) _ Fy; rw [em₁]; subst hy₁; wram_simp
        exact hout (hbv j hj))
    (by show IntAt w y₁.mem (y₁.regs ePe) _ Fy; rw [em₁]; subst hy₁; wram_simp
        exact hout (hdv j hj.le))
    (hd0 j hj) (hdK _ hj) (huK j hj.le) (haK j hj) (hbK j hj) (hdK j hj.le)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs eRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs eFrontier = F := ⟨_, rfl⟩
  replace hres₂ : Fy ≤ R₂ := hR₂ ▸ hres₂
  replace hint₂ : IntAt w y₂.mem R₂ ((d (j + 1) * lllRec d a b u₀ j - a j * b j) / d j) F₂ :=
    hR₂ ▸ hF₂ ▸ hint₂
  replace hhi₂ : F₂ ≤ Fy + BareissEntry.alloc K := hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < Fy, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 80, 57 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂j : y₂.regs idx = j := by rw [g₂ idx (by decide)]; subst hy₁; wram_simp [hjv]
  have k₂one : y₂.regs one = 1 := by rw [g₂ one (by decide)]; subst hy₁; wram_simp [hyone]
  have hRF : R₂ < F₂ := hint₂.lt
  wram_exec [hR₂, hF₂, k₂j, k₂one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega, fun a' ha' => ?_, ?_⟩,
    by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := bank_ne hq
    wram_simp
    rw [g₂ q hq, ← hfz q hq hS]
    subst hy₁
    wram_simp
  · simp only [Data.set_mem]
    rw [hm₂ a' (by omega), hyM a' ha']
  · wram_simp [hF₂]
    exact IntOut.new hint₂ (by omega)

/-- **The recurrence on the word RAM.** For the cells `D + l` (`l ≤ N`), `A + l` and `B + l`
(`l < N`) holding pointers to `d_l`, `a_l` and `b_l`, and a pointer to `u_0` in `acc`, all integers
avoiding `[lo, hi)`, with `d_l ≠ 0` for `l < N` and all operands and all `u_l` below `2 ^ K` in
absolute value, the program leaves in `res` a pointer to `u_N` (`lllRec`), within `time N K`
instructions and `alloc N K` cells. Memory below the frontier `F` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {Dd A B N K lo hi F : ℕ} {d a b : ℕ → ℤ}
    {u₀ : ℤ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = F) (hd : x.regs pdv = Dd) (ha : x.regs pa = A) (hb : x.regs pb = B)
    (hN : x.regs len = N) (hDF : Dd + N + 1 ≤ F) (hAF : A + N ≤ F) (hBF : B + N ≤ F)
    (hlohi : lo ≤ hi) (hhiF : hi ≤ F)
    (hdv : ∀ l ≤ N, IntOut w x.mem (x.mem (Dd + l)) (d l) lo hi F)
    (hav : ∀ l < N, IntOut w x.mem (x.mem (A + l)) (a l) lo hi F)
    (hbv : ∀ l < N, IntOut w x.mem (x.mem (B + l)) (b l) lo hi F)
    (hu : IntOut w x.mem (x.regs acc) u₀ lo hi F) (hd0 : ∀ l < N, d l ≠ 0)
    (hdK : ∀ l ≤ N, (d l).natAbs < 2 ^ K) (haK : ∀ l < N, (a l).natAbs < 2 ^ K)
    (hbK : ∀ l < N, (b l).natAbs < 2 ^ K) (huK : ∀ l ≤ N, (lllRec d a b u₀ l).natAbs < 2 ^ K)
    (hfit : Fits w (F + alloc N K)) :
    ∃ y, ExecWithin w program x y (time N K) ∧
      IntOut w y.mem (y.regs res) (lllRec d a b u₀ N) lo hi (y.regs frontier) ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + alloc N K := by
  unfold alloc at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs one = 1 ∧ x₀.regs idx = 0 ∧ x₀.regs pdv = Dd ∧ x₀.regs pa = A ∧
      x₀.regs pb = B ∧ x₀.regs len = N ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs frontier = F ∧ x₀.regs acc = x.regs acc := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hd, ha, hb, hN, hbeta, hhalf, hf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := e
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hI : LoopInv w d a b u₀ lo hi F (BareissEntry.alloc K) x.mem x₀ (x₀.regs idx) x₀ := by
    rw [e₂]
    refine ⟨fun _ _ _ => rfl, by rw [e₉], by rw [e₉]; omega, fun a _ => by rw [em₀], ?_⟩
    rw [e₁₀, e₉, em₀]
    exact hu
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := N)
    (T := BareissEntry.time K + 19) (body := body)
    (fun j y => LoopInv w d a b u₀ lo hi F (BareissEntry.alloc K) x.mem x₀ j y)
    (fun y hy => (hy.1 len (by decide) (by decide)).trans e₆)
    (fun y hy hj => body_step hw e₃ e₄ e₅ e₇ e₈ e₁ hDF hAF hBF hlohi hhiF hdv hav hbv hd0 hdK haK
      hbK huK hfit y hy hj)
    (by omega) hI
  rw [e₂, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, hyF₁, hyF₂, hyM, hyacc⟩ := hyI
  have ht' : N * (BareissEntry.time K + 19 + 2) = N * (BareissEntry.time K + 21) := by ring
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hyacc,
    fun a' ha' => by wram_simp; exact hyM a' ha', by wram_simp; exact hyF₁,
    by wram_simp; exact hyF₂⟩

/-- `LLLRecW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 80 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {Dd A B N K lo hi F : ℕ} {d a b : ℕ → ℤ} {u₀ : ℤ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F) (hd : x.regs (g pdv) = Dd) (ha : x.regs (g pa) = A)
    (hb : x.regs (g pb) = B) (hN : x.regs (g len) = N) (hDF : Dd + N + 1 ≤ F) (hAF : A + N ≤ F)
    (hBF : B + N ≤ F) (hlohi : lo ≤ hi) (hhiF : hi ≤ F)
    (hdv : ∀ l ≤ N, IntOut w x.mem (x.mem (Dd + l)) (d l) lo hi F)
    (hav : ∀ l < N, IntOut w x.mem (x.mem (A + l)) (a l) lo hi F)
    (hbv : ∀ l < N, IntOut w x.mem (x.mem (B + l)) (b l) lo hi F)
    (hu : IntOut w x.mem (x.regs (g acc)) u₀ lo hi F) (hd0 : ∀ l < N, d l ≠ 0)
    (hdK : ∀ l ≤ N, (d l).natAbs < 2 ^ K) (haK : ∀ l < N, (a l).natAbs < 2 ^ K)
    (hbK : ∀ l < N, (b l).natAbs < 2 ^ K) (huK : ∀ l ≤ N, (lllRec d a b u₀ l).natAbs < 2 ^ K)
    (hfit : Fits w (F + alloc N K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N K) ∧
      IntOut w y.mem (y.regs (g res)) (lllRec d a b u₀ N) lo hi (y.regs (g frontier)) ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧ F ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ F + alloc N K ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hd ha hb hN hDF hAF hBF hlohi
      hhiF hdv hav hbv hu hd0 hdK haK hbK huK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end LLLRecW

/-! ### The rows below `κ` in the exchange -/

/-- The new `λ_iκ` of the exchange: `(D₁ L_ip − Λ L_iκ) / D_{p+1}`. -/
def tailT1 (L : ℕ → ℕ → ℤ) (p κ : ℕ) (D1 Dp1 Lm : ℤ) (i : ℕ) : ℤ :=
  (D1 * L i p - Lm * L i κ) / Dp1

/-- The new `λ_ip` of the exchange: `(B L_iκ − N t₁) / D₁`, with `N = −Λ`. -/
def tailT2 (L : ℕ → ℕ → ℤ) (p κ : ℕ) (D1 Dp1 Lm Ng Bn : ℤ) (i : ℕ) : ℤ :=
  (Bn * L i κ - Ng * tailT1 L p κ D1 Dp1 Lm i) / D1

namespace LLLTailW

/-- The factor `a` of `LLLEntryW` (bank register `BareissEntry.pa`). -/
abbrev ePa : Fin 80 := 45
/-- The factor `b` of `LLLEntryW` (bank register `BareissEntry.pb`). -/
abbrev ePb : Fin 80 := 46
/-- The factor `c` of `LLLEntryW` (bank register `BareissEntry.pc`). -/
abbrev ePc : Fin 80 := 47
/-- The factor `d` of `LLLEntryW` (bank register `BareissEntry.pd`). -/
abbrev ePd : Fin 80 := 48
/-- The divisor `e` of `LLLEntryW` (bank register `BareissEntry.pe`). -/
abbrev ePe : Fin 80 := 49
/-- The radix of `LLLEntryW` (bank register `BareissEntry.beta`). -/
abbrev eBeta : Fin 80 := 50
/-- The half width of `LLLEntryW` (bank register `BareissEntry.half`). -/
abbrev eHalf : Fin 80 := 51
/-- The frontier of `LLLEntryW` (bank register `BareissEntry.frontier`). -/
abbrev eFrontier : Fin 80 := 52
/-- The result of `LLLEntryW` (bank register `BareissEntry.res`). -/
abbrev eRes : Fin 80 := 53
/-- The radix (preserved). -/
abbrev beta : Fin 80 := 57
/-- The half width (preserved). -/
abbrev half : Fin 80 := 58
/-- The frontier. -/
abbrev frontier : Fin 80 := 59
/-- Constant one. -/
abbrev one : Fin 80 := 61
/-- The row `i`. -/
abbrev ii : Fin 80 := 62
/-- Address scratch. -/
abbrev addr : Fin 80 := 63
/-- Input: the first cell `L` of `λ` (preserved). -/
abbrev lbase : Fin 80 := 64
/-- Input: the dimension `n` (preserved). -/
abbrev nn : Fin 80 := 65
/-- Input: the index `p` (preserved). -/
abbrev pp : Fin 80 := 66
/-- Input: the index `κ = p + 1` (preserved). -/
abbrev kp : Fin 80 := 67
/-- Input: the pointer to `d_{κ+1}` (preserved). -/
abbrev pdk1 : Fin 80 := 68
/-- Input: the pointer to the old `d_{p+1}` (preserved). -/
abbrev pdp1 : Fin 80 := 69
/-- Input: the pointer to `λ_κp` (preserved). -/
abbrev plam : Fin 80 := 70
/-- Input: the pointer to `−λ_κp` (preserved). -/
abbrev pneg : Fin 80 := 71
/-- Input: the pointer to the new `d_{p+1}` (preserved). -/
abbrev pBn : Fin 80 := 72
/-- The address `L + i n` of row `i`. -/
abbrev rowi : Fin 80 := 73
/-- The pointer to `λ_ip`. -/
abbrev xp : Fin 80 := 74
/-- The pointer to the old `λ_iκ`. -/
abbrev xk : Fin 80 := 75
/-- The pointer to the new `λ_iκ`. -/
abbrev t1 : Fin 80 := 76
/-- The pointer to the new `λ_ip`. -/
abbrev t2 : Fin 80 := 77

/-- Row `i`: the new `λ_iκ` and `λ_ip`. -/
def body : Code .standard 80 := ram[
  rowi ← ii * nn; rowi ← lbase + rowi;
  addr ← rowi + pp; xp ← *addr; addr ← rowi + kp; xk ← *addr;
  ePa ← pdk1; ePb ← xp; ePc ← plam; ePd ← xk; ePe ← pdp1; eBeta ← beta; eHalf ← half;
  eFrontier ← frontier;
  ⟪BareissEntry.program.rename (natBank (by norm_num))⟫;
  t1 ← eRes; frontier ← eFrontier;
  ePa ← pBn; ePb ← xk; ePc ← pneg; ePd ← t1; ePe ← pdk1; eBeta ← beta; eHalf ← half;
  eFrontier ← frontier;
  ⟪BareissEntry.program.rename (natBank (by norm_num))⟫;
  t2 ← eRes; frontier ← eFrontier;
  addr ← rowi + kp; *addr ← t1; addr ← rowi + pp; *addr ← t2; ii ← ii + one ]

/-- The loop over the rows `κ < i < n`. -/
def loop : Code .standard 80 := .loop (.lt ii nn) body

/-- **The rows below `κ` in the exchange.** -/
def program : Code .standard 80 := ram[ one ← #1; ii ← kp + one; ⟪loop⟫ ]

/-- The instruction bound on `N` rows, for operands below `2 ^ K`. -/
def time (N K : ℕ) : ℕ := N * (2 * BareissEntry.time K + 33) + 4

/-- The cells allocated on `N` rows. -/
def alloc (N K : ℕ) : ℕ := N * (2 * BareissEntry.alloc K)

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 80} (hq : 57 ≤ q.val) :
    q ≠ ePa ∧ q ≠ ePb ∧ q ≠ ePc ∧ q ≠ ePd ∧ q ≠ ePe ∧ q ≠ eBeta ∧ q ≠ eHalf ∧ q ≠ eFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop. -/
def loopRegs : List (Fin 80) := [ii, addr, rowi, xp, xk, t1, t2, frontier]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 80) : Prop :=
  ∀ q : Fin 80, 57 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant before row `c`: the rows `κ < i < c` are done. -/
def LoopInv (w : ℕ) (Lb n p κ : ℕ) (L : ℕ → ℕ → ℤ) (D1 Dp1 Lm Ng Bn : ℤ) (lo hi F₀ E : ℕ)
    (M₀ : ℕ → ℕ) (x₀ : Data 80) (c : ℕ) (y : Data 80) : Prop :=
  κ + 1 ≤ c ∧ Frozen x₀ y ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + (c - (κ + 1)) * E ∧
    (∀ a < F₀, (∀ i, κ < i → i < c → a ≠ Lb + i * n + κ ∧ a ≠ Lb + i * n + p) →
      y.mem a = M₀ a) ∧
    ∀ i, κ < i → i < c →
      IntOut w y.mem (y.mem (Lb + i * n + κ)) (tailT1 L p κ D1 Dp1 Lm i) lo hi
        (y.regs frontier) ∧
      IntOut w y.mem (y.mem (Lb + i * n + p)) (tailT2 L p κ D1 Dp1 Lm Ng Bn i) lo hi
        (y.regs frontier)

/-- **One row** keeps the invariant. -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {Lb n p κ K lo hi F₀ : ℕ} {L : ℕ → ℕ → ℤ}
    {D1 Dp1 Lm Ng Bn : ℤ} {M₀ : ℕ → ℕ} {x₀ : Data 80}
    (hx₀lb : x₀.regs lbase = Lb) (hx₀n : x₀.regs nn = n) (hx₀p : x₀.regs pp = p)
    (hx₀k : x₀.regs kp = κ) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hx₀one : x₀.regs one = 1)
    (hpk : p < κ) (hkn : κ < n) (hlo : lo ≤ Lb) (hLhi : Lb + n * n ≤ hi) (hhiF : hi ≤ F₀)
    (hL : ∀ i, κ < i → i < n → IntOut w M₀ (M₀ (Lb + i * n + p)) (L i p) lo hi F₀ ∧
      IntOut w M₀ (M₀ (Lb + i * n + κ)) (L i κ) lo hi F₀)
    (hD1 : IntOut w M₀ (x₀.regs pdk1) D1 lo hi F₀) (hDp1 : IntOut w M₀ (x₀.regs pdp1) Dp1 lo hi F₀)
    (hLm : IntOut w M₀ (x₀.regs plam) Lm lo hi F₀) (hNg : IntOut w M₀ (x₀.regs pneg) Ng lo hi F₀)
    (hBn : IntOut w M₀ (x₀.regs pBn) Bn lo hi F₀) (hD10 : D1 ≠ 0) (hDp10 : Dp1 ≠ 0)
    (hK1 : D1.natAbs < 2 ^ K) (hK2 : Dp1.natAbs < 2 ^ K) (hK3 : Lm.natAbs < 2 ^ K)
    (hK4 : Ng.natAbs < 2 ^ K) (hK5 : Bn.natAbs < 2 ^ K)
    (hLK : ∀ i, κ < i → i < n → (L i p).natAbs < 2 ^ K ∧ (L i κ).natAbs < 2 ^ K ∧
      (tailT1 L p κ D1 Dp1 Lm i).natAbs < 2 ^ K)
    (hfit : Fits w (F₀ + (n - (κ + 1)) * (2 * BareissEntry.alloc K))) (y : Data 80)
    (hy : LoopInv w Lb n p κ L D1 Dp1 Lm Ng Bn lo hi F₀ (2 * BareissEntry.alloc K) M₀ x₀
      (y.regs ii) y)
    (hc : y.regs ii < n) :
    ∃ z, ExecWithin w body y z (2 * BareissEntry.time K + 31) ∧
      LoopInv w Lb n p κ L D1 Dp1 Lm Ng Bn lo hi F₀ (2 * BareissEntry.alloc K) M₀ x₀
        (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hκc, hfz, hF₀y, hyF, hyM, hyD⟩ := hy
  obtain ⟨c, hcv⟩ : ∃ c, y.regs ii = c := ⟨_, rfl⟩
  rw [hcv] at hc hκc hyF hyM hyD ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hyD
  have hyl : y.regs lbase = Lb := (hfz lbase (by decide) (by decide)).trans hx₀lb
  have hyn : y.regs nn = n := (hfz nn (by decide) (by decide)).trans hx₀n
  have hyp : y.regs pp = p := (hfz pp (by decide) (by decide)).trans hx₀p
  have hyk : y.regs kp = κ := (hfz kp (by decide) (by decide)).trans hx₀k
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hyd1 : y.regs pdk1 = x₀.regs pdk1 := hfz pdk1 (by decide) (by decide)
  have hydp1 : y.regs pdp1 = x₀.regs pdp1 := hfz pdp1 (by decide) (by decide)
  have hylm : y.regs plam = x₀.regs plam := hfz plam (by decide) (by decide)
  have hyng : y.regs pneg = x₀.regs pneg := hfz pneg (by decide) (by decide)
  have hybn : y.regs pBn = x₀.regs pBn := hfz pBn (by decide) (by decide)
  have hκc' : κ < c := by omega
  -- the cells of row `c` and the earlier rows
  have hcn : c * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n hc
    rw [Nat.succ_mul] at this
    omega
  have hrow : ∀ i, i < c → ∀ j, j < n → ∀ j', j' < n → Lb + i * n + j ≠ Lb + c * n + j' :=
    fun i hi j hj j' hj' => by
      have := lll_cell_ne (n := n) (ne_of_lt hi) hj hj'
      omega
  have hTF : ∀ a < F₀, (a < lo ∨ hi ≤ a) → y.mem a = M₀ a := fun a ha h =>
    hyM a ha (fun i _ _ => ⟨by have := lll_row_lt (show i < n by omega) hkn; omega,
      by have := lll_row_lt (show i < n by omega) (show p < n by omega); omega⟩)
  have hout : ∀ {P : ℕ} {z : ℤ}, IntOut w M₀ P z lo hi F₀ → IntAt w y.mem P z Fy := fun h =>
    ((h.frame hTF (by omega)).mono hF₀y).intAt (by omega)
  have hPp : y.mem (Lb + c * n + p) = M₀ (Lb + c * n + p) :=
    hyM _ (by omega) (fun i _ hic => ⟨(hrow i hic κ hkn p (by omega)).symm,
      (hrow i hic p (by omega) p (by omega)).symm⟩)
  have hPk : y.mem (Lb + c * n + κ) = M₀ (Lb + c * n + κ) :=
    hyM _ (by omega) (fun i _ hic => ⟨(hrow i hic κ hkn κ hkn).symm,
      (hrow i hic p (by omega) κ hkn).symm⟩)
  obtain ⟨hLp, hLk⟩ := hL c hκc' hc
  obtain ⟨hKp, hKk, hKt⟩ := hLK c hκc' hc
  have hnext : (c + 1 - (κ + 1)) * (2 * BareissEntry.alloc K) ≤
      (n - (κ + 1)) * (2 * BareissEntry.alloc K) := Nat.mul_le_mul_right _ (by omega)
  have hstep : (c + 1 - (κ + 1)) * (2 * BareissEntry.alloc K) =
      (c - (κ + 1)) * (2 * BareissEntry.alloc K) + 2 * BareissEntry.alloc K := by
    rw [show c + 1 - (κ + 1) = (c - (κ + 1)) + 1 by omega]; ring
  have hf₀ : Fits w (c * n) := hfit.of_le (by omega)
  have hf₁ : Fits w (Lb + c * n) := hfit.of_le (by omega)
  have hf₂ : Fits w (Lb + c * n + p) := hfit.of_le (by omega)
  have hf₃ : Fits w (Lb + c * n + κ) := hfit.of_le (by omega)
  have hf₄ : Fits w (c + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hcv, hyn, hyl, hyp, hPp, hyk, hPk, hyd1, hydp1, hylm, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (LLLEntryW.exec hw (y₁.comap (natBank (k := 57) (n := 80) (by norm_num)))
    (a := D1) (b := L c p) (c := Lm) (d := L c κ) (e := Dp1) (K := K) (f := Fy)
    (by show y₁.regs eBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs eHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs eFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show IntAt w y₁.mem (y₁.regs ePa) _ Fy; rw [em₁]; subst hy₁; wram_simp [hyd1]
        exact hout hD1)
    (by show IntAt w y₁.mem (y₁.regs ePb) _ Fy; rw [em₁]; subst hy₁; wram_simp
        exact hout hLp)
    (by show IntAt w y₁.mem (y₁.regs ePc) _ Fy; rw [em₁]; subst hy₁; wram_simp [hylm]
        exact hout hLm)
    (by show IntAt w y₁.mem (y₁.regs ePd) _ Fy; rw [em₁]; subst hy₁; wram_simp
        exact hout hLk)
    (by show IntAt w y₁.mem (y₁.regs ePe) _ Fy; rw [em₁]; subst hy₁; wram_simp [hydp1]
        exact hout hDp1)
    hDp10 hK1 hKp hK3 hKk hK2 (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs eRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs eFrontier = F := ⟨_, rfl⟩
  replace hres₂ : Fy ≤ R₂ := hR₂ ▸ hres₂
  replace hint₂ : IntAt w y₂.mem R₂ (tailT1 L p κ D1 Dp1 Lm c) F₂ := hR₂ ▸ hF₂ ▸ hint₂
  replace hhi₂ : F₂ ≤ Fy + BareissEntry.alloc K := hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < Fy, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 80, 57 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hRF₂ : R₂ < F₂ := hint₂.lt
  have k₂ : y₂.regs pBn = x₀.regs pBn ∧ y₂.regs xk = M₀ (Lb + c * n + κ) ∧
      y₂.regs pneg = x₀.regs pneg ∧ y₂.regs pdk1 = x₀.regs pdk1 ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hybn, hyng, hyd1, hybeta, hyhalf])
  obtain ⟨k₂bn, k₂xk, k₂ng, k₂d1, k₂beta, k₂half⟩ := k₂
  have hout₂' : ∀ {P : ℕ} {z : ℤ}, IntOut w M₀ P z lo hi F₀ → IntAt w y₂.mem P z F₂ := fun h =>
    ((hout h).mono_mem fun a' ha' => hm₂ a' ha').mono (by omega)
  wram_exec [hR₂, hF₂, k₂bn, k₂xk, k₂ng, k₂d1, k₂beta, k₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (LLLEntryW.exec hw (y₃.comap (natBank (k := 57) (n := 80) (by norm_num)))
    (a := Bn) (b := L c κ) (c := Ng) (d := tailT1 L p κ D1 Dp1 Lm c) (e := D1) (K := K) (f := F₂)
    (by show y₃.regs eBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs eHalf = w / 2; subst hy₃; wram_simp [k₂half])
    (by show y₃.regs eFrontier = F₂; subst hy₃; wram_simp)
    (by show IntAt w y₃.mem (y₃.regs ePa) _ F₂; rw [em₃]; subst hy₃; wram_simp [k₂bn]
        exact hout₂' hBn)
    (by show IntAt w y₃.mem (y₃.regs ePb) _ F₂; rw [em₃]; subst hy₃; wram_simp [k₂xk]
        exact hout₂' hLk)
    (by show IntAt w y₃.mem (y₃.regs ePc) _ F₂; rw [em₃]; subst hy₃; wram_simp [k₂ng]
        exact hout₂' hNg)
    (by show IntAt w y₃.mem (y₃.regs ePd) _ F₂; rw [em₃]; subst hy₃; wram_simp; exact hint₂)
    (by show IntAt w y₃.mem (y₃.regs ePe) _ F₂; rw [em₃]; subst hy₃; wram_simp [k₂d1]
        exact hout₂' hD1)
    hD10 hK5 hKk hK4 hKt hK1 (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hhi₄, hmem₄⟩, hout₄⟩
  obtain ⟨R₄, hR₄⟩ : ∃ p, y₄.regs eRes = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs eFrontier = F := ⟨_, rfl⟩
  replace hres₄ : F₂ ≤ R₄ := hR₄ ▸ hres₄
  replace hint₄ : IntAt w y₄.mem R₄ (tailT2 L p κ D1 Dp1 Lm Ng Bn c) F₄ := hR₄ ▸ hF₄ ▸ hint₄
  replace hhi₄ : F₄ ≤ F₂ + BareissEntry.alloc K := hF₄ ▸ hhi₄
  have hm₄ : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hmem₄ a' ha', em₃]
  have g₄ : ∀ q : Fin 80, 57 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have hRF₄ : R₄ < F₄ := hint₄.lt
  have k₄t1 : y₄.regs t1 = R₂ := by rw [g₄ _ (by decide)]; subst hy₃; wram_simp [hR₂]
  have k₄ : y₄.regs rowi = Lb + c * n ∧ y₄.regs kp = κ ∧ y₄.regs pp = p ∧
      y₄.regs ii = c ∧ y₄.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₄ _ (by decide)]; subst hy₃; wram_simp; rw [g₂ _ (by decide)]; subst hy₁;
       wram_simp [hcv, hyn, hyl, hyk, hyp, hyone])
  obtain ⟨k₄row, k₄k, k₄p, k₄c, k₄one⟩ := k₄
  have hint₂₄ : IntAt w y₄.mem R₂ (tailT1 L p κ D1 Dp1 Lm c) F₄ :=
    (hint₂.mono_mem fun a' ha' => hm₄ a' ha').mono (by omega)
  wram_exec [hR₄, hF₄, k₄row, k₄k, k₄p, k₄t1, k₄c, k₄one]
  have hck : Lb + c * n + κ ≠ Lb + c * n + p := by omega
  have hz : ∀ a, ((((((y₄.set t2 R₄).set frontier F₄).set addr (Lb + c * n + κ)).write
      (Lb + c * n + κ) R₂).set addr (Lb + c * n + p)).write (Lb + c * n + p) R₄ |>.set ii
        (c + 1)).mem a = Function.update (Function.update y₄.mem (Lb + c * n + κ) R₂)
          (Lb + c * n + p) R₄ a := fun a => rfl
  have hzF : ((((((y₄.set t2 R₄).set frontier F₄).set addr (Lb + c * n + κ)).write
      (Lb + c * n + κ) R₂).set addr (Lb + c * n + p)).write (Lb + c * n + p) R₄ |>.set ii
        (c + 1)).regs frontier = F₄ := by wram_simp
  have hzm : ∀ a, a ≠ Lb + c * n + κ → a ≠ Lb + c * n + p → a < Fy →
      Function.update (Function.update y₄.mem (Lb + c * n + κ) R₂) (Lb + c * n + p) R₄ a =
        y.mem a := fun a h₁ h₂ h₃ => by
    rw [Function.update_of_ne h₂, Function.update_of_ne h₁, hm₄ a (by omega), hm₂ a h₃]
  refine ⟨⟨by omega, fun q hq hS => ?_, by rw [hzF]; omega, by rw [hzF]; omega,
    fun a ha hne => ?_, fun i hκi hic => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := bank_ne hq
    wram_simp
    rw [g₄ q hq, ← hfz q hq hS]
    subst hy₃
    wram_simp
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  · obtain ⟨h₁, h₂⟩ := hne c hκc' (by omega)
    rw [hz, hzm a h₁ h₂ (by omega)]
    exact hyM a ha fun i hi hic => hne i hi (by omega)
  · rw [hz, hz, hzF]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hic with hlt | heq
    · have hne₁ := hrow i hlt κ hkn κ hkn
      have hne₂ := hrow i hlt κ hkn p (by omega)
      have hne₃ := hrow i hlt p (by omega) κ hkn
      have hne₄ := hrow i hlt p (by omega) p (by omega)
      have hlt₁ := lll_row_lt (show i < n by omega) hkn
      have hlt₂ := lll_row_lt (show i < n by omega) (show p < n by omega)
      rw [hzm _ hne₁ hne₂ (by omega), hzm _ hne₃ hne₄ (by omega)]
      obtain ⟨hA, hB⟩ := hyD i hκi hlt
      have hfr : ∀ a < Fy, (a < lo ∨ hi ≤ a) →
          Function.update (Function.update y₄.mem (Lb + c * n + κ) R₂) (Lb + c * n + p) R₄ a =
            y.mem a := fun a ha h => hzm a (by omega) (by omega) ha
      exact ⟨(hA.frame hfr (by omega)).mono (by omega), (hB.frame hfr (by omega)).mono (by omega)⟩
    · rw [heq, Function.update_of_ne hck, Function.update_self, Function.update_self]
      have hfr₁ : ∀ a, R₂ ≤ a → a < F₄ →
          Function.update (Function.update y₄.mem (Lb + c * n + κ) R₂) (Lb + c * n + p) R₄ a =
            y₄.mem a := fun a h₁ _ => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hfr₂ : ∀ a, R₄ ≤ a → a < F₄ →
          Function.update (Function.update y₄.mem (Lb + c * n + κ) R₂) (Lb + c * n + p) R₄ a =
            y₄.mem a := fun a h₁ _ => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ⟨IntOut.new (hint₂₄.frame hfr₁) (by omega), IntOut.new (hint₄.frame hfr₂) (by omega)⟩

/-- **The rows below `κ` on the word RAM.** For the `λ` table at `L` (cells `L + i n + j`) in the
table region, `p < κ < n`, and pointers to `D₁ = d_{κ+1}`, `D_{p+1}`, `Λ = λ_κp`, `−Λ` and the new
`B = d'_{p+1}`, the program writes, for every row `κ < i < n`, the new `λ_iκ = tailT1` and the new
`λ_ip = tailT2` into the cells `L + i n + κ` and `L + i n + p`, within
`time (n − κ − 1) K` instructions and `alloc (n − κ − 1) K` cells. Memory below the frontier `F`
outside these cells is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {Lb n p κ K lo hi F : ℕ} {L : ℕ → ℕ → ℤ}
    {D1 Dp1 Lm Ng Bn : ℤ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = F) (hlb : x.regs lbase = Lb) (hn : x.regs nn = n)
    (hp : x.regs pp = p) (hk : x.regs kp = κ)
    (hpk : p < κ) (hkn : κ < n) (hlo : lo ≤ Lb) (hLhi : Lb + n * n ≤ hi) (hhiF : hi ≤ F)
    (hL : ∀ i, κ < i → i < n → IntOut w x.mem (x.mem (Lb + i * n + p)) (L i p) lo hi F ∧
      IntOut w x.mem (x.mem (Lb + i * n + κ)) (L i κ) lo hi F)
    (hD1 : IntOut w x.mem (x.regs pdk1) D1 lo hi F)
    (hDp1 : IntOut w x.mem (x.regs pdp1) Dp1 lo hi F)
    (hLm : IntOut w x.mem (x.regs plam) Lm lo hi F) (hNg : IntOut w x.mem (x.regs pneg) Ng lo hi F)
    (hBn : IntOut w x.mem (x.regs pBn) Bn lo hi F) (hD10 : D1 ≠ 0) (hDp10 : Dp1 ≠ 0)
    (hK1 : D1.natAbs < 2 ^ K) (hK2 : Dp1.natAbs < 2 ^ K) (hK3 : Lm.natAbs < 2 ^ K)
    (hK4 : Ng.natAbs < 2 ^ K) (hK5 : Bn.natAbs < 2 ^ K)
    (hLK : ∀ i, κ < i → i < n → (L i p).natAbs < 2 ^ K ∧ (L i κ).natAbs < 2 ^ K ∧
      (tailT1 L p κ D1 Dp1 Lm i).natAbs < 2 ^ K)
    (hfit : Fits w (F + alloc (n - (κ + 1)) K)) :
    ∃ y, ExecWithin w program x y (time (n - (κ + 1)) K) ∧
      (∀ i, κ < i → i < n →
        IntOut w y.mem (y.mem (Lb + i * n + κ)) (tailT1 L p κ D1 Dp1 Lm i) lo hi
          (y.regs frontier) ∧
        IntOut w y.mem (y.mem (Lb + i * n + p)) (tailT2 L p κ D1 Dp1 Lm Ng Bn i) lo hi
          (y.regs frontier)) ∧
      (∀ a < F, (∀ i, κ < i → i < n → a ≠ Lb + i * n + κ ∧ a ≠ Lb + i * n + p) →
        y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc (n - (κ + 1)) K := by
  unfold alloc at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hfk : Fits w (κ + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hk]
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs one = 1 ∧ x₀.regs ii = κ + 1 ∧ x₀.regs lbase = Lb ∧ x₀.regs nn = n ∧
      x₀.regs pp = p ∧ x₀.regs kp = κ ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs frontier = F ∧ x₀.regs pdk1 = x.regs pdk1 ∧ x₀.regs pdp1 = x.regs pdp1 ∧
      x₀.regs plam = x.regs plam ∧ x₀.regs pneg = x.regs pneg ∧ x₀.regs pBn = x.regs pBn := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hlb, hn, hp, hk, hbeta, hhalf, hf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄⟩ := e
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hI : LoopInv w Lb n p κ L D1 Dp1 Lm Ng Bn lo hi F (2 * BareissEntry.alloc K) x.mem x₀
      (x₀.regs ii) x₀ := by
    rw [e₂]
    refine ⟨le_rfl, fun _ _ _ => rfl, by rw [e₉], by rw [e₉]; omega,
      fun a _ _ => by rw [em₀], fun i hi hi' => absurd hi' (by omega)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (T := 2 * BareissEntry.time K + 31) (body := body)
    (fun c y => LoopInv w Lb n p κ L D1 Dp1 Lm Ng Bn lo hi F (2 * BareissEntry.alloc K) x.mem
      x₀ c y)
    (fun y hy => (hy.2.1 nn (by decide) (by decide)).trans e₄)
    (fun y hy hc => body_step hw e₃ e₄ e₅ e₆ e₇ e₈ e₁ hpk hkn hlo hLhi hhiF hL
      (by rw [e₁₀]; exact hD1) (by rw [e₁₁]; exact hDp1) (by rw [e₁₂]; exact hLm)
      (by rw [e₁₃]; exact hNg) (by rw [e₁₄]; exact hBn) hD10 hDp10 hK1 hK2 hK3 hK4 hK5 hLK hfit
      y hy hc)
    (by omega) hI
  rw [e₂] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, -, hyF₁, hyF₂, hyM, hyD⟩ := hyI
  have ht' : (n - (κ + 1)) * (2 * BareissEntry.time K + 31 + 2) =
      (n - (κ + 1)) * (2 * BareissEntry.time K + 33) := by ring
  exact ⟨by unfold time; omega, hyD, hyM, hyF₁, hyF₂⟩

/-- `LLLTailW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 80 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {Lb n p κ K lo hi F : ℕ} {L : ℕ → ℕ → ℤ} {D1 Dp1 Lm Ng Bn : ℤ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F) (hlb : x.regs (g lbase) = Lb) (hn : x.regs (g nn) = n)
    (hp : x.regs (g pp) = p) (hk : x.regs (g kp) = κ)
    (hpk : p < κ) (hkn : κ < n) (hlo : lo ≤ Lb) (hLhi : Lb + n * n ≤ hi) (hhiF : hi ≤ F)
    (hL : ∀ i, κ < i → i < n → IntOut w x.mem (x.mem (Lb + i * n + p)) (L i p) lo hi F ∧
      IntOut w x.mem (x.mem (Lb + i * n + κ)) (L i κ) lo hi F)
    (hD1 : IntOut w x.mem (x.regs (g pdk1)) D1 lo hi F)
    (hDp1 : IntOut w x.mem (x.regs (g pdp1)) Dp1 lo hi F)
    (hLm : IntOut w x.mem (x.regs (g plam)) Lm lo hi F)
    (hNg : IntOut w x.mem (x.regs (g pneg)) Ng lo hi F)
    (hBn : IntOut w x.mem (x.regs (g pBn)) Bn lo hi F) (hD10 : D1 ≠ 0) (hDp10 : Dp1 ≠ 0)
    (hK1 : D1.natAbs < 2 ^ K) (hK2 : Dp1.natAbs < 2 ^ K) (hK3 : Lm.natAbs < 2 ^ K)
    (hK4 : Ng.natAbs < 2 ^ K) (hK5 : Bn.natAbs < 2 ^ K)
    (hLK : ∀ i, κ < i → i < n → (L i p).natAbs < 2 ^ K ∧ (L i κ).natAbs < 2 ^ K ∧
      (tailT1 L p κ D1 Dp1 Lm i).natAbs < 2 ^ K)
    (hfit : Fits w (F + alloc (n - (κ + 1)) K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (n - (κ + 1)) K) ∧
      (∀ i, κ < i → i < n →
        IntOut w y.mem (y.mem (Lb + i * n + κ)) (tailT1 L p κ D1 Dp1 Lm i) lo hi
          (y.regs (g frontier)) ∧
        IntOut w y.mem (y.mem (Lb + i * n + p)) (tailT2 L p κ D1 Dp1 Lm Ng Bn i) lo hi
          (y.regs (g frontier))) ∧
      (∀ a < F, (∀ i, κ < i → i < n → a ≠ Lb + i * n + κ ∧ a ≠ Lb + i * n + p) →
        y.mem a = x.mem a) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc (n - (κ + 1)) K ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hlb hn hp hk hpk hkn hlo hLhi
      hhiF hL hD1 hDp1 hLm hNg hBn hD10 hDp10 hK1 hK2 hK3 hK4 hK5 hLK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end LLLTailW

/-! ### The Lovász test -/

/-- Digit counts of a sum. -/
theorem lll_digitLen_add {w : ℕ} (hw : 2 ≤ w) (a b : ℤ) :
    digitLen w (a + b).natAbs ≤ max (digitLen w a.natAbs) (digitLen w b.natAbs) + 1 :=
  (digitLen_mono (Int.natAbs_add_le a b)).trans (digitLen_add_le hw _ _)

/-- Digit counts of a product. -/
theorem lll_digitLen_mul {w : ℕ} (hw : 2 ≤ w) (a b : ℤ) :
    digitLen w (a * b).natAbs ≤ digitLen w a.natAbs + digitLen w b.natAbs := by
  rw [Int.natAbs_mul]
  exact NatMul.digitLen_mul_le hw _ _

namespace LLLLovaszW

/-- The first integer of `IntCmp` (bank register `IntCmp.pa`). -/
abbrev cPa : Fin 80 := 12
/-- The second integer of `IntCmp` (bank register `IntCmp.pb`). -/
abbrev cPb : Fin 80 := 13
/-- The order of `IntCmp` (bank register `IntCmp.ord`). -/
abbrev cOrd : Fin 80 := 14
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
/-- The radix (preserved). -/
abbrev beta : Fin 80 := 57
/-- The frontier. -/
abbrev frontier : Fin 80 := 59
/-- Output: `0` exactly when the test (1.19) fails, i.e. the exchange is due. -/
abbrev res : Fin 80 := 60
/-- Input: the pointer to `d_{κ+1}`. -/
abbrev pdk1 : Fin 80 := 64
/-- Input: the pointer to `d_p`. -/
abbrev pdp : Fin 80 := 65
/-- Input: the pointer to `d_{p+1}`. -/
abbrev pdp1 : Fin 80 := 66
/-- Input: the pointer to `λ_κp`. -/
abbrev plam : Fin 80 := 67
/-- The pointer to `d_{κ+1} d_p`. -/
abbrev a1 : Fin 80 := 68
/-- The pointer to `λ_κp²`. -/
abbrev a2 : Fin 80 := 69
/-- The pointer to `X = d_{κ+1} d_p + λ_κp²`. -/
abbrev x1 : Fin 80 := 70
/-- The pointer to `2 X`. -/
abbrev x2 : Fin 80 := 71
/-- The pointer to `4 X`. -/
abbrev x4 : Fin 80 := 72
/-- The pointer to `Y = d_{p+1}²`. -/
abbrev y1 : Fin 80 := 73
/-- The pointer to `2 Y`. -/
abbrev y2 : Fin 80 := 74
/-- The pointer to `3 Y`. -/
abbrev y3 : Fin 80 := 75

/-- **The test (1.19) in integers**: `res = 0` exactly when `4 X < 3 Y`. -/
def program : Code .standard 80 := ram[
  mPa ← pdk1; mPb ← pdp; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫; a1 ← mRes; frontier ← mFrontier;
  mPa ← plam; mPb ← plam; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫; a2 ← mRes; frontier ← mFrontier;
  sPa ← a1; sPb ← a2; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫; x1 ← sRes; frontier ← sFrontier;
  sPa ← x1; sPb ← x1; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫; x2 ← sRes; frontier ← sFrontier;
  sPa ← x2; sPb ← x2; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫; x4 ← sRes; frontier ← sFrontier;
  mPa ← pdp1; mPb ← pdp1; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫; y1 ← mRes; frontier ← mFrontier;
  sPa ← y1; sPb ← y1; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫; y2 ← sRes; frontier ← sFrontier;
  sPa ← y2; sPb ← y1; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫; y3 ← sRes; frontier ← sFrontier;
  cPa ← x4; cPb ← y3;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫; res ← cOrd ]

/-- The instruction bound, for operands below `2 ^ K`. -/
def time (K : ℕ) : ℕ := 1500 * (K + 1) ^ 2

/-- The cells allocated. -/
def alloc (K : ℕ) : ℕ := 40 * (K + 1)

/-- The nine calls fit the instruction bound. -/
theorem time_le {K m₁ m₂ m₃ m₄ m₅ m₆ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ c₁ c₂ : ℕ}
    (h₁ : m₁ ≤ K) (h₂ : m₂ ≤ K) (h₃ : m₃ ≤ K) (h₄ : m₄ ≤ K) (h₅ : m₅ ≤ K) (h₆ : m₆ ≤ K)
    (g₁ : s₁ ≤ 2 * K + 3) (g₂ : s₂ ≤ 2 * K + 3) (g₃ : s₃ ≤ 2 * K + 3) (g₄ : s₄ ≤ 2 * K + 3)
    (g₅ : s₅ ≤ 2 * K + 3) (g₆ : s₆ ≤ 2 * K + 3) (g₇ : s₇ ≤ 2 * K + 3) (g₈ : s₈ ≤ 2 * K + 3)
    (g₉ : s₉ ≤ 2 * K + 3) (g₁₀ : s₁₀ ≤ 2 * K + 3) (k₁ : c₁ ≤ 2 * K + 3) (k₂ : c₂ ≤ 2 * K + 3) :
    IntMul.time m₁ m₂ + IntMul.time m₃ m₄ + IntAdd.time s₁ s₂ + IntAdd.time s₃ s₄ +
      IntAdd.time s₅ s₆ + IntMul.time m₅ m₆ + IntAdd.time s₇ s₈ + IntAdd.time s₉ s₁₀ +
      IntCmp.time c₁ c₂ + 60 ≤ time K := by
  unfold IntMul.time IntAdd.time IntCmp.time time
  have e₁ : 13 * m₁ * m₂ ≤ 13 * (K * K) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
  have e₂ : 13 * m₃ * m₄ ≤ 13 * (K * K) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h₃ h₄)
  have e₃ : 13 * m₅ * m₆ ≤ 13 * (K * K) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h₅ h₆)
  have e₄ : 1500 * (K + 1) ^ 2 = 1500 * (K * K) + 3000 * K + 1500 := by ring
  omega

/-- The nine calls fit the allocation bound. -/
theorem alloc_le {K m₁ m₂ m₃ m₄ m₅ m₆ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ : ℕ}
    (h₁ : m₁ ≤ K) (h₂ : m₂ ≤ K) (h₃ : m₃ ≤ K) (h₄ : m₄ ≤ K) (h₅ : m₅ ≤ K) (h₆ : m₆ ≤ K)
    (g₁ : s₁ ≤ 2 * K + 3) (g₂ : s₂ ≤ 2 * K + 3) (g₃ : s₃ ≤ 2 * K + 3) (g₄ : s₄ ≤ 2 * K + 3)
    (g₅ : s₅ ≤ 2 * K + 3) (g₆ : s₆ ≤ 2 * K + 3) (g₇ : s₇ ≤ 2 * K + 3) (g₈ : s₈ ≤ 2 * K + 3)
    (g₉ : s₉ ≤ 2 * K + 3) (g₁₀ : s₁₀ ≤ 2 * K + 3) :
    IntMul.alloc m₁ m₂ + IntMul.alloc m₃ m₄ + IntAdd.alloc s₁ s₂ + IntAdd.alloc s₃ s₄ +
      IntAdd.alloc s₅ s₆ + IntMul.alloc m₅ m₆ + IntAdd.alloc s₇ s₈ + IntAdd.alloc s₉ s₁₀ ≤
        alloc K := by
  unfold IntMul.alloc IntAdd.alloc alloc
  have := max_le g₁ g₂
  have := max_le g₃ g₄
  have := max_le g₅ g₆
  have := max_le g₇ g₈
  have := max_le g₉ g₁₀
  omega

/-- **The test (1.19) on the word RAM.** For integers `D₁ = d_{κ+1}` at `pdk1`, `D = d_p` at `pdp`,
`D' = d_{p+1}` at `pdp1` and `Λ = λ_κp` at `plam` below the frontier `F`, all below `2 ^ K` in
absolute value, the program leaves in `res` a number that is `0` exactly when
`4 (D₁ D + Λ²) < 3 D'²`, within `time K` instructions and `alloc K` cells. Memory below `F` is
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 80) {K F : ℕ} {D1 Dp Dp1 Lm : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F)
    (h1 : IntAt w x.mem (x.regs pdk1) D1 F) (h2 : IntAt w x.mem (x.regs pdp) Dp F)
    (h3 : IntAt w x.mem (x.regs pdp1) Dp1 F) (h4 : IntAt w x.mem (x.regs plam) Lm F)
    (hK1 : D1.natAbs < 2 ^ K) (hK2 : Dp.natAbs < 2 ^ K) (hK3 : Dp1.natAbs < 2 ^ K)
    (hK4 : Lm.natAbs < 2 ^ K) (hfit : Fits w (F + alloc K)) :
    ∃ y, ExecWithin w program x y (time K) ∧
      (y.regs res = 0 ↔ 4 * (D1 * Dp + Lm ^ 2) < 3 * Dp1 ^ 2) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc K := by
  -- digit counts
  have l₁ := lll_digitLen_le hw hK1
  have l₂ := lll_digitLen_le hw hK2
  have l₃ := lll_digitLen_le hw hK3
  have l₄ := lll_digitLen_le hw hK4
  obtain ⟨A1, hA1⟩ : ∃ v, D1 * Dp = v := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ v, Lm * Lm = v := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ v, A1 + A2 = v := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ v, X1 + X1 = v := ⟨_, rfl⟩
  obtain ⟨X4, hX4⟩ : ∃ v, X2 + X2 = v := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ v, Dp1 * Dp1 = v := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ v, Y1 + Y1 = v := ⟨_, rfl⟩
  obtain ⟨Y3, hY3⟩ : ∃ v, Y2 + Y1 = v := ⟨_, rfl⟩
  have dA1 : digitLen w A1.natAbs ≤ 2 * K := by
    have := lll_digitLen_mul hw D1 Dp; rw [hA1] at this; omega
  have dA2 : digitLen w A2.natAbs ≤ 2 * K := by
    have := lll_digitLen_mul hw Lm Lm; rw [hA2] at this; omega
  have dX1 : digitLen w X1.natAbs ≤ 2 * K + 1 := by
    have := lll_digitLen_add hw A1 A2; rw [hX1] at this
    have := max_le dA1 dA2; omega
  have dX2 : digitLen w X2.natAbs ≤ 2 * K + 2 := by
    have := lll_digitLen_add hw X1 X1; rw [hX2, max_self] at this; omega
  have dX4 : digitLen w X4.natAbs ≤ 2 * K + 3 := by
    have := lll_digitLen_add hw X2 X2; rw [hX4, max_self] at this; omega
  have dY1 : digitLen w Y1.natAbs ≤ 2 * K := by
    have := lll_digitLen_mul hw Dp1 Dp1; rw [hY1] at this; omega
  have dY2 : digitLen w Y2.natAbs ≤ 2 * K + 1 := by
    have := lll_digitLen_add hw Y1 Y1; rw [hY2, max_self] at this; omega
  have dY3 : digitLen w Y3.natAbs ≤ 2 * K + 2 := by
    have := lll_digitLen_add hw Y2 Y1; rw [hY3] at this
    have := max_le dY2 (show digitLen w Y1.natAbs ≤ 2 * K + 1 by omega); omega
  have hT := time_le l₁ l₂ l₄ l₄ l₃ l₃ (show digitLen w A1.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w A2.natAbs ≤ 2 * K + 3 by omega) (show digitLen w X1.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w X1.natAbs ≤ 2 * K + 3 by omega) (show digitLen w X2.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w X2.natAbs ≤ 2 * K + 3 by omega) (show digitLen w Y1.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w Y1.natAbs ≤ 2 * K + 3 by omega) (show digitLen w Y2.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w Y1.natAbs ≤ 2 * K + 3 by omega) dX4 (show digitLen w Y3.natAbs ≤ 2 * K + 3 by omega)
  have hA := alloc_le l₁ l₂ l₄ l₄ l₃ l₃ (show digitLen w A1.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w A2.natAbs ≤ 2 * K + 3 by omega) (show digitLen w X1.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w X1.natAbs ≤ 2 * K + 3 by omega) (show digitLen w X2.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w X2.natAbs ≤ 2 * K + 3 by omega) (show digitLen w Y1.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w Y1.natAbs ≤ 2 * K + 3 by omega) (show digitLen w Y2.natAbs ≤ 2 * K + 3 by omega)
    (show digitLen w Y1.natAbs ≤ 2 * K + 3 by omega)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pdk1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pdp = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pdp1 = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs plam = p := ⟨_, rfl⟩
  rw [hP1] at h1
  rw [hP2] at h2
  rw [hP3] at h3
  rw [hP4] at h4
  unfold program
  -- `A1 = D1 Dp`
  wram_exec [hP1, hP2, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntMul.exec hw (x₁.comap (natBank (k := 36) (n := 80) (by norm_num)))
    (z₁ := D1) (z₂ := Dp) (f := F)
    (by show x₁.regs mBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs mFrontier = F; subst hx₁; wram_simp [hf])
    (by show IntAt w x₁.mem (x₁.regs mPa) D1 F; rw [em₁]; subst hx₁; wram_simp [hP1]; exact h1)
    (by show IntAt w x₁.mem (x₁.regs mPb) Dp F; rw [em₁]; subst hx₁; wram_simp [hP2]; exact h2)
    (hfit.of_le (by unfold IntMul.alloc at hA ⊢; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨r₁, i₁, f₁, m₁, -, -, -⟩, o₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFrontier = F' := ⟨_, rfl⟩
  replace r₁ : y₁.regs mRes = F := r₁
  replace i₁ : IntAt w y₁.mem F A1 F₁ := hA1 ▸ hF₁ ▸ i₁
  replace f₁ : F₁ ≤ F + IntMul.alloc (digitLen w D1.natAbs) (digitLen w Dp.natAbs) := hF₁ ▸ f₁
  replace m₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [m₁ a ha, em₁]
  have q₁ : ∀ q : Fin 80, 36 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => o₁ q (natBank_ne _ hq)
  have v₁ : y₁.regs plam = P4 ∧ y₁.regs pdp1 = P3 ∧ y₁.regs beta = radix w := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [q₁ _ (by decide)]; subst hx₁; wram_simp [hP4, hP3, hbeta])
  have lt₁ : F < F₁ := i₁.lt
  -- `A2 = Lm Lm`
  wram_exec [r₁, hF₁, v₁.1, v₁.2.2]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IntMul.exec hw (x₂.comap (natBank (k := 36) (n := 80) (by norm_num)))
    (z₁ := Lm) (z₂ := Lm) (f := F₁)
    (by show x₂.regs mBeta = radix w; subst hx₂; wram_simp [v₁.2.2])
    (by show x₂.regs mFrontier = F₁; subst hx₂; wram_simp)
    (by show IntAt w x₂.mem (x₂.regs mPa) Lm F₁; rw [em₂]; subst hx₂; wram_simp [v₁.1]
        exact (h4.mono_mem m₁).mono lt₁.le)
    (by show IntAt w x₂.mem (x₂.regs mPb) Lm F₁; rw [em₂]; subst hx₂; wram_simp [v₁.1]
        exact (h4.mono_mem m₁).mono lt₁.le)
    (hfit.of_le (by unfold IntMul.alloc at hA f₁ ⊢; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨r₂, i₂, f₂, m₂, -, -, -⟩, o₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace r₂ : y₂.regs mRes = F₁ := r₂
  replace i₂ : IntAt w y₂.mem F₁ A2 F₂ := hA2 ▸ hF₂ ▸ i₂
  replace f₂ : F₂ ≤ F₁ + IntMul.alloc (digitLen w Lm.natAbs) (digitLen w Lm.natAbs) := hF₂ ▸ f₂
  replace m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [m₂ a ha, em₂]
  have q₂ : ∀ q : Fin 80, 36 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => o₂ q (natBank_ne _ hq)
  have v₂ : y₂.regs a1 = F ∧ y₂.regs pdp1 = P3 ∧ y₂.regs beta = radix w := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [q₂ _ (by decide)]; subst hx₂; wram_simp [r₁, v₁.2.1, v₁.2.2])
  have lt₂ : F₁ < F₂ := i₂.lt
  -- `X1 = A1 + A2`
  wram_exec [r₂, hF₂, v₂.1, v₂.2.2]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (IntAdd.exec hw (x₃.comap (natBank (k := 30) (n := 80) (by norm_num)))
    (z₁ := A1) (z₂ := A2) (f := F₂)
    (by show x₃.regs sBeta = radix w; subst hx₃; wram_simp [v₂.2.2])
    (by show x₃.regs sFrontier = F₂; subst hx₃; wram_simp)
    (by show IntAt w x₃.mem (x₃.regs sPa) A1 F₂; rw [em₃]; subst hx₃; wram_simp [v₂.1]
        exact (i₁.mono_mem m₂).mono lt₂.le)
    (by show IntAt w x₃.mem (x₃.regs sPb) A2 F₂; rw [em₃]; subst hx₃; wram_simp; exact i₂)
    (hfit.of_le (by unfold IntMul.alloc IntAdd.alloc at *; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨r₃, i₃, f₃, m₃, -, -, -⟩, o₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs sFrontier = F' := ⟨_, rfl⟩
  replace r₃ : y₃.regs sRes = F₂ := r₃
  replace i₃ : IntAt w y₃.mem F₂ X1 F₃ := hX1 ▸ hF₃ ▸ i₃
  replace f₃ : F₃ ≤ F₂ + IntAdd.alloc (digitLen w A1.natAbs) (digitLen w A2.natAbs) := hF₃ ▸ f₃
  replace m₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [m₃ a ha, em₃]
  have q₃ : ∀ q : Fin 80, 30 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq => o₃ q (natBank_ne _ hq)
  have v₃ : y₃.regs pdp1 = P3 ∧ y₃.regs beta = radix w := by
    refine ⟨?_, ?_⟩ <;> (rw [q₃ _ (by decide)]; subst hx₃; wram_simp [v₂.2.1, v₂.2.2])
  have lt₃ : F₂ < F₃ := i₃.lt
  -- `X2 = X1 + X1`
  wram_exec [r₃, hF₃, v₃.2]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (IntAdd.exec hw (x₄.comap (natBank (k := 30) (n := 80) (by norm_num)))
    (z₁ := X1) (z₂ := X1) (f := F₃)
    (by show x₄.regs sBeta = radix w; subst hx₄; wram_simp [v₃.2])
    (by show x₄.regs sFrontier = F₃; subst hx₄; wram_simp)
    (by show IntAt w x₄.mem (x₄.regs sPa) X1 F₃; rw [em₄]; subst hx₄; wram_simp; exact i₃)
    (by show IntAt w x₄.mem (x₄.regs sPb) X1 F₃; rw [em₄]; subst hx₄; wram_simp; exact i₃)
    (hfit.of_le (by unfold IntMul.alloc IntAdd.alloc at *; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨r₄, i₄, f₄, m₄, -, -, -⟩, o₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs sFrontier = F' := ⟨_, rfl⟩
  replace r₄ : y₄.regs sRes = F₃ := r₄
  replace i₄ : IntAt w y₄.mem F₃ X2 F₄ := hX2 ▸ hF₄ ▸ i₄
  replace f₄ : F₄ ≤ F₃ + IntAdd.alloc (digitLen w X1.natAbs) (digitLen w X1.natAbs) := hF₄ ▸ f₄
  replace m₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [m₄ a ha, em₄]
  have q₄ : ∀ q : Fin 80, 30 ≤ q.val → y₄.regs q = x₄.regs q := fun q hq => o₄ q (natBank_ne _ hq)
  have v₄ : y₄.regs pdp1 = P3 ∧ y₄.regs beta = radix w := by
    refine ⟨?_, ?_⟩ <;> (rw [q₄ _ (by decide)]; subst hx₄; wram_simp [v₃.1, v₃.2])
  have lt₄ : F₃ < F₄ := i₄.lt
  -- `X4 = X2 + X2`
  wram_exec [r₄, hF₄, v₄.2]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  wram_call (IntAdd.exec hw (x₅.comap (natBank (k := 30) (n := 80) (by norm_num)))
    (z₁ := X2) (z₂ := X2) (f := F₄)
    (by show x₅.regs sBeta = radix w; subst hx₅; wram_simp [v₄.2])
    (by show x₅.regs sFrontier = F₄; subst hx₅; wram_simp)
    (by show IntAt w x₅.mem (x₅.regs sPa) X2 F₄; rw [em₅]; subst hx₅; wram_simp; exact i₄)
    (by show IntAt w x₅.mem (x₅.regs sPb) X2 F₄; rw [em₅]; subst hx₅; wram_simp; exact i₄)
    (hfit.of_le (by unfold IntMul.alloc IntAdd.alloc at *; omega)))
    renamed (natBank_injective _) with y₅ ⟨⟨r₅, i₅, f₅, m₅, -, -, -⟩, o₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F', y₅.regs sFrontier = F' := ⟨_, rfl⟩
  replace r₅ : y₅.regs sRes = F₄ := r₅
  replace i₅ : IntAt w y₅.mem F₄ X4 F₅ := hX4 ▸ hF₅ ▸ i₅
  replace f₅ : F₅ ≤ F₄ + IntAdd.alloc (digitLen w X2.natAbs) (digitLen w X2.natAbs) := hF₅ ▸ f₅
  replace m₅ : ∀ a < F₄, y₅.mem a = y₄.mem a := fun a ha => by rw [m₅ a ha, em₅]
  have q₅ : ∀ q : Fin 80, 30 ≤ q.val → y₅.regs q = x₅.regs q := fun q hq => o₅ q (natBank_ne _ hq)
  have v₅ : y₅.regs pdp1 = P3 ∧ y₅.regs beta = radix w := by
    refine ⟨?_, ?_⟩ <;> (rw [q₅ _ (by decide)]; subst hx₅; wram_simp [v₄.1, v₄.2])
  have lt₅ : F₄ < F₅ := i₅.lt
  have h3₅ : IntAt w y₅.mem P3 Dp1 F₅ := by
    have e₁ : ∀ a < F, y₅.mem a = x.mem a := fun a ha => by
      rw [m₅ a (by omega), m₄ a (by omega), m₃ a (by omega), m₂ a (by omega), m₁ a ha]
    exact (h3.mono_mem e₁).mono (by omega)
  -- `Y1 = Dp1 Dp1`
  wram_exec [r₅, hF₅, v₅.1, v₅.2]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  wram_call (IntMul.exec hw (x₆.comap (natBank (k := 36) (n := 80) (by norm_num)))
    (z₁ := Dp1) (z₂ := Dp1) (f := F₅)
    (by show x₆.regs mBeta = radix w; subst hx₆; wram_simp [v₅.2])
    (by show x₆.regs mFrontier = F₅; subst hx₆; wram_simp)
    (by show IntAt w x₆.mem (x₆.regs mPa) Dp1 F₅; rw [em₆]; subst hx₆; wram_simp [v₅.1]
        exact h3₅)
    (by show IntAt w x₆.mem (x₆.regs mPb) Dp1 F₅; rw [em₆]; subst hx₆; wram_simp [v₅.1]
        exact h3₅)
    (hfit.of_le (by unfold IntMul.alloc IntAdd.alloc at *; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨r₆, i₆, f₆, m₆, -, -, -⟩, o₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs mFrontier = F' := ⟨_, rfl⟩
  replace r₆ : y₆.regs mRes = F₅ := r₆
  replace i₆ : IntAt w y₆.mem F₅ Y1 F₆ := hY1 ▸ hF₆ ▸ i₆
  replace f₆ : F₆ ≤ F₅ + IntMul.alloc (digitLen w Dp1.natAbs) (digitLen w Dp1.natAbs) := hF₆ ▸ f₆
  replace m₆ : ∀ a < F₅, y₆.mem a = y₅.mem a := fun a ha => by rw [m₆ a ha, em₆]
  have q₆ : ∀ q : Fin 80, 36 ≤ q.val → y₆.regs q = x₆.regs q := fun q hq => o₆ q (natBank_ne _ hq)
  have v₆ : y₆.regs beta = radix w := by rw [q₆ _ (by decide)]; subst hx₆; wram_simp [v₅.2]
  have lt₆ : F₅ < F₆ := i₆.lt
  -- `Y2 = Y1 + Y1`
  wram_exec [r₆, hF₆, v₆]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = y₆.mem := by subst hx₇; rfl
  wram_call (IntAdd.exec hw (x₇.comap (natBank (k := 30) (n := 80) (by norm_num)))
    (z₁ := Y1) (z₂ := Y1) (f := F₆)
    (by show x₇.regs sBeta = radix w; subst hx₇; wram_simp [v₆])
    (by show x₇.regs sFrontier = F₆; subst hx₇; wram_simp)
    (by show IntAt w x₇.mem (x₇.regs sPa) Y1 F₆; rw [em₇]; subst hx₇; wram_simp; exact i₆)
    (by show IntAt w x₇.mem (x₇.regs sPb) Y1 F₆; rw [em₇]; subst hx₇; wram_simp; exact i₆)
    (hfit.of_le (by unfold IntMul.alloc IntAdd.alloc at *; omega)))
    renamed (natBank_injective _) with y₇ ⟨⟨r₇, i₇, f₇, m₇, -, -, -⟩, o₇⟩
  obtain ⟨F₇, hF₇⟩ : ∃ F', y₇.regs sFrontier = F' := ⟨_, rfl⟩
  replace r₇ : y₇.regs sRes = F₆ := r₇
  replace i₇ : IntAt w y₇.mem F₆ Y2 F₇ := hY2 ▸ hF₇ ▸ i₇
  replace f₇ : F₇ ≤ F₆ + IntAdd.alloc (digitLen w Y1.natAbs) (digitLen w Y1.natAbs) := hF₇ ▸ f₇
  replace m₇ : ∀ a < F₆, y₇.mem a = y₆.mem a := fun a ha => by rw [m₇ a ha, em₇]
  have q₇ : ∀ q : Fin 80, 30 ≤ q.val → y₇.regs q = x₇.regs q := fun q hq => o₇ q (natBank_ne _ hq)
  have v₇ : y₇.regs y1 = F₅ ∧ y₇.regs beta = radix w := by
    refine ⟨?_, ?_⟩ <;> (rw [q₇ _ (by decide)]; subst hx₇; wram_simp [r₆, v₆])
  have lt₇ : F₆ < F₇ := i₇.lt
  -- `Y3 = Y2 + Y1`
  wram_exec [r₇, hF₇, v₇.1, v₇.2]
  refine WP.name fun x₈ hx₈ => ?_
  have em₈ : x₈.mem = y₇.mem := by subst hx₈; rfl
  wram_call (IntAdd.exec hw (x₈.comap (natBank (k := 30) (n := 80) (by norm_num)))
    (z₁ := Y2) (z₂ := Y1) (f := F₇)
    (by show x₈.regs sBeta = radix w; subst hx₈; wram_simp [v₇.2])
    (by show x₈.regs sFrontier = F₇; subst hx₈; wram_simp)
    (by show IntAt w x₈.mem (x₈.regs sPa) Y2 F₇; rw [em₈]; subst hx₈; wram_simp; exact i₇)
    (by show IntAt w x₈.mem (x₈.regs sPb) Y1 F₇; rw [em₈]; subst hx₈; wram_simp [v₇.1]
        exact (i₆.mono_mem m₇).mono lt₇.le)
    (hfit.of_le (by unfold IntMul.alloc IntAdd.alloc at *; omega)))
    renamed (natBank_injective _) with y₈ ⟨⟨r₈, i₈, f₈, m₈, -, -, -⟩, o₈⟩
  obtain ⟨F₈, hF₈⟩ : ∃ F', y₈.regs sFrontier = F' := ⟨_, rfl⟩
  replace r₈ : y₈.regs sRes = F₇ := r₈
  replace i₈ : IntAt w y₈.mem F₇ Y3 F₈ := hY3 ▸ hF₈ ▸ i₈
  replace f₈ : F₈ ≤ F₇ + IntAdd.alloc (digitLen w Y2.natAbs) (digitLen w Y1.natAbs) := hF₈ ▸ f₈
  replace m₈ : ∀ a < F₇, y₈.mem a = y₇.mem a := fun a ha => by rw [m₈ a ha, em₈]
  have q₈ : ∀ q : Fin 80, 30 ≤ q.val → y₈.regs q = x₈.regs q := fun q hq => o₈ q (natBank_ne _ hq)
  have v₈ : y₈.regs x4 = F₄ := by
    rw [q₈ _ (by decide)]; subst hx₈; wram_simp
    rw [q₇ _ (by decide)]; subst hx₇; wram_simp
    rw [q₆ _ (by decide)]; subst hx₆; wram_simp [r₅]
  have lt₈ : F₇ < F₈ := i₈.lt
  have i₅₈ : IntAt w y₈.mem F₄ X4 F₈ := by
    have e₁ : ∀ a < F₅, y₈.mem a = y₅.mem a := fun a ha => by
      rw [m₈ a (by omega), m₇ a (by omega), m₆ a ha]
    exact (i₅.mono_mem e₁).mono (by omega)
  -- the comparison `4 X` against `3 Y`
  have hfF₈ : Fits w F₈ := hfit.of_le (by unfold IntMul.alloc IntAdd.alloc at *; omega)
  wram_exec [r₈, hF₈, v₈]
  refine WP.name fun x₉ hx₉ => ?_
  have em₉ : x₉.mem = y₈.mem := by subst hx₉; rfl
  wram_call (IntCmp.exec hw (x₉.comap (natBank (k := 18) (n := 80) (by norm_num)))
    (z₁ := X4) (z₂ := Y3) (f := F₈)
    (by show IntAt w x₉.mem (x₉.regs cPa) X4 F₈; rw [em₉]; subst hx₉; wram_simp; exact i₅₈)
    (by show IntAt w x₉.mem (x₉.regs cPb) Y3 F₈; rw [em₉]; subst hx₉; wram_simp; exact i₈)
    hfF₈)
    renamed (natBank_injective _) with y₉ ⟨⟨r₉, m₉, -, -⟩, o₉⟩
  have q₉ : ∀ q : Fin 80, 18 ≤ q.val → y₉.regs q = x₉.regs q := fun q hq => o₉ q (natBank_ne _ hq)
  have v₉ : y₉.regs frontier = F₈ := by rw [q₉ _ (by decide)]; subst hx₉; wram_simp
  have hord : y₉.regs cOrd = if X4 < Y3 then 0 else if X4 = Y3 then 1 else 2 := r₉
  have hm₉ : ∀ a < F, y₉.mem a = x.mem a := fun a ha => by
    have : y₉.mem = x₉.mem := m₉
    rw [this, em₉, m₈ a (by omega), m₇ a (by omega), m₆ a (by omega), m₅ a (by omega),
      m₄ a (by omega), m₃ a (by omega), m₂ a (by omega), m₁ a ha]
  have hX4v : X4 = 4 * (D1 * Dp + Lm ^ 2) := by rw [← hX4, ← hX2, ← hX1, ← hA1, ← hA2]; ring
  have hY3v : Y3 = 3 * Dp1 ^ 2 := by rw [← hY3, ← hY2, ← hY1]; ring
  have hord' : y₉.regs cOrd = 0 ↔ X4 < Y3 := by
    rw [hord]
    by_cases hlt : X4 < Y3
    · rw [ite_eq_left hlt]
      exact ⟨fun _ => hlt, fun _ => rfl⟩
    · rw [ite_eq_right hlt]
      refine ⟨fun h => ?_, fun h => absurd h hlt⟩
      split_ifs at h
  wram_exec [v₉]
  refine ⟨?_, fun a ha => by wram_simp; exact hm₉ a ha, by wram_simp [v₉]; omega, ?_⟩
  · wram_simp
    rw [← hX4v, ← hY3v]
    exact hord'
  · wram_simp [v₉]
    unfold IntMul.alloc IntAdd.alloc at *
    omega

/-- `LLLLovaszW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 80 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {K F : ℕ} {D1 Dp Dp1 Lm : ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (h1 : IntAt w x.mem (x.regs (g pdk1)) D1 F) (h2 : IntAt w x.mem (x.regs (g pdp)) Dp F)
    (h3 : IntAt w x.mem (x.regs (g pdp1)) Dp1 F) (h4 : IntAt w x.mem (x.regs (g plam)) Lm F)
    (hK1 : D1.natAbs < 2 ^ K) (hK2 : Dp.natAbs < 2 ^ K) (hK3 : Dp1.natAbs < 2 ^ K)
    (hK4 : Lm.natAbs < 2 ^ K) (hfit : Fits w (F + alloc K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time K) ∧
      (y.regs (g res) = 0 ↔ 4 * (D1 * Dp + Lm ^ 2) < 3 * Dp1 ^ 2) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ F ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ F + alloc K ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf h1 h2 h3 h4 hK1 hK2 hK3 hK4 hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end LLLLovaszW

end ShortestVectorLIP.WordRAM
