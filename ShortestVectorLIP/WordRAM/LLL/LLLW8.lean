import ShortestVectorLIP.WordRAM.LLL.LLLW7

/-!
# The integral reduction algorithm on the word RAM, VIII: the initialization program

The initialization `ShortestVectorLIP.LLL.iInit` of the integral version of the basis reduction
algorithm of [LLL82, §1] on the word RAM: from the input basis in the basis table, a `λ` table of
pointers to `0` and a `d` vector of pointers to `1` (the tables of `initTables z 0`), the program
`LLLInitW.program` fills in the tables of `initTables z n`, which are those of `iInit z`. The
program `LLLMaxNormW.program` computes the bound `maxNormSq z` of the input. It proves no numbered
lemma of the paper.

## The program

`LLLInitW.program` (`105` registers; `LLLDotW` and `LLLRecW` in the bank `0, …, 79`): for every row
`i < n` and every column `t ≤ i`,

* `colCompute`: the inner product `z_i ⬝ z_t` (`LLLDotW`, from the pointer to `0` in `pz0`), then
  the recurrence `initU` (`LLLRecW`) with the current `d` and the rows `i` and `t` of `λ`;
* `colStore`: the pointer of the result into the cell of `λ_it` for `t < i`, and of `d_{i+1}` for
  `t = i`.

The tables before column `t` of row `i` are those of `initRow … t` (`initLam`, `initD`), so each
step is the corresponding step of `initRow` or of `initTables`.

## Costs

With `Lb = ⌊log₂ (maxNormSq z)⌋ + 1` (all entries and partial inner products of the input are
below `2 ^ Lb`, `natAbs_tabAt_le`, `natAbs_partial_dot_le`) and `K = lllBits z` (the bound of
`iInit`, and of every intermediate value of the recurrence by `initU_natAbs_lt`), every column
costs at most `colTime n m Lb K` instructions and `colAlloc n m Lb K` cells.

## The bound `maxNormSq`

`LLLMaxNormW.program` (`105` registers; `LLLDotW` in the bank `0, …, 79` and `IntCmp` in
`0, …, 17`): for every row `i < n`, the inner product `|z_i|²` (`LLLDotW`) and a comparison with the
running maximum (`IntCmp`), starting from `1`; the result is `maxNormPre z n = maxNormSq z`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.LLL

namespace LLLInitW

/-- The radix of `LLLDotW` / `LLLRecW` (bank register `57`). -/
abbrev bBeta : Fin 105 := 57
/-- The half width of `LLLRecW` (bank register `LLLRecW.half`). -/
abbrev bHalf : Fin 105 := 58
/-- The frontier of `LLLDotW` / `LLLRecW` (bank register `59`). -/
abbrev bFrontier : Fin 105 := 59
/-- The result of `LLLDotW` / `LLLRecW` (bank register `60`). -/
abbrev bRes : Fin 105 := 60
/-- `LLLDotW.pa` / `LLLRecW.pdv` (bank register `64`). -/
abbrev b64 : Fin 105 := 64
/-- `LLLDotW.pb` / `LLLRecW.pa` (bank register `65`). -/
abbrev b65 : Fin 105 := 65
/-- `LLLDotW.len` / `LLLRecW.pb` (bank register `66`). -/
abbrev b66 : Fin 105 := 66
/-- `LLLDotW.acc` / `LLLRecW.len` (bank register `67`). -/
abbrev b67 : Fin 105 := 67
/-- `LLLRecW.acc` (bank register `68`). -/
abbrev b68 : Fin 105 := 68
/-- Input: `Pb + 2` (preserved). -/
abbrev pbt : Fin 105 := 80
/-- Input: `Pl + 2` (preserved). -/
abbrev plt : Fin 105 := 81
/-- Input: `Pd + 1` (preserved). -/
abbrev pdc : Fin 105 := 82
/-- Input: `m` (preserved). -/
abbrev mm : Fin 105 := 83
/-- Input: `n` (preserved). -/
abbrev nn : Fin 105 := 84
/-- The radix (preserved). -/
abbrev beta : Fin 105 := 85
/-- The half width (preserved). -/
abbrev half : Fin 105 := 86
/-- The frontier. -/
abbrev frontier : Fin 105 := 87
/-- Input: the pointer to the integer `0` (preserved). -/
abbrev pz0 : Fin 105 := 88
/-- Constant one. -/
abbrev one : Fin 105 := 89
/-- The row `i`. -/
abbrev ii : Fin 105 := 90
/-- The column `t`. -/
abbrev tt : Fin 105 := 91
/-- `i + 1`. -/
abbrev ilim : Fin 105 := 92
/-- The first cell of row `i` of the basis. -/
abbrev rowb : Fin 105 := 93
/-- Scratch. -/
abbrev tmp : Fin 105 := 94
/-- The first cell of row `i` of `λ`. -/
abbrev rowl : Fin 105 := 95
/-- The pointer to the new number. -/
abbrev uu : Fin 105 := 96
/-- Address scratch. -/
abbrev addr : Fin 105 := 97

/-- The number of column `t` of row `i`: `z_i ⬝ z_t`, then the recurrence `initU`. -/
def colCompute : Code .standard 105 := ram[
  rowb ← ii * mm; rowb ← pbt + rowb; tmp ← tt * mm; tmp ← pbt + tmp;
  b64 ← rowb; b65 ← tmp; b66 ← mm; b67 ← pz0; bBeta ← beta; bFrontier ← frontier;
  ⟪LLLDotW.program.rename (natBank (by norm_num))⟫;
  uu ← bRes; frontier ← bFrontier;
  rowl ← ii * nn; rowl ← plt + rowl; tmp ← tt * nn; tmp ← plt + tmp;
  b64 ← pdc; b65 ← rowl; b66 ← tmp; b67 ← tt; b68 ← uu; bBeta ← beta; bHalf ← half;
  bFrontier ← frontier;
  ⟪LLLRecW.program.rename (natBank (by norm_num))⟫;
  uu ← bRes; frontier ← bFrontier ]

/-- Store the number into `λ_it` (`t < i`) or `d_{i+1}` (`t = i`). -/
def colStore : Code .standard 105 := ram[
  if tt < ii then [ addr ← rowl + tt; *addr ← uu ]
  else [ addr ← pdc + ii; addr ← addr + one; *addr ← uu ];
  tt ← tt + one ]

/-- Column `t` of row `i`. -/
def colBody : Code .standard 105 := ram[ ⟪colCompute⟫; ⟪colStore⟫ ]

/-- The loop over the columns `t ≤ i`. -/
def colLoop : Code .standard 105 := .loop (.lt tt ilim) colBody

/-- Row `i`. -/
def rowBody : Code .standard 105 := ram[ tt ← #0; ilim ← ii + one; ⟪colLoop⟫; ii ← ii + one ]

/-- The loop over the rows. -/
def rowLoop : Code .standard 105 := .loop (.lt ii nn) rowBody

/-- **The initialization** (`initTables`). -/
def program : Code .standard 105 := ram[ one ← #1; ii ← #0; ⟪rowLoop⟫ ]

/-- The instruction bound of one column. -/
def colTime (n m Lb K : ℕ) : ℕ := LLLVec.time m Lb + LLLRecW.time n K + 40

/-- The cells allocated by one column. -/
def colAlloc (n m Lb K : ℕ) : ℕ := LLLVec.alloc m Lb + LLLRecW.alloc n K

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 105} (hq : 80 ≤ q.val) :
    q ≠ bBeta ∧ q ≠ bHalf ∧ q ≠ bFrontier ∧ q ≠ b64 ∧ q ≠ b65 ∧ q ≠ b66 ∧ q ≠ b67 ∧
      q ≠ b68 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **The number of one column.** -/
private theorem colCompute_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 105) {n m : ℕ}
    {z : Fin n → Fin m → ℤ} {L : Fin n → Fin n → ℤ} {D : ℕ → ℤ} {i t : ℕ}
    {Pb Pl Pd lo hi F Lb K : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hf : y.regs frontier = F)
    (hpbt : y.regs pbt = Pb + 2) (hplt : y.regs plt = Pl + 2) (hpdc : y.regs pdc = Pd + 1)
    (hmm : y.regs mm = m) (hnn : y.regs nn = n) (hii : y.regs ii = i) (htt : y.regs tt = t)
    (hin : i < n) (hti : t ≤ i) (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F)
    (htab : TabsAt w y.mem Pb Pl Pd n m (tabAt z) (tabAt L) D lo hi F)
    (hz0 : IntOut w y.mem (y.regs pz0) 0 lo hi F)
    (hzK : ∀ r c, (tabAt z r c).natAbs < 2 ^ Lb)
    (hsK : ∀ t' ≤ m, (∑ c ∈ Finset.range t', tabAt z i c * tabAt z t c).natAbs < 2 ^ Lb)
    (hd0 : ∀ l < t, D l ≠ 0) (hdK : ∀ l ≤ t, (D l).natAbs < 2 ^ K)
    (haK : ∀ l < t, (tabAt L i l).natAbs < 2 ^ K) (hbK : ∀ l < t, (tabAt L t l).natAbs < 2 ^ K)
    (huK : ∀ l ≤ t, (lllRec D (tabAt L i) (tabAt L t)
      (∑ c ∈ Finset.range m, tabAt z i c * tabAt z t c) l).natAbs < 2 ^ K)
    (hfit : Fits w (F + colAlloc n m Lb K)) :
    ∃ y', ExecWithin w colCompute y y' (colTime n m Lb K) ∧
      IntOut w y'.mem (y'.regs uu) (lllRec D (tabAt L i) (tabAt L t)
        (∑ c ∈ Finset.range m, tabAt z i c * tabAt z t c) t) lo hi (y'.regs frontier) ∧
      y'.regs rowl = Pl + 2 + i * n ∧ (∀ a < F, y'.mem a = y.mem a) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + colAlloc n m Lb K ∧
      ∀ q : Fin 105, 80 ≤ q.val → q ≠ rowb → q ≠ tmp → q ≠ uu → q ≠ rowl → q ≠ frontier →
        y'.regs q = y.regs q := by
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay
  have hlay' : TabsLayout Pb Pl Pd n m lo hi := ⟨hlo, hPl, hPd, hhi⟩
  have hm1 : i * m + m ≤ n * m := by
    have := Nat.mul_le_mul_right m (show i + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hm2 : t * m + m ≤ n * m := by
    have := Nat.mul_le_mul_right m (show t + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hn1 : i * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show i + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hn2 : t * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show t + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hRa : LLLRecW.alloc t K ≤ LLLRecW.alloc n K := Nat.mul_le_mul_right _ (by omega)
  have hRt : LLLRecW.time t K ≤ LLLRecW.time n K := by
    unfold LLLRecW.time
    have := Nat.mul_le_mul_right (BareissEntry.time K + 21) (show t ≤ n by omega)
    omega
  unfold colAlloc at hfit ⊢
  unfold colTime
  have hf₁ : Fits w (i * m) := hfit.of_le (by omega)
  have hf₂ : Fits w (Pb + 2 + i * m) := hfit.of_le (by omega)
  have hf₃ : Fits w (t * m) := hfit.of_le (by omega)
  have hf₄ : Fits w (Pb + 2 + t * m) := hfit.of_le (by omega)
  have hf₅ : Fits w (i * n) := hfit.of_le (by omega)
  have hf₆ : Fits w (Pl + 2 + i * n) := hfit.of_le (by omega)
  have hf₇ : Fits w (t * n) := hfit.of_le (by omega)
  have hf₈ : Fits w (Pl + 2 + t * n) := hfit.of_le (by omega)
  obtain ⟨P0, hP0⟩ : ∃ p, y.regs pz0 = p := ⟨_, rfl⟩
  rw [hP0] at hz0
  unfold colCompute
  wram_exec [hii, hmm, hpbt, htt, hP0, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (LLLDotW.exec hw (x₁.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (A := Pb + 2 + i * m) (B := Pb + 2 + t * m) (N := m) (K := Lb) (lo := lo) (hi := hi) (F := F)
    (a := tabAt z i) (b := tabAt z t)
    (by show x₁.regs bBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs bFrontier = F; subst hx₁; wram_simp [hf])
    (by show x₁.regs b64 = Pb + 2 + i * m; subst hx₁; wram_simp)
    (by show x₁.regs b65 = Pb + 2 + t * m; subst hx₁; wram_simp)
    (by show x₁.regs b66 = m; subst hx₁; wram_simp [hmm])
    (by omega) (by omega) (by omega) hhiF
    (fun c hc => by simp only [Data.comap_mem]; rw [em₁]; exact htab.b i hin c hc)
    (fun c hc => by simp only [Data.comap_mem]; rw [em₁]; exact htab.b t (by omega) c hc)
    (by show IntOut w x₁.mem (x₁.regs b67) 0 lo hi F; rw [em₁]; subst hx₁; wram_simp; exact hz0)
    (fun c _ => hzK _ _) (fun c _ => hzK _ _) hsK (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hd₁, hm₁, hF₁, hF₁'⟩, o₁⟩
  obtain ⟨G₁, hG₁⟩ : ∃ g, y₁.regs bFrontier = g := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ r, y₁.regs bRes = r := ⟨_, rfl⟩
  replace hd₁ : IntOut w y₁.mem R₁ (∑ c ∈ Finset.range m, tabAt z i c * tabAt z t c) lo hi G₁ :=
    hR₁ ▸ hG₁ ▸ hd₁
  replace hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  replace hF₁ : F ≤ G₁ := hG₁ ▸ hF₁
  replace hF₁' : G₁ ≤ F + LLLVec.alloc m Lb := hG₁ ▸ hF₁'
  have q₁ : ∀ q : Fin 105, 80 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  have v₁ : y₁.regs ii = i ∧ y₁.regs nn = n ∧ y₁.regs plt = Pl + 2 ∧ y₁.regs tt = t ∧
      y₁.regs pdc = Pd + 1 ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [q₁ _ (by decide)]; subst hx₁; wram_simp [hii, hnn, hplt, htt, hpdc, hbeta, hhalf])
  obtain ⟨v₁i, v₁n, v₁l, v₁t, v₁d, v₁β, v₁h⟩ := v₁
  have htab₁ : TabsAt w y₁.mem Pb Pl Pd n m (tabAt z) (tabAt L) D lo hi G₁ :=
    (htab.of_mem hlay' hhiF hm₁).mono hF₁
  wram_exec [hR₁, hG₁, v₁i, v₁n, v₁l, v₁t, v₁d, v₁β, v₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (LLLRecW.exec hw (x₂.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (Dd := Pd + 1) (A := Pl + 2 + i * n) (B := Pl + 2 + t * n) (N := t) (K := K) (lo := lo)
    (hi := hi) (F := G₁) (d := D) (a := tabAt L i) (b := tabAt L t)
    (u₀ := ∑ c ∈ Finset.range m, tabAt z i c * tabAt z t c)
    (by show x₂.regs bBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs bHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs bFrontier = G₁; subst hx₂; wram_simp)
    (by show x₂.regs b64 = Pd + 1; subst hx₂; wram_simp)
    (by show x₂.regs b65 = Pl + 2 + i * n; subst hx₂; wram_simp)
    (by show x₂.regs b66 = Pl + 2 + t * n; subst hx₂; wram_simp)
    (by show x₂.regs b67 = t; subst hx₂; wram_simp)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun l hl => by simp only [Data.comap_mem]; rw [em₂]; exact htab₁.d l (by omega))
    (fun l hl => by simp only [Data.comap_mem]; rw [em₂]; exact htab₁.lam i hin l (by omega))
    (fun l hl => by simp only [Data.comap_mem]; rw [em₂]; exact htab₁.lam t (by omega) l (by omega))
    (by show IntOut w x₂.mem (x₂.regs b68) _ lo hi G₁; rw [em₂]; subst hx₂; wram_simp; exact hd₁)
    hd0 hdK haK hbK huK (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hm₂, hF₂, hF₂'⟩, o₂⟩
  obtain ⟨G₂, hG₂⟩ : ∃ g, y₂.regs bFrontier = g := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ r, y₂.regs bRes = r := ⟨_, rfl⟩
  replace hr₂ := hR₂ ▸ hG₂ ▸ hr₂
  replace hm₂ : ∀ a < G₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
  replace hF₂ : G₁ ≤ G₂ := hG₂ ▸ hF₂
  replace hF₂' : G₂ ≤ G₁ + LLLRecW.alloc t K := hG₂ ▸ hF₂'
  have q₂ : ∀ q : Fin 105, 80 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  wram_exec [hR₂, hG₂]
  refine ⟨by wram_simp; exact hr₂, ?_, fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha],
    by wram_simp; omega, by wram_simp; omega, fun q hq b₁ b₂ b₃ b₄ b₅ => ?_⟩
  · wram_simp
    rw [q₂ _ (by decide)]; subst hx₂; wram_simp [v₁n, v₁i, v₁l]
  · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := bank_ne hq
    wram_simp
    rw [q₂ q hq]; subst hx₂; wram_simp
    rw [q₁ q hq]; subst hx₁; wram_simp

/-- The `λ` table before column `t` of row `i`. -/
def initLam {n m : ℕ} (z : Fin n → Fin m → ℤ) (i : ℕ) (hin : i < n) (t : ℕ) :
    Fin n → Fin n → ℤ :=
  (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hin⟩ (min t i)).get

/-- The `d` vector before column `t` of row `i`. -/
def initD {n m : ℕ} (z : Fin n → Fin m → ℤ) (i t : ℕ) : ℕ → ℤ :=
  if t ≤ i then (initTables z i).1 else (initTables z (i + 1)).1

/-- The registers written by the loop over the columns. -/
def colRegs : List (Fin 105) := [tt, rowb, tmp, uu, rowl, addr, frontier]

/-- The invariant of the loop over the columns of row `i`. -/
def ColInv (w : ℕ) {n m : ℕ} (z : Fin n → Fin m → ℤ) (i : ℕ) (hin : i < n)
    (Pb Pl Pd lo hi F₀ E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 105) (t : ℕ) (y : Data 105) : Prop :=
  t ≤ i + 1 ∧ (∀ q : Fin 105, 80 ≤ q.val → q ∉ colRegs → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + t * E ∧
    (∀ a < F₀, (a < lo ∨ hi ≤ a) → y.mem a = M₀ a) ∧
    TabsAt w y.mem Pb Pl Pd n m (tabAt z) (tabAt (initLam z i hin t)) (initD z i t) lo hi
      (y.regs frontier)

/-- **One column** keeps the invariant. -/
private theorem col_step {w : ℕ} (hw : 2 ≤ w) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    (hz : LinearIndependent ℤ z) {i : ℕ} (hin : i < n) {Pb Pl Pd lo hi F₀ : ℕ} {M₀ : ℕ → ℕ}
    {x₀ : Data 105}
    (hx₀β : x₀.regs beta = radix w) (hx₀h : x₀.regs half = w / 2) (hx₀b : x₀.regs pbt = Pb + 2)
    (hx₀l : x₀.regs plt = Pl + 2) (hx₀d : x₀.regs pdc = Pd + 1) (hx₀m : x₀.regs mm = m)
    (hx₀n : x₀.regs nn = n) (hx₀i : x₀.regs ii = i) (hx₀one : x₀.regs one = 1)
    (hx₀z : IntOut w M₀ (x₀.regs pz0) 0 lo hi F₀) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F₀)
    (hfit : Fits w (F₀ + (i + 1) *
      colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)))
    (y : Data 105)
    (hy : ColInv w z i hin Pb Pl Pd lo hi F₀
      (colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) M₀ x₀ (y.regs tt) y)
    (ht : y.regs tt < i + 1) :
    ∃ y', ExecWithin w colBody y y' (colTime n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 6) ∧
      ColInv w z i hin Pb Pl Pd lo hi F₀
        (colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) M₀ x₀ (y.regs tt + 1) y' ∧
      y'.regs tt = y.regs tt + 1 := by
  obtain ⟨-, hfz, hF₀y, hyF, hyM, htab⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at ht hyF htab ⊢
  obtain ⟨Fy, hFy⟩ : ∃ f, y.regs frontier = f := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF htab
  have hti : t ≤ i := by omega
  have hn1 : 1 ≤ n := by omega
  set Lb := Nat.log 2 (maxNormSq z) + 1 with hLb
  set K := lllBits z with hK
  set E := colAlloc n m Lb K with hE
  have hreg : ∀ q : Fin 105, 80 ≤ q.val → q ∉ colRegs → ∀ v, x₀.regs q = v → y.regs q = v :=
    fun q hq hS v hv => (hfz q hq hS).trans hv
  have hyβ := hreg beta (by decide) (by decide) _ hx₀β
  have hyh := hreg half (by decide) (by decide) _ hx₀h
  have hyb := hreg pbt (by decide) (by decide) _ hx₀b
  have hyl := hreg plt (by decide) (by decide) _ hx₀l
  have hyd := hreg pdc (by decide) (by decide) _ hx₀d
  have hym := hreg mm (by decide) (by decide) _ hx₀m
  have hyn := hreg nn (by decide) (by decide) _ hx₀n
  have hyi := hreg ii (by decide) (by decide) _ hx₀i
  have hyone := hreg one (by decide) (by decide) _ hx₀one
  have hyz : y.regs pz0 = x₀.regs pz0 := hfz pz0 (by decide) (by decide)
  have hTF : ∀ a < F₀, (a < lo ∨ hi ≤ a) → y.mem a = M₀ a := hyM
  have hlay' := hlay
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay'
  have hz0 : IntOut w y.mem (y.regs pz0) 0 lo hi Fy := by
    rw [hyz]; exact (hx₀z.frame hTF (by omega)).mono hF₀y
  -- the tables at column `t`
  have hL : initLam z i hin t = (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hin⟩ t).get :=
    by unfold initLam; rw [Nat.min_eq_left hti]
  have hD : initD z i t = (initTables z i).1 := by unfold initD; rw [ite_eq_left hti]
  rw [hL, hD] at htab
  set D := (initTables z i).1 with hDdef
  set L := (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hin⟩ t).get with hLdef
  -- the bounds
  have hB0 := lllBnd_run z hz hn1 0
  have hInit : iRun 0 (iInit z) = iInit z := rfl
  rw [hInit] at hB0
  have hRl := initRow_lam_eq z hz hin hti
  have hzK : ∀ r c, (tabAt z r c).natAbs < 2 ^ Lb := fun r c =>
    lt_of_le_of_lt (natAbs_tabAt_le z r c) (maxNormSq_lt z)
  have hsK : ∀ t' ≤ m, (∑ c ∈ Finset.range t', tabAt z i c * tabAt z t c).natAbs < 2 ^ Lb :=
    fun t' ht' => lt_of_le_of_lt (natAbs_partial_dot_le z ⟨i, hin⟩ ⟨t, by omega⟩ ht')
      (maxNormSq_lt z)
  have hd0 : ∀ l < t, D l ≠ 0 := fun l hl => by
    rw [hDdef, initTables_d_eq z hz hin.le (show l ≤ i by omega)]
    have := hB0.d_pos l (by omega); omega
  have hdK : ∀ l ≤ t, (D l).natAbs < 2 ^ K := fun l hl => by
    rw [hDdef, initTables_d_eq z hz hin.le (show l ≤ i by omega)]
    exact hB0.d_lt l (by omega)
  have haK : ∀ l < t, (tabAt L i l).natAbs < 2 ^ K := fun l hl => by
    rw [tabAt_of_lt _ hin (show l < n by omega), hLdef, hRl.2 ⟨l, by omega⟩ hl]
    have := hB0.lam_lt i l (by omega)
    rwa [tabAt_of_lt _ hin (show l < n by omega)] at this
  have hbK : ∀ l < t, (tabAt L t l).natAbs < 2 ^ K := fun l hl => by
    rw [tabAt_of_lt _ (show t < n by omega) (show l < n by omega), hLdef]
    by_cases hti' : t = i
    · subst hti'
      rw [hRl.2 ⟨l, by omega⟩ hl]
      have := hB0.lam_lt t l hl
      rwa [tabAt_of_lt _ hin (show l < n by omega)] at this
    · rw [hRl.1 ⟨t, by omega⟩ ⟨l, by omega⟩ (by rw [Fin.lt_def]; exact hl) (show t < i by omega)]
      have := hB0.lam_lt t l hl
      rwa [tabAt_of_lt _ (show t < n by omega) (show l < n by omega)] at this
  have hdot : (∑ c ∈ Finset.range m, tabAt z i c * tabAt z t c) =
      z ⟨i, hin⟩ ⬝ᵥ z ⟨t, by omega⟩ := (dot_eq_sum_tabAt z ⟨i, hin⟩ ⟨t, by omega⟩).symm
  have hrec : ∀ l ≤ t, lllRec D (tabAt L i) (tabAt L t)
      (∑ c ∈ Finset.range m, tabAt z i c * tabAt z t c) l =
        initU z D L ⟨i, hin⟩ ⟨t, by omega⟩ l := fun l hl => by
    rw [hdot]
    exact (initU_eq_lllRec z D L ⟨i, hin⟩ ⟨t, by omega⟩ l (by omega)).symm
  have hKn : 2 ^ (n * Lb) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by
    rw [hK]; unfold lllBits; rw [← hLb, Nat.mul_assoc]
    omega)
  have huK : ∀ l ≤ t, (lllRec D (tabAt L i) (tabAt L t)
      (∑ c ∈ Finset.range m, tabAt z i c * tabAt z t c) l).natAbs < 2 ^ K := fun l hl => by
    rw [hrec l hl]
    exact lt_of_lt_of_le (initU_natAbs_lt z hz hin hti hl) hKn
  have hnext : (t + 1) * E ≤ (i + 1) * E := Nat.mul_le_mul_right E (by omega)
  have hstep : (t + 1) * E = t * E + E := Nat.succ_mul _ _
  unfold colBody
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (colCompute_exec hw y (z := z) (L := L) (D := D) (i := i) (t := t) (Lb := Lb) (K := K)
    hyβ hyh hFy hyb hyl hyd hym hyn hyi htv hin hti hlay (by omega) htab hz0 hzK hsK hd0 hdK haK
    hbK huK (hfit.of_le (by omega)))
    with y₁ ⟨hu₁, hrow₁, hm₁, hF₁, hF₁', hr₁⟩
  obtain ⟨U, hU⟩ : ∃ u, y₁.regs uu = u := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ f, y₁.regs frontier = f := ⟨_, rfl⟩
  rw [hU, hF₁e, hrec t le_rfl] at hu₁
  rw [hF₁e] at hF₁ hF₁'
  have htab₁ : TabsAt w y₁.mem Pb Pl Pd n m (tabAt z) (tabAt L) D lo hi F₁ :=
    (htab.of_mem hlay (by omega) hm₁).mono hF₁
  have v₁ : y₁.regs ii = i ∧ y₁.regs tt = t ∧ y₁.regs pdc = Pd + 1 ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rwa [hr₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
  obtain ⟨v₁i, v₁t, v₁d, v₁one⟩ := v₁
  have hthru : ∀ q : Fin 105, 80 ≤ q.val → q ∉ colRegs → y₁.regs q = x₀.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
    rw [hr₁ q hq b₂ b₃ b₄ b₅ b₇]
    exact hfz q hq hS
  have hfr₁ : ∀ a < F₀, (a < lo ∨ hi ≤ a) → y₁.mem a = M₀ a := fun a ha h => by
    rw [hm₁ a (by omega), hyM a ha h]
  unfold colStore
  have hfc : Fits w (t + 1) := hfit.of_le (by omega)
  by_cases hti' : t < i
  · have hcell := lll_row_lt hin (show t < n by omega)
    have hfa : Fits w (Pl + 2 + i * n + t) := hfit.of_le (by omega)
    wram_exec [v₁t, v₁i, hti', hrow₁, hU, v₁one]
    refine ⟨⟨by omega, fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha h => ?_, ?_⟩, by wram_simp⟩
    · have hS' := hS
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
      wram_simp
      exact hthru q hq hS
    · simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hfr₁ a ha h
    · wram_simp [hF₁e]
      have hw := htab₁.write_lam hlay (by omega) hin (show t < n by omega) hu₁
      refine hw.congr (fun _ _ _ _ => rfl) (fun r hr c hc => ?_) (fun l _ => ?_)
      · unfold initLam
        rw [Nat.min_eq_left (show t + 1 ≤ i by omega), initRow_succ_get z _ _ _ (show t < n by omega),
          tabAt_update_entry _ _ _ _ hr hc]
      · unfold initD
        rw [ite_eq_left (show t + 1 ≤ i by omega)]
  · have hti2 : t = i := by omega
    subst hti2
    have hfa : Fits w (Pd + 1 + t + 1) := hfit.of_le (by omega)
    wram_exec [v₁t, v₁i, hti', v₁d, hU, v₁one]
    refine ⟨⟨by omega, fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha h => ?_, ?_⟩, by wram_simp⟩
    · have hS' := hS
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
      wram_simp
      exact hthru q hq hS
    · simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hfr₁ a ha h
    · wram_simp [hF₁e]
      rw [show Pd + 1 + t + 1 = Pd + 1 + (t + 1) by omega]
      have hw := htab₁.write_d hlay (by omega) (show t + 1 ≤ n by omega) hu₁
      refine hw.congr (fun _ _ _ _ => rfl) (fun r hr c hc => ?_) (fun l _ => ?_)
      · unfold initLam
        rw [Nat.min_eq_right (show t ≤ t + 1 by omega)]
      · unfold initD
        rw [ite_eq_right (show ¬(t + 1 ≤ t) by omega), initTables_succ z hin]

/-- The registers written by the loop over the rows. -/
def rowRegs : List (Fin 105) := [ii, tt, ilim, rowb, tmp, uu, rowl, addr, frontier]

/-- The invariant of the loop over the rows: after `i` rows the tables are those of
`initTables z i`. -/
def RowInv (w : ℕ) {n m : ℕ} (z : Fin n → Fin m → ℤ) (Pb Pl Pd lo hi F₀ E : ℕ) (M₀ : ℕ → ℕ)
    (x₀ : Data 105) (i : ℕ) (y : Data 105) : Prop :=
  i ≤ n ∧ (∀ q : Fin 105, 80 ≤ q.val → q ∉ rowRegs → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * ((n + 1) * E) ∧
    (∀ a < F₀, (a < lo ∨ hi ≤ a) → y.mem a = M₀ a) ∧
    TabsAt w y.mem Pb Pl Pd n m (tabAt z) (tabAt (initTables z i).2) (initTables z i).1 lo hi
      (y.regs frontier)

/-- **One row** keeps the invariant. -/
private theorem row_step {w : ℕ} (hw : 2 ≤ w) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    (hz : LinearIndependent ℤ z) {Pb Pl Pd lo hi F₀ : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 105}
    (hx₀β : x₀.regs beta = radix w) (hx₀h : x₀.regs half = w / 2) (hx₀b : x₀.regs pbt = Pb + 2)
    (hx₀l : x₀.regs plt = Pl + 2) (hx₀d : x₀.regs pdc = Pd + 1) (hx₀m : x₀.regs mm = m)
    (hx₀n : x₀.regs nn = n) (hx₀one : x₀.regs one = 1)
    (hx₀z : IntOut w M₀ (x₀.regs pz0) 0 lo hi F₀) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F₀)
    (hfit : Fits w (F₀ + n * ((n + 1) *
      colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z))))
    (y : Data 105)
    (hy : RowInv w z Pb Pl Pd lo hi F₀ (colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z))
      M₀ x₀ (y.regs ii) y)
    (hin : y.regs ii < n) :
    ∃ y', ExecWithin w rowBody y y'
        ((n + 1) * (colTime n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 8) + 5) ∧
      RowInv w z Pb Pl Pd lo hi F₀ (colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z))
        M₀ x₀ (y.regs ii + 1) y' ∧ y'.regs ii = y.regs ii + 1 := by
  obtain ⟨-, hfz, hF₀y, hyF, hyM, htab⟩ := hy
  obtain ⟨i, hiv⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hiv] at hin hyF htab ⊢
  obtain ⟨Fy, hFy⟩ : ∃ f, y.regs frontier = f := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF htab
  have hlay' := hlay
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay'
  have hreg : ∀ q : Fin 105, 80 ≤ q.val → q ∉ rowRegs → ∀ v, x₀.regs q = v → y.regs q = v :=
    fun q hq hS v hv => (hfz q hq hS).trans hv
  have hyone := hreg one (by decide) (by decide) _ hx₀one
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  have hrow : (i + 1) * ((n + 1) * colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) =
      i * ((n + 1) * colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) +
        (n + 1) * colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) := Nat.succ_mul _ _
  have hiE : (i + 1) * colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) ≤
      (n + 1) * colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) :=
    Nat.mul_le_mul_right _ (by omega)
  have hnE : (i + 1) * ((n + 1) * colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) ≤
      n * ((n + 1) * colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hiT : (i + 1 - 0) * (colTime n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 6 + 2) ≤
      (n + 1) * (colTime n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 8) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold rowBody
  wram_exec [hiv, hyone]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs tt = 0 ∧ x₁.regs ilim = i + 1 := by
    subst hx₁; refine ⟨?_, ?_⟩ <;> wram_simp
  have hx₁r : ∀ q : Fin 105, 80 ≤ q.val → q ≠ tt → q ≠ ilim → x₁.regs q = y.regs q := by
    intro q hq b₁ b₂; subst hx₁; wram_simp
  have hcr : ∀ q : Fin 105, 80 ≤ q.val → q ∉ rowRegs → x₁.regs q = x₀.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨-, b₂, b₃, -, -, -, -, -, -⟩ := hS'
    rw [hx₁r q hq b₂ b₃]; exact hfz q hq hS
  have hx₁v : ∀ q : Fin 105, 80 ≤ q.val → q ∉ rowRegs → ∀ v, x₀.regs q = v → x₁.regs q = v :=
    fun q hq hS v hv => (hcr q hq hS).trans hv
  have hx₁i : x₁.regs ii = i := by rw [hx₁r ii (by decide) (by decide) (by decide), hiv]
  have hx₁F : x₁.regs frontier = Fy := by
    rw [hx₁r frontier (by decide) (by decide) (by decide), hFy]
  have hx₁m : x₁.mem = y.mem := by subst hx₁; rfl
  have hx₁z : IntOut w y.mem (x₁.regs pz0) 0 lo hi Fy := by
    rw [hcr pz0 (by decide) (by decide)]
    exact (hx₀z.frame hyM (by omega)).mono hF₀y
  have hI : ColInv w z i hin Pb Pl Pd lo hi Fy
      (colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) y.mem x₁ (x₁.regs tt) x₁ := by
    rw [e₁.1]
    refine ⟨by omega, fun _ _ _ => rfl, by rw [hx₁F], by rw [hx₁F]; omega, fun a _ _ => by
      rw [hx₁m], ?_⟩
    rw [hx₁m, hx₁F]
    unfold initLam initD
    rw [Nat.min_eq_left (Nat.zero_le i), ite_eq_left (Nat.zero_le i)]
    exact htab
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := tt) (limit := ilim) (N := i + 1)
    (T := colTime n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 6) (body := colBody)
    (fun t d => ColInv w z i hin Pb Pl Pd lo hi Fy
      (colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) y.mem x₁ t d)
    (fun d hd => (hd.2.1 ilim (by decide) (by decide)).trans e₁.2)
    (fun d hd ht => col_step hw hz hin
      (hx₁v beta (by decide) (by decide) _ hx₀β) (hx₁v half (by decide) (by decide) _ hx₀h)
      (hx₁v pbt (by decide) (by decide) _ hx₀b) (hx₁v plt (by decide) (by decide) _ hx₀l)
      (hx₁v pdc (by decide) (by decide) _ hx₀d) (hx₁v mm (by decide) (by decide) _ hx₀m)
      (hx₁v nn (by decide) (by decide) _ hx₀n) hx₁i (hx₁v one (by decide) (by decide) _ hx₀one)
      hx₁z hlay (by omega) (hfit.of_le (by omega)) d hd ht)
    (by rw [e₁.1]; omega) hI
  rw [e₁.1] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨-, hfz₂, hF₂lo, hF₂hi, hM₂, htab₂⟩ := hI₂
  have hy₂i : y₂.regs ii = i := by
    rw [hfz₂ ii (by decide) (by decide)]; exact hx₁i
  have hy₂one : y₂.regs one = 1 := by
    rw [hfz₂ one (by decide) (by decide)]; exact hx₁v one (by decide) (by decide) _ hx₀one
  wram_exec [hy₂i, hy₂one]
  refine ⟨by omega, ⟨by omega, fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha h => ?_, ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS'
    have hS₂ : q ∉ colRegs := by
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨b₂, b₄, b₅, b₆, b₇, b₈, b₉⟩
    wram_simp
    rw [hfz₂ q hq hS₂]
    exact hcr q hq hS
  · simp only [Data.set_mem]
    rw [hM₂ a (by omega) h, hyM a ha h]
  · wram_simp
    have hL : initLam z i hin (i + 1) = (initTables z (i + 1)).2 := by
      unfold initLam
      rw [Nat.min_eq_right (Nat.le_succ i), initTables_succ z hin]
    have hD : initD z i (i + 1) = (initTables z (i + 1)).1 := by
      unfold initD
      rw [ite_eq_right (show ¬(i + 1 ≤ i) by omega)]
    rw [hL, hD] at htab₂
    exact htab₂

/-- The instruction bound of the initialization. -/
def time (n m Lb K : ℕ) : ℕ := n * ((n + 1) * (colTime n m Lb K + 8) + 7) + 4

/-- The cells allocated by the initialization. -/
def alloc (n m Lb K : ℕ) : ℕ := n * ((n + 1) * colAlloc n m Lb K)

/-- `iInit z` without the memoization. -/
theorem iInit_eq {n m : ℕ} (z : Fin n → Fin m → ℤ) :
    iInit z = ⟨2, z, (initTables z n).1, (initTables z n).2⟩ := by
  unfold iInit
  rw [IState.memo_eq]

/-- **The initialization on the word RAM** (`iInit`). For a linearly independent input basis `z`
in the basis table, a `λ` table and a `d` vector holding the numbers of `initTables z 0` (`0` and
`1`), all in the table region `[lo, hi)` below the frontier `F`, and a pointer to the integer `0`
in `pz0`, the program fills in the tables of `iInit z`, within
`time n m Lb K` instructions and `alloc n m Lb K` cells, `Lb = ⌊log₂ (maxNormSq z)⌋ + 1` and
`K = lllBits z`. Memory below `F` outside the table region is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 105) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    (hz : LinearIndependent ℤ z) {Pb Pl Pd lo hi F : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpbt : x.regs pbt = Pb + 2) (hplt : x.regs plt = Pl + 2) (hpdc : x.regs pdc = Pd + 1)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n)
    (hz0 : IntOut w x.mem (x.regs pz0) 0 lo hi F) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F)
    (htab : TabsAt w x.mem Pb Pl Pd n m (tabAt z) (tabAt (initTables z 0).2) (initTables z 0).1
      lo hi F)
    (hfit : Fits w (F + alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z))) :
    ∃ y, ExecWithin w program x y (time n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) ∧
      StAt w y.mem Pb Pl Pd (iInit z) lo hi (y.regs frontier) ∧
      (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) := by
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs one = 1 ∧ x₀.regs ii = 0 ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs frontier = F ∧ x₀.regs pbt = Pb + 2 ∧ x₀.regs plt = Pl + 2 ∧
      x₀.regs pdc = Pd + 1 ∧ x₀.regs mm = m ∧ x₀.regs nn = n ∧ x₀.regs pz0 = x.regs pz0 := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hbeta, hhalf, hf, hpbt, hplt, hpdc, hmm, hnn]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁⟩ := e
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hI : RowInv w z Pb Pl Pd lo hi F
      (colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) x.mem x₀ (x₀.regs ii) x₀ := by
    rw [e₂]
    refine ⟨by omega, fun _ _ _ => rfl, by rw [e₅], by rw [e₅]; omega, fun a _ _ => by rw [em₀],
      by rw [em₀, e₅]; exact htab⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (T := (n + 1) * (colTime n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 8) + 5)
    (body := rowBody)
    (fun i d => RowInv w z Pb Pl Pd lo hi F
      (colAlloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)) x.mem x₀ i d)
    (fun d hd => (hd.2.1 nn (by decide) (by decide)).trans e₁₀)
    (fun d hd hi' => row_step hw hz e₃ e₄ e₆ e₇ e₈ e₉ e₁₀ e₁ (by rw [e₁₁]; exact hz0) hlay hhiF
      hfit d hd hi')
    (by omega) hI
  rw [e₂, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, -, hF₁, hF₂, hM, htabn⟩ := hyI
  have ht : n * ((n + 1) * (colTime n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 8) + 5 + 2) =
      n * ((n + 1) * (colTime n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 8) + 7) := by ring
  refine ⟨by omega, ?_, hM, hF₁, hF₂⟩
  rw [iInit_eq]
  exact htabn

end LLLInitW

/-! ### The bound `maxNormSq` -/

namespace LLLMaxNormW

/-- The first integer of `IntCmp` (bank register `IntCmp.pa`). -/
abbrev cPa : Fin 105 := 12
/-- The second integer of `IntCmp` (bank register `IntCmp.pb`). -/
abbrev cPb : Fin 105 := 13
/-- The order of `IntCmp` (bank register `IntCmp.ord`). -/
abbrev cOrd : Fin 105 := 14
/-- The radix of `LLLDotW` (bank register `LLLDotW.beta`). -/
abbrev bBeta : Fin 105 := 57
/-- The frontier of `LLLDotW` (bank register `LLLDotW.frontier`). -/
abbrev bFrontier : Fin 105 := 59
/-- The result of `LLLDotW` (bank register `LLLDotW.res`). -/
abbrev bRes : Fin 105 := 60
/-- The first array of `LLLDotW` (bank register `LLLDotW.pa`). -/
abbrev bPa : Fin 105 := 64
/-- The second array of `LLLDotW` (bank register `LLLDotW.pb`). -/
abbrev bPb : Fin 105 := 65
/-- The length of `LLLDotW` (bank register `LLLDotW.len`). -/
abbrev bLen : Fin 105 := 66
/-- The accumulator of `LLLDotW` (bank register `LLLDotW.acc`). -/
abbrev bAcc : Fin 105 := 67
/-- Input: `Pb + 2` (preserved). -/
abbrev pbt : Fin 105 := 80
/-- Input: `m` (preserved). -/
abbrev mm : Fin 105 := 83
/-- Input: `n` (preserved). -/
abbrev nn : Fin 105 := 84
/-- The radix (preserved). -/
abbrev beta : Fin 105 := 85
/-- The frontier. -/
abbrev frontier : Fin 105 := 87
/-- Input: the pointer to the integer `0` (preserved). -/
abbrev pz0 : Fin 105 := 88
/-- Constant one. -/
abbrev one : Fin 105 := 89
/-- The row `i`. -/
abbrev ii : Fin 105 := 90
/-- The first cell of row `i`. -/
abbrev rowb : Fin 105 := 93
/-- The pointer to `|z_i|²`. -/
abbrev uu : Fin 105 := 96
/-- Input: the pointer to the integer `1` (preserved). -/
abbrev pone : Fin 105 := 98
/-- The pointer to the running maximum. -/
abbrev mx : Fin 105 := 99
/-- Constant zero. -/
abbrev zero : Fin 105 := 100
/-- Output: the pointer to `maxNormSq z`. -/
abbrev res : Fin 105 := 101

/-- Row `i`: `|z_i|²` and the running maximum. -/
def body : Code .standard 105 := ram[
  rowb ← ii * mm; rowb ← pbt + rowb;
  bPa ← rowb; bPb ← rowb; bLen ← mm; bAcc ← pz0; bBeta ← beta; bFrontier ← frontier;
  ⟪LLLDotW.program.rename (natBank (by norm_num))⟫;
  uu ← bRes; frontier ← bFrontier;
  cPa ← mx; cPb ← uu;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫;
  if cOrd = zero then [ mx ← uu ] else [ mx ← mx ];
  ii ← ii + one ]

/-- The loop over the rows. -/
def loop : Code .standard 105 := .loop (.lt ii nn) body

/-- **`maxNormSq z`**, the running maximum of `1` and the `|z_i|²`. -/
def program : Code .standard 105 := ram[ one ← #1; zero ← #0; ii ← #0; mx ← pone; ⟪loop⟫; res ← mx ]

/-- The instruction bound, for entries and partial inner products below `2 ^ Lb`. -/
def time (n m Lb : ℕ) : ℕ := n * (LLLVec.time m Lb + IntCmp.time Lb Lb + 18) + 7

/-- The cells allocated. -/
def alloc (n m Lb : ℕ) : ℕ := n * LLLVec.alloc m Lb

/-- The registers written by the loop. -/
def loopRegs : List (Fin 105) := [ii, rowb, uu, mx, frontier]

/-- The invariant after `i` rows. -/
def LoopInv (w : ℕ) {n m : ℕ} (z : Fin n → Fin m → ℤ) (lo hi F₀ E : ℕ) (M₀ : ℕ → ℕ)
    (x₀ : Data 105) (i : ℕ) (y : Data 105) : Prop :=
  i ≤ n ∧ (∀ q : Fin 105, 80 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * E ∧ (∀ a < F₀, y.mem a = M₀ a) ∧
    IntOut w y.mem (y.regs mx) (maxNormPre z i) lo hi (y.regs frontier)

/-- `maxNormPre` one row at a time. -/
theorem maxNormPre_succ {n m : ℕ} (z : Fin n → Fin m → ℤ) {i : ℕ} (hi : i < n) :
    maxNormPre z (i + 1) = max (maxNormPre z i) (z ⟨i, hi⟩ ⬝ᵥ z ⟨i, hi⟩) := by
  rw [maxNormPre, dite_eq_left hi]

/-- The running maximum stays below `maxNormSq z`. -/
theorem natAbs_maxNormPre_le {n m : ℕ} (z : Fin n → Fin m → ℤ) :
    ∀ i, (maxNormPre z i).natAbs ≤ maxNormSq z ∧ 1 ≤ maxNormPre z i
  | 0 => ⟨by simp [maxNormPre, one_le_maxNormSq], by simp [maxNormPre]⟩
  | i + 1 => by
    obtain ⟨h1, h2⟩ := natAbs_maxNormPre_le z i
    by_cases hi : i < n
    · rw [maxNormPre_succ z hi]
      have h3 := dot_le_maxNormSq z ⟨i, hi⟩
      have h4 : (maxNormPre z i) ≤ (maxNormSq z : ℤ) := by omega
      have h5 : max (maxNormPre z i) (z ⟨i, hi⟩ ⬝ᵥ z ⟨i, hi⟩) ≤ (maxNormSq z : ℤ) := max_le h4 h3
      have h6 : 1 ≤ max (maxNormPre z i) (z ⟨i, hi⟩ ⬝ᵥ z ⟨i, hi⟩) := le_max_of_le_left h2
      exact ⟨by omega, h6⟩
    · rw [maxNormPre, dite_eq_right hi]
      exact ⟨h1, h2⟩

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 105} (hq : 80 ≤ q.val) :
    q ≠ cPa ∧ q ≠ cPb ∧ q ≠ bBeta ∧ q ≠ bFrontier ∧ q ≠ bPa ∧ q ≠ bPb ∧ q ≠ bLen ∧ q ≠ bAcc := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- **One row** keeps the invariant. -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    {Pb lo hi F₀ : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 105}
    (hx₀β : x₀.regs beta = radix w) (hx₀b : x₀.regs pbt = Pb + 2) (hx₀m : x₀.regs mm = m)
    (hx₀one : x₀.regs one = 1) (hx₀zero : x₀.regs zero = 0)
    (hx₀z : IntOut w M₀ (x₀.regs pz0) 0 lo hi F₀) (hlo : lo ≤ hi) (hhiF : hi ≤ F₀)
    (hrows : Pb + 2 + n * m ≤ hi) (hnhi : n ≤ hi)
    (htab : ∀ i < n, ∀ c < m, IntOut w M₀ (M₀ (Pb + 2 + i * m + c)) (tabAt z i c) lo hi F₀)
    (hfit : Fits w (F₀ + n * LLLVec.alloc m (Nat.log 2 (maxNormSq z) + 1))) (y : Data 105)
    (hy : LoopInv w z lo hi F₀ (LLLVec.alloc m (Nat.log 2 (maxNormSq z) + 1)) M₀ x₀
      (y.regs ii) y)
    (hin : y.regs ii < n) :
    ∃ y', ExecWithin w body y y' (LLLVec.time m (Nat.log 2 (maxNormSq z) + 1) +
        IntCmp.time (Nat.log 2 (maxNormSq z) + 1) (Nat.log 2 (maxNormSq z) + 1) + 16) ∧
      LoopInv w z lo hi F₀ (LLLVec.alloc m (Nat.log 2 (maxNormSq z) + 1)) M₀ x₀
        (y.regs ii + 1) y' ∧ y'.regs ii = y.regs ii + 1 := by
  obtain ⟨-, hfz, hF₀y, hyF, hyM, hmx⟩ := hy
  obtain ⟨i, hiv⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hiv] at hin hyF hmx ⊢
  obtain ⟨Fy, hFy⟩ : ∃ f, y.regs frontier = f := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hmx
  set Lb := Nat.log 2 (maxNormSq z) + 1 with hLb
  have hreg : ∀ q : Fin 105, 80 ≤ q.val → q ∉ loopRegs → ∀ v, x₀.regs q = v → y.regs q = v :=
    fun q hq hS v hv => (hfz q hq hS).trans hv
  have hyβ := hreg beta (by decide) (by decide) _ hx₀β
  have hyb := hreg pbt (by decide) (by decide) _ hx₀b
  have hym := hreg mm (by decide) (by decide) _ hx₀m
  have hyone := hreg one (by decide) (by decide) _ hx₀one
  have hyzero := hreg zero (by decide) (by decide) _ hx₀zero
  have hyz : y.regs pz0 = x₀.regs pz0 := hfz pz0 (by decide) (by decide)
  obtain ⟨Pm, hPm⟩ : ∃ p, y.regs mx = p := ⟨_, rfl⟩
  rw [hPm] at hmx
  have hm1 : i * m + m ≤ n * m := by
    have := Nat.mul_le_mul_right m (show i + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  have hnext : (i + 1) * LLLVec.alloc m Lb ≤ n * LLLVec.alloc m Lb :=
    Nat.mul_le_mul_right _ (by omega)
  have hstep : (i + 1) * LLLVec.alloc m Lb = i * LLLVec.alloc m Lb + LLLVec.alloc m Lb :=
    Nat.succ_mul _ _
  have hf₁ : Fits w (i * m) := hfit.of_le (by omega)
  have hf₂ : Fits w (Pb + 2 + i * m) := hfit.of_le (by omega)
  have hf₃ : Fits w (i + 1) := hfit.of_le (by omega)
  have hout : ∀ {P : ℕ} {v : ℤ}, IntOut w M₀ P v lo hi F₀ → IntOut w y.mem P v lo hi Fy :=
    fun h => (h.of_mem hyM (by omega)).mono hF₀y
  have hzK : ∀ c, (tabAt z i c).natAbs < 2 ^ Lb := fun c =>
    lt_of_le_of_lt (natAbs_tabAt_le z i c) (maxNormSq_lt z)
  have hsK : ∀ t ≤ m, (∑ c ∈ Finset.range t, tabAt z i c * tabAt z i c).natAbs < 2 ^ Lb :=
    fun t ht => lt_of_le_of_lt (natAbs_partial_dot_le z ⟨i, hin⟩ ⟨i, hin⟩ ht) (maxNormSq_lt z)
  unfold body
  wram_exec [hiv, hym, hyb, hyz, hyβ, hFy]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (LLLDotW.exec hw (x₁.comap (natBank (k := 80) (n := 105) (by norm_num)))
    (A := Pb + 2 + i * m) (B := Pb + 2 + i * m) (N := m) (K := Lb) (lo := lo) (hi := hi) (F := Fy)
    (a := tabAt z i) (b := tabAt z i)
    (by show x₁.regs bBeta = radix w; subst hx₁; wram_simp [hyβ])
    (by show x₁.regs bFrontier = Fy; subst hx₁; wram_simp [hFy])
    (by show x₁.regs bPa = Pb + 2 + i * m; subst hx₁; wram_simp)
    (by show x₁.regs bPb = Pb + 2 + i * m; subst hx₁; wram_simp)
    (by show x₁.regs bLen = m; subst hx₁; wram_simp [hym])
    (by omega) (by omega) hlo (by omega)
    (fun c hc => by simp only [Data.comap_mem]; rw [em₁, hyM _ (by omega)]
                    exact hout (htab i hin c hc))
    (fun c hc => by simp only [Data.comap_mem]; rw [em₁, hyM _ (by omega)]
                    exact hout (htab i hin c hc))
    (by show IntOut w x₁.mem (x₁.regs bAcc) 0 lo hi Fy; rw [em₁]; subst hx₁; wram_simp [hyz]
        exact hout hx₀z)
    (fun c _ => hzK c) (fun c _ => hzK c) hsK (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hd₁, hm₁, hF₁, hF₁'⟩, o₁⟩
  obtain ⟨G₁, hG₁⟩ : ∃ g, y₁.regs bFrontier = g := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ r, y₁.regs bRes = r := ⟨_, rfl⟩
  have hsum : (∑ c ∈ Finset.range m, tabAt z i c * tabAt z i c) = z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩ :=
    (dot_eq_sum_tabAt z ⟨i, hin⟩ ⟨i, hin⟩).symm
  replace hd₁ : IntOut w y₁.mem R₁ (z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩) lo hi G₁ := by
    rw [← hsum]; exact hR₁ ▸ hG₁ ▸ hd₁
  replace hm₁ : ∀ a < Fy, y₁.mem a = y.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  replace hF₁ : Fy ≤ G₁ := hG₁ ▸ hF₁
  replace hF₁' : G₁ ≤ Fy + LLLVec.alloc m Lb := hG₁ ▸ hF₁'
  have q₁ : ∀ q : Fin 105, 80 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  have v₁ : y₁.regs mx = Pm ∧ y₁.regs zero = 0 ∧ y₁.regs ii = i ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [q₁ _ (by decide)]; subst hx₁; wram_simp [hPm, hyzero, hiv, hyone])
  obtain ⟨v₁m, v₁z, v₁i, v₁one⟩ := v₁
  have hmx₁ : IntAt w y₁.mem Pm (maxNormPre z i) G₁ :=
    ((hmx.of_mem hm₁ (by omega)).mono hF₁).intAt (by omega)
  have hd₁' : IntAt w y₁.mem R₁ (z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩) G₁ := hd₁.intAt (by omega)
  have hfG : Fits w G₁ := hfit.of_le (by omega)
  have hlM := natAbs_maxNormPre_le z i
  have hdK : (z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩).natAbs ≤ maxNormSq z := by
    have h1 := dot_le_maxNormSq z ⟨i, hin⟩
    have h0 : 0 ≤ z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩ := by
      rw [dotProduct]; exact Finset.sum_nonneg fun c _ => mul_self_nonneg _
    omega
  have hlA := lll_digitLen_le hw (lt_of_le_of_lt hlM.1 (maxNormSq_lt z))
  have hlB := lll_digitLen_le hw (lt_of_le_of_lt hdK (maxNormSq_lt z))
  have hTc : IntCmp.time (digitLen w (maxNormPre z i).natAbs)
      (digitLen w (z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩).natAbs) ≤ IntCmp.time Lb Lb := by
    unfold IntCmp.time; omega
  wram_exec [hR₁, hG₁, v₁m]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IntCmp.exec hw (x₂.comap (natBank (k := 18) (n := 105) (by norm_num)))
    (z₁ := maxNormPre z i) (z₂ := z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩) (f := G₁)
    (by show IntAt w x₂.mem (x₂.regs cPa) _ G₁; rw [em₂]; subst hx₂; wram_simp; exact hmx₁)
    (by show IntAt w x₂.mem (x₂.regs cPb) _ G₁; rw [em₂]; subst hx₂; wram_simp; exact hd₁')
    hfG)
    renamed (natBank_injective _) with y₂ ⟨⟨hord, hm₂, -, -⟩, o₂⟩
  have q₂ : ∀ q : Fin 105, 18 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    o₂ q (natBank_ne _ hq)
  have v₂ : y₂.regs zero = 0 ∧ y₂.regs uu = R₁ ∧ y₂.regs mx = Pm ∧ y₂.regs ii = i ∧
      y₂.regs one = 1 ∧ y₂.regs frontier = G₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [q₂ _ (by decide)]; subst hx₂; wram_simp [v₁z, v₁i, v₁one, v₁m])
  obtain ⟨v₂z, v₂u, v₂m, v₂i, v₂one, v₂F⟩ := v₂
  have hm₂' : y₂.mem = y₁.mem := by rw [hm₂, em₂]
  have hord' : y₂.regs cOrd = if maxNormPre z i < z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩ then 0
      else if maxNormPre z i = z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩ then 1 else 2 := hord
  have hthru : ∀ q : Fin 105, 80 ≤ q.val → q ∉ loopRegs → y₂.regs q = x₀.regs q := by
    intro q hq hS
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := bank_ne hq
    rw [q₂ q (by omega)]; subst hx₂; wram_simp
    rw [q₁ q (by omega)]; subst hx₁; wram_simp
    exact hfz q hq hS
  have hmem : ∀ a < F₀, y₂.mem a = M₀ a := fun a ha => by
    rw [hm₂', hm₁ a (by omega), hyM a ha]
  have hsucc := maxNormPre_succ z hin
  by_cases hlt : maxNormPre z i < z ⟨i, hin⟩ ⬝ᵥ z ⟨i, hin⟩
  · have h0 : y₂.regs cOrd = 0 := by rw [hord', ite_eq_left hlt]
    wram_exec [h0, v₂z, v₂u, v₂i, v₂one]
    refine ⟨⟨by omega, fun q hq hS => ?_, by wram_simp [v₂F]; omega, by wram_simp [v₂F]; omega,
      fun a ha => by wram_simp; exact hmem a ha, ?_⟩, by wram_simp⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
      wram_simp
      exact hthru q hq hS
    · wram_simp [v₂F]
      rw [hsucc, max_eq_right hlt.le, hm₂']
      exact hd₁
  · have h0 : y₂.regs cOrd ≠ 0 := by
      rw [hord', ite_eq_right hlt]; split_ifs <;> omega
    wram_exec [h0, v₂z, v₂m, v₂i, v₂one]
    refine ⟨⟨by omega, fun q hq hS => ?_, by wram_simp [v₂F]; omega, by wram_simp [v₂F]; omega,
      fun a ha => by wram_simp; exact hmem a ha, ?_⟩, by wram_simp⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
      wram_simp
      exact hthru q hq hS
    · wram_simp [v₂F]
      rw [hsucc, max_eq_left (not_lt.1 hlt), hm₂']
      exact (hmx.of_mem hm₁ (by omega)).mono hF₁

/-- **`maxNormSq` on the word RAM.** For the basis table of `z` in the table region (cells
`Pb + 2 + i m + c`), and pointers to the integers `0` and `1` in `pz0` and `pone`, the program
leaves in `res` a pointer to `maxNormSq z`, within `time n m Lb` instructions and `alloc n m Lb`
cells, `Lb = ⌊log₂ (maxNormSq z)⌋ + 1`. Memory below the frontier `F` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 105) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    {Pb lo hi F : ℕ} (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F)
    (hpbt : x.regs pbt = Pb + 2) (hmm : x.regs mm = m) (hnn : x.regs nn = n)
    (hz0 : IntOut w x.mem (x.regs pz0) 0 lo hi F) (hone1 : IntOut w x.mem (x.regs pone) 1 lo hi F)
    (hlo : lo ≤ hi) (hhiF : hi ≤ F) (hrows : Pb + 2 + n * m ≤ hi) (hnhi : n ≤ hi)
    (htab : ∀ i < n, ∀ c < m, IntOut w x.mem (x.mem (Pb + 2 + i * m + c)) (tabAt z i c) lo hi F)
    (hfit : Fits w (F + alloc n m (Nat.log 2 (maxNormSq z) + 1))) :
    ∃ y, ExecWithin w program x y (time n m (Nat.log 2 (maxNormSq z) + 1)) ∧
      IntOut w y.mem (y.regs res) (maxNormSq z : ℤ) lo hi (y.regs frontier) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + alloc n m (Nat.log 2 (maxNormSq z) + 1) := by
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs one = 1 ∧ x₀.regs zero = 0 ∧ x₀.regs ii = 0 ∧ x₀.regs beta = radix w ∧
      x₀.regs frontier = F ∧ x₀.regs pbt = Pb + 2 ∧ x₀.regs mm = m ∧ x₀.regs nn = n ∧
      x₀.regs pz0 = x.regs pz0 ∧ x₀.regs mx = x.regs pone := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hbeta, hf, hpbt, hmm, hnn]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := e
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have hI : LoopInv w z lo hi F (LLLVec.alloc m (Nat.log 2 (maxNormSq z) + 1)) x.mem x₀
      (x₀.regs ii) x₀ := by
    rw [e₃]
    refine ⟨by omega, fun _ _ _ => rfl, by rw [e₅], by rw [e₅]; omega, fun a _ => by rw [em₀], ?_⟩
    rw [e₁₀, em₀, e₅]
    exact hone1
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (T := LLLVec.time m (Nat.log 2 (maxNormSq z) + 1) +
      IntCmp.time (Nat.log 2 (maxNormSq z) + 1) (Nat.log 2 (maxNormSq z) + 1) + 16)
    (body := body)
    (fun i d => LoopInv w z lo hi F (LLLVec.alloc m (Nat.log 2 (maxNormSq z) + 1)) x.mem x₀ i d)
    (fun d hd => (hd.2.1 nn (by decide) (by decide)).trans e₈)
    (fun d hd hi' => body_step hw e₄ e₆ e₇ e₁ e₂ (by rw [e₉]; exact hz0) hlo hhiF hrows hnhi htab
      hfit d hd hi')
    (by omega) hI
  rw [e₃, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, -, hF₁, hF₂, hM, hmx⟩ := hyI
  rw [maxNormPre_eq] at hmx
  have ht : n * (LLLVec.time m (Nat.log 2 (maxNormSq z) + 1) +
      IntCmp.time (Nat.log 2 (maxNormSq z) + 1) (Nat.log 2 (maxNormSq z) + 1) + 16 + 2) =
      n * (LLLVec.time m (Nat.log 2 (maxNormSq z) + 1) +
      IntCmp.time (Nat.log 2 (maxNormSq z) + 1) (Nat.log 2 (maxNormSq z) + 1) + 18) := by ring
  wram_exec
  refine ⟨by wram_simp; exact hmx, fun a ha => by wram_simp; exact hM a ha,
    by wram_simp; exact hF₁, by wram_simp; exact hF₂⟩

end LLLMaxNormW

end ShortestVectorLIP.WordRAM




