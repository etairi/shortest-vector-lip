import ShortestVectorLIP.WordRAM.Factoring.FactorGlueW1

/-!
# Glue of the factoring algorithm (3.5) of [LLL82] on the word RAM, II: division in the API layout

This file continues `FactorGlueW1.lean`. It wraps the long division by a monic polynomial over
`𝔽ₚ = ZMod p` (`divModMonic a b`, `DivModMonicRes`, `PolyW3.lean`) and the remainder
(`modMonic a b`, `ModMonicRes`, `PolyW4.lean`) in the API layout of lists over `ZMod p`
(`ZModListAt`: integer lists of the representatives in `[0, p)`): the inputs are converted to
residue lists (`ZModToRes`), the outputs back to the API layout (`OfRes`, `IntPolyW1.lean`).

* `DivModMonicApiW`: `divModMonic a b`, both the quotient and the remainder, within
  `time La Lb = ZModToRes.time La + ZModToRes.time Lb + DivModMonicRes.time La Lb +
  2 OfRes.time La + 31` instructions and `alloc La Lb = La + Lb + 2 + DivModMonicRes.alloc La +
  2 OfRes.alloc La` cells, for `|a| = La`, `|b| = Lb`.
* `ModMonicApiW`: `modMonic a b`, within `time La Lb = ZModToRes.time La + ZModToRes.time Lb +
  ModMonicRes.time La Lb + OfRes.time La + 24` instructions and `alloc La Lb = La + Lb + 2 +
  ModMonicRes.alloc La + OfRes.alloc La` cells.

Both compute their Level-F functions on every input (no monicity is assumed), need
`1 < p < radix w`, and have costs that are closed forms in the lengths (quadratic in `|a|`,
linear in `|b|`), monotone (`time_mono`, `alloc_mono`) and independent of `p`. Each has `exec`,
`exec_rename`, `call` and `call_exec`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Long division in the API layout -/

namespace DivModMonicApiW

/-- Input: the dividend `a` in the API layout (`ZModListAt`; preserved). -/
abbrev pa : Fin 76 := 62
/-- Input: the divisor `b` in the API layout (`ZModListAt`; preserved). -/
abbrev pb : Fin 76 := 63
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 76 := 64
/-- The frontier. -/
abbrev frontier : Fin 76 := 65
/-- Output: the address of the quotient in the API layout. -/
abbrev resq : Fin 76 := 66
/-- Output: the address of the remainder in the API layout. -/
abbrev resr : Fin 76 := 67
/-- The residue list `a`. -/
abbrev ra : Fin 76 := 68
/-- Its length. -/
abbrev la : Fin 76 := 69
/-- The residue list `b`. -/
abbrev rb : Fin 76 := 70
/-- Its length. -/
abbrev lb : Fin 76 := 71
/-- The quotient as a residue list. -/
abbrev rq : Fin 76 := 72
/-- The remainder as a residue list. -/
abbrev rr : Fin 76 := 73
/-- The length of the quotient. -/
abbrev lq : Fin 76 := 74
/-- The length of the remainder. -/
abbrev lr : Fin 76 := 75

/-- The bank of `ZModToRes`. -/
theorem h11 : 11 ≤ 76 := by norm_num
/-- The bank of `OfRes`. -/
theorem h13 : 13 ≤ 76 := by norm_num
/-- The bank of `DivModMonicRes`. -/
theorem h47 : 47 ≤ 76 := by norm_num

/-- A register outside the bank of `ZModToRes`. -/
theorem nb11 (j : Fin 76) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i
/-- A register outside the bank of `OfRes`. -/
theorem nb13 (j : Fin 76) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i
/-- A register outside the bank of `DivModMonicRes`. -/
theorem nb47 (j : Fin 76) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h47 i ≠ j :=
  fun i => natBank_ne h47 (by omega) i

/-- **Long division in the API layout**: both inputs as residue lists (`ZModToRes`), the long
division (`DivModMonicRes`), and the quotient and the remainder in the API layout (`OfRes`). -/
def program : Code .standard 76 := ram[
  ⟪ZModToRes.call h11 pa frontier ra⟫; la ← *ra;
  ⟪ZModToRes.call h11 pb frontier rb⟫; lb ← *rb;
  ⟪DivModMonicRes.call h47 ra la rb lb pp frontier rq rr⟫;
  lq ← *rq; ⟪OfRes.call h13 rq lq frontier resq⟫;
  lr ← *rr; ⟪OfRes.call h13 rr lr frontier resr⟫ ]

/-- The instruction bound, for a dividend of length `La` and a divisor of length `Lb`. -/
def time (La Lb : ℕ) : ℕ :=
  ZModToRes.time La + ZModToRes.time Lb + DivModMonicRes.time La Lb + 2 * OfRes.time La + 31

/-- The cells allocated. -/
def alloc (La Lb : ℕ) : ℕ := La + Lb + 2 + DivModMonicRes.alloc La + 2 * OfRes.alloc La

/-- `time` is monotone. -/
theorem time_mono {La La' Lb Lb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb') :
    time La Lb ≤ time La' Lb' := by
  unfold time ZModToRes.time
  have := FactorGlueW.divModMonicRes_time_mono ha hb
  have := OfRes.time_mono ha
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {La La' Lb Lb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb') :
    alloc La Lb ≤ alloc La' Lb' := by
  unfold alloc OfRes.alloc
  have := FactorGlueW.divModMonicRes_alloc_mono ha
  omega

/-- **Long division on the word RAM, in the API layout.** For lists `a` at `pa` and `b` at `pb`
over `ZMod p` in the API layout (`ZModListAt`) below the frontier `f` and the modulus
`1 < p < radix w` in `pp`, the program writes the quotient `(divModMonic a b).1` and the remainder
`(divModMonic a b).2` in the API layout at the addresses left in `resq` and `resr` (at least `f`),
below the new frontier, within `time |a| |b|` instructions and `alloc |a| |b|` cells. Memory below
`f` and the input registers are unchanged. No hypothesis on `b` is needed. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 76)
    {a b : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (ha : ZModListAt w x.mem (x.regs pa) a f) (hb : ZModListAt w x.mem (x.regs pb) b f)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w program x y (time a.length b.length) ∧
      ZModListAt w y.mem (y.regs resq) (divModMonic a b).1 (y.regs frontier) ∧
      ZModListAt w y.mem (y.regs resr) (divModMonic a b).2 (y.regs frontier) ∧
      f ≤ y.regs resq ∧ f ≤ y.regs resr ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc a.length b.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs pp = p := by
  have hallocv : alloc a.length b.length = a.length + b.length + 2 +
      DivModMonicRes.alloc a.length + 2 * OfRes.alloc a.length := rfl
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (ZModToRes.call_exec h11 (nb11 frontier) (nb11 ra) (by decide) hp x (l := a)
    (f := f) hf ha (hfit.of_le (by omega)))
    with x₁ ⟨h₁r, h₁list, h₁F, h₁m, h₁o⟩
  have g₁ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ ra → r ≠ frontier → x₁.regs r = x.regs r :=
    fun r hr b₁ b₂ => h₁o r (nb11 r hr) b₁ b₂
  wram_exec [h₁r, h₁list.2.1]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 76, r ≠ la → x₂.regs r = x₁.regs r := by
    intro r b₁; subst hx₂; wram_simp
  have e₂ : x₂.regs la = a.length := by subst hx₂; wram_simp
  wram_call (ZModToRes.call_exec h11 (nb11 frontier) (nb11 rb) (by decide) hp x₂ (l := b)
    (f := f + a.length + 1) (by rw [g₂ frontier (by decide), h₁F])
    (by rw [g₂ pb (by decide), g₁ pb (by decide) (by decide) (by decide), em₂]
        exact IntListAt.mono (ZModListAt.mono_mem hb h₁m) (by omega))
    (hfit.of_le (by omega)))
    with x₃ ⟨h₃r, h₃list, h₃F, h₃m, h₃o⟩
  have g₃ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ rb → r ≠ frontier → x₃.regs r = x₂.regs r :=
    fun r hr b₁ b₂ => h₃o r (nb11 r hr) b₁ b₂
  wram_exec [h₃r, h₃list.2.1]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = x₃.mem := by subst hx₄; rfl
  have g₄ : ∀ r : Fin 76, r ≠ lb → x₄.regs r = x₃.regs r := by
    intro r b₁; subst hx₄; wram_simp
  have e₄ : x₄.regs lb = b.length := by subst hx₄; wram_simp
  wram_call (DivModMonicRes.call_exec h47 (nb47 la) (nb47 rb) (nb47 lb) (nb47 pp)
    (nb47 frontier) (nb47 rq) (nb47 rr) (by decide) (by decide) (by decide) hp hp1 x₄ (a := a)
    (b := b) (f := f + a.length + 1 + b.length + 1)
    (by rw [g₄ frontier (by decide), h₃F])
    (by rw [g₄ pp (by decide), g₃ pp (by decide) (by decide) (by decide), g₂ pp (by decide),
      g₁ pp (by decide) (by decide) (by decide), hpp])
    (by rw [g₄ ra (by decide), g₃ ra (by decide) (by decide) (by decide), g₂ ra (by decide), h₁r,
      em₄]
        exact (h₁list.mono_mem fun c hc => by rw [h₃m c hc, em₂]).toView.mono (by omega))
    (by rw [g₄ la (by decide), g₃ la (by decide) (by decide) (by decide), e₂])
    (by rw [g₄ rb (by decide), h₃r, em₄]; exact h₃list.toView)
    e₄ (hfit.of_le (by omega)))
    with x₅ ⟨h₅q, h₅Q, h₅r, h₅R, h₅F, h₅m, h₅o⟩
  have g₅ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ rq → r ≠ rr → r ≠ frontier → x₅.regs r = x₄.regs r :=
    fun r hr b₁ b₂ b₃ => h₅o r (nb47 r hr) b₁ b₂ b₃
  obtain ⟨Q, hQv⟩ : ∃ Q, x₅.regs rq = Q := ⟨_, rfl⟩
  obtain ⟨R, hRv⟩ : ∃ R, x₅.regs rr = R := ⟨_, rfl⟩
  obtain ⟨F₅, hF₅v⟩ : ∃ F, x₅.regs frontier = F := ⟨_, rfl⟩
  rw [hQv, hF₅v] at h₅Q
  rw [hRv, hF₅v] at h₅R
  rw [hQv] at h₅q
  rw [hRv] at h₅r
  rw [hF₅v] at h₅F
  have hqlen : (divModMonic a b).1.length ≤ a.length :=
    (length_divModMonic_fst_le _ _).trans (by omega)
  have hrlen : (divModMonic a b).2.length ≤ a.length := length_divModMonic_snd_le _ _
  have hOtq := OfRes.time_mono hqlen
  have hOtr := OfRes.time_mono hrlen
  have hOaq : OfRes.alloc (divModMonic a b).1.length ≤ OfRes.alloc a.length := by
    unfold OfRes.alloc; omega
  have hOar : OfRes.alloc (divModMonic a b).2.length ≤ OfRes.alloc a.length := by
    unfold OfRes.alloc; omega
  have hQF := h₅Q.1
  have hRF := h₅R.1
  wram_exec [hQv, h₅Q.2.1]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = x₅.mem := by subst hx₆; rfl
  have g₆ : ∀ r : Fin 76, r ≠ lq → x₆.regs r = x₅.regs r := by
    intro r b₁; subst hx₆; wram_simp
  wram_call (OfRes.call_exec h13 (nb13 lq) (nb13 frontier) (nb13 resq) (by decide) hp x₆
    (l := (divModMonic a b).1) (f := F₅) (by rw [g₆ frontier (by decide), hF₅v])
    (by rw [g₆ rq (by decide), hQv, em₆]; exact h₅Q.toView)
    (by subst hx₆; wram_simp) (hfit.of_le (by omega)))
    with x₇ ⟨h₇res, h₇list, -, h₇F, h₇m, h₇o⟩
  have g₇ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ resq → r ≠ frontier → x₇.regs r = x₆.regs r :=
    fun r hr b₁ b₂ => h₇o r (nb13 r hr) b₁ b₂
  have hR₇ : ResListAt x₇.mem R (divModMonic a b).2 F₅ :=
    h₅R.mono_mem fun c hc => by rw [h₇m c hc, em₆]
  have e₇ : x₇.regs rr = R := by
    rw [g₇ rr (by decide) (by decide) (by decide), g₆ rr (by decide), hRv]
  wram_exec [e₇, hR₇.2.1]
  refine WP.name fun x₈ hx₈ => ?_
  have em₈ : x₈.mem = x₇.mem := by subst hx₈; rfl
  have g₈ : ∀ r : Fin 76, r ≠ lr → x₈.regs r = x₇.regs r := by
    intro r b₁; subst hx₈; wram_simp
  wram_call (OfRes.call_exec h13 (nb13 lr) (nb13 frontier) (nb13 resr) (by decide) hp x₈
    (l := (divModMonic a b).2) (f := F₅ + OfRes.alloc (divModMonic a b).1.length)
    (by rw [g₈ frontier (by decide), h₇F])
    (by rw [g₈ rr (by decide), e₇, em₈]; exact hR₇.toView.mono (by omega))
    (by subst hx₈; wram_simp) (hfit.of_le (by omega)))
    with y ⟨hyres, hylist, -, hyF, hym, hyo⟩
  have hthru : ∀ r : Fin 76, 62 ≤ r.val → r.val < 65 → y.regs r = x.regs r := by
    intro r hr h2
    have b₁ : r ≠ resr := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₂ : r ≠ frontier := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₃ : r ≠ lr := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₄ : r ≠ resq := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₅ : r ≠ lq := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₆ : r ≠ rq := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₇ : r ≠ rr := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₈ : r ≠ lb := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₉ : r ≠ rb := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₁₀ : r ≠ la := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₁₁ : r ≠ ra := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    rw [hyo r (nb13 r hr) b₁ b₂, g₈ r b₃, g₇ r hr b₄ b₂, g₆ r b₅, g₅ r hr b₆ b₇ b₂, g₄ r b₈,
      g₃ r hr b₉ b₂, g₂ r b₁₀, g₁ r hr b₁₁ b₂]
  have hresq : y.regs resq = F₅ := by
    rw [hyo resq (nb13 resq) (by decide) (by decide), g₈ resq (by decide), h₇res]
  refine ⟨?_, ?_, by rw [hyres, hyF]; exact hylist, by rw [hresq]; omega, by rw [hyres]; omega,
    by rw [hyF]; omega, by rw [hyF]; omega, fun c hc => ?_, hthru pa (by decide) (by decide),
    hthru pb (by decide) (by decide), by rw [hthru pp (by decide) (by decide), hpp]⟩
  · unfold time
    omega
  · rw [hresq, hyF]
    exact IntListAt.mono (ZModListAt.mono_mem h₇list fun c hc => by rw [hym c hc, em₈])
      (by omega)
  · rw [hym c (by omega), em₈, h₇m c (by omega), em₆, h₅m c (by omega), em₄, h₃m c (by omega),
      em₂, h₁m c hc]

/-- `DivModMonicApiW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 76 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data r) {a b : List (ZMod p)} {f : ℕ}
    (hf : x.regs (g frontier) = f) (hpp : x.regs (g pp) = p)
    (ha : ZModListAt w x.mem (x.regs (g pa)) a f) (hb : ZModListAt w x.mem (x.regs (g pb)) b f)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time a.length b.length) ∧
      ZModListAt w y.mem (y.regs (g resq)) (divModMonic a b).1 (y.regs (g frontier)) ∧
      ZModListAt w y.mem (y.regs (g resr)) (divModMonic a b).2 (y.regs (g frontier)) ∧
      f ≤ y.regs (g resq) ∧ f ≤ y.regs (g resr) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc a.length b.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧ y.regs (g pp) = p ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp hp1 (x.comap g) hf hpp ha hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- Call `DivModMonicApiW.program` in the bank `0, …, 75` of a file of `n ≥ 76` registers: copy
the arguments from `rpa, rpb, rp, rfr`, run, copy the results to `rresq`, `rresr` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 76 ≤ n) (rpa rpb rp rfr rresq rresr : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bpb := g pb; let bp := g pp; let bfr := g frontier
  let bresq := g resq; let bresr := g resr
  ram[ bpa ← rpa; bpb ← rpb; bp ← rp; bfr ← rfr; ⟪program.rename g⟫;
    rresq ← bresq; rresr ← bresr; rfr ← bfr ]

/-- **Calling long division in the API layout.** `DivModMonicApiW.exec` through `call`, for caller
registers outside the bank: the quotient and the remainder in the API layout at the addresses in
`rresq` and `rresr`, the new frontier in `rfr`; every register outside the bank other than
`rresq`, `rresr`, `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 76 ≤ n) {rpa rpb rp rfr rresq rresr : Fin n}
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrresq : ∀ i, natBank h i ≠ rresq)
    (hrresr : ∀ i, natBank h i ≠ rresr) (h₁ : rresq ≠ rresr) (h₂ : rresq ≠ rfr)
    (h₃ : rresr ≠ rfr) (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {a b : List (ZMod p)}
    {f : ℕ} (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (ha : ZModListAt w x.mem (x.regs rpa) a f) (hb : ZModListAt w x.mem (x.regs rpb) b f)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w (call h rpa rpb rp rfr rresq rresr) x y (time a.length b.length + 7) ∧
      ZModListAt w y.mem (y.regs rresq) (divModMonic a b).1 (y.regs rfr) ∧
      ZModListAt w y.mem (y.regs rresr) (divModMonic a b).2 (y.regs rfr) ∧
      f ≤ y.regs rresq ∧ f ≤ y.regs rresr ∧ f ≤ y.regs rfr ∧
      y.regs rfr ≤ f + alloc a.length b.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rresq → j ≠ rresr → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp hp1 (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁ e₄
    (by show ZModListAt w x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₂]; exact ha)
    (by show ZModListAt w x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₃]; exact hb) hfit)
    renamed (natBank_injective h)
    with y ⟨⟨hlq, hlr, hq, hr, hF₁, hF₂, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlq, by wram_simp; exact hlr, by wram_simp; exact hq,
    by wram_simp; exact hr, by wram_simp; exact hF₁, by wram_simp; exact hF₂,
    fun c hc => by wram_simp; rw [hmem c hc, em₁], fun j hj b₁ b₂ b₃ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end DivModMonicApiW

/-! ### The remainder in the API layout -/

namespace ModMonicApiW

/-- Input: the dividend `a` in the API layout (`ZModListAt`; preserved). -/
abbrev pa : Fin 73 := 62
/-- Input: the divisor `b` in the API layout (`ZModListAt`; preserved). -/
abbrev pb : Fin 73 := 63
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 73 := 64
/-- The frontier. -/
abbrev frontier : Fin 73 := 65
/-- Output: the address of `modMonic a b` in the API layout. -/
abbrev res : Fin 73 := 66
/-- The residue list `a`. -/
abbrev ra : Fin 73 := 67
/-- Its length. -/
abbrev la : Fin 73 := 68
/-- The residue list `b`. -/
abbrev rb : Fin 73 := 69
/-- Its length. -/
abbrev lb : Fin 73 := 70
/-- The remainder as a residue list. -/
abbrev rm : Fin 73 := 71
/-- Its length. -/
abbrev lm : Fin 73 := 72

/-- The bank of `ZModToRes`. -/
theorem h11 : 11 ≤ 73 := by norm_num
/-- The bank of `OfRes`. -/
theorem h13 : 13 ≤ 73 := by norm_num
/-- The bank of `ModMonicRes`. -/
theorem h62 : 62 ≤ 73 := by norm_num

/-- A register outside the bank of `ZModToRes`. -/
theorem nb11 (j : Fin 73) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i
/-- A register outside the bank of `OfRes`. -/
theorem nb13 (j : Fin 73) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i
/-- A register outside the bank of `ModMonicRes`. -/
theorem nb62 (j : Fin 73) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 hj i

/-- **The remainder in the API layout**: both inputs as residue lists (`ZModToRes`), the remainder
(`ModMonicRes`), and the result in the API layout (`OfRes`). -/
def program : Code .standard 73 := ram[
  ⟪ZModToRes.call h11 pa frontier ra⟫; la ← *ra;
  ⟪ZModToRes.call h11 pb frontier rb⟫; lb ← *rb;
  ⟪ModMonicRes.call h62 ra la rb lb pp frontier rm⟫;
  lm ← *rm; ⟪OfRes.call h13 rm lm frontier res⟫ ]

/-- The instruction bound, for a dividend of length `La` and a divisor of length `Lb`. -/
def time (La Lb : ℕ) : ℕ :=
  ZModToRes.time La + ZModToRes.time Lb + ModMonicRes.time La Lb + OfRes.time La + 24

/-- The cells allocated. -/
def alloc (La Lb : ℕ) : ℕ := La + Lb + 2 + ModMonicRes.alloc La + OfRes.alloc La

/-- `time` is monotone. -/
theorem time_mono {La La' Lb Lb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb') :
    time La Lb ≤ time La' Lb' := by
  unfold time ZModToRes.time
  have := ModMonicRes.time_mono ha hb
  have := OfRes.time_mono ha
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {La La' Lb Lb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb') :
    alloc La Lb ≤ alloc La' Lb' := by
  unfold alloc OfRes.alloc
  have := ModMonicRes.alloc_mono ha
  omega

/-- **The remainder on the word RAM, in the API layout.** For lists `a` at `pa` and `b` at `pb`
over `ZMod p` in the API layout (`ZModListAt`) below the frontier `f` and the modulus
`1 < p < radix w` in `pp`, the program writes `modMonic a b` in the API layout at the address left
in `res` (at least `f`), below the new frontier, within `time |a| |b|` instructions and
`alloc |a| |b|` cells. Memory below `f` and the input registers are unchanged. No hypothesis on
`b` is needed. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 73)
    {a b : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (ha : ZModListAt w x.mem (x.regs pa) a f) (hb : ZModListAt w x.mem (x.regs pb) b f)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w program x y (time a.length b.length) ∧
      ZModListAt w y.mem (y.regs res) (modMonic a b) (y.regs frontier) ∧
      f ≤ y.regs res ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc a.length b.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs pp = p := by
  have hallocv : alloc a.length b.length = a.length + b.length + 2 +
      ModMonicRes.alloc a.length + OfRes.alloc a.length := rfl
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (ZModToRes.call_exec h11 (nb11 frontier) (nb11 ra) (by decide) hp x (l := a)
    (f := f) hf ha (hfit.of_le (by omega)))
    with x₁ ⟨h₁r, h₁list, h₁F, h₁m, h₁o⟩
  have g₁ : ∀ r : Fin 73, 62 ≤ r.val → r ≠ ra → r ≠ frontier → x₁.regs r = x.regs r :=
    fun r hr b₁ b₂ => h₁o r (nb11 r hr) b₁ b₂
  wram_exec [h₁r, h₁list.2.1]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 73, r ≠ la → x₂.regs r = x₁.regs r := by
    intro r b₁; subst hx₂; wram_simp
  have e₂ : x₂.regs la = a.length := by subst hx₂; wram_simp
  wram_call (ZModToRes.call_exec h11 (nb11 frontier) (nb11 rb) (by decide) hp x₂ (l := b)
    (f := f + a.length + 1) (by rw [g₂ frontier (by decide), h₁F])
    (by rw [g₂ pb (by decide), g₁ pb (by decide) (by decide) (by decide), em₂]
        exact IntListAt.mono (ZModListAt.mono_mem hb h₁m) (by omega))
    (hfit.of_le (by omega)))
    with x₃ ⟨h₃r, h₃list, h₃F, h₃m, h₃o⟩
  have g₃ : ∀ r : Fin 73, 62 ≤ r.val → r ≠ rb → r ≠ frontier → x₃.regs r = x₂.regs r :=
    fun r hr b₁ b₂ => h₃o r (nb11 r hr) b₁ b₂
  wram_exec [h₃r, h₃list.2.1]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = x₃.mem := by subst hx₄; rfl
  have g₄ : ∀ r : Fin 73, r ≠ lb → x₄.regs r = x₃.regs r := by
    intro r b₁; subst hx₄; wram_simp
  have e₄ : x₄.regs lb = b.length := by subst hx₄; wram_simp
  wram_call (ModMonicRes.call_exec h62 (nb62 la) (nb62 rb) (nb62 lb) (nb62 pp) (nb62 frontier)
    (nb62 rm) (by decide) hp hp1 x₄ (a := a) (b := b) (f := f + a.length + 1 + b.length + 1)
    (by rw [g₄ frontier (by decide), h₃F])
    (by rw [g₄ pp (by decide), g₃ pp (by decide) (by decide) (by decide), g₂ pp (by decide),
      g₁ pp (by decide) (by decide) (by decide), hpp])
    (by rw [g₄ ra (by decide), g₃ ra (by decide) (by decide) (by decide), g₂ ra (by decide), h₁r,
      em₄]
        exact (h₁list.mono_mem fun c hc => by rw [h₃m c hc, em₂]).toView.mono (by omega))
    (by rw [g₄ la (by decide), g₃ la (by decide) (by decide) (by decide), e₂])
    (by rw [g₄ rb (by decide), h₃r, em₄]; exact h₃list.toView)
    e₄ (hfit.of_le (by omega)))
    with x₅ ⟨h₅r, h₅list, h₅F, h₅m, h₅o⟩
  have g₅ : ∀ r : Fin 73, 62 ≤ r.val → r ≠ rm → r ≠ frontier → x₅.regs r = x₄.regs r :=
    fun r hr b₁ b₂ => h₅o r (nb62 r hr) b₁ b₂
  obtain ⟨M, hMv⟩ : ∃ M, x₅.regs rm = M := ⟨_, rfl⟩
  obtain ⟨F₅, hF₅v⟩ : ∃ F, x₅.regs frontier = F := ⟨_, rfl⟩
  rw [hMv, hF₅v] at h₅list
  rw [hMv] at h₅r
  rw [hF₅v] at h₅F
  have hmlen : (modMonic a b).length ≤ a.length :=
    (length_trim_le _).trans (length_divModMonic_snd_le _ _)
  have hOt := OfRes.time_mono hmlen
  have hOa : OfRes.alloc (modMonic a b).length ≤ OfRes.alloc a.length := by
    unfold OfRes.alloc; omega
  have hMF := h₅list.1
  wram_exec [hMv, h₅list.2.1]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = x₅.mem := by subst hx₆; rfl
  have g₆ : ∀ r : Fin 73, r ≠ lm → x₆.regs r = x₅.regs r := by
    intro r b₁; subst hx₆; wram_simp
  wram_call (OfRes.call_exec h13 (nb13 lm) (nb13 frontier) (nb13 res) (by decide) hp x₆
    (l := modMonic a b) (f := F₅) (by rw [g₆ frontier (by decide), hF₅v])
    (by rw [g₆ rm (by decide), hMv, em₆]; exact h₅list.toView)
    (by subst hx₆; wram_simp) (hfit.of_le (by omega)))
    with y ⟨hyres, hylist, -, hyF, hym, hyo⟩
  have hthru : ∀ r : Fin 73, 62 ≤ r.val → r.val < 65 → y.regs r = x.regs r := by
    intro r hr h2
    have b₁ : r ≠ res := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₂ : r ≠ frontier := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₃ : r ≠ lm := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₄ : r ≠ rm := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₅ : r ≠ lb := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₆ : r ≠ rb := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₇ : r ≠ la := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₈ : r ≠ ra := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    rw [hyo r (nb13 r hr) b₁ b₂, g₆ r b₃, g₅ r hr b₄ b₂, g₄ r b₅, g₃ r hr b₆ b₂, g₂ r b₇,
      g₁ r hr b₈ b₂]
  refine ⟨?_, by rw [hyres, hyF]; exact hylist, by rw [hyres]; omega, by rw [hyF]; omega,
    by rw [hyF]; omega, fun c hc => ?_, hthru pa (by decide) (by decide),
    hthru pb (by decide) (by decide), by rw [hthru pp (by decide) (by decide), hpp]⟩
  · unfold time
    omega
  · rw [hym c (by omega), em₆, h₅m c (by omega), em₄, h₃m c (by omega), em₂, h₁m c hc]

/-- `ModMonicApiW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 73 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data r) {a b : List (ZMod p)} {f : ℕ}
    (hf : x.regs (g frontier) = f) (hpp : x.regs (g pp) = p)
    (ha : ZModListAt w x.mem (x.regs (g pa)) a f) (hb : ZModListAt w x.mem (x.regs (g pb)) b f)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time a.length b.length) ∧
      ZModListAt w y.mem (y.regs (g res)) (modMonic a b) (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc a.length b.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧ y.regs (g pp) = p ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp hp1 (x.comap g) hf hpp ha hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- Call `ModMonicApiW.program` in the bank `0, …, 72` of a file of `n ≥ 73` registers: copy the
arguments from `rpa, rpb, rp, rfr`, run, copy the result to `rres` and the new frontier to
`rfr`. -/
def call {n : ℕ} (h : 73 ≤ n) (rpa rpb rp rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bpb := g pb; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bpb ← rpb; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the remainder in the API layout.** `ModMonicApiW.exec` through `call`, for caller
registers outside the bank: `modMonic a b` in the API layout at the address in `rres`, the new
frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 73 ≤ n) {rpa rpb rp rfr rres : Fin n}
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {a b : List (ZMod p)} {f : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (ha : ZModListAt w x.mem (x.regs rpa) a f) (hb : ZModListAt w x.mem (x.regs rpb) b f)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w (call h rpa rpb rp rfr rres) x y (time a.length b.length + 6) ∧
      ZModListAt w y.mem (y.regs rres) (modMonic a b) (y.regs rfr) ∧
      f ≤ y.regs rres ∧ f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc a.length b.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp hp1 (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁ e₄
    (by show ZModListAt w x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₂]; exact ha)
    (by show ZModListAt w x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₃]; exact hb) hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hres, hF₁, hF₂, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hres, by wram_simp; exact hF₁,
    by wram_simp; exact hF₂, fun c hc => by wram_simp; rw [hmem c hc, em₁],
    fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end ModMonicApiW

end ShortestVectorLIP.WordRAM
