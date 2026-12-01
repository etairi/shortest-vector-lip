import ShortestVectorLIP.WordRAM.FactorLLL82.Take
import ShortestVectorLIP.WordRAM.FactorLA.GcdRowW
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW6
import ShortestVectorLIP.Factoring.Sizes

/-!
# The gcd of algorithm (3.1) of [LLL82] on the word RAM

Algorithm (3.1) of Lenstra–Lenstra–Lovász [LLL82] ends with `h₀ = gcd(b_1, …, b_t)`, and the
first step of algorithm (3.5) computes `g = gcd(f, f′)`. At Level F both are
`Factoring.gcdPrim bs = trim (primPartZ (gcdRow bs))` (`Factoring/Gcd.lean`): the gcd row of a
fraction-free Bareiss–Jordan elimination, its primitive part, trimmed. This file composes the
word-RAM routines `GcdRowW` (`WordRAM/FactorLA/GcdRowW.lean`), `PrimPartZW`
(`WordRAM/Factoring/IntPolyW6.lean`) and `TrimListW` (`WordRAM/FactorLLL82/Take.lean`) into a
program that computes `gcdPrim bs` exactly. No numbered statement of the paper is proved here.

## The program

`GcdPrimW.program` (`146` registers; the callees in the bank `0, …, 131`): the gcd row
(`GcdRowW.exec_of_callBound`, under the size bounds `Factoring.CallBound n λ L'` of the recorded
call `LLLCall.bareiss (gcdTable bs)`), its primitive part (`PrimPartZW`), and the trimmed copy
(`TrimListW`).

## Costs

For `t` lists of length at most `L` and the digit bound `K = bareissBits n λ` of the elimination,
the gcd row has at most `2 (L + 1)` entries (`gcdRow_length_le`, `GcdRowW.gcdDeg_le`), all below
`2 ^ K` in absolute value (`gcdRow_bound`, from `Factoring.sz_gcdRow_le`), and so do those of its
primitive part (`primPartZ_bound`). The program runs within
`time t L K = GcdRowW.time t L K + PrimPartZW.time (2 (L + 1)) K + TrimListW.time (2 (L + 1)) + 30`
instructions and allocates at most `alloc t L K` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Cslib.LinearAlgebra

namespace GcdPrimW

/-! ### Level-F facts -/

/-- **The gcd row has at most `numCols` entries**: it is a row of the final table of the
elimination (or empty), and the elimination keeps the dimensions. -/
theorem gcdRow_length_le (bs : List (List ℤ)) : (gcdRow bs).length ≤ (gcdTable bs).numCols := by
  have hinv := bareissElim_inv (gcdTable_wellFormed bs)
  obtain ⟨hrl, hrw⟩ := hinv.wellFormed
  unfold gcdRow
  simp only [List.length_reverse]
  by_cases hi : (bareissElim (gcdTable bs)).pivotRows.getD
      ((bareissElim (gcdTable bs)).pivotRows.length - 1) 0 <
      (bareissElim (gcdTable bs)).table.rows.length
  · rw [List.getD_eq_getElem _ _ hi, hrw _ (List.getElem_mem hi), hinv.dims.2]
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

/-- The gcd row of lists of length at most `L` has at most `2 (L + 1)` entries. -/
theorem gcdRow_length_le' {bs : List (List ℤ)} {L : ℕ} (hL : ∀ b ∈ bs, b.length ≤ L) :
    (gcdRow bs).length ≤ 2 * (L + 1) := by
  have h1 := gcdRow_length_le bs
  have h2 := GcdRowW.gcdDeg_le hL
  rw [gcdTable_numCols] at h1
  omega

/-- **The entries of the gcd row** are below `2 ^ bareissBits n λ` under the bounds of the
recorded elimination. -/
theorem gcdRow_bound {bs : List (List ℤ)} {n lam L : ℕ}
    (hcb : CallBound n lam L (LLLCall.bareiss (gcdTable bs))) :
    IntListBound (gcdRow bs) (bareissBits n lam) := by
  obtain ⟨-, -, -, hB, -, hS, -⟩ := hcb
  intro x hx
  exact lt_of_le_of_lt (sz_gcdRow_le hB x hx) hS

/-- **The primitive part keeps a bound on the entries.** -/
theorem primPartZ_bound {l : List ℤ} {K : ℕ} (h : IntListBound l K) :
    IntListBound (primPartZ l) K := by
  intro x hx
  rw [IntPolyW.primPartZ_eq_map] at hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  rw [IntPolyW.divMapF, ite_eq_right (by omega)]
  exact lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs z _) (h z hz)

/-- `PrimPartZW.time` is monotone. -/
theorem primPart_time_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') :
    PrimPartZW.time L K ≤ PrimPartZW.time L' K' := by
  simp only [PrimPartZW.time, PrimPartZW.stepTime, NatGcd.time, TrimZ.time, IntOfNat.time,
    DivMapZ.time, DivMapZ.stepTime, IntDiv.time]
  gcongr

/-- `PrimPartZW.alloc` is monotone. -/
theorem primPart_alloc_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') :
    PrimPartZW.alloc L K ≤ PrimPartZW.alloc L' K' := by
  simp only [PrimPartZW.alloc, PrimPartZW.stepAlloc, NatGcd.alloc, IntOfNat.alloc,
    DivMapZ.alloc, DivMapZ.stepAlloc, IntDiv.alloc]
  gcongr

/-- `TrimListW.time` is monotone. -/
theorem trimList_time_mono {L L' : ℕ} (hL : L ≤ L') : TrimListW.time L ≤ TrimListW.time L' := by
  simp only [TrimListW.time, TrimZ.time, TakeW.time]
  omega

/-! ### The program -/

/-- Bank register `GcdRowW.pbs`. -/
abbrev gPbs : Fin 146 := 111
/-- Bank register `GcdRowW.beta`. -/
abbrev gBeta : Fin 146 := 112
/-- Bank register `GcdRowW.half`. -/
abbrev gHalf : Fin 146 := 113
/-- Bank register `GcdRowW.frontier`. -/
abbrev gFrontier : Fin 146 := 114
/-- Bank register `GcdRowW.res`. -/
abbrev gRes : Fin 146 := 115
/-- Input: the list of lists `bs` (preserved). -/
abbrev pbs : Fin 146 := 132
/-- The radix (preserved). -/
abbrev beta : Fin 146 := 133
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 146 := 134
/-- The frontier. -/
abbrev frontier : Fin 146 := 135
/-- Output: the address of `gcdPrim bs`. -/
abbrev res : Fin 146 := 136
/-- The address of the gcd row. -/
abbrev r1 : Fin 146 := 137
/-- Its length. -/
abbrev l1 : Fin 146 := 138
/-- The content (unused). -/
abbrev pct : Fin 146 := 139
/-- The signed content (unused). -/
abbrev psg : Fin 146 := 140
/-- The address of the primitive part. -/
abbrev r2 : Fin 146 := 141
/-- Its length. -/
abbrev l2 : Fin 146 := 142
/-- The trimmed length (unused). -/
abbrev tl : Fin 146 := 143
/-- The pointer to the leading coefficient (unused). -/
abbrev ld : Fin 146 := 144
/-- The degree (unused). -/
abbrev dg : Fin 146 := 145

/-- The bank of `GcdRowW`. -/
theorem h132 : 132 ≤ 146 := by norm_num
/-- The bank of `PrimPartZW`. -/
theorem h83 : 83 ≤ 146 := by norm_num
/-- The bank of `TrimListW`. -/
theorem h20 : 20 ≤ 146 := by norm_num

/-- A register outside the bank of `GcdRowW`. -/
theorem nb132 (j : Fin 146) (hj : 132 ≤ j.val := by decide) : ∀ i, natBank h132 i ≠ j :=
  fun i => natBank_ne h132 hj i
/-- A register outside the bank of `PrimPartZW`. -/
theorem nb83 (j : Fin 146) (hj : 132 ≤ j.val := by decide) : ∀ i, natBank h83 i ≠ j :=
  fun i => natBank_ne h83 (by omega) i
/-- A register outside the bank of `TrimListW`. -/
theorem nb20 (j : Fin 146) (hj : 132 ≤ j.val := by decide) : ∀ i, natBank h20 i ≠ j :=
  fun i => natBank_ne h20 (by omega) i

/-- **The gcd of algorithm (3.1) on the word RAM** (`gcdPrim bs`): the gcd row (`GcdRowW`), its
primitive part (`PrimPartZW`), the trimmed copy (`TrimListW`). -/
def program : Code .standard 146 := ram[
  gPbs ← pbs; gBeta ← beta; gHalf ← half; gFrontier ← frontier;
  ⟪GcdRowW.program.rename (natBank h132)⟫;
  r1 ← gRes; frontier ← gFrontier; l1 ← *r1;
  ⟪PrimPartZW.call h83 r1 l1 beta half frontier pct psg r2⟫;
  l2 ← *r2;
  ⟪TrimListW.call h20 r2 l2 frontier res tl ld dg⟫ ]

/-- The instruction bound, for `t` lists of length at most `L` and the digit bound `K` of the
elimination. -/
def time (t L K : ℕ) : ℕ :=
  GcdRowW.time t L K + PrimPartZW.time (2 * (L + 1)) K + TrimListW.time (2 * (L + 1)) + 30

/-- The cells allocated. -/
def alloc (t L K : ℕ) : ℕ :=
  GcdRowW.alloc t L K + PrimPartZW.alloc (2 * (L + 1)) K + 2 * (L + 1) + 3

/-- **The gcd of algorithm (3.1) on the word RAM.** For a list of integer lists `bs`
(`IntListListAt`) at `pbs` below the frontier `F`, all of length at most `L`, satisfying the
bounds `CallBound n λ L'` of the recorded elimination of `gcdTable bs`, with the radix in `beta`
and the half width in `half`, the program leaves in `res` the address of `gcdPrim bs`
(`IntListAt`), within `time |bs| L K` instructions, `K = bareissBits n λ`; the frontier stays in
`[F, F + alloc |bs| L K]`. Memory below `F`, `pbs`, `beta` and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 146) {bs : List (List ℤ)} {F L n lam L' : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hbs : IntListListAt w x.mem (x.regs pbs) bs F) (hL : ∀ b ∈ bs, b.length ≤ L)
    (hcb : CallBound n lam L' (LLLCall.bareiss (gcdTable bs)))
    (hfit : Fits w (F + alloc bs.length L (bareissBits n lam))) :
    ∃ y, ExecWithin w program x y (time bs.length L (bareissBits n lam)) ∧
      IntListAt w y.mem (y.regs res) (gcdPrim bs) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc bs.length L (bareissBits n lam) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pbs = x.regs pbs := by
  obtain ⟨K, hK⟩ : ∃ K, bareissBits n lam = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  have hlen1 := gcdRow_length_le' hL
  have hbd1 : IntListBound (gcdRow bs) K := hK ▸ gcdRow_bound hcb
  have hbd2 : IntListBound (primPartZ (gcdRow bs)) K := primPartZ_bound hbd1
  have hlen2 : (primPartZ (gcdRow bs)).length = (gcdRow bs).length := length_primPartZ _
  have hPt := primPart_time_mono hlen1 (le_refl K)
  have hPa := primPart_alloc_mono hlen1 (le_refl K)
  have hTt := trimList_time_mono (show (primPartZ (gcdRow bs)).length ≤ 2 * (L + 1) by omega)
  have htrim := length_trim_le (primPartZ (gcdRow bs))
  unfold alloc at hfit
  unfold program
  wram_exec [hbeta, hhalf, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hgr := GcdRowW.exec_of_callBound hw (x₁.comap (natBank h132)) (bs := bs) (F := F)
    (L := L) (n := n) (lam := lam) (L' := L')
    (by show x₁.regs gBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs gHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs gFrontier = F; subst hx₁; wram_simp [hfr])
    (by show IntListListAt w x₁.mem (x₁.regs gPbs) bs F; rw [em₁]; subst hx₁; wram_simp
        exact hbs)
    hL hcb (by rw [hK]; exact hfit.of_le (by omega))
  rw [hK] at hgr
  wram_call hgr renamed (natBank_injective _) with y₂ ⟨⟨hrow₂, hF₂, hF₂', hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨R₁, hR₁⟩ : ∃ r, y₂.regs gRes = r := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs gFrontier = F' := ⟨_, rfl⟩
  replace hrow₂ : IntListAt w y₂.mem R₁ (gcdRow bs) F₂ := by
    rw [← hR₁, ← hF₂e]; exact hrow₂
  replace hF₂ : F ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ F + GcdRowW.alloc bs.length L K := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 146, 132 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂beta : y₂.regs beta = radix w := by
    rw [g₂ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₂half : y₂.regs half = w / 2 := by
    rw [g₂ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have k₂pbs : y₂.regs pbs = x.regs pbs := by
    rw [g₂ pbs (by decide)]; subst hx₁; wram_simp
  have hlenR : y₂.mem R₁ = (gcdRow bs).length := hrow₂.2.1
  have hRf : Fits w R₁ := hfit.of_le (by have := hrow₂.1; omega)
  wram_exec [hR₁, hF₂e, hlenR]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ q : Fin 146, q ≠ r1 → q ≠ frontier → q ≠ l1 → x₃.regs q = y₂.regs q := by
    intro q b₁ b₂ b₃; subst hx₃; wram_simp
  wram_call (PrimPartZW.call_exec h83 (nb83 l1) (nb83 beta) (nb83 half) (nb83 frontier)
    (nb83 pct) (nb83 psg) (nb83 r2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hw x₃ (l := gcdRow bs) (f := F₂) (K := K)
    (by rw [g₃ beta (by decide) (by decide) (by decide), k₂beta])
    (by rw [g₃ half (by decide) (by decide) (by decide), k₂half])
    (by subst hx₃; wram_simp [hF₂e])
    (by rw [em₃]; have h : x₃.regs r1 = R₁ := by subst hx₃; wram_simp [hR₁]
        rw [h]; exact hrow₂.toView)
    (by subst hx₃; wram_simp [hR₁, hlenR])
    hbd1 (hfit.of_le (by omega)))
    with y₄ ⟨-, -, hpp₄, -, -, hR₂, hF₄, hm₄, hout₄⟩
  obtain ⟨R₂, hR₂e⟩ : ∃ r, y₄.regs r2 = r := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hR₂e, hF₄e] at hpp₄
  rw [hR₂e] at hR₂
  rw [hF₄e] at hF₄
  have g₄ : ∀ q : Fin 146, 132 ≤ q.val → q ≠ pct → q ≠ psg → q ≠ r2 → q ≠ frontier →
      y₄.regs q = x₃.regs q := fun q hq b₁ b₂ b₃ b₄ => hout₄ q (nb83 q hq) b₁ b₂ b₃ b₄
  have hlenR₂ : y₄.mem R₂ = (primPartZ (gcdRow bs)).length := hpp₄.2.1
  have hR₂f : Fits w R₂ := hfit.of_le (by have := hpp₄.1; omega)
  wram_exec [hR₂e, hlenR₂]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ q : Fin 146, q ≠ l2 → x₅.regs q = y₄.regs q := by
    intro q b₁; subst hx₅; wram_simp
  wram_call (TrimListW.call_exec h20 (nb20 l2) (nb20 frontier) (nb20 res) (nb20 tl) (nb20 ld)
    (nb20 dg) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hw x₅ (l := primPartZ (gcdRow bs))
    (f := F₄) (by rw [g₅ frontier (by decide), hF₄e])
    (by rw [em₅, g₅ r2 (by decide), hR₂e]; exact hpp₄.toView)
    (by subst hx₅; wram_simp [hR₂e, hlenR₂])
    (hfit.of_le (by omega)))
    with y ⟨hyres, hylist, -, -, -, hyfr, hym, hyo⟩
  have gy : ∀ q : Fin 146, 132 ≤ q.val → q ≠ res → q ≠ tl → q ≠ ld → q ≠ dg →
      q ≠ frontier → y.regs q = x₅.regs q := fun q hq b₁ b₂ b₃ b₄ b₅ =>
    hyo q (nb20 q hq) b₁ b₂ b₃ b₄ b₅
  have hreg (q : Fin 146) (hq : 132 ≤ q.val := by decide) (b₁ : q ≠ res := by decide)
      (b₂ : q ≠ tl := by decide) (b₃ : q ≠ ld := by decide) (b₄ : q ≠ dg := by decide)
      (b₅ : q ≠ frontier := by decide) (b₆ : q ≠ l2 := by decide) (b₇ : q ≠ pct := by decide)
      (b₈ : q ≠ psg := by decide) (b₉ : q ≠ r2 := by decide) (b₁₀ : q ≠ r1 := by decide)
      (b₁₁ : q ≠ l1 := by decide) : y.regs q = y₂.regs q := by
    rw [gy q hq b₁ b₂ b₃ b₄ b₅, g₅ q b₆, g₄ q hq b₇ b₈ b₉ b₅, g₃ q b₁₀ b₅ b₁₁]
  have hF4lo : F₂ ≤ F₄ := by have := hpp₄.1; omega
  have hF4hi : F₄ ≤ F₂ + PrimPartZW.alloc (gcdRow bs).length K := hF₄
  have htl2 : (trim (primPartZ (gcdRow bs))).length ≤ 2 * (L + 1) := by omega
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · have := TrimListW.time.eq_1 (primPartZ (gcdRow bs)).length
    have := time.eq_1 bs.length L K
    omega
  · rw [hyres, hyfr]
    exact hylist
  · rw [hyfr]; omega
  · rw [hyfr]
    have := alloc.eq_1 bs.length L K
    omega
  · rw [hym a (by omega), em₅, hm₄ a (by omega), em₃, hm₂' a ha]
  · rw [hreg beta, k₂beta]
  · rw [hreg half, k₂half]
  · rw [hreg pbs, k₂pbs]

/-- `GcdPrimW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 146 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {bs : List (List ℤ)} {F L n lam L' : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hfr : x.regs (g frontier) = F) (hbs : IntListListAt w x.mem (x.regs (g pbs)) bs F)
    (hL : ∀ b ∈ bs, b.length ≤ L) (hcb : CallBound n lam L' (LLLCall.bareiss (gcdTable bs)))
    (hfit : Fits w (F + alloc bs.length L (bareissBits n lam))) :
    ∃ y, ExecWithin w (program.rename g) x y (time bs.length L (bareissBits n lam)) ∧
      IntListAt w y.mem (y.regs (g res)) (gcdPrim bs) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc bs.length L (bareissBits n lam) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pbs) = x.regs (g pbs) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hfr hbs hL hcb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- Call `GcdPrimW.program` in the bank `0, …, 145` of a file of `n ≥ 146` registers: copy the
arguments from `rbs`, `rbeta`, `rhalf`, `rfr`, run, copy the result to `rres` and the new frontier
to `rfr`. -/
def call {m : ℕ} (h : 146 ≤ m) (rbs rbeta rhalf rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bbs := g pbs; let bbeta := g beta; let bhalf := g half; let bfr := g frontier
  let bres := g res
  ram[ bbs ← rbs; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫; rres ← bres;
    rfr ← bfr ]

/-- **Calling the gcd.** `GcdPrimW.exec` through `call`, for caller registers outside the bank:
`gcdPrim bs` at the address in `rres`, the new frontier in `rfr`; every register outside the bank
other than `rres` and `rfr` is unchanged. -/
theorem call_exec {m w : ℕ} (h : 146 ≤ m) {rbs rbeta rhalf rfr rres : Fin m}
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data m) {bs : List (List ℤ)} {F L n lam L' : ℕ}
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = F)
    (hbs : IntListListAt w x.mem (x.regs rbs) bs F) (hL : ∀ b ∈ bs, b.length ≤ L)
    (hcb : CallBound n lam L' (LLLCall.bareiss (gcdTable bs)))
    (hfit : Fits w (F + alloc bs.length L (bareissBits n lam))) :
    ∃ y, ExecWithin w (call h rbs rbeta rhalf rfr rres) x y
        (time bs.length L (bareissBits n lam) + 6) ∧
      IntListAt w y.mem (y.regs rres) (gcdPrim bs) (y.regs rfr) ∧
      F ≤ y.regs rfr ∧ y.regs rfr ≤ F + alloc bs.length L (bareissBits n lam) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = F := by subst hx₁; wram_simp [hfr]
  have e₂ : x₁.regs (natBank h pbs) = x.regs rbs := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (GcdPrimW.exec hw (x₁.comap (natBank h)) (bs := bs) (F := F) (L := L) (n := n)
    (lam := lam) (L' := L') e₃ e₄ e₁
    (by show IntListListAt w x₁.mem (x₁.regs (natBank h pbs)) bs F; rw [em₁, e₂]; exact hbs)
    hL hcb hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hF₁, hF₂, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hF₁, by wram_simp; exact hF₂,
    fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end GcdPrimW

end ShortestVectorLIP.WordRAM
