import ShortestVectorLIP.WordRAM.IQS.KerListW

/-!
# [IQS18] on the word RAM: the pseudo-inverse of the Bareiss minor applied to a vector

The derived operations `pre` and `inRange` of the Bareiss finder (`ShrunkSubspace/IQS/LinAlgF.lean`) both apply the
pseudo-inverse `M♯ = minorPinv M I J` of the maximal minor `S = M[I, J]` to a vector `u`. By CV4
(`pinv_mulVec_eq`, `WordRAM/IQS/CanonLinAlg.lean`) `M♯ u = E_J (adj S (u ∘ I))`, which this module computes on the word
RAM from the final Bareiss state and `adj S`, by pointer gathers and one matrix-vector product. It proves no numbered
lemma of the paper.

## The program (`PinvW`, 124 registers)

1. setup: `n = card β` (from the header of the table of the state), the number `r` of pivots and the pivot arrays, the
   rational `0` (six cells at the frontier `f`) and the column positions of the pivot columns (`ColPosW`, at `f + 6`);
2. `GatherW`: `u ∘ I` (stride `1`);
3. `MatVec`: `v = adj S *ᵥ (u ∘ I)`;
4. `PlaceW`: `E_J v`, the vector `(M♯ u) ∘ e⁻¹` (`FVecAt (bareiss.pinv M *ᵥ u)`).

## Costs

For `n = card β` and entries of `adj S` and `u` of at most `K` bits: `time m n K = ColPosW.time n n +
GatherW.time n + MatVec.time n n K K + PlaceW.time n + 50` and `alloc m n K = n + 6 + GatherW.alloc n +
MatVec.alloc n n K K + PlaceW.alloc n`, with closed forms `time m n K ≤ 40100 (n + 1)⁴ (K + 1)³` and
`alloc m n K ≤ 1010 (n + 1)⁴ (K + 1)²`. The entries of the result have at most `bits2 n K` bits and digits
(`pinv_mulVec_sizes`).

## Main results

* `PinvW.exec`, `PinvW.exec_rename`: `FVecAt (MaxMinorFinder.bareiss.pinv M *ᵥ u)`.
* `PinvW.pinv_mulVec_comp`: `(M♯ u) ∘ e⁻¹ = placeFn (pivotCols) (adj S *ᵥ (u ∘ I))`.
* `PinvW.pinv_mulVec_sizes`: the sizes of the entries of `M♯ u`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

namespace PinvW

open KerListW (adjS bits2 bits2_facts matVec_time_mono matVec_alloc_mono)

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]

/-! ### The value -/

/-- The vector `u ∘ I` of the entries of `u` in the pivot rows. -/
def rowsU (M : Matrix α β ℚ) (u : α → ℚ) : Fin (MaxMinorFinder.bareissMinor M).size → ℚ :=
  fun l => u ((MaxMinorFinder.bareissMinor M).rows l)

/-- **`M♯ u` through the enumeration** (CV4): `(M♯ u) ∘ e⁻¹ = E_J (adj S (u ∘ I))`, with `E_J` read through the pivot
columns of the final state. -/
theorem pinv_mulVec_comp (M : Matrix α β ℚ) (u : α → ℚ) :
    (MaxMinorFinder.bareiss.pinv M *ᵥ u) ∘ FinEnum.equiv.symm =
      fun i : Fin (FinEnum.card β) => placeFn (MaxMinorFinder.bareissState M).pivotCols (adjS M *ᵥ rowsU M u) i := by
  funext i
  rw [Function.comp_apply, pinv_mulVec_eq MaxMinorFinder.bareiss M u]
  exact iqsPlace_bareiss_apply M _ i

/-- **The sizes of `M♯ u`**: if the entries of `adj S` and `u` have at most `K` bits, the entries of `M♯ u` have at most
`bits2 (card β) K` bits and digits. -/
theorem pinv_mulVec_sizes {w : ℕ} (hw : 2 ≤ w) (M : Matrix α β ℚ) (u : α → ℚ) {K : ℕ}
    (hadjb : ∀ a c, ratBits (adjS M a c) ≤ K) (hub : ∀ i, ratBits (u i) ≤ K) (j : β) :
    ratBits ((MaxMinorFinder.bareiss.pinv M *ᵥ u) j) ≤ bits2 (FinEnum.card β) K ∧
      ratDigits w ((MaxMinorFinder.bareiss.pinv M *ᵥ u) j) ≤ bits2 (FinEnum.card β) K := by
  have hinv := MaxMinorFinder.bareissState_inv M
  have hrn : (MaxMinorFinder.bareissMinor M).size ≤ FinEnum.card β :=
    (bareissInv_pivotRows_length_le hinv).trans (min_le_right _ _)
  have hK₂ := bits2_facts (K := K) hrn
  have hvsz := iqs_sizes_mulVec hw (adjS M) (rowsU M u) hadjb (fun l => hub _)
  have e := congrFun (pinv_mulVec_comp M u) (FinEnum.equiv j)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at e
  rw [e]
  exact placeFn_sizes hw _ _ hK₂.2.1 hK₂.2.1 (fun k => (hvsz k).1.trans hK₂.2.2.1)
    (fun k => (hvsz k).2.trans hK₂.2.2.2) _

/-! ### Registers and program -/

/-- `ColPosW` input `pcol` (bank register). -/
abbrev cpPcol : Fin 122 := 0
/-- `ColPosW` input `rr` (bank register). -/
abbrev cpRr : Fin 122 := 1
/-- `ColPosW` input `nn` (bank register). -/
abbrev cpNn : Fin 122 := 2
/-- `ColPosW` frontier (bank register). -/
abbrev cpFrontier : Fin 122 := 3
/-- `ColPosW` result (bank register). -/
abbrev cpRes : Fin 122 := 4
/-- `GatherW` input `src` (bank register). -/
abbrev gSrc : Fin 122 := 0
/-- `GatherW` input `pidx` (bank register). -/
abbrev gPidx : Fin 122 := 1
/-- `GatherW` input `stride` (bank register). -/
abbrev gStride : Fin 122 := 2
/-- `GatherW` input `len` (bank register). -/
abbrev gLen : Fin 122 := 3
/-- `GatherW` input `hdr` (bank register). -/
abbrev gHdr : Fin 122 := 4
/-- `GatherW` frontier (bank register). -/
abbrev gFrontier : Fin 122 := 5
/-- `GatherW` result (bank register). -/
abbrev gRes : Fin 122 := 6
/-- `MatVec` input `pm` (bank register). -/
abbrev mPm : Fin 122 := 90
/-- `MatVec` input `px` (bank register). -/
abbrev mPx : Fin 122 := 91
/-- `MatVec` radix (bank register). -/
abbrev mBeta : Fin 122 := 92
/-- `MatVec` half width (bank register). -/
abbrev mHalf : Fin 122 := 93
/-- `MatVec` frontier (bank register). -/
abbrev mFrontier : Fin 122 := 94
/-- `MatVec` result (bank register). -/
abbrev mRes : Fin 122 := 95
/-- `PlaceW` input `pcp` (bank register). -/
abbrev plPcp : Fin 122 := 0
/-- `PlaceW` input `src` (bank register). -/
abbrev plSrc : Fin 122 := 1
/-- `PlaceW` input `pz` (bank register). -/
abbrev plPz : Fin 122 := 2
/-- `PlaceW` input `nn` (bank register). -/
abbrev plNn : Fin 122 := 3
/-- `PlaceW` frontier (bank register). -/
abbrev plFrontier : Fin 122 := 4
/-- `PlaceW` result (bank register). -/
abbrev plRes : Fin 122 := 5
/-- Input: the final Bareiss state of `M` (`BareissStateAt`; preserved). -/
abbrev pst : Fin 122 := 103
/-- Input: `adj S` (`MatAt`; preserved). -/
abbrev padj : Fin 122 := 104
/-- Input: the vector `u` (`FVecAt`; preserved). -/
abbrev pw : Fin 122 := 105
/-- The radix (preserved). -/
abbrev beta : Fin 122 := 106
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 122 := 107
/-- The frontier. -/
abbrev frontier : Fin 122 := 108
/-- Output: the address of `M♯ u` (`FVecAt`). -/
abbrev res : Fin 122 := 109
/-- The number `n = card β` of columns. -/
abbrev nn : Fin 122 := 110
/-- The number `r` of pivots. -/
abbrev rr : Fin 122 := 111
/-- The address of the pivot rows. -/
abbrev prow : Fin 122 := 112
/-- The address of the pivot columns. -/
abbrev pcol : Fin 122 := 113
/-- The address of the rational `0`. -/
abbrev pz : Fin 122 := 114
/-- The address of the column positions. -/
abbrev pcp : Fin 122 := 115
/-- The vector `u ∘ I`. -/
abbrev pu : Fin 122 := 116
/-- The vector `adj S (u ∘ I)`. -/
abbrev pv : Fin 122 := 117
/-- Constant one. -/
abbrev one : Fin 122 := 118
/-- Constant two. -/
abbrev two : Fin 122 := 119
/-- Scratch. -/
abbrev t : Fin 122 := 120
/-- Scratch. -/
abbrev s : Fin 122 := 121

/-- The setup: `n` (the number of columns of the table of the state), `r`, the pivot arrays, the rational `0` (six cells
at the frontier `f`) and the column positions (`ColPosW`, at `f + 6`). -/
def setup : Code .standard 122 := ram[
  one ← #1; two ← #2;
  nn ← *pst; nn ← nn + one; nn ← *nn;
  rr ← pst + two; rr ← *rr;
  t ← #3; prow ← pst + t; prow ← *prow;
  t ← #4; pcol ← pst + t; pcol ← *pcol;
  pz ← frontier; t ← pz + two; *pz ← t; s ← #0; *t ← s; t ← t + one; *t ← s;
  t ← t + one; s ← pz + one; *s ← t; *t ← one; t ← t + one; *t ← one;
  t ← t + one; frontier ← t;
  cpPcol ← pcol; cpRr ← rr; cpNn ← nn; cpFrontier ← frontier;
  ⟪ColPosW.program.rename (natBank (by norm_num))⟫;
  pcp ← cpRes; frontier ← cpFrontier ]

/-- `u ∘ I` (`GatherW`) and `adj S (u ∘ I)` (`MatVec`). -/
def partA : Code .standard 122 := ram[
  gSrc ← pw; gPidx ← prow; gStride ← one; gLen ← rr; gHdr ← rr; gFrontier ← frontier;
  ⟪GatherW.program.rename (natBank (by norm_num))⟫;
  pu ← gRes; frontier ← gFrontier;
  mPm ← padj; mPx ← pu; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MatVec.program.rename (natBank (by norm_num))⟫;
  pv ← mRes; frontier ← mFrontier ]

/-- `E_J (adj S (u ∘ I))` (`PlaceW`). -/
def partB : Code .standard 122 := ram[
  plPcp ← pcp; plSrc ← pv; plPz ← pz; plNn ← nn; plFrontier ← frontier;
  ⟪PlaceW.program.rename (natBank (by norm_num))⟫;
  res ← plRes; frontier ← plFrontier ]

/-- **`M♯ u` on the word RAM**: the setup, `partA`, `partB`. -/
def program : Code .standard 122 := .seq setup (.seq partA partB)

/-! ### Costs -/

/-- The instruction bound, for an `m × n` matrix and inputs of at most `K` bits. -/
def time (_m n K : ℕ) : ℕ := ColPosW.time n n + GatherW.time n + MatVec.time n n K K + PlaceW.time n + 56

/-- The cells allocated at the frontier. -/
def alloc (_m n K : ℕ) : ℕ := n + 6 + GatherW.alloc n + MatVec.alloc n n K K + PlaceW.alloc n

/-- `time` is monotone. -/
theorem time_mono {m m' n n' K K' : ℕ} (_hm : m ≤ m') (hn : n ≤ n') (hK : K ≤ K') :
    time m n K ≤ time m' n' K' := by
  unfold time
  have := ColPosW.time_mono hn hn
  have := GatherW.time_mono hn
  have := matVec_time_mono hn hn hK hK
  have := PlaceW.time_mono hn
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' K K' : ℕ} (_hm : m ≤ m') (hn : n ≤ n') (hK : K ≤ K') :
    alloc m n K ≤ alloc m' n' K' := by
  unfold alloc
  have := GatherW.alloc_mono hn
  have := matVec_alloc_mono hn hn hK hK
  have := PlaceW.alloc_mono hn
  omega

/-- **Closed form of `time`.** `PinvW.time m n K ≤ 40100 (n + 1)⁴ (K + 1)³`. -/
theorem time_le (m n K : ℕ) : time m n K ≤ 40100 * (n + 1) ^ 4 * (K + 1) ^ 3 := by
  unfold time ColPosW.time GatherW.time PlaceW.time
  have h1 := MatVec.time_le n n K K
  have e1 : 40000 * (n + 1) * (n + 1) ^ 3 * (K + 1) * (K + 1) ^ 2 = 40000 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by ring
  have e3 : n + 1 ≤ (n + 1) ^ 4 * (K + 1) ^ 3 := by
    have h₁ : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h₂ : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  rw [e1] at h1
  nlinarith

/-- **Closed form of `alloc`.** `PinvW.alloc m n K ≤ 1010 (n + 1)⁴ (K + 1)²`. -/
theorem alloc_le (m n K : ℕ) : alloc m n K ≤ 1010 * (n + 1) ^ 4 * (K + 1) ^ 2 := by
  unfold alloc GatherW.alloc PlaceW.alloc
  have h1 := MatVec.alloc_le n n K K
  have e1 : 1000 * (n + 1) * (n + 1) ^ 3 * (K + 1) * (K + 1) = 1000 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by ring
  have e3 : n + 1 ≤ (n + 1) ^ 4 * (K + 1) ^ 2 := by
    have h₁ : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h₂ : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  rw [e1] at h1
  nlinarith

/-! ### The setup -/

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 122) {M : Matrix α β ℚ} {f : ℕ} (hf : x.regs frontier = f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hfit : Fits w (f + FinEnum.card β + 6)) :
    ∃ y, ExecWithin w setup x y (ColPosW.time (FinEnum.card β) (MaxMinorFinder.bareissState M).pivotRows.length + 34) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nn = FinEnum.card β ∧
      y.regs rr = (MaxMinorFinder.bareissState M).pivotRows.length ∧ y.regs prow = x.mem (x.regs pst + 3) ∧
      y.regs pz = f ∧ y.regs pcp = f + 6 ∧ y.regs frontier = f + 6 + FinEnum.card β ∧ RatAt w y.mem f 0 (f + 6) ∧
      WordsAt y.mem (f + 6) ((List.range (FinEnum.card β)).map (iqsColPos (MaxMinorFinder.bareissState M).pivotCols))
        (f + 6 + FinEnum.card β) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pst = x.regs pst ∧ y.regs padj = x.regs padj ∧ y.regs pw = x.regs pw ∧
      y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  rw [hPS] at hst ⊢
  set n := FinEnum.card β with hn
  have hinv := MaxMinorFinder.bareissState_inv M
  obtain ⟨hq6, htab, -, hk, hlen, hrows, hcols, -⟩ := hst
  have hcn : x.mem (x.mem PS + 1) = n := by rw [htab.2.2.2.1, hinv.dims.2]; rfl
  have hT1 : x.mem PS + 1 < f := by
    have := htab.2.1
    omega
  have hcollt : ∀ c ∈ (MaxMinorFinder.bareissState M).pivotCols, c < n := fun c hc => hinv.col_dim c hc
  have hnd : (MaxMinorFinder.bareissState M).pivotCols.Nodup :=
    hinv.col_strict.imp (fun h => Nat.ne_of_lt h)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have hfT : Fits w (x.mem PS + 1) := hfit.of_le (by omega)
  have hfPS2 : Fits w (PS + 2) := hfit.of_le (by omega)
  have hfPS3 : Fits w (PS + 3) := hfit.of_le (by omega)
  have hfPS4 : Fits w (PS + 4) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold setup
  wram_exec [hPS, hcn, hk, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a, a < f → x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have z₀ : x₁.mem f = f + 2 := by subst hx₁; wram_simp
  have z₁ : x₁.mem (f + 1) = f + 4 := by subst hx₁; wram_simp
  have z₂ : x₁.mem (f + 2) = 0 := by subst hx₁; wram_simp
  have z₃ : x₁.mem (f + 3) = 0 := by subst hx₁; wram_simp
  have z₄ : x₁.mem (f + 4) = 1 := by subst hx₁; wram_simp
  have z₅ : x₁.mem (f + 5) = 1 := by subst hx₁; wram_simp
  have e₁ : x₁.regs cpPcol = x.mem (PS + 4) := by subst hx₁; wram_simp
  have e₂ : x₁.regs cpRr = (MaxMinorFinder.bareissState M).pivotRows.length := by subst hx₁; wram_simp
  have e₃ : x₁.regs cpNn = n := by subst hx₁; wram_simp
  have e₄ : x₁.regs cpFrontier = f + 6 := by subst hx₁; wram_simp
  have hcols₁ : WordsAt x₁.mem (x₁.regs cpPcol) (MaxMinorFinder.bareissState M).pivotCols (f + 6) := by
    rw [e₁]
    exact (hcols.mono_mem fun a ha => em₁ a ha).mono (by omega)
  wram_call (ColPosW.exec hw (x₁.comap (natBank (k := 12) (n := 122) (by norm_num)))
    (cols := (MaxMinorFinder.bareissState M).pivotCols) (n := n) (f := f + 6) e₄ hcols₁
    (by show x₁.regs cpRr = _; rw [e₂, hlen]) e₃ hnd hcollt (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hcp₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs cpRes = f + 6 := hres₁
  have hF₁ : y₁.regs cpFrontier = f + 6 + n := hfr₁
  have g₁ : ∀ q : Fin 122, 12 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₂ : ∀ a < f + 6, y₁.mem a = x₁.mem a := fun a ha => hmem₁ a ha
  wram_exec [hr₁, hF₁]
  refine ⟨by unfold ColPosW.time; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [g₁ one (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ two (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ nn (by decide)]; subst hx₁; wram_simp [hcn]
  · wram_simp; rw [g₁ rr (by decide)]; subst hx₁; wram_simp [hk]
  · wram_simp; rw [g₁ prow (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ pz (by decide)]; subst hx₁; wram_simp [hf]
  · wram_simp
  · wram_simp
  · wram_simp
    have hz₁ : RatAt w x₁.mem f 0 (f + 6) := RatVec.ratAt_zero hw z₀ z₁ z₂ z₃ z₄ z₅ le_rfl
    exact hz₁.mono_mem fun a ha => hm₂ a ha
  · wram_simp
    rw [hfr₁] at hcp₁
    exact hcp₁
  · intro a ha
    wram_simp
    rw [hm₂ a (by omega), em₁ a ha]
  · wram_simp; rw [g₁ pst (by decide)]; subst hx₁; wram_simp [hPS]
  · wram_simp; rw [g₁ padj (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ pw (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ beta (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ half (by decide)]; subst hx₁; wram_simp

/-! ### `u ∘ I` and `adj S (u ∘ I)` -/

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
set_option maxHeartbeats 1000000 in
/-- **`u ∘ I` and `adj S (u ∘ I)`.** -/
theorem partA_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 122) {M : Matrix α β ℚ} {u : α → ℚ} {K PW PR PA F : ℕ}
    (r_pw : y.regs pw = PW) (r_prow : y.regs prow = PR) (r_one : y.regs one = 1)
    (r_rr : y.regs rr = (MaxMinorFinder.bareissState M).pivotRows.length) (r_pa : y.regs padj = PA)
    (r_beta : y.regs beta = radix w) (r_half : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hu : FVecAt w y.mem PW u F) (hrw : WordsAt y.mem PR (MaxMinorFinder.bareissState M).pivotRows F)
    (hadj : MatAt w y.mem PA (adjS M) F) (hadjb : ∀ a c, ratBits (adjS M a c) ≤ K) (hub : ∀ i, ratBits (u i) ≤ K)
    (hfit : Fits w (F + GatherW.alloc (FinEnum.card β) + MatVec.alloc (FinEnum.card β) (FinEnum.card β) K K)) :
    ∃ z, ExecWithin w partA y z
        (GatherW.time (FinEnum.card β) + MatVec.time (FinEnum.card β) (FinEnum.card β) K K + 15) ∧
      (∀ q : Fin 122, 103 ≤ q.val → q ≠ pu → q ≠ pv → q ≠ frontier → z.regs q = y.regs q) ∧
      z.regs pv = F + ((MaxMinorFinder.bareissMinor M).size + 1) ∧
      F + ((MaxMinorFinder.bareissMinor M).size + 1) < z.regs frontier ∧
      z.regs frontier ≤ F + ((MaxMinorFinder.bareissMinor M).size + 1) +
        MatVec.alloc (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      VecAt w z.mem (F + ((MaxMinorFinder.bareissMinor M).size + 1)) (adjS M *ᵥ rowsU M u) (z.regs frontier) := by
  set r := (MaxMinorFinder.bareissState M).pivotRows.length with hr
  have hinv := MaxMinorFinder.bareissState_inv M
  have hrn : r ≤ FinEnum.card β := (bareissInv_pivotRows_length_le hinv).trans (min_le_right _ _)
  have hsz : (MaxMinorFinder.bareissMinor M).size = r := rfl
  have hMVa : MatVec.alloc (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K ≤
      MatVec.alloc (FinEnum.card β) (FinEnum.card β) K K := matVec_alloc_mono hrn hrn le_rfl le_rfl
  have hMVt : MatVec.time (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K ≤
      MatVec.time (FinEnum.card β) (FinEnum.card β) K K := matVec_time_mono hrn hrn le_rfl le_rfl
  have hGa : GatherW.alloc r ≤ GatherW.alloc (FinEnum.card β) := GatherW.alloc_mono hrn
  have hGt : GatherW.time r ≤ GatherW.time (FinEnum.card β) := GatherW.time_mono hrn
  have hGa' : GatherW.alloc r = r + 1 := rfl
  have hPW : PW + FinEnum.card α < F := hu.1
  have hrowlt : ∀ l < r, (MaxMinorFinder.bareissState M).pivotRows.getD l 0 < FinEnum.card α := fun l hl => by
    rw [List.getD_eq_getElem _ _ hl]
    exact hinv.row_lt _ (List.getElem_mem _)
  have haddr : ∀ l < r, PW + (MaxMinorFinder.bareissState M).pivotRows.getD l 0 * 1 + 1 < F := fun l hl => by
    have := hrowlt l hl; omega
  unfold partA
  wram_exec [r_pw, r_prow, r_one, r_rr, hF]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y.mem := by subst hx₂; rfl
  wram_call (GatherW.exec hw (x₂.comap (natBank (k := 12) (n := 122) (by norm_num)))
    (idx := (MaxMinorFinder.bareissState M).pivotRows) (S := PW) (St := 1) (n := r) (H := r) (f := F)
    (by show x₂.regs gFrontier = F; subst hx₂; wram_simp [hF])
    (by show x₂.regs gSrc = PW; subst hx₂; wram_simp [r_pw])
    (by show x₂.regs gStride = 1; subst hx₂; wram_simp [r_one])
    (by show x₂.regs gLen = r; subst hx₂; wram_simp [r_rr])
    (by show x₂.regs gHdr = r; subst hx₂; wram_simp [r_rr])
    (by show WordsAt x₂.mem (x₂.regs gPidx) _ F; rw [em₂]; subst hx₂; wram_simp [r_prow]; exact hrw)
    le_rfl haddr (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hhdr₂, hcells₂, hfr₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs gRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs gFrontier = F' := ⟨_, rfl⟩
  have hF₂e : F₂ = F + (r + 1) := by rw [← hF₂]; exact hfr₂
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have k₂ : ∀ q : Fin 122, 103 ≤ q.val → q ≠ pu → q ≠ frontier → y₂.regs q = y.regs q := fun q hq n₇ n₈ => by
    rw [hout₂ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ gSrc := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ gPidx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ gStride := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ gLen := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ gHdr := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ gFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  -- `u ∘ I` as a vector
  have hrowsU : VecAt w y₂.mem F (rowsU M u) F₂ := by
    refine ⟨by omega, hhdr₂, fun l => ?_⟩
    have hl := l.2
    have hrl' : (FinEnum.equiv ((MaxMinorFinder.bareissMinor M).rows l) : ℕ) =
        (MaxMinorFinder.bareissState M).pivotRows.getD l 0 := by
      rw [MaxMinorFinder.val_equiv_bareissMinor_rows, List.getD_eq_getElem]
    have hrl : (MaxMinorFinder.bareissMinor M).rows l =
        FinEnum.equiv.symm ⟨(MaxMinorFinder.bareissState M).pivotRows.getD l 0, hrowlt l hl⟩ := by
      rw [Equiv.eq_symm_apply]
      exact Fin.ext hrl'
    have he := hu.2.2 ⟨(MaxMinorFinder.bareissState M).pivotRows.getD l 0, hrowlt l hl⟩
    have ha := haddr l hl
    rw [hcells₂ l hl, em₂, show PW + (MaxMinorFinder.bareissState M).pivotRows.getD l 0 * 1 + 1 =
      PW + 1 + (MaxMinorFinder.bareissState M).pivotRows.getD l 0 by ring]
    show RatAt w y₂.mem _ (u ((MaxMinorFinder.bareissMinor M).rows l)) _
    rw [hrl]
    exact (he.mono_mem hm₂).mono (by omega)
  have s₂padj : y₂.regs padj = PA := by rw [k₂ padj (by decide) (by decide) (by decide), r_pa]
  have s₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide) (by decide) (by decide), r_beta]
  have s₂half : y₂.regs half = w / 2 := by rw [k₂ half (by decide) (by decide) (by decide), r_half]
  have hadj₂ : MatAt w y₂.mem PA (adjS M) F₂ := RatVec.matAt_mono (hadj.mono_mem hm₂) (by omega)
  -- `adj S (u ∘ I)`
  wram_exec [hr₂, hF₂, s₂padj, s₂beta, s₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (MatVec.exec hw (x₃.comap (natBank (k := 103) (n := 122) (by norm_num)))
    (M := adjS M) (v := rowsU M u) (f := F₂) (β := K) (ℓ := K)
    (by show x₃.regs mBeta = radix w; subst hx₃; wram_simp [s₂beta])
    (by show x₃.regs mHalf = w / 2; subst hx₃; wram_simp [s₂half])
    (by show x₃.regs mFrontier = F₂; subst hx₃; wram_simp [hF₂])
    (by show MatAt w x₃.mem (x₃.regs mPm) _ F₂; rw [em₃]; subst hx₃; wram_simp [s₂padj]; exact hadj₂)
    (by show VecAt w x₃.mem (x₃.regs mPx) _ F₂; rw [em₃]; subst hx₃; wram_simp [hr₂]; exact hrowsU)
    hadjb (fun i j => (iqs_ratDigits_le_ratBits hw _).trans (hadjb i j))
    (fun j => hub _) (fun j => (iqs_ratDigits_le_ratBits hw _).trans (hub _))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hvec₃, -, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  have hr₃ : y₃.regs mRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs mFrontier = F' := ⟨_, rfl⟩
  have hvec₃' : VecAt w y₃.mem F₂ (adjS M *ᵥ rowsU M u) F₃ := hF₃ ▸ hvec₃
  have hhi₃' : F₃ ≤ F₂ + MatVec.alloc (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K :=
    hF₃ ▸ hhi₃
  have hlo₃ : F₂ < F₃ := by have := hvec₃'.1; omega
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have k₃ : ∀ q : Fin 122, 103 ≤ q.val → q ≠ pu → q ≠ frontier → y₃.regs q = y.regs q := fun q hq n₆ n₇ => by
    rw [hout₃ q (natBank_ne _ hq)]
    have n₁ : q ≠ mPm := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
    exact k₂ q hq n₆ n₇
  have hm₃y : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by rw [hm₃ a (by omega), hm₂ a ha]
  wram_exec [hr₃, hF₃]
  refine ⟨fun q hq n₁ n₂ n₃ => ?_, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hm₃y a ha, ?_⟩
  · wram_simp
    exact k₃ q hq n₁ n₃
  · wram_simp
    rw [hF₂e] at hvec₃'
    exact hvec₃'

/-! ### `E_J v` -/

/-- **`E_J v`.** -/
theorem partB_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 122) {r n : ℕ} {cols : List ℕ} {v : Fin r → ℚ} {CP V Z F : ℕ}
    (r_pcp : y.regs pcp = CP) (r_pv : y.regs pv = V) (r_pz : y.regs pz = Z) (r_nn : y.regs nn = n)
    (hF : y.regs frontier = F) (hcp : WordsAt y.mem CP ((List.range n).map (iqsColPos cols)) F)
    (hv : VecAt w y.mem V v F) (hr : cols.length = r) (hz : RatAt w y.mem Z 0 F)
    (hfit : Fits w (F + PlaceW.alloc n)) :
    ∃ z, ExecWithin w partB y z (PlaceW.time n + 7) ∧
      (∀ q : Fin 122, 103 ≤ q.val → q ≠ res → q ≠ frontier → z.regs q = y.regs q) ∧
      z.regs res = F ∧ z.regs frontier = F + PlaceW.alloc n ∧ (∀ a < F, z.mem a = y.mem a) ∧
      VecAt w z.mem F (fun i : Fin n => placeFn cols v i) (z.regs frontier) := by
  unfold partB
  wram_exec [r_pcp, r_pv, r_pz, r_nn, hF]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y.mem := by subst hx₄; rfl
  wram_call (PlaceW.exec hw (x₄.comap (natBank (k := 12) (n := 122) (by norm_num)))
    (cols := cols) (r := r) (n := n) (f := F) (v := v)
    (by show x₄.regs plFrontier = F; subst hx₄; wram_simp [hF])
    (by show x₄.regs plNn = n; subst hx₄; wram_simp [r_nn])
    (by show WordsAt x₄.mem (x₄.regs plPcp) _ F; rw [em₄]; subst hx₄; wram_simp [r_pcp]; exact hcp)
    (by show VecAt w x₄.mem (x₄.regs plSrc) _ F; rw [em₄]; subst hx₄; wram_simp [r_pv]; exact hv)
    hr
    (by show RatAt w x₄.mem (x₄.regs plPz) 0 F; rw [em₄]; subst hx₄; wram_simp [r_pz]; exact hz)
    hfit)
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hvec₄, hfr₄, hmem₄, -, -, -, -⟩, hout₄⟩
  have hr₄ : y₄.regs plRes = F := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs plFrontier = F' := ⟨_, rfl⟩
  have hF₄e : F₄ = F + PlaceW.alloc n := by rw [← hF₄]; exact hfr₄
  have hvec₄' : VecAt w y₄.mem F (fun i : Fin n => placeFn cols v i) F₄ := hF₄ ▸ hvec₄
  have k₄ : ∀ q : Fin 122, 103 ≤ q.val → y₄.regs q = y.regs q := fun q hq => by
    rw [hout₄ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ plPcp := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ plSrc := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ plPz := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ plNn := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ plFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₄; wram_simp
  wram_exec [hr₄, hF₄]
  refine ⟨fun q hq n₁ n₂ => ?_, by wram_simp, by wram_simp [hF₄e], fun a ha => ?_, by wram_simp; exact hvec₄'⟩
  · wram_simp
    exact k₄ q hq
  · wram_simp
    rw [hmem₄ a ha, em₄]

/-! ### The program -/

/-- **`M♯ u` on the word RAM.** For `w ≥ 2`, the final state of the Bareiss finder on `M : Matrix α β ℚ` at `pst`
(`BareissStateAt`), the adjugate `adj S` of its maximal minor at `padj` (`MatAt`) and a vector `u : α → ℚ` at `pw`
(`FVecAt`), all below the frontier `f`, every entry of `adj S` and `u` of at most `K` bits, the radix in `beta`, `w / 2`
in `half`, and the largest address `f + alloc m n K` fitting a word (`m = card α`, `n = card β`), the program writes
`MaxMinorFinder.bareiss.pinv M *ᵥ u` (`FVecAt`) and leaves its address in `res`, within `time m n K` instructions; all new
cells lie in `[f, f + alloc m n K)`. Memory below `f`, the radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 122) {M : Matrix α β ℚ} {u : α → ℚ} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hadj : MatAt w x.mem (x.regs padj)
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hu : FVecAt w x.mem (x.regs pw) u f)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hub : ∀ i, ratBits (u i) ≤ K) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) K)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) K) ∧
      FVecAt w y.mem (y.regs res) (MaxMinorFinder.bareiss.pinv M *ᵥ u) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pst = x.regs pst ∧ y.regs padj = x.regs padj ∧ y.regs pw = x.regs pw := by
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs padj = p := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, x.regs pw = p := ⟨_, rfl⟩
  rw [hPS] at hst ⊢
  rw [hPA] at hadj ⊢
  rw [hPW] at hu ⊢
  have hinv := MaxMinorFinder.bareissState_inv M
  have hrn : (MaxMinorFinder.bareissState M).pivotRows.length ≤ FinEnum.card β :=
    (bareissInv_pivotRows_length_le hinv).trans (min_le_right _ _)
  have hlen : (MaxMinorFinder.bareissState M).pivotCols.length = (MaxMinorFinder.bareissMinor M).size :=
    hinv.len_eq.symm
  have hal : alloc (FinEnum.card α) (FinEnum.card β) K = FinEnum.card β + 6 + GatherW.alloc (FinEnum.card β) +
      MatVec.alloc (FinEnum.card β) (FinEnum.card β) K K + PlaceW.alloc (FinEnum.card β) := rfl
  have hMVa : MatVec.alloc (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K ≤
      MatVec.alloc (FinEnum.card β) (FinEnum.card β) K K := matVec_alloc_mono hrn hrn le_rfl le_rfl
  have hGa : GatherW.alloc (MaxMinorFinder.bareissMinor M).size ≤ GatherW.alloc (FinEnum.card β) :=
    GatherW.alloc_mono hrn
  have hGa' : GatherW.alloc (MaxMinorFinder.bareissMinor M).size = (MaxMinorFinder.bareissMinor M).size + 1 := rfl
  have hPa : PlaceW.alloc (FinEnum.card β) = FinEnum.card β + 1 := rfl
  rw [hal] at hfit ⊢
  obtain ⟨y₁, h₁, s_one, s_two, s_nn, s_rr, s_prow, s_pz, s_pcp, s_fr, s_z, s_cp, s_mem, s_pst, s_pa, s_pw, s_beta,
    s_half⟩ := setup_exec hw x (M := M) hf (by rw [hPS]; exact hst) (hfit.of_le (by omega))
  obtain ⟨-, -, -, -, -, hrows, -, -⟩ := hst
  rw [hPS] at s_prow
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := s_mem
  obtain ⟨y₂, h₂, k₂, p₂pv, hlo₂, hhi₂, hm₂, hvec₂⟩ := partA_exec hw y₁ (M := M) (u := u) (K := K)
    (by rw [s_pw, hPW]) s_prow s_one s_rr (by rw [s_pa, hPA]) (by rw [s_beta, hbeta]) (by rw [s_half, hhalf]) s_fr
    ((hu.mono_mem hm₁).mono (by omega)) ((hrows.mono_mem hm₁).mono (by omega))
    (RatVec.matAt_mono (hadj.mono_mem hm₁) (by omega)) hadjb hub (hfit.of_le (by omega))
  have t₂pcp : y₂.regs pcp = f + 6 := by rw [k₂ pcp (by decide) (by decide) (by decide) (by decide), s_pcp]
  have t₂pz : y₂.regs pz = f := by rw [k₂ pz (by decide) (by decide) (by decide) (by decide), s_pz]
  have t₂nn : y₂.regs nn = FinEnum.card β := by rw [k₂ nn (by decide) (by decide) (by decide) (by decide), s_nn]
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂] at hlo₂ hhi₂ hvec₂
  obtain ⟨y₃, h₃, k₃, t₃res, t₃fr, hm₃, hvec₃⟩ := partB_exec hw y₂ (cols := (MaxMinorFinder.bareissState M).pivotCols)
    (v := adjS M *ᵥ rowsU M u) t₂pcp p₂pv t₂pz t₂nn hF₂
    ((s_cp.mono_mem fun a ha => hm₂ a (by omega)).mono (by omega)) hvec₂ hlen
    ((s_z.mono_mem fun a ha => hm₂ a (by omega)).mono (by omega)) (hfit.of_le (by omega))
  refine ⟨y₃, ExecWithin.mono (ExecWithin.seq h₁ (ExecWithin.seq h₂ h₃)) ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · have := ColPosW.time_mono (n := FinEnum.card β) le_rfl hrn
    unfold time
    omega
  · rw [t₃res]
    show VecAt w y₃.mem F₂ ((MaxMinorFinder.bareiss.pinv M *ᵥ u) ∘ FinEnum.equiv.symm) _
    rw [pinv_mulVec_comp]
    exact hvec₃
  · rw [t₃fr]; omega
  · rw [t₃fr]; omega
  · rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  · rw [k₃ beta (by decide) (by decide) (by decide), k₂ beta (by decide) (by decide) (by decide) (by decide), s_beta,
      hbeta]
  · rw [k₃ half (by decide) (by decide) (by decide), k₂ half (by decide) (by decide) (by decide) (by decide), s_half,
      hhalf]
  · rw [k₃ pst (by decide) (by decide) (by decide), k₂ pst (by decide) (by decide) (by decide) (by decide), s_pst,
      hPS]
  · rw [k₃ padj (by decide) (by decide) (by decide), k₂ padj (by decide) (by decide) (by decide) (by decide), s_pa,
      hPA]
  · rw [k₃ pw (by decide) (by decide) (by decide), k₂ pw (by decide) (by decide) (by decide) (by decide), s_pw, hPW]

/-- **`M♯ u` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 122 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : Matrix α β ℚ} {u : α → ℚ} {K f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hst : BareissStateAt w x.mem (x.regs (g pst)) (MaxMinorFinder.bareissState M) f)
    (hadj : MatAt w x.mem (x.regs (g padj))
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hu : FVecAt w x.mem (x.regs (g pw)) u f)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hub : ∀ i, ratBits (u i) ≤ K) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) K) ∧
      FVecAt w y.mem (y.regs (g res)) (MaxMinorFinder.bareiss.pinv M *ᵥ u) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pst) = x.regs (g pst) ∧ y.regs (g padj) = x.regs (g padj) ∧ y.regs (g pw) = x.regs (g pw) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hst hadj hu hadjb hub hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end PinvW

end ShortestVectorLIP.WordRAM.IqsW
