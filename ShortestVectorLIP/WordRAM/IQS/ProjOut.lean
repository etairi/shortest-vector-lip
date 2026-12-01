import ShortestVectorLIP.WordRAM.IQS.ProjOutCost
import ShortestVectorLIP.WordRAM.IQS.BasisListW
import ShortestVectorLIP.WordRAM.IQS.DataConst
import ShortestVectorLIP.WordRAM.IQS.CanonProj

/-!
# [IQS18] on the word RAM, XIV: the output projector

The output of the [IQS18]-based shrunk-subspace oracle on a certificate (`Algorithm.iqsProjOfCert`) is the projector
`iqsProjMatrix (iqsBasisMatrix bareiss L)` onto the span of a list `L` of vectors, through the basis list
`bareiss.basisList L` (the columns of `iqsBasisMatrix bareiss L`, `CanonProj.get_basisList`). Row `j` of the projector
is the Level-F projection `projF 1 (bareiss.basisList L) eⱼ` of the unit vector `eⱼ` (`projF_one_basisList_single_row`,
plan CV5). This module computes the projector on the word RAM with `BasisListW` and `n` runs of `ProjW`
(`WordRAM/LinAlg/Proj.lean`). It proves no numbered lemma of the paper.

## The program

`ProjOutW.program` (176 registers; `ProjW` in the bank `0, …, 142`, `BasisListW` in `0, …, 137`, `ConstMatW` in
`0, …, 23`, cslib-frontier's `ArrayCopy` in `0, …, 6`; the roles `pl, beta, half, frontier, res` in `160, …, 164`),
for a list `L` of vectors of length `n` (read from the header of the list) at the frontier `f`:

* `head`: the basis list `V = bareiss.basisList L` (`BasisListW`);
* `setup`: the rationals `0` at `Z` and `1` at `Z + 6` and the identity `1 : Matrix (Fin n) (Fin n) ℚ` at `Z + 11`
  (`ConstMatW.consts`, `ConstMatW.core`); the vector `U` of length `n` whose `n` pointer cells point to `0` (a counted
  loop `zbody`); the header `n, n` of the result table at `T = U + n + 1`, whose `n²` pointer cells follow;
* the rows: for `j < n` (`body`), the pointer cell `U + 1 + j` is set to `1` (so `U` holds `eⱼ`), `ProjW` writes
  `projF 1 V eⱼ` at the frontier, its `n` pointers are copied into row `j` of the table (`ArrayCopy`), and the cell
  `U + 1 + j` is set back to `0`;
* the result is the table at `T`.

The rationals of row `j` lie above the table, at or above the frontier `F₀` after `setup` (`RatAbove`), so the
later writes into the table and into `U` keep them.

## Costs

With `projT n β = 6 · 10¹¹ (n + 1)¹⁶ (β + 1)³` and `projA n β = 61 · 10⁶ (n + 1)¹² (β + 1)²` bounding one run of
`ProjW` (`ProjOutCost.lean`, for at most `n` basis vectors):

* `time n l β = BasisListW.time n l β + 9 n² + 5 n + n (projT n β + 7 n + 32) + 90`;
* `alloc n l β = BasisListW.alloc n l β + 2 n² + n + 16 + n projA n β`;
* `time_le`: `time n l β ≤ 600000100000 (n + 1)¹⁷ (l + 1)⁶ (β + 1)³`;
* `alloc_le`: `alloc n l β ≤ 61002000 (n + 1)¹³ (l + 1)⁶ (β + 1)²`.

## Main results

* `ProjOutW.exec`, `ProjOutW.exec_rename` (`ProjOut2.lean`): the projector
  `iqsProjMatrix (iqsBasisMatrix MaxMinorFinder.bareiss L)` (`MatAt`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace ProjOutW

/-! ### Registers -/

/-- `ConstMatW`: rows. -/
abbrev cPk : Fin 176 := 0
/-- `ConstMatW`: columns. -/
abbrev cPl : Fin 176 := 1
/-- `ConstMatW`: the frontier. -/
abbrev cFrontier : Fin 176 := 2
/-- `ConstMatW`: the result. -/
abbrev cRes : Fin 176 := 3
/-- `ConstMatW`: `1`. -/
abbrev cOne : Fin 176 := 4
/-- `ConstMatW`: `2`. -/
abbrev cTwo : Fin 176 := 5
/-- `ConstMatW`: the rational `0`. -/
abbrev cZp : Fin 176 := 7
/-- `ConstMatW`: the rational on the diagonal. -/
abbrev cDp : Fin 176 := 8
/-- `ArrayCopy`: the source. -/
abbrev aSrc : Fin 176 := 0
/-- `ArrayCopy`: the destination. -/
abbrev aDst : Fin 176 := 1
/-- `ArrayCopy`: the length. -/
abbrev aLen : Fin 176 := 2
/-- `BasisListW`: the list. -/
abbrev bPl : Fin 176 := 120
/-- `BasisListW`: the radix. -/
abbrev bBeta : Fin 176 := 121
/-- `BasisListW`: `w / 2`. -/
abbrev bHalf : Fin 176 := 122
/-- `BasisListW`: the frontier. -/
abbrev bFrontier : Fin 176 := 123
/-- `BasisListW`: the result. -/
abbrev bRes : Fin 176 := 124
/-- `ProjW`: the Gram matrix. -/
abbrev pPg : Fin 176 := 127
/-- `ProjW`: the list of vectors. -/
abbrev pPv : Fin 176 := 128
/-- `ProjW`: the projected vector. -/
abbrev pPx : Fin 176 := 129
/-- `ProjW`: the radix. -/
abbrev pBeta : Fin 176 := 130
/-- `ProjW`: `w / 2`. -/
abbrev pHalf : Fin 176 := 131
/-- `ProjW`: the frontier. -/
abbrev pFrontier : Fin 176 := 132
/-- `ProjW`: the result. -/
abbrev pRes : Fin 176 := 133
/-- Input: the list `L` (preserved). -/
abbrev pl : Fin 176 := 160
/-- The radix (preserved). -/
abbrev beta : Fin 176 := 161
/-- `w / 2` (preserved). -/
abbrev half : Fin 176 := 162
/-- The frontier. -/
abbrev frontier : Fin 176 := 163
/-- Output: the projector. -/
abbrev res : Fin 176 := 164
/-- The constant `1`. -/
abbrev one : Fin 176 := 165
/-- The dimension `n`. -/
abbrev nn : Fin 176 := 166
/-- The basis list. -/
abbrev pV : Fin 176 := 167
/-- The identity matrix. -/
abbrev pG : Fin 176 := 168
/-- The unit vector `U`. -/
abbrev pU : Fin 176 := 169
/-- The rational `0`. -/
abbrev pz : Fin 176 := 170
/-- The rational `1`. -/
abbrev po : Fin 176 := 171
/-- The result table. -/
abbrev tab : Fin 176 := 172
/-- The current row of the table (and the pointer cells of `U` in `setup`). -/
abbrev rowp : Fin 176 := 173
/-- The counter. -/
abbrev jj : Fin 176 := 174
/-- Scratch. -/
abbrev t : Fin 176 := 175

/-! ### The program -/

/-- The length `n` of the vectors and the basis list (`BasisListW`). -/
def head : Code .standard 176 := ram[
  one ← #1; t ← pl + one; nn ← *t;
  bPl ← pl; bBeta ← beta; bHalf ← half; bFrontier ← frontier;
  ⟪BasisListW.program.rename (natBank (by norm_num))⟫;
  pV ← bRes; frontier ← bFrontier ]

/-- One pointer cell of `U`: cell `rowp + jj` points to the rational `0`. -/
def zbody : Code .standard 176 := ram[ t ← rowp + jj; *t ← pz; jj ← jj + one ]

/-- The rationals `0` and `1`, the identity, the vector `U` (all pointers at `0`) and the header of the table. -/
def setup : Code .standard 176 := ram[
  cFrontier ← frontier;
  ⟪ConstMatW.consts.rename (natBank (by norm_num))⟫;
  pz ← cZp; po ← cDp; cPk ← nn; cPl ← nn;
  ⟪ConstMatW.core.rename (natBank (by norm_num))⟫;
  pG ← cRes; pU ← cFrontier; *pU ← nn; rowp ← pU + one; jj ← #0;
  while jj < nn do [ ⟪zbody⟫ ];
  t ← rowp + nn; tab ← t; *tab ← nn; t ← tab + one; *t ← nn; rowp ← t + one; t ← nn * nn; frontier ← rowp + t;
  jj ← #0 ]

/-- Row `jj`: `U` holds `e_jj`, its projection (`ProjW`), the copy of its pointers into the row, and `U` reset. -/
def body : Code .standard 176 := ram[
  t ← pU + one; t ← t + jj; *t ← po;
  pPg ← pG; pPv ← pV; pPx ← pU; pBeta ← beta; pHalf ← half; pFrontier ← frontier;
  ⟪ProjW.program.rename (natBank (by norm_num))⟫;
  frontier ← pFrontier; aSrc ← pRes + one; aDst ← rowp; aLen ← nn;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  *t ← pz; rowp ← rowp + nn; jj ← jj + one ]

/-- **The output projector**: the basis list, the constants, the rows, and the table. -/
def program : Code .standard 176 := ram[ ⟪head⟫; ⟪setup⟫; while jj < nn do [ ⟪body⟫ ]; res ← tab ]

/-! ### Costs -/

/-- The instruction bound, for vectors of length `n`, a list of length `l` and entries of at most `β` bits. -/
def time (n l β : ℕ) : ℕ := BasisListW.time n l β + 9 * (n * n) + 5 * n + n * (projT n β + 7 * n + 32) + 90

/-- The cells allocated at the frontier. -/
def alloc (n l β : ℕ) : ℕ := BasisListW.alloc n l β + 2 * (n * n) + n + 16 + n * projA n β

/-- `time` is monotone. -/
theorem time_mono {n n' l l' β β' : ℕ} (hn : n ≤ n') (hl : l ≤ l') (hβ : β ≤ β') : time n l β ≤ time n' l' β' := by
  unfold time
  have h₁ := BasisListW.time_mono hn hl hβ
  have h₂ := projT_mono hn hβ
  have h₃ : n * (projT n β + 7 * n + 32) ≤ n' * (projT n' β' + 7 * n' + 32) := Nat.mul_le_mul hn (by omega)
  have h₄ : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {n n' l l' β β' : ℕ} (hn : n ≤ n') (hl : l ≤ l') (hβ : β ≤ β') :
    alloc n l β ≤ alloc n' l' β' := by
  unfold alloc
  have h₁ := BasisListW.alloc_mono hn hl hβ
  have h₂ : n * projA n β ≤ n' * projA n' β' := Nat.mul_le_mul hn (projA_mono hn hβ)
  have h₄ : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  omega

/-- **Closed form of `time`**: `time n l β ≤ 600000100000 (n + 1)¹⁷ (l + 1)⁶ (β + 1)³`. -/
theorem time_le (n l β : ℕ) : time n l β ≤ 600000100000 * (n + 1) ^ 17 * (l + 1) ^ 6 * (β + 1) ^ 3 := by
  unfold time projT
  have h₁ := BasisListW.time_le n l β
  obtain ⟨Q, hQ⟩ : ∃ Q, (n + 1) ^ 17 * (l + 1) ^ 6 * (β + 1) ^ 3 = Q := ⟨_, rfl⟩
  have hQ1 : (n + 1) * (l + 1) ^ 6 * (β + 1) ^ 2 ≤ Q := by
    rw [← hQ]
    have a₁ : n + 1 ≤ (n + 1) ^ 17 := Nat.le_self_pow (by norm_num) _
    have a₂ : (β + 1) ^ 2 ≤ (β + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos β) (by norm_num)
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ a₁) a₂
  have hP : n * (600000000000 * ((n + 1) ^ 16 * (β + 1) ^ 3)) ≤ 600000000000 * Q := by
    rw [← hQ]
    have a₁ : 1 ≤ (l + 1) ^ 6 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n * (600000000000 * ((n + 1) ^ 16 * (β + 1) ^ 3))
        ≤ (n + 1) * (600000000000 * ((n + 1) ^ 16 * (β + 1) ^ 3)) := Nat.mul_le_mul_right _ (by omega)
      _ = 600000000000 * ((n + 1) ^ 17 * 1 * (β + 1) ^ 3) := by ring
      _ ≤ 600000000000 * ((n + 1) ^ 17 * (l + 1) ^ 6 * (β + 1) ^ 3) := by gcongr
  have hn2 : (n + 1) * (n + 1) ≤ Q := by
    rw [← hQ]
    calc (n + 1) * (n + 1) = (n + 1) ^ 2 * 1 * 1 := by ring
      _ ≤ (n + 1) ^ 17 * (l + 1) ^ 6 * (β + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.one_le_iff_ne_zero.2 (by positivity))) (Nat.one_le_iff_ne_zero.2 (by positivity))
  have e₁ : 36060 * (n + 1) * (l + 1) ^ 6 * (β + 1) ^ 2 = 36060 * ((n + 1) * (l + 1) ^ 6 * (β + 1) ^ 2) := by ring
  have e₂ : n * (600000000000 * ((n + 1) ^ 16 * (β + 1) ^ 3) + 7 * n + 32) =
      n * (600000000000 * ((n + 1) ^ 16 * (β + 1) ^ 3)) + 7 * (n * n) + 32 * n := by ring
  have e₃ : 600000100000 * (n + 1) ^ 17 * (l + 1) ^ 6 * (β + 1) ^ 3 = 600000100000 * Q := by rw [← hQ]; ring
  have hnn : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hn1 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [e₁] at h₁
  rw [e₂, e₃]
  omega

/-- **Closed form of `alloc`**: `alloc n l β ≤ 61002000 (n + 1)¹³ (l + 1)⁶ (β + 1)²`. -/
theorem alloc_le (n l β : ℕ) : alloc n l β ≤ 61002000 * (n + 1) ^ 13 * (l + 1) ^ 6 * (β + 1) ^ 2 := by
  unfold alloc projA
  have h₁ := BasisListW.alloc_le n l β
  obtain ⟨Q, hQ⟩ : ∃ Q, (n + 1) ^ 13 * (l + 1) ^ 6 * (β + 1) ^ 2 = Q := ⟨_, rfl⟩
  have hQ1 : (n + 1) * (l + 1) ^ 6 * (β + 1) ^ 2 ≤ Q := by
    rw [← hQ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
  have hP : n * (61000000 * ((n + 1) ^ 12 * (β + 1) ^ 2)) ≤ 61000000 * Q := by
    rw [← hQ]
    have a₁ : 1 ≤ (l + 1) ^ 6 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n * (61000000 * ((n + 1) ^ 12 * (β + 1) ^ 2))
        ≤ (n + 1) * (61000000 * ((n + 1) ^ 12 * (β + 1) ^ 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = 61000000 * ((n + 1) ^ 13 * 1 * (β + 1) ^ 2) := by ring
      _ ≤ 61000000 * ((n + 1) ^ 13 * (l + 1) ^ 6 * (β + 1) ^ 2) := by gcongr
  have hn2 : (n + 1) * (n + 1) ≤ Q := by
    rw [← hQ]
    calc (n + 1) * (n + 1) = (n + 1) ^ 2 * 1 * 1 := by ring
      _ ≤ (n + 1) ^ 13 * (l + 1) ^ 6 * (β + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.one_le_iff_ne_zero.2 (by positivity))) (Nat.one_le_iff_ne_zero.2 (by positivity))
  have e₁ : 1306 * (n + 1) * (l + 1) ^ 6 * (β + 1) ^ 2 = 1306 * ((n + 1) * (l + 1) ^ 6 * (β + 1) ^ 2) := by ring
  have e₃ : 61002000 * (n + 1) ^ 13 * (l + 1) ^ 6 * (β + 1) ^ 2 = 61002000 * Q := by rw [← hQ]; ring
  have hnn : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hn1 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [e₁] at h₁
  rw [e₃]
  omega

/-! ### Representations -/

/-- A list of vectors over `Fin n` (`FVecListAt`, in the `FinEnum` order) is the list `L.get` (`VecListAt`). -/
theorem vecListAt_of_fVecListAt {w : ℕ} {m : ℕ → ℕ} {p f n : ℕ} {L : List (Fin n → ℚ)}
    (h : FVecListAt w m p L f) : VecListAt w m p L.get f := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hc := finEnum_card_fin n
  refine ⟨h₁, h₂, by rw [h₃, hc], fun j => ?_⟩
  obtain ⟨v₁, v₂, v₃⟩ := h₄ j
  refine ⟨by rw [hc] at v₁; exact v₁, by rw [v₂, hc], fun i => ?_⟩
  have e := v₃ (Fin.cast hc.symm i)
  have e₁ : (FinEnum.equiv.symm (Fin.cast hc.symm i) : Fin n) = i := by
    rw [finEnum_equiv_symm_fin]; rfl
  simp only [Function.comp_apply, e₁, Fin.val_cast] at e
  exact e

/-- **Frame above a bound for `RatAbove`.** A rational above `L` is kept when memory is unchanged at and above `L`. -/
theorem ratAbove_of_eq_above {w : ℕ} {m m' : ℕ → ℕ} {p L f : ℕ} {q : ℚ} (h : RatAbove w m p q L f)
    (hm : ∀ a, L ≤ a → m' a = m a) : RatAbove w m' p q L f := by
  obtain ⟨h₁, h₂, h₃, hr⟩ := h
  refine ⟨h₁, by rw [hm p h₁]; exact h₂, by rw [hm (p + 1) (by omega)]; exact h₃, ?_⟩
  exact Proj.ratAt_of_eq_above hr h₁ h₂ h₃ (fun a ha _ => hm a ha)

/-! ### The basis list -/

/-- **The basis list.** For a list `L` of vectors of length `n` at `pl` (`FVecListAt`) below the frontier `f`, with
entries of at most `β` bits, `head` leaves `n` in `nn`, `1` in `one` and the basis list `bareiss.basisList L`
(`FVecListAt`, `BasisListW`) at `pV`, within `BasisListW.time n |L| β + 9` instructions and
`BasisListW.alloc n |L| β` cells. Memory below `f` and the registers `≥ 160` other than `one, nn, t, pV, frontier`
are unchanged. -/
theorem head_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 176) {n : ℕ} {L : List (Fin n → ℚ)} {f β P : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpl : x.regs pl = P) (hL : FVecListAt w x.mem P L f) (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ β)
    (hfit : Fits w (f + BasisListW.alloc n L.length β)) :
    ∃ y, ExecWithin w head x y (BasisListW.time n L.length β + 9) ∧
      FVecListAt w y.mem (y.regs pV) (MaxMinorFinder.bareiss.basisList L) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + BasisListW.alloc n L.length β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧ y.regs nn = n ∧
      ∀ q : Fin 176, 160 ≤ q.val → q ≠ one → q ≠ nn → q ≠ t → q ≠ pV → q ≠ frontier → y.regs q = x.regs q := by
  have hc := finEnum_card_fin n
  have hL' := hL
  obtain ⟨hPf, -, hPn, -⟩ := hL'
  have hPn' : x.mem (P + 1) = n := by rw [hPn, hc]
  have h1 : Fits w 1 := fits_one (by omega)
  have hfP : Fits w (P + 1) := hfit.of_le (by omega)
  unfold head
  wram_exec [hpl, hPn']
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (BasisListW.exec (α := Fin n) hw (x₁.comap (natBank (k := 138) (n := 176) (by norm_num))) (L := L)
    (b := β) (f := f)
    (by show x₁.regs bBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs bHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs bFrontier = f; subst hx₁; wram_simp [hf])
    (by show FVecListAt w x₁.mem (x₁.regs bPl) L f; rw [em₁]; subst hx₁; wram_simp [hpl]; exact hL)
    (fun v hv i => ratHeightLE_of_ratBits_le (hLb v hv i)) (by rw [hc]; exact hfit))
    renamed (natBank_injective _) with y₁ ⟨⟨hV₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs bFrontier = F := ⟨_, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs bRes = q := ⟨_, rfl⟩
  have hV₁' : FVecListAt w y₁.mem Q₁ (MaxMinorFinder.bareiss.basisList L) F₁ := by
    rw [← hQ₁, ← hF₁]; exact hV₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + BasisListW.alloc n L.length β := by rw [hc] at hhi₁; rw [← hF₁]; exact hhi₁
  have g₁ : ∀ q : Fin 176, 138 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs one = 1 ∧ y₁.regs nn = n := by
    refine ⟨?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;> wram_simp [hpl, hPn']
  obtain ⟨k₁o, k₁n⟩ := k₁
  wram_exec [hF₁, hQ₁]
  refine ⟨by rw [hc]; omega, by wram_simp; exact hV₁', by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], by wram_simp; exact k₁o, by wram_simp; exact k₁n,
    fun q hq h₁ h₂ h₃ h₄ h₅ => ?_⟩
  wram_simp
  rw [g₁ q (by omega)]
  have n₁ : q ≠ bPl := RatVec.fin_ne_of_lt hq (by decide)
  have n₂ : q ≠ bBeta := RatVec.fin_ne_of_lt hq (by decide)
  have n₃ : q ≠ bHalf := RatVec.fin_ne_of_lt hq (by decide)
  have n₄ : q ≠ bFrontier := RatVec.fin_ne_of_lt hq (by decide)
  subst hx₁; wram_simp

/-! ### The constants -/

/-- The invariant of the loop of the pointer cells of `U` after `j` rounds, from the data `y₀` at its start. -/
def ZInv (y₀ : Data 176) (d Z : ℕ) (j : ℕ) (y : Data 176) : Prop :=
  (∀ q : Fin 176, q ≠ t → q ≠ jj → y.regs q = y₀.regs q) ∧ (∀ i < j, y.mem (d + i) = Z) ∧
    ∀ a, ¬(d ≤ a ∧ a < d + j) → y.mem a = y₀.mem a

/-- One pointer cell of `U`: cell `d + j` points to the rational `0` at `Z`. -/
theorem zbody_exec {w : ℕ} (y₀ : Data 176) {d Z N : ℕ} (hrow : y₀.regs rowp = d) (hz : y₀.regs pz = Z)
    (hone : y₀.regs one = 1) (hfit : Fits w (d + N)) (y : Data 176) (hy : ZInv y₀ d Z (y.regs jj) y)
    (hlt : y.regs jj < N) :
    ∃ z, ExecWithin w zbody y z 3 ∧ ZInv y₀ d Z (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_row : y.regs rowp = d := by rw [hregs rowp (by decide) (by decide), hrow]
  have r_z : y.regs pz = Z := by rw [hregs pz (by decide) (by decide), hz]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (d + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => Z) hpre hrest rfl
  unfold zbody
  wram_exec [r_row, hj, r_z, r_one]
  refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

/-- The instruction bound of `setup`. -/
def setupTime (n : ℕ) : ℕ := 9 * (n * n) + 5 * n + 70

set_option maxHeartbeats 2000000 in
/-- **The constants.** From the frontier `F`, with `1` in `one` and `n` in `nn`, `setup` writes the rational `0` at
`F`, the rational `1` at `F + 6`, the identity `1 : Matrix (Fin n) (Fin n) ℚ` at `F + 11`, the vector `U` at
`U₀ = F + 13 + n²` (the length `n` and `n` pointers to `0`) and the header `n, n` of the table at `T = U₀ + n + 1`,
reserves the `n²` pointer cells of the table, and leaves `T + 2` in `rowp`, `0` in `jj` and the frontier at
`T + 2 + n²`, within `setupTime n` instructions. Memory below `F` and the registers `≥ 160` other than
`pz, po, pG, pU, tab, rowp, t, frontier, jj` are unchanged. -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 176) {n F : ℕ}
    (hf : x.regs frontier = F) (hone : x.regs one = 1) (hnn : x.regs nn = n)
    (hfit : Fits w (F + (2 * (n * n) + n + 16))) :
    ∃ y, ExecWithin w setup x y (setupTime n) ∧
      y.regs pz = F ∧ y.regs po = F + 6 ∧ y.regs pG = F + 11 ∧ y.regs pU = F + 13 + n * n ∧
      y.regs tab = F + 14 + n * n + n ∧ y.regs rowp = F + 16 + n * n + n ∧
      y.regs frontier = F + 16 + n * n + n + n * n ∧ y.regs jj = 0 ∧
      RatAt w y.mem F 0 (F + 11) ∧ RatAt w y.mem (F + 6) 1 (F + 11) ∧
      MatAt w y.mem (F + 11) (1 : Matrix (Fin n) (Fin n) ℚ) (F + 13 + n * n) ∧
      y.mem (F + 13 + n * n) = n ∧ (∀ i < n, y.mem (F + 13 + n * n + 1 + i) = F) ∧
      y.mem (F + 14 + n * n + n) = n ∧ y.mem (F + 14 + n * n + n + 1) = n ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 176, 160 ≤ q.val → q ≠ pz → q ≠ po → q ≠ pG → q ≠ pU → q ≠ tab → q ≠ rowp → q ≠ t →
        q ≠ frontier → q ≠ jj → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold setup
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  -- the rationals `0` and `1`
  wram_call (ConstMatW.consts_exec hw (x₁.comap (natBank (k := 24) (n := 176) (by norm_num))) (f := F)
    (by show x₁.regs cFrontier = F; subst hx₁; wram_simp [hf]) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨c₁, c₂, -, c₄, c₅, c₆, hz₁, ho₁, hm₁, -⟩, hout₁⟩
  have c₁' : y₁.regs cOne = 1 := c₁
  have c₂' : y₁.regs cTwo = 2 := c₂
  have c₄' : y₁.regs cZp = F := c₄
  have c₅' : y₁.regs cDp = F + 6 := c₅
  have c₆' : y₁.regs cFrontier = F + 11 := c₆
  have g₁ : ∀ q : Fin 176, 24 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have y₁nn : y₁.regs nn = n := by rw [g₁ nn (by decide)]; subst hx₁; wram_simp [hnn]
  have y₁one : y₁.regs one = 1 := by rw [g₁ one (by decide)]; subst hx₁; wram_simp [hone]
  -- the identity
  wram_exec [c₄', c₅', y₁nn]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ConstMatW.core_exec (x₂.comap (natBank (k := 24) (n := 176) (by norm_num))) (k := n) (l := n)
    (f := F + 11) (D := F + 6) (Z := F) (c₀ := 0) (c₁ := 1)
    (by show x₂.regs cFrontier = F + 11; subst hx₂; wram_simp [c₆'])
    (by show x₂.regs cPk = n; subst hx₂; wram_simp [y₁nn])
    (by show x₂.regs cPl = n; subst hx₂; wram_simp [y₁nn])
    (by show x₂.regs cOne = 1; subst hx₂; wram_simp [c₁'])
    (by show x₂.regs cTwo = 2; subst hx₂; wram_simp [c₂'])
    (by show x₂.regs cDp = F + 6; subst hx₂; wram_simp [c₅'])
    (by show x₂.regs cZp = F; subst hx₂; wram_simp [c₄'])
    (by show RatAt w x₂.mem (F + 6) 1 (F + 11); rw [em₂]; exact ho₁)
    (by show RatAt w x₂.mem F 0 (F + 11); rw [em₂]; exact hz₁)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨k₁, k₂, k₃, k₄, -⟩, hout₂⟩
  have k₁' : y₂.regs cRes = F + 11 := k₁
  have k₃' : y₂.regs cFrontier = F + 11 + (n * n + 2) := k₃
  have k₂' : MatAt w y₂.mem (F + 11) (1 : Matrix (Fin n) (Fin n) ℚ) (F + 13 + n * n) := by
    have e := k₂
    rw [diagConst_one] at e
    have e₂ : F + 11 + (n * n + 2) = F + 13 + n * n := by omega
    rw [← e₂, ← k₃']
    exact e
  have hm₂ : ∀ a < F + 11, y₂.mem a = y₁.mem a := fun a ha => by rw [k₄ a ha, em₂]
  have g₂ : ∀ q : Fin 176, 24 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ (by omega))
  have y₂nn : y₂.regs nn = n := by rw [g₂ nn (by decide)]; subst hx₂; wram_simp [y₁nn]
  have y₂one : y₂.regs one = 1 := by rw [g₂ one (by decide)]; subst hx₂; wram_simp [y₁one]
  have y₂pz : y₂.regs pz = F := by rw [g₂ pz (by decide)]; subst hx₂; wram_simp [c₄']
  have y₂po : y₂.regs po = F + 6 := by rw [g₂ po (by decide)]; subst hx₂; wram_simp [c₅']
  have hfU : Fits w (F + 11 + (n * n + 2)) := hfit.of_le (by omega)
  have hfU1 : Fits w (F + 11 + (n * n + 2) + 1) := hfit.of_le (by omega)
  -- the vector `U`
  wram_exec [k₁', k₃', y₂nn, y₂one]
  refine WP.name fun x₃ hx₃ => ?_
  have e₃ : x₃.regs rowp = F + 13 + n * n + 1 ∧ x₃.regs pz = F ∧ x₃.regs one = 1 ∧ x₃.regs jj = 0 ∧
      x₃.regs nn = n := by
    subst hx₃; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [y₂pz, y₂one, y₂nn]
    omega
  obtain ⟨e₃r, e₃z, e₃o, e₃j, e₃n⟩ := e₃
  obtain ⟨y₃, hy₃, hI₃, -⟩ := ExecWithin.loop_count (index := jj) (limit := nn) (N := n) (T := 3) (body := zbody)
    (fun j y' => ZInv x₃ (F + 13 + n * n + 1) F j y')
    (fun y' hy' => (hy'.1 nn (by decide) (by decide)).trans e₃n)
    (fun y' hy' hj => zbody_exec x₃ e₃r e₃z e₃o (hfit.of_le (by omega)) y' hy' hj)
    (by rw [e₃j]; omega)
    (by rw [e₃j]; exact ⟨fun _ _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩)
  rw [e₃j, Nat.sub_zero] at hy₃
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨hr₃, hc₃, hrest₃⟩ := hI₃
  have y₃r : y₃.regs rowp = F + 13 + n * n + 1 := by rw [hr₃ rowp (by decide) (by decide), e₃r]
  have y₃n : y₃.regs nn = n := by rw [hr₃ nn (by decide) (by decide), e₃n]
  have y₃o : y₃.regs one = 1 := by rw [hr₃ one (by decide) (by decide), e₃o]
  have hm₃ : ∀ a, ¬(F + 13 + n * n + 1 ≤ a ∧ a < F + 13 + n * n + 1 + n) → y₃.mem a = x₃.mem a := hrest₃
  have em₃ : x₃.mem = Function.update y₂.mem (F + 11 + (n * n + 2)) n := by subst hx₃; rfl
  have hfT : Fits w (F + 13 + n * n + 1 + n) := hfit.of_le (by omega)
  have hfT1 : Fits w (F + 13 + n * n + 1 + n + 1) := hfit.of_le (by omega)
  have hfT2 : Fits w (F + 13 + n * n + 1 + n + 1 + 1) := hfit.of_le (by omega)
  have hfN : Fits w (n * n) := hfit.of_le (by omega)
  have hfF : Fits w (F + 13 + n * n + 1 + n + 1 + 1 + n * n) := hfit.of_le (by omega)
  -- the memory below `U₀` is that after the identity
  have hlow : ∀ a < F + 13 + n * n, y₃.mem a = y₂.mem a := fun a ha => by
    rw [hm₃ a (by omega), em₃, Function.update_of_ne (by omega)]
  -- the header of the table
  wram_exec [y₃r, y₃n, y₃o]
  refine ⟨by unfold setupTime ConstMatW.coreTime; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hi => ?_, ?_, ?_, fun a ha => ?_, fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_⟩
  · wram_simp
    rw [hr₃ pz (by decide) (by decide), e₃z]
  · wram_simp
    rw [hr₃ po (by decide) (by decide)]
    subst hx₃; wram_simp [y₂po]
  · wram_simp
    rw [hr₃ pG (by decide) (by decide)]
    subst hx₃; wram_simp [k₁']
  · wram_simp
    rw [hr₃ pU (by decide) (by decide)]
    subst hx₃; wram_simp [k₃']; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
  · wram_simp
    exact hz₁.mono_mem fun a ha => by
      simp only [Function.update_apply]; split_ifs <;> try omega
      rw [hlow a (by omega), hm₂ a ha]
  · wram_simp
    exact ho₁.mono_mem fun a ha => by
      simp only [Function.update_apply]; split_ifs <;> try omega
      rw [hlow a (by omega), hm₂ a ha]
  · wram_simp
    exact k₂'.mono_mem fun a ha => by
      simp only [Function.update_apply]; split_ifs <;> try omega
      rw [hlow a ha]
  · wram_simp
    rw [hm₃ _ (by omega), em₃]
    simp only [Function.update_apply]; split_ifs <;> omega
  · wram_simp
    exact hc₃ i hi
  · wram_simp
  · wram_simp
  · wram_simp
    rw [hlow a (by omega), hm₂ a (by omega)]
    exact (hm₁ a ha).trans (congrFun em₁ a)
  · wram_simp
    rw [hr₃ q h₇ h₉]
    subst hx₃; wram_simp
    rw [g₂ q (by omega)]
    have n₁ : q ≠ cPk := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cPl := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
    rw [g₁ q (by omega)]
    have n₃ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp

end ProjOutW

end ShortestVectorLIP.WordRAM.IqsW
