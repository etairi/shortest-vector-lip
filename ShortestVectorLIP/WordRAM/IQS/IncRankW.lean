import ShortestVectorLIP.WordRAM.IQS.Specs
import ShortestVectorLIP.WordRAM.IQS.FindLambdaW
import ShortestVectorLIP.WordRAM.IQS.BlowupPencil
import ShortestVectorLIP.WordRAM.IQS.FinderW

/-!
# [IQS18] on the word RAM: the rank increment, I (registers, results, the pencil step)

The program `IncRankW` (`IncRankW2.lean`) implements the contract `IncRankSpec` (`WordRAM/IQS/Specs.lean`): it computes
`incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' S`, `S = {0, …, k − 1}` ([IQS18] Thm. 5.1, first part; [IQS17]
Algorithm 2, lines 1–25), on `384` registers. This module holds its registers, the registers of the result (`ResRegs`:
a tag and a pointer, written as the record `IncResAt` at the end, `epilogue_exec`), the Level-F case distinctions of
`incrementRank`, `incrementFromExit` and `incrementFromPath`, and the last two steps of the program ([IQS17] Algorithm 2,
lines 13–25): the path pencil `C' = pathPencil (blowup B d) cs d'` (`PathPencilW`), its rank (`FinderW`), and the search
for `λ` (`FindLambdaW`) (`pathBranch_exec`, `lamBranch_exec`). It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix Kronecker

/-! ### The Level-F case distinctions -/

section LevelF

variable {K' : Type} [Field K'] [DecidableEq K'] (F : MaxMinorFinder K') {ι m n : Type} [Fintype m] [Fintype n]
  [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] (A₀ : Matrix m n K') (A : ι → Matrix m n K')

/-- The certificate branch of the rank increment. -/
theorem incrementRank_of_none {d' : ℕ} {S : List K'} (h : searchNat (wongExitTest F A₀ A) 0 (F.rk A₀ + 1) = none) :
    incrementRank F A₀ A d' S = .certificate ((wongGens F A₀ A (F.rk A₀ + 1)).map (F.pre A₀) ++ F.kerList A₀) := by
  unfold incrementRank; rw [h]

/-- The exit branch of the rank increment. -/
theorem incrementRank_of_some {d' ℓ : ℕ} {S : List K'}
    (h : searchNat (wongExitTest F A₀ A) 0 (F.rk A₀ + 1) = some ℓ) :
    incrementRank F A₀ A d' S = incrementFromExit F A₀ A ℓ d' S := by
  unfold incrementRank; rw [h]

/-- A Wong path longer than `d'`: failure. -/
theorem incrementFromExit_of_lt {ℓ d' : ℕ} {S : List K'} (h : d' < ℓ) :
    incrementFromExit F A₀ A ℓ d' S = .failure := by
  unfold incrementFromExit; rw [ite_eq_right (by omega)]

/-- A Wong path of length at most `d'` and a successful backward selection: the pencil step. -/
theorem incrementFromExit_of_le_some {ℓ d' : ℕ} {S : List K'} {cs : List ι} (h : ℓ ≤ d')
    (hcs : backwardSelect F A₀ A ℓ [] = some cs) :
    incrementFromExit F A₀ A ℓ d' S = incrementFromPath F A₀ A cs d' S := by
  unfold incrementFromExit; simp only [ite_eq_left h, hcs]

/-- A Wong path of length at most `d'` and a failed backward selection: failure. -/
theorem incrementFromExit_of_le_none {ℓ d' : ℕ} {S : List K'} (h : ℓ ≤ d')
    (hcs : backwardSelect F A₀ A ℓ [] = none) : incrementFromExit F A₀ A ℓ d' S = .failure := by
  unfold incrementFromExit; simp only [ite_eq_left h, hcs]

omit [DecidableEq K'] [DecidableEq m] [DecidableEq n] [FinEnum ι] in
/-- The path pencil increases the rank: it is the increment. -/
theorem incrementFromPath_of_lt {cs : List ι} {d' : ℕ} {S : List K'}
    (h : d' * F.rk A₀ < F.rk (pathPencil A cs d')) : incrementFromPath F A₀ A cs d' S = .increment (pathPencil A cs d') := by
  unfold incrementFromPath; rw [ite_eq_left h]

omit [DecidableEq K'] [DecidableEq m] [DecidableEq n] [FinEnum ι] in
/-- The path pencil does not increase the rank and the search for `λ` succeeds: the pencil at `λ`. -/
theorem incrementFromPath_of_not_lt_some {cs : List ι} {d' : ℕ} {S : List K'} {c : K'}
    (h : ¬ d' * F.rk A₀ < F.rk (pathPencil A cs d'))
    (hc : findLambda F.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K')) (pathPencil A cs d') (d' * F.rk A₀) S = some c) :
    incrementFromPath F A₀ A cs d' S = .increment (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K') + c • pathPencil A cs d') := by
  unfold incrementFromPath; simp only [ite_eq_right h, hc]

omit [DecidableEq K'] [DecidableEq m] [DecidableEq n] [FinEnum ι] in
/-- The path pencil does not increase the rank and the search for `λ` fails: failure. -/
theorem incrementFromPath_of_not_lt_none {cs : List ι} {d' : ℕ} {S : List K'}
    (h : ¬ d' * F.rk A₀ < F.rk (pathPencil A cs d'))
    (hc : findLambda F.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K')) (pathPencil A cs d') (d' * F.rk A₀) S = none) :
    incrementFromPath F A₀ A cs d' S = .failure := by
  unfold incrementFromPath; simp only [ite_eq_right h, hc]

end LevelF

namespace IncRankW

/-! ### Registers -/

/-- `A0DataW` input `pm` (bank register). -/
abbrev aPm : Fin 384 := 155
/-- `A0DataW` radix (bank register). -/
abbrev aBeta : Fin 384 := 156
/-- `A0DataW` half width (bank register). -/
abbrev aHalf : Fin 384 := 157
/-- `A0DataW` frontier (bank register). -/
abbrev aFrontier : Fin 384 := 158
/-- `A0DataW` output (bank register). -/
abbrev aRes : Fin 384 := 159
/-- `ExitSearchW` input `pb` (bank register). -/
abbrev ePb : Fin 384 := 176
/-- `ExitSearchW` input `dd` (bank register). -/
abbrev eDd : Fin 384 := 177
/-- `ExitSearchW` input `pa` (bank register). -/
abbrev ePa : Fin 384 := 178
/-- `ExitSearchW` input `pq` (bank register). -/
abbrev ePq : Fin 384 := 179
/-- `ExitSearchW` radix (bank register). -/
abbrev eBeta : Fin 384 := 180
/-- `ExitSearchW` half width (bank register). -/
abbrev eHalf : Fin 384 := 181
/-- `ExitSearchW` frontier (bank register). -/
abbrev eFrontier : Fin 384 := 182
/-- `ExitSearchW` output `found` (bank register). -/
abbrev eFound : Fin 384 := 183
/-- `ExitSearchW` output `ell` (bank register). -/
abbrev eEll : Fin 384 := 184
/-- `ExitSearchW` output `hd` (bank register). -/
abbrev eHd : Fin 384 := 185
/-- `ExitSearchW` output `cur` (bank register). -/
abbrev eCur : Fin 384 := 186
/-- `PreKerW` input `pq` (bank register). -/
abbrev kPq : Fin 384 := 140
/-- `PreKerW` input `pl` (bank register). -/
abbrev kPl : Fin 384 := 141
/-- `PreKerW` radix (bank register). -/
abbrev kBeta : Fin 384 := 142
/-- `PreKerW` half width (bank register). -/
abbrev kHalf : Fin 384 := 143
/-- `PreKerW` frontier (bank register). -/
abbrev kFrontier : Fin 384 := 144
/-- `PreKerW` output (bank register). -/
abbrev kRes : Fin 384 := 145
/-- `BackSelW` input `pb` (bank register). -/
abbrev bPb : Fin 384 := 175
/-- `BackSelW` input `dd` (bank register). -/
abbrev bDd : Fin 384 := 176
/-- `BackSelW` input `pa` (bank register). -/
abbrev bPa : Fin 384 := 177
/-- `BackSelW` input `pq` (bank register). -/
abbrev bPq : Fin 384 := 178
/-- `BackSelW` input `pt` (bank register). -/
abbrev bPt : Fin 384 := 179
/-- `BackSelW` input `ell` (bank register). -/
abbrev bEll : Fin 384 := 180
/-- `BackSelW` radix (bank register). -/
abbrev bBeta : Fin 384 := 181
/-- `BackSelW` half width (bank register). -/
abbrev bHalf : Fin 384 := 182
/-- `BackSelW` frontier (bank register). -/
abbrev bFrontier : Fin 384 := 183
/-- `BackSelW` output `res` (bank register). -/
abbrev bRes : Fin 384 := 184
/-- `BackSelW` output `flag` (bank register). -/
abbrev bFlag : Fin 384 := 185
/-- `PathPencilW` frontier (bank register). -/
abbrev qFrontier : Fin 384 := 0
/-- `PathPencilW` output (bank register). -/
abbrev qRes : Fin 384 := 1
/-- `PathPencilW` input `pb` (bank register). -/
abbrev qPb : Fin 384 := 23
/-- `PathPencilW` input `csp` (bank register). -/
abbrev qCsp : Fin 384 := 24
/-- `PathPencilW` input `dd` (bank register). -/
abbrev qDd : Fin 384 := 28
/-- `PathPencilW` input `dp` (bank register). -/
abbrev qDp : Fin 384 := 29
/-- `FinderW` input `pm` (bank register). -/
abbrev fPm : Fin 384 := 111
/-- `FinderW` radix (bank register). -/
abbrev fBeta : Fin 384 := 112
/-- `FinderW` half width (bank register). -/
abbrev fHalf : Fin 384 := 113
/-- `FinderW` frontier (bank register). -/
abbrev fFrontier : Fin 384 := 114
/-- `FinderW` output `res` (bank register). -/
abbrev fRes : Fin 384 := 115
/-- `FinderW` output `rk` (bank register). -/
abbrev fRk : Fin 384 := 116
/-- `FindLambdaW` input `pa` (bank register). -/
abbrev lPa : Fin 384 := 120
/-- `FindLambdaW` input `pc` (bank register). -/
abbrev lPc : Fin 384 := 121
/-- `FindLambdaW` input `rr` (bank register). -/
abbrev lRr : Fin 384 := 122
/-- `FindLambdaW` input `kk` (bank register). -/
abbrev lKk : Fin 384 := 123
/-- `FindLambdaW` input `dp` (bank register). -/
abbrev lDp : Fin 384 := 124
/-- `FindLambdaW` radix (bank register). -/
abbrev lBeta : Fin 384 := 125
/-- `FindLambdaW` half width (bank register). -/
abbrev lHalf : Fin 384 := 126
/-- `FindLambdaW` frontier (bank register). -/
abbrev lFrontier : Fin 384 := 127
/-- `FindLambdaW` output `res` (bank register). -/
abbrev lRes : Fin 384 := 128
/-- `FindLambdaW` output `flag` (bank register). -/
abbrev lFlag : Fin 384 := 129
/-- The address of the record `A0DataAt` of `A₀`. -/
abbrev qd : Fin 384 := 210
/-- The rank `R = rk A₀`. -/
abbrev rr : Fin 384 := 211
/-- `1` if the exit search found an index. -/
abbrev fnd : Fin 384 := 212
/-- The exit index `ℓ`. -/
abbrev lel : Fin 384 := 213
/-- The chain of the members of the Wong sequence. -/
abbrev chd : Fin 384 := 214
/-- The last member of the Wong sequence computed. -/
abbrev ccur : Fin 384 := 215
/-- Constant one. -/
abbrev one : Fin 384 := 216
/-- Constant two. -/
abbrev two : Fin 384 := 217
/-- Constant zero. -/
abbrev zero : Fin 384 := 218
/-- The tag of the result: `0` certificate, `1` increment, `2` failure. -/
abbrev tag : Fin 384 := 219
/-- The pointer of the result. -/
abbrev ptr : Fin 384 := 220
/-- Scratch. -/
abbrev t : Fin 384 := 221
/-- Scratch. -/
abbrev s : Fin 384 := 222
/-- The list `cs` of the backward selection. -/
abbrev csq : Fin 384 := 223
/-- The flag of the backward selection. -/
abbrev flg : Fin 384 := 224
/-- The path pencil `C'`. -/
abbrev pcc : Fin 384 := 225
/-- The rank of `C'`. -/
abbrev rkc : Fin 384 := 226
/-- `d' R`. -/
abbrev rd : Fin 384 := 227
/-- The address of the result record. -/
abbrev out : Fin 384 := 228

/-! ### The result -/

/-- **The result in the registers**: the tag `0` and the pointer of the list (`FVecListAt`) for a certificate, the tag
`1` and the pointer of the matrix (`FMatAt`) for an increment, the tag `2` for a failure. -/
def ResRegs (w : ℕ) (y : Data 384) {α β : Type} [FinEnum α] [FinEnum β] {d' : ℕ} :
    IncrementResult ℚ α β d' → ℕ → Prop
  | .certificate gens, f => y.regs tag = 0 ∧ FVecListAt w y.mem (y.regs ptr) gens f
  | .increment B, f => y.regs tag = 1 ∧ FMatAt w y.mem (y.regs ptr) B f
  | .failure, _ => y.regs tag = 2

/-- The record of the result at the frontier. -/
def epilogue : Code .standard 384 := ram[
  out ← irFrontier; *out ← tag; t ← out + one; *t ← ptr; irFrontier ← t + one; irRes ← out ]

/-- **The record of the result**: from the result in the registers, the record `IncResAt` at the frontier. -/
theorem epilogue_exec {w : ℕ} (y : Data 384) {α β : Type} [FinEnum α] [FinEnum β] {d' : ℕ}
    {o : IncrementResult ℚ α β d'} {F : ℕ} (r_fr : y.regs irFrontier = F) (r_one : y.regs one = 1)
    (hres : ResRegs w y o F) (hfit : Fits w (F + 2)) :
    ∃ z, ExecWithin w epilogue y z 6 ∧ IncResAt w z.mem (z.regs irRes) o (z.regs irFrontier) ∧
      z.regs irFrontier = F + 2 ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 384, q ≠ out → q ≠ t → q ≠ irFrontier → q ≠ irRes → z.regs q = y.regs q := by
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  obtain ⟨T, hT⟩ : ∃ v, y.regs tag = v := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ v, y.regs ptr = v := ⟨_, rfl⟩
  have hm : ∀ a < F, Function.update (Function.update y.mem F T) (F + 1) P a = y.mem a := fun a ha => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hrec : IncResAt w (Function.update (Function.update y.mem F T) (F + 1) P) F o (F + 1 + 1) := by
    have c₀ : Function.update (Function.update y.mem F T) (F + 1) P F = T := by
      rw [Function.update_of_ne (by omega), Function.update_self]
    have c₁ : Function.update (Function.update y.mem F T) (F + 1) P (F + 1) = P := Function.update_self _ _ _
    cases o with
    | certificate gens =>
      obtain ⟨h₁, h₂⟩ := hres
      rw [hT] at h₁; rw [hP] at h₂
      exact ⟨by omega, by rw [c₀, h₁], by rw [c₁]; exact (h₂.mono_mem hm).mono (by omega)⟩
    | increment B =>
      obtain ⟨h₁, h₂⟩ := hres
      rw [hT] at h₁; rw [hP] at h₂
      exact ⟨by omega, by rw [c₀, h₁], by rw [c₁]; exact (h₂.mono_mem hm).mono (by omega)⟩
    | failure =>
      have h₁ : y.regs tag = 2 := hres
      rw [hT] at h₁
      exact ⟨by omega, by rw [c₀, h₁]⟩
  unfold epilogue
  wram_exec [r_fr, r_one, hT, hP]
  exact ⟨by wram_simp; exact hrec, by wram_simp, fun a ha => by wram_simp,
    fun q h₁ h₂ h₃ h₄ => by wram_simp⟩

/-! ### The search for `λ` -/

/-- [IQS17] Algorithm 2, lines 24–25: the search for `λ` (`FindLambdaW`), and the result. -/
def lamBranch : Code .standard 384 := ram[
  lPa ← irPa; lPc ← pcc; lRr ← rd; lKk ← irK; lDp ← irDp; lBeta ← irBeta; lHalf ← irHalf; lFrontier ← irFrontier;
  ⟪FindLambdaW.program.rename (natBank (by norm_num))⟫;
  irFrontier ← lFrontier; t ← lFlag;
  if t = zero then [ tag ← two ] else [ tag ← one; ptr ← lRes ] ]

set_option maxHeartbeats 1000000 in
/-- **The search for `λ`.** -/
theorem lamBranch_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 384) {α β : Type} [Fintype α] [Fintype β] [FinEnum α]
    [FinEnum β] {d' : ℕ} {A₀ : Matrix α β ℚ} {C : Matrix (α × Fin d') (β × Fin d') ℚ} {r k K F PA PC : ℕ}
    (r_beta : y.regs irBeta = radix w) (r_half : y.regs irHalf = w / 2) (r_fr : y.regs irFrontier = F)
    (r_pa : y.regs irPa = PA) (r_pc : y.regs pcc = PC) (r_rd : y.regs rd = r) (r_k : y.regs irK = k)
    (r_dp : y.regs irDp = d') (r_one : y.regs one = 1) (r_two : y.regs two = 2) (r_zero : y.regs zero = 0)
    (hA : FMatAt w y.mem PA A₀ F) (hC : FMatAt w y.mem PC C F)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ K) (hCb : ∀ i j, ratBits (C i j) ≤ K)
    (hPb : ∀ c < k, ∀ i j, ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C) i j) ≤ K)
    (hfit : Fits w (F + FindLambdaW.alloc (FinEnum.card α) (FinEnum.card β) d' k K)) :
    ∃ z, ExecWithin w lamBranch y z (FindLambdaW.time (FinEnum.card α) (FinEnum.card β) d' k K + 14) ∧
      ResRegs w z (match findLambda MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ)) C r
          ((List.range k).map (Nat.cast : ℕ → ℚ)) with
        | some c => IncrementResult.increment (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • C)
        | none => IncrementResult.failure) (z.regs irFrontier) ∧
      F ≤ z.regs irFrontier ∧ z.regs irFrontier ≤ F + FindLambdaW.alloc (FinEnum.card α) (FinEnum.card β) d' k K ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ tag → q ≠ ptr → q ≠ t → z.regs q = y.regs q := by
  unfold lamBranch
  wram_exec [r_pa, r_pc, r_rd, r_k, r_dp, r_beta, r_half, r_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (FindLambdaW.exec hw (x₁.comap (natBank (k := 136) (n := 384) (by norm_num))) (A₀ := A₀) (C := C)
    (r := r) (k := k) (K := K) (f := F) (d' := d')
    (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp [r_beta])
    (by show x₁.regs lHalf = w / 2; subst hx₁; wram_simp [r_half])
    (by show x₁.regs lFrontier = F; subst hx₁; wram_simp [r_fr])
    (by show x₁.regs lRr = r; subst hx₁; wram_simp [r_rd])
    (by show x₁.regs lKk = k; subst hx₁; wram_simp [r_k])
    (by show x₁.regs lDp = d'; subst hx₁; wram_simp [r_dp])
    (by show FMatAt w x₁.mem (x₁.regs lPa) A₀ F; rw [em₁]; subst hx₁; wram_simp [r_pa]; exact hA)
    (by show FMatAt w x₁.mem (x₁.regs lPc) C F; rw [em₁]; subst hx₁; wram_simp [r_pc]; exact hC)
    hAb hCb hPb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs lFrontier = F' := ⟨_, rfl⟩
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + FindLambdaW.alloc (FinEnum.card α) (FinEnum.card β) d' k K := hF₁ ▸ hhi₁
  have k₁ : ∀ q : Fin 384, 136 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have kr : ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → y₁.regs q = y.regs q := fun q hq n₁ => by
    rw [k₁ q (by omega)]
    have m₁ : q ≠ lPa := RatVec.fin_ne_of_lt (show 136 ≤ q.val by omega) (by decide)
    have m₂ : q ≠ lPc := RatVec.fin_ne_of_lt (show 136 ≤ q.val by omega) (by decide)
    have m₃ : q ≠ lRr := RatVec.fin_ne_of_lt (show 136 ≤ q.val by omega) (by decide)
    have m₄ : q ≠ lKk := RatVec.fin_ne_of_lt (show 136 ≤ q.val by omega) (by decide)
    have m₅ : q ≠ lDp := RatVec.fin_ne_of_lt (show 136 ≤ q.val by omega) (by decide)
    have m₆ : q ≠ lBeta := RatVec.fin_ne_of_lt (show 136 ≤ q.val by omega) (by decide)
    have m₇ : q ≠ lHalf := RatVec.fin_ne_of_lt (show 136 ≤ q.val by omega) (by decide)
    have m₈ : q ≠ lFrontier := RatVec.fin_ne_of_lt (show 136 ≤ q.val by omega) (by decide)
    subst hx₁; wram_simp
  have t_zero : y₁.regs zero = 0 := by rw [kr zero (by decide) (by decide), r_zero]
  have t_one : y₁.regs one = 1 := by rw [kr one (by decide) (by decide), r_one]
  have t_two : y₁.regs two = 2 := by rw [kr two (by decide) (by decide), r_two]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  cases hfl : findLambda MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ)) C r
      ((List.range k).map (Nat.cast : ℕ → ℚ)) with
  | none =>
    rw [hfl] at hres₁
    have hf0 : y₁.regs lFlag = 0 := hres₁
    wram_exec [hF₁, hf0, t_zero, t_two]
    exact ⟨by dsimp only [ResRegs]; wram_simp, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hm₁ a ha, fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact kr q h₁ h₂⟩
  | some c =>
    rw [hfl] at hres₁
    obtain ⟨hf1, hP⟩ := hres₁
    obtain ⟨P, hPv⟩ : ∃ v, y₁.regs lRes = v := ⟨_, rfl⟩
    have hP' : FMatAt w y₁.mem P (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • C) F₁ := by
      rw [← hPv, ← hF₁]; exact hP
    have hf1' : y₁.regs lFlag = 1 := hf1
    have hne : (1 : ℕ) ≠ 0 := by decide
    wram_exec [hF₁, hf1', t_zero, t_one, hPv]
    exact ⟨by dsimp only [ResRegs]; exact ⟨by wram_simp, by wram_simp; exact hP'⟩, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hm₁ a ha,
      fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact kr q h₁ h₂⟩

/-! ### The path pencil -/

/-- `card ((α × Fin d') ) = card α · d'` for `α = Fin m × Fin d`. -/
theorem finEnum_card_fin_prod_fin (m d d' : ℕ) : FinEnum.card ((Fin m × Fin d) × Fin d') = m * d * d' := by
  rw [finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin]

/-- [IQS17] Algorithm 2, lines 13–20: the path pencil `C'` (`PathPencilW`), its rank (`FinderW`) and `d' R`. -/
def pathFront : Code .standard 384 := ram[
  qPb ← irPb; qCsp ← csq; qDd ← irD; qDp ← irDp; qFrontier ← irFrontier;
  ⟪PathPencilW.program.rename (natBank (by norm_num))⟫;
  pcc ← qRes; irFrontier ← qFrontier;
  fPm ← pcc; fBeta ← irBeta; fHalf ← irHalf; fFrontier ← irFrontier;
  ⟪FinderW.program.rename (natBank (by norm_num))⟫;
  irFrontier ← fFrontier; rkc ← fRk; rd ← irDp * rr ]

/-- [IQS17] Algorithm 2, lines 21–25: the increment `C'` if `rk C' > d' R`, otherwise the search for `λ`. -/
def pathBack : Code .standard 384 := ram[ if rd < rkc then [ tag ← one; ptr ← pcc ] else [ ⟪lamBranch⟫ ] ]

/-- [IQS17] Algorithm 2, lines 13–25: the pencil step. -/
def pathBranch : Code .standard 384 := .seq pathFront pathBack

/-- The cells allocated by the pencil step. -/
def pathAlloc (m n d d' k K : ℕ) : ℕ :=
  PathPencilW.alloc m n d d' + FinderW.alloc (m * d * d') (n * d * d') K + FindLambdaW.alloc (m * d) (n * d) d' k K

/-- The instruction bound of the pencil step. -/
def pathTime (m n d d' k K : ℕ) : ℕ :=
  PathPencilW.time m n d d' + FinderW.time (m * d * d') (n * d * d') K + FindLambdaW.time (m * d) (n * d) d' k K + 40

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2000000 in
/-- **The path pencil and its rank.** -/
theorem pathFront_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 384) {p m n d d' K F PB CS : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    {cs : List (Fin p × Fin d × Fin d)}
    (r_beta : y.regs irBeta = radix w) (r_half : y.regs irHalf = w / 2) (r_fr : y.regs irFrontier = F)
    (r_pb : y.regs irPb = PB) (r_d : y.regs irD = d) (r_dp : y.regs irDp = d') (r_csq : y.regs csq = CS)
    (r_rr : y.regs rr = MaxMinorFinder.bareiss.rk A₀)
    (hB : RatFamAt w y.mem PB B F) (hCS : CsListAt y.mem CS cs F)
    (hCb : ∀ i j, ratBits (pathPencil (blowup B d) cs d' i j) ≤ K)
    (hfit : Fits w (F + (PathPencilW.alloc m n d d' + FinderW.alloc (m * d * d') (n * d * d') K))) :
    ∃ z, ExecWithin w pathFront y z (PathPencilW.time m n d d' + FinderW.time (m * d * d') (n * d * d') K + 15) ∧
      FMatAt w z.mem (z.regs pcc) (pathPencil (blowup B d) cs d') (z.regs irFrontier) ∧
      z.regs rkc = MaxMinorFinder.bareiss.rk (pathPencil (blowup B d) cs d') ∧
      z.regs rd = d' * MaxMinorFinder.bareiss.rk A₀ ∧
      F ≤ z.regs irFrontier ∧
      z.regs irFrontier ≤ F + (PathPencilW.alloc m n d d' + FinderW.alloc (m * d * d') (n * d * d') K) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ pcc → q ≠ rkc → q ≠ rd → z.regs q = y.regs q := by
  have hRmd : MaxMinorFinder.bareiss.rk A₀ ≤ m * d := by
    rw [MaxMinorFinder.rk_eq]
    have := Matrix.rank_le_card_height A₀
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  have hdR : d' * MaxMinorFinder.bareiss.rk A₀ ≤ PathPencilW.alloc m n d d' := by
    unfold PathPencilW.alloc
    have h₁ : d' * MaxMinorFinder.bareiss.rk A₀ ≤ d' * (m * d) := Nat.mul_le_mul_left _ hRmd
    have h₂ : d' * (m * d) = m * (d * d') := by ring
    omega
  unfold pathFront
  wram_exec [r_pb, r_csq, r_d, r_dp, r_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (PathPencilW.exec hw (x₁.comap (natBank (k := 40) (n := 384) (by norm_num))) (PB := PB) (CS := CS)
    (f := F) (B := B) (cs := cs) (d := d) (d' := d')
    (by show x₁.regs qFrontier = F; subst hx₁; wram_simp [r_fr])
    (by show x₁.regs qPb = PB; subst hx₁; wram_simp [r_pb])
    (by show x₁.regs qCsp = CS; subst hx₁; wram_simp [r_csq])
    (by show x₁.regs qDd = d; subst hx₁; wram_simp [r_d])
    (by show x₁.regs qDp = d'; subst hx₁; wram_simp [r_dp])
    (by show RatFamAt w x₁.mem PB B F; rw [em₁]; exact hB)
    (by show CsListAt x₁.mem CS cs F; rw [em₁]; exact hCS)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hC₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs qFrontier = F' := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ v, y₁.regs qRes = v := ⟨_, rfl⟩
  have hC₁' : FMatAt w y₁.mem PC (pathPencil (blowup B d) cs d') F₁ := by rw [← hPC, ← hF₁]; exact hC₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + PathPencilW.alloc m n d d' := hF₁ ▸ hhi₁
  have k₁ : ∀ q : Fin 384, 40 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have kr₁ : ∀ q : Fin 384, 203 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    rw [k₁ q (by omega)]
    have m₁ : q ≠ qPb := RatVec.fin_ne_of_lt (show 40 ≤ q.val by omega) (by decide)
    have m₂ : q ≠ qCsp := RatVec.fin_ne_of_lt (show 40 ≤ q.val by omega) (by decide)
    have m₃ : q ≠ qDd := RatVec.fin_ne_of_lt (show 40 ≤ q.val by omega) (by decide)
    have m₄ : q ≠ qDp := RatVec.fin_ne_of_lt (show 40 ≤ q.val by omega) (by decide)
    have m₅ : q ≠ qFrontier := RatVec.fin_ne_of_lt (show 40 ≤ q.val by omega) (by decide)
    subst hx₁; wram_simp
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have u_beta : y₁.regs irBeta = radix w := by rw [kr₁ irBeta (by decide), r_beta]
  have u_half : y₁.regs irHalf = w / 2 := by rw [kr₁ irHalf (by decide), r_half]
  have u_dp : y₁.regs irDp = d' := by rw [kr₁ irDp (by decide), r_dp]
  have u_rr : y₁.regs rr = MaxMinorFinder.bareiss.rk A₀ := by rw [kr₁ rr (by decide), r_rr]
  -- the rank of `C'`
  have hCh : ∀ i j, RatHeightLE K (pathPencil (blowup B d) cs d' i j) := fun i j =>
    ratHeightLE_of_ratBits_le (hCb i j)
  have hcα : FinEnum.card ((Fin m × Fin d) × Fin d') = m * d * d' := finEnum_card_fin_prod_fin m d d'
  have hcβ : FinEnum.card ((Fin n × Fin d) × Fin d') = n * d * d' := finEnum_card_fin_prod_fin n d d'
  wram_exec [hPC, hF₁, u_beta, u_half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (FinderW.exec hw (x₂.comap (natBank (k := 120) (n := 384) (by norm_num)))
    (M := pathPencil (blowup B d) cs d') (b := K) (f := F₁)
    (by show x₂.regs fBeta = radix w; subst hx₂; wram_simp [u_beta])
    (by show x₂.regs fHalf = w / 2; subst hx₂; wram_simp [u_half])
    (by show x₂.regs fFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show FMatAt w x₂.mem (x₂.regs fPm) _ F₁; rw [em₂]; subst hx₂; wram_simp [hPC]; exact hC₁')
    hCh (by rw [hcα, hcβ]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨-, hrk₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs fFrontier = F' := ⟨_, rfl⟩
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + FinderW.alloc (m * d * d') (n * d * d') K := by
    rw [← hF₂, ← hcα, ← hcβ]; exact hhi₂
  have hrk₂' : y₂.regs fRk = MaxMinorFinder.bareiss.rk (pathPencil (blowup B d) cs d') := hrk₂
  have k₂ : ∀ q : Fin 384, 120 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ (by omega))
  have kr₂ : ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ pcc → y₂.regs q = y₁.regs q := fun q hq n₁ n₂ => by
    rw [k₂ q (by omega)]
    have m₁ : q ≠ fPm := RatVec.fin_ne_of_lt (show 120 ≤ q.val by omega) (by decide)
    have m₂ : q ≠ fBeta := RatVec.fin_ne_of_lt (show 120 ≤ q.val by omega) (by decide)
    have m₃ : q ≠ fHalf := RatVec.fin_ne_of_lt (show 120 ≤ q.val by omega) (by decide)
    have m₄ : q ≠ fFrontier := RatVec.fin_ne_of_lt (show 120 ≤ q.val by omega) (by decide)
    subst hx₂; wram_simp
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have v_pcc : y₂.regs pcc = PC := by rw [k₂ pcc (by decide)]; subst hx₂; wram_simp [hPC]
  have v_dp : y₂.regs irDp = d' := by rw [kr₂ irDp (by decide) (by decide) (by decide), u_dp]
  have v_rr : y₂.regs rr = MaxMinorFinder.bareiss.rk A₀ := by rw [kr₂ rr (by decide) (by decide) (by decide), u_rr]
  have hC₂ : FMatAt w y₂.mem PC (pathPencil (blowup B d) cs d') F₂ := (hC₁'.mono_mem hm₂).mono hlo₂'
  have hfR : Fits w (d' * MaxMinorFinder.bareiss.rk A₀) := hfit.of_le (by omega)
  wram_exec [hF₂, hrk₂', v_dp, v_rr]
  exact ⟨by rw [hcα, hcβ]; omega, by wram_simp [v_pcc]; exact hC₂, by wram_simp, by wram_simp, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha],
    fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp; rw [kr₂ q h₁ h₂ h₃, kr₁ q h₁]⟩

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2000000 in
/-- **The increment or the search for `λ`.** -/
theorem pathBack_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 384) {p m n d d' k K F PA PC : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    {cs : List (Fin p × Fin d × Fin d)}
    (r_beta : y.regs irBeta = radix w) (r_half : y.regs irHalf = w / 2) (r_fr : y.regs irFrontier = F)
    (r_pa : y.regs irPa = PA) (r_dp : y.regs irDp = d') (r_k : y.regs irK = k) (r_pcc : y.regs pcc = PC)
    (r_rkc : y.regs rkc = MaxMinorFinder.bareiss.rk (pathPencil (blowup B d) cs d'))
    (r_rd : y.regs rd = d' * MaxMinorFinder.bareiss.rk A₀)
    (r_one : y.regs one = 1) (r_two : y.regs two = 2) (r_zero : y.regs zero = 0)
    (hA : FMatAt w y.mem PA A₀ F) (hC : FMatAt w y.mem PC (pathPencil (blowup B d) cs d') F)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ K)
    (hCb : ∀ i j, ratBits (pathPencil (blowup B d) cs d' i j) ≤ K)
    (hPb : ∀ c < k, ∀ i j,
      ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • pathPencil (blowup B d) cs d') i j) ≤ K)
    (hfit : Fits w (F + FindLambdaW.alloc (m * d) (n * d) d' k K)) :
    ∃ z, ExecWithin w pathBack y z (FindLambdaW.time (m * d) (n * d) d' k K + 16) ∧
      ResRegs w z (incrementFromPath MaxMinorFinder.bareiss A₀ (blowup B d) cs d'
        ((List.range k).map (Nat.cast : ℕ → ℚ))) (z.regs irFrontier) ∧
      F ≤ z.regs irFrontier ∧ z.regs irFrontier ≤ F + FindLambdaW.alloc (m * d) (n * d) d' k K ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ tag → q ≠ ptr → q ≠ t → z.regs q = y.regs q := by
  unfold pathBack
  by_cases hlt : d' * MaxMinorFinder.bareiss.rk A₀ < MaxMinorFinder.bareiss.rk (pathPencil (blowup B d) cs d')
  · -- the path pencil is the increment
    rw [incrementFromPath_of_lt _ _ _ hlt]
    wram_exec [r_rd, r_rkc, hlt, r_one, r_pcc]
    exact ⟨⟨by wram_simp, by wram_simp [r_fr]; exact hC⟩, by wram_simp [r_fr]; exact le_rfl,
      by wram_simp [r_fr]; omega, fun a ha => by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ => by wram_simp⟩
  · -- the search for `λ`
    wram_exec [r_rd, r_rkc, hlt]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y.mem := by subst hx₃; rfl
    have e₁ : x₃ = y := by subst hx₃; rfl
    subst e₁
    obtain ⟨z, hz, hres, hlo₃, hhi₃, hmem₃, hregs₃⟩ := lamBranch_exec hw x₃ (A₀ := A₀)
      (C := pathPencil (blowup B d) cs d') (r := d' * MaxMinorFinder.bareiss.rk A₀) (k := k) (K := K) (F := F)
      (PA := PA) (PC := PC) r_beta r_half r_fr r_pa r_pcc r_rd r_k r_dp r_one r_two r_zero hA hC hAb hCb hPb
      (by rw [finEnum_card_fin_prod, finEnum_card_fin_prod]; exact hfit)
    refine WP.of_execWithin hz ?_
    rw [finEnum_card_fin_prod, finEnum_card_fin_prod] at hhi₃
    have hres' : ResRegs w z (incrementFromPath MaxMinorFinder.bareiss A₀ (blowup B d) cs d'
        ((List.range k).map (Nat.cast : ℕ → ℚ))) (z.regs irFrontier) := by
      cases hfl : findLambda MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ))
          (pathPencil (blowup B d) cs d') (d' * MaxMinorFinder.bareiss.rk A₀)
          ((List.range k).map (Nat.cast : ℕ → ℚ)) with
      | none =>
        rw [hfl] at hres
        rw [incrementFromPath_of_not_lt_none _ _ _ hlt hfl]
        exact hres
      | some c =>
        rw [hfl] at hres
        rw [incrementFromPath_of_not_lt_some _ _ _ hlt hfl]
        exact hres
    exact ⟨by rw [finEnum_card_fin_prod, finEnum_card_fin_prod], hres', hlo₃, hhi₃, hmem₃, hregs₃⟩

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- **The pencil step** ([IQS17] Algorithm 2, lines 13–25): the result `incrementFromPath bareiss A₀ (blowup B d) cs d' S`
in the registers. -/
theorem pathBranch_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 384) {p m n d d' k K F PB PA CS : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    {cs : List (Fin p × Fin d × Fin d)}
    (r_beta : y.regs irBeta = radix w) (r_half : y.regs irHalf = w / 2) (r_fr : y.regs irFrontier = F)
    (r_pb : y.regs irPb = PB) (r_d : y.regs irD = d) (r_pa : y.regs irPa = PA) (r_dp : y.regs irDp = d')
    (r_k : y.regs irK = k) (r_csq : y.regs csq = CS) (r_rr : y.regs rr = MaxMinorFinder.bareiss.rk A₀)
    (r_one : y.regs one = 1) (r_two : y.regs two = 2) (r_zero : y.regs zero = 0)
    (hB : RatFamAt w y.mem PB B F) (hA : FMatAt w y.mem PA A₀ F) (hCS : CsListAt y.mem CS cs F)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ K)
    (hCb : ∀ i j, ratBits (pathPencil (blowup B d) cs d' i j) ≤ K)
    (hPb : ∀ c < k, ∀ i j,
      ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • pathPencil (blowup B d) cs d') i j) ≤ K)
    (hfit : Fits w (F + pathAlloc m n d d' k K)) :
    ∃ z, ExecWithin w pathBranch y z (pathTime m n d d' k K) ∧
      ResRegs w z (incrementFromPath MaxMinorFinder.bareiss A₀ (blowup B d) cs d'
        ((List.range k).map (Nat.cast : ℕ → ℚ))) (z.regs irFrontier) ∧
      F ≤ z.regs irFrontier ∧ z.regs irFrontier ≤ F + pathAlloc m n d d' k K ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 384, 203 ≤ q.val → q ≠ irFrontier → q ≠ tag → q ≠ ptr → q ≠ t → q ≠ pcc → q ≠ rkc → q ≠ rd →
        z.regs q = y.regs q := by
  have hal : pathAlloc m n d d' k K = PathPencilW.alloc m n d d' + FinderW.alloc (m * d * d') (n * d * d') K +
      FindLambdaW.alloc (m * d) (n * d) d' k K := rfl
  rw [hal] at hfit ⊢
  obtain ⟨y₁, h₁, hC₁, hrk₁, hrd₁, hlo₁, hhi₁, hmem₁, hregs₁⟩ := pathFront_exec hw y (A₀ := A₀) (cs := cs) r_beta
    r_half r_fr r_pb r_d r_dp r_csq r_rr hB hCS hCb (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs irFrontier = F' := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ v, y₁.regs pcc = v := ⟨_, rfl⟩
  rw [hF₁] at hC₁ hlo₁ hhi₁
  rw [hPC] at hC₁
  have g := fun q (h₁ : 203 ≤ q.val) (h₂ : q ≠ irFrontier) (h₃ : q ≠ pcc) (h₄ : q ≠ rkc) (h₅ : q ≠ rd) =>
    hregs₁ q h₁ h₂ h₃ h₄ h₅
  obtain ⟨z, h₂, hres, hlo₂, hhi₂, hmem₂, hregs₂⟩ := pathBack_exec hw y₁ (B := B) (A₀ := A₀) (cs := cs) (K := K)
    (F := F₁) (PA := PA) (PC := PC)
    (by rw [g irBeta (by decide) (by decide) (by decide) (by decide) (by decide), r_beta])
    (by rw [g irHalf (by decide) (by decide) (by decide) (by decide) (by decide), r_half]) hF₁
    (by rw [g irPa (by decide) (by decide) (by decide) (by decide) (by decide), r_pa])
    (by rw [g irDp (by decide) (by decide) (by decide) (by decide) (by decide), r_dp])
    (by rw [g irK (by decide) (by decide) (by decide) (by decide) (by decide), r_k]) hPC hrk₁ hrd₁
    (by rw [g one (by decide) (by decide) (by decide) (by decide) (by decide), r_one])
    (by rw [g two (by decide) (by decide) (by decide) (by decide) (by decide), r_two])
    (by rw [g zero (by decide) (by decide) (by decide) (by decide) (by decide), r_zero])
    ((hA.mono_mem hmem₁).mono hlo₁) hC₁ hAb hCb hPb (hfit.of_le (by omega))
  refine ⟨z, ExecWithin.mono (ExecWithin.seq h₁ h₂) (by unfold pathTime; omega), hres, by omega, by omega,
    fun a ha => by rw [hmem₂ a (by omega), hmem₁ a ha], fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
  rw [hregs₂ q h₁ h₂ h₃ h₄ h₅, hregs₁ q h₁ h₂ h₆ h₇ h₈]

end IncRankW

end ShortestVectorLIP.WordRAM.IqsW
