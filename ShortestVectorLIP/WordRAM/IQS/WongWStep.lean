import ShortestVectorLIP.WordRAM.IQS.WongWPre
import ShortestVectorLIP.WordRAM.IQS.WongWMap
import ShortestVectorLIP.WordRAM.IQS.BasisListW
import ShortestVectorLIP.WordRAM.IQS.FormsFInc

/-!
# [IQS18] on the word RAM: one step of the second Wong sequence

The rank increment ([IQS18] Thm. 5.1; [IQS17] Algorithm 2, lines 1–6) computes bases of the members `W_k` of the second
Wong sequence of `(A₀, 𝒜)`, `𝒜 = ⟨blowup B d⟩`: `wongGens (k + 1) = basisList (wongNextSpan (wongGens k))`
(`wongGens_succ_eq_wongNextSpan`, `WordRAM/IQS/FormsFInc.lean`), where `wongNextSpan L` is the list of the products
`Aᵢ v`, `i` in the enumeration of the members, `v` running over `L.map pre ++ kerList`. This module computes one step,
`L ↦ basisList (wongNextSpan L)`, on the word RAM. It proves no numbered lemma of the paper.

## The program (`WongStepW`, 176 registers)

1. `PreKerW` (bank `0, …, 159`): `U = L.map pre ++ kerList`;
2. the word array `0, 1, …, p d² − 1` of the index words of all members (`FinEnum.toList`) at the frontier;
3. `MapMulW` (bank `0, …, 146`): `(FinEnum.toList ι).flatMap (fun z => U.map (blowup B d z *ᵥ ·)) = wongNextSpan L`;
4. `BasisListW` (bank `0, …, 137`): its basis list.

## Costs

For `B` of `p` matrices `m × n`, a list of `l` vectors, `N = p d²`, `U` of `l + n d` vectors and entries of at most `K`
bits: `time p m n d l K = PreKerW.time (m d) (n d) l K + 5 N + MapMulW.time m n d N (l + n d) K +
BasisListW.time (m d) (N (l + n d)) K + 40`, and `alloc` likewise.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-- `card (Fin p × Fin d × Fin d) = p d²`. -/
theorem finEnum_card_fin_prod3 (p d : ℕ) : FinEnum.card (Fin p × Fin d × Fin d) = p * (d * d) := by
  rw [finEnum_card_prod, finEnum_card_fin, finEnum_card_fin_prod]

/-- The index word of entry `t` of the enumeration list is `t`. -/
theorem finEnum_equiv_getElem_toList {α : Type*} [FinEnum α] {t : ℕ} (ht : t < (FinEnum.toList α).length) :
    (FinEnum.equiv (FinEnum.toList α)[t] : ℕ) = t := by
  rw [finEnum_getElem_toList, Equiv.apply_symm_apply]

namespace WongStepW

/-! ### Registers and program -/

/-- `PreKerW` input `pq` (bank register). -/
abbrev kPq : Fin 176 := 140
/-- `PreKerW` input `pl` (bank register). -/
abbrev kPl : Fin 176 := 141
/-- `PreKerW` radix (bank register). -/
abbrev kBeta : Fin 176 := 142
/-- `PreKerW` half width (bank register). -/
abbrev kHalf : Fin 176 := 143
/-- `PreKerW` frontier (bank register). -/
abbrev kFrontier : Fin 176 := 144
/-- `PreKerW` output (bank register). -/
abbrev kRes : Fin 176 := 145
/-- `MapMulW` input `pb` (bank register). -/
abbrev mPb : Fin 176 := 128
/-- `MapMulW` input `dd` (bank register). -/
abbrev mDd : Fin 176 := 129
/-- `MapMulW` input `pu` (bank register). -/
abbrev mPu : Fin 176 := 130
/-- `MapMulW` input `pz` (bank register). -/
abbrev mPz : Fin 176 := 131
/-- `MapMulW` input `nz` (bank register). -/
abbrev mNz : Fin 176 := 132
/-- `MapMulW` radix (bank register). -/
abbrev mBeta : Fin 176 := 133
/-- `MapMulW` half width (bank register). -/
abbrev mHalf : Fin 176 := 134
/-- `MapMulW` frontier (bank register). -/
abbrev mFrontier : Fin 176 := 135
/-- `MapMulW` output (bank register). -/
abbrev mRes : Fin 176 := 136
/-- `BasisListW` input `pl` (bank register). -/
abbrev bPl : Fin 176 := 120
/-- `BasisListW` radix (bank register). -/
abbrev bBeta : Fin 176 := 121
/-- `BasisListW` half width (bank register). -/
abbrev bHalf : Fin 176 := 122
/-- `BasisListW` frontier (bank register). -/
abbrev bFrontier : Fin 176 := 123
/-- `BasisListW` output (bank register). -/
abbrev bRes : Fin 176 := 124
/-- Input: the family `B` (`RatFamAt`; preserved). -/
abbrev pb : Fin 176 := 160
/-- Input: the blow-up size `d` (preserved). -/
abbrev dd : Fin 176 := 161
/-- Input: the record `A0DataAt` of `A₀` (preserved). -/
abbrev pq : Fin 176 := 162
/-- Input: the list `L` (`FVecListAt`; preserved). -/
abbrev pl : Fin 176 := 163
/-- The radix (preserved). -/
abbrev beta : Fin 176 := 164
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 176 := 165
/-- The frontier. -/
abbrev frontier : Fin 176 := 166
/-- Output: the basis `basisList (wongNextSpan L)` (`FVecListAt`). -/
abbrev res : Fin 176 := 167
/-- Constant one. -/
abbrev one : Fin 176 := 168
/-- The number `p d²` of members. -/
abbrev nz : Fin 176 := 169
/-- The list `U = L.map pre ++ kerList`. -/
abbrev pu : Fin 176 := 170
/-- The word array of the index words of the members. -/
abbrev pzs : Fin 176 := 171
/-- The loop index. -/
abbrev tt : Fin 176 := 172
/-- Scratch. -/
abbrev t : Fin 176 := 173
/-- Scratch. -/
abbrev s : Fin 176 := 174
/-- The list `wongNextSpan L`. -/
abbrev ps : Fin 176 := 175

/-- **One step of the second Wong sequence on the word RAM**: `U = L.map pre ++ kerList` (`PreKerW`), the index words
`0, …, p d² − 1`, the products (`MapMulW`) and their basis (`BasisListW`). -/
def program : Code .standard 176 := ram[
  one ← #1;
  kPq ← pq; kPl ← pl; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪PreKerW.program.rename (natBank (by norm_num))⟫;
  pu ← kRes; frontier ← kFrontier;
  pzs ← frontier; nz ← *pb; s ← dd * dd; nz ← nz * s; frontier ← pzs + nz; tt ← #0;
  while tt < nz do [ t ← pzs + tt; *t ← tt; tt ← tt + one ];
  mPb ← pb; mDd ← dd; mPu ← pu; mPz ← pzs; mNz ← nz; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MapMulW.program.rename (natBank (by norm_num))⟫;
  ps ← mRes; frontier ← mFrontier;
  bPl ← ps; bBeta ← beta; bHalf ← half; bFrontier ← frontier;
  ⟪BasisListW.program.rename (natBank (by norm_num))⟫;
  res ← bRes; frontier ← bFrontier ]

/-! ### Costs -/

/-- The instruction bound, for `p` matrices `m × n`, blow-up size `d`, a list of `l` vectors and entries of at most `K`
bits. -/
def time (p m n d l K : ℕ) : ℕ :=
  PreKerW.time (m * d) (n * d) l K + 5 * (p * (d * d)) + MapMulW.time m n d (p * (d * d)) (l + n * d) K +
    BasisListW.time (m * d) (p * (d * d) * (l + n * d)) K + 40

/-- The cells allocated at the frontier. -/
def alloc (p m n d l K : ℕ) : ℕ :=
  PreKerW.alloc (m * d) (n * d) l K + p * (d * d) + MapMulW.alloc m n d (p * (d * d)) (l + n * d) K +
    BasisListW.alloc (m * d) (p * (d * d) * (l + n * d)) K + d * d + 1

/-- `time` is monotone. -/
theorem time_mono {p p' m m' n n' d d' l l' K K' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d')
    (hl : l ≤ l') (hK : K ≤ K') : time p m n d l K ≤ time p' m' n' d' l' K' := by
  unfold time
  have hmd : m * d ≤ m' * d' := Nat.mul_le_mul hm hd
  have hnd : n * d ≤ n' * d' := Nat.mul_le_mul hn hd
  have hN : p * (d * d) ≤ p' * (d' * d') := Nat.mul_le_mul hp (Nat.mul_le_mul hd hd)
  have hU : l + n * d ≤ l' + n' * d' := by omega
  have h₁ := PreKerW.time_mono hmd hnd hl hK
  have h₂ := MapMulW.time_mono hm hn hd hN hU hK
  have h₃ := BasisListW.time_mono hmd (Nat.mul_le_mul hN hU) hK
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {p p' m m' n n' d d' l l' K K' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d')
    (hl : l ≤ l') (hK : K ≤ K') : alloc p m n d l K ≤ alloc p' m' n' d' l' K' := by
  unfold alloc
  have hmd : m * d ≤ m' * d' := Nat.mul_le_mul hm hd
  have hnd : n * d ≤ n' * d' := Nat.mul_le_mul hn hd
  have hdd : d * d ≤ d' * d' := Nat.mul_le_mul hd hd
  have hN : p * (d * d) ≤ p' * (d' * d') := Nat.mul_le_mul hp hdd
  have hU : l + n * d ≤ l' + n' * d' := by omega
  have h₁ := PreKerW.alloc_mono hmd hnd hl hK
  have h₂ := MapMulW.alloc_mono hm hn hd hN hU hK
  have h₃ := BasisListW.alloc_mono hmd (Nat.mul_le_mul hN hU) hK
  omega

/-! ### The program -/

variable {p m n d : ℕ}

/-- The invariant of the loop writing the index words, after `j` cells, from the data `y₀` at its start: the registers
other than the index and the scratch, the cells `D + i` (`i < j`) holding `i`, and the other cells. -/
def IotaInv (y₀ : Data 176) (D : ℕ) (j : ℕ) (y : Data 176) : Prop :=
  (∀ q : Fin 176, q ≠ t → q ≠ tt → y.regs q = y₀.regs q) ∧ (∀ i < j, y.mem (D + i) = i) ∧
    (∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = y₀.mem a)

/-- **One index word.** -/
theorem iotaBody_exec {w : ℕ} (y₀ : Data 176) {D N : ℕ} (hpzs : y₀.regs pzs = D) (hone : y₀.regs one = 1)
    (hfit : Fits w (D + N)) (y : Data 176) (hy : IotaInv y₀ D (y.regs tt) y) (hlt : y.regs tt < N) :
    ∃ z, ExecWithin w (ram[ t ← pzs + tt; *t ← tt; tt ← tt + one ]) y z 3 ∧ IotaInv y₀ D (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs tt = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pzs : y.regs pzs = D := by rw [hregs pzs (by decide) (by decide), hpzs]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (D + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => i) hpre hrest rfl
  wram_exec [r_pzs, hj, r_one]
  refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

set_option maxHeartbeats 4000000 in
/-- **One step of the second Wong sequence on the word RAM.** For `w ≥ 2`, a family `B` of `p` rational `m × n`
matrices at `pb` (`RatFamAt`), the record `A0DataAt` of `A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ` at `pq` and a
list `L` of vectors `Fin m × Fin d → ℚ` at `pl` (`FVecListAt`), all below the frontier `f`, `d` in `dd`, `δ`, `adj S`,
the entries of `B`, of the vectors of `L`, of `L.map pre ++ kerList` and of `wongNextSpan L` of at most `K` bits, the
radix in `beta`, `w / 2` in `half`, and the largest address `f + alloc p m n d |L| K` fitting a word, the program
writes the list `basisList (wongNextSpan L)` (`FVecListAt`; for `L = wongGens k` it is `wongGens (k + 1)`) and leaves
its address in `res`, within `time p m n d |L| K` instructions; all new cells lie in `[f, f + alloc p m n d |L| K)`.
Memory below `f`, the radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 176) {K f : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ} {L : List (Fin m × Fin d → ℚ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hB : RatFamAt w x.mem (x.regs pb) B f) (hQ : A0DataAt w x.mem (x.regs pq) A₀ f)
    (hL : FVecListAt w x.mem (x.regs pl) L f) (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K) (hLb : ∀ v ∈ L, ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ u ∈ L.map (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (u j) ≤ K)
    (hSb : ∀ v ∈ wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d) L, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + alloc p m n d L.length K)) :
    ∃ y, ExecWithin w program x y (time p m n d L.length K) ∧
      FVecListAt w y.mem (y.regs res) (MaxMinorFinder.bareiss.basisList (wongNextSpan MaxMinorFinder.bareiss A₀
        (blowup B d) L)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc p m n d L.length K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pb = x.regs pb ∧ y.regs dd = d ∧
      y.regs pq = x.regs pq ∧ y.regs pl = x.regs pl := by
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPB] at hB ⊢
  rw [hPQ] at hQ ⊢
  rw [hPL] at hL ⊢
  have hcα : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hcβ : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  have hcι : FinEnum.card (Fin p × Fin d × Fin d) = p * (d * d) := finEnum_card_fin_prod3 p d
  have hlenι : (FinEnum.toList (Fin p × Fin d × Fin d)).length = p * (d * d) := by
    rw [finEnum_length_toList, hcι]
  have hUlen : (L.map (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀).length =
      L.length + n * d := by
    rw [List.length_append, List.length_map, bareiss_kerList_length, hcβ]
  have hSlen : (wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d) L).length =
      p * (d * d) * (L.length + n * d) := by
    unfold wongNextSpan
    rw [flatMap_map_length, hlenι, hUlen]
  have hal : alloc p m n d L.length K = PreKerW.alloc (m * d) (n * d) L.length K + p * (d * d) +
      MapMulW.alloc m n d (p * (d * d)) (L.length + n * d) K +
      BasisListW.alloc (m * d) (p * (d * d) * (L.length + n * d)) K + d * d + 1 := rfl
  rw [hal] at hfit ⊢
  have hpm : x.mem PB = p := hB.2.1
  have hPBf : PB + 2 + p < f := hB.1
  have hdd2 : Fits w (d * d) := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  -- `U = L.map pre ++ kerList`
  wram_exec [hPQ, hPL, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PreKerW.exec hw (x₁.comap (natBank (k := 160) (n := 176) (by norm_num))) (M := A₀) (L := L)
    (K := K) (f := f)
    (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs kFrontier = f; subst hx₁; wram_simp [hf])
    (by show A0DataAt w x₁.mem (x₁.regs kPq) A₀ f; rw [em₁]; subst hx₁; wram_simp [hPQ]; exact hQ)
    (by show FVecListAt w x₁.mem (x₁.regs kPl) L f; rw [em₁]; subst hx₁; wram_simp [hPL]; exact hL)
    hδb hadjb hLb (hfit.of_le (by rw [hcα, hcβ]; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hU₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs kFrontier = F := ⟨_, rfl⟩
  obtain ⟨PU, hPU⟩ : ∃ q, y₁.regs kRes = q := ⟨_, rfl⟩
  have hU₁' : FVecListAt w y₁.mem PU (L.map (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀)
      F₁ := by rw [← hPU, ← hF₁]; exact hU₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + PreKerW.alloc (m * d) (n * d) L.length K := by
    rw [← hF₁, ← hcα, ← hcβ]; exact hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 176, 160 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs pb = PB ∧ y₁.regs dd = d ∧ y₁.regs pq = PQ ∧ y₁.regs pl = PL ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hPB, hdd, hPQ, hPL, hbeta, hhalf]
  obtain ⟨k₁b, k₁d, k₁q, k₁l, k₁β, k₁h, k₁o⟩ := k₁
  have hpm₁ : y₁.mem PB = p := by rw [hm₁ _ (by omega), hpm]
  have hf₂ : Fits w (p * (d * d)) := hfit.of_le (by omega)
  have hf₃ : Fits w (F₁ + p * (d * d)) := hfit.of_le (by omega)
  -- the index words of all members
  wram_exec [hPU, hF₁, k₁b, hpm₁, k₁d]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀tt : y₀.regs tt = 0 := by subst hy₀; wram_simp
  have y₀r : ∀ q : Fin 176, q ≠ pu → q ≠ frontier → q ≠ pzs → q ≠ nz → q ≠ s → q ≠ tt → y₀.regs q = y₁.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆; subst hy₀; wram_simp
  have y₀pu : y₀.regs pu = PU := by subst hy₀; wram_simp [hPU]
  have y₀fr : y₀.regs frontier = F₁ + p * (d * d) := by subst hy₀; wram_simp [hF₁, hpm₁, k₁b, k₁d]
  have y₀pzs : y₀.regs pzs = F₁ := by subst hy₀; wram_simp [hF₁]
  have y₀nz : y₀.regs nz = p * (d * d) := by subst hy₀; wram_simp [hpm₁, k₁b, k₁d]
  have y₀mem : y₀.mem = y₁.mem := by subst hy₀; rfl
  have y₀one : y₀.regs one = 1 := by
    rw [y₀r one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁o]
  obtain ⟨y₂, hrun₂, ⟨hregs₂, hpre₂, hrest₂⟩, -⟩ := ExecWithin.loop_count (index := tt) (limit := nz)
    (N := p * (d * d)) (T := 3) (body := ram[ t ← pzs + tt; *t ← tt; tt ← tt + one ]) (IotaInv y₀ F₁)
    (fun z hz => by rw [hz.1 nz (by decide) (by decide), y₀nz])
    (iotaBody_exec y₀ y₀pzs y₀one hf₃) (by omega) ⟨fun _ _ _ => rfl, fun i hi => by rw [y₀tt] at hi; omega,
      fun _ _ => rfl⟩
  rw [y₀tt, Nat.sub_zero] at hrun₂
  refine WP.of_execWithin hrun₂ ?_
  have g₂ : ∀ q : Fin 176, q ≠ t → q ≠ tt → y₂.regs q = y₀.regs q := fun q h₁ h₂ => hregs₂ q h₁ h₂
  have z_pb : y₂.regs pb = PB := by
    rw [g₂ pb (by decide) (by decide), y₀r pb (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁b]
  have z_dd : y₂.regs dd = d := by
    rw [g₂ dd (by decide) (by decide), y₀r dd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁d]
  have z_beta : y₂.regs beta = radix w := by
    rw [g₂ beta (by decide) (by decide), y₀r beta (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁β]
  have z_half : y₂.regs half = w / 2 := by
    rw [g₂ half (by decide) (by decide), y₀r half (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁h]
  have z_pu : y₂.regs pu = PU := by rw [g₂ pu (by decide) (by decide), y₀pu]
  have z_pzs : y₂.regs pzs = F₁ := by rw [g₂ pzs (by decide) (by decide), y₀pzs]
  have z_nz : y₂.regs nz = p * (d * d) := by rw [g₂ nz (by decide) (by decide), y₀nz]
  have z_fr : y₂.regs frontier = F₁ + p * (d * d) := by rw [g₂ frontier (by decide) (by decide), y₀fr]
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hrest₂ a (by omega), y₀mem]
  -- the products
  set F₂ := F₁ + p * (d * d) with hF₂def
  have hB₂ : RatFamAt w y₂.mem PB B F₂ :=
    ((hB.mono_mem fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]).mono (by omega))
  have hU₂ : FVecListAt w y₂.mem PU (L.map (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀)
      F₂ := (hU₁'.mono_mem hm₂).mono (by omega)
  have hzs₂ : ∀ (t' : ℕ) (ht : t' < (FinEnum.toList (Fin p × Fin d × Fin d)).length),
      y₂.mem (F₁ + t') = FinEnum.equiv (FinEnum.toList (Fin p × Fin d × Fin d))[t'] := fun t' ht => by
    rw [hpre₂ t' (by rw [hlenι] at ht; exact ht), finEnum_equiv_getElem_toList]
  wram_exec [z_pb, z_dd, z_pu, z_pzs, z_nz, z_beta, z_half, z_fr]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (MapMulW.exec hw (x₃.comap (natBank (k := 147) (n := 176) (by norm_num))) (K := K) (f := F₂) (B := B)
    (zs := FinEnum.toList (Fin p × Fin d × Fin d))
    (U := L.map (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀)
    (by show x₃.regs mBeta = radix w; subst hx₃; wram_simp [z_beta])
    (by show x₃.regs mHalf = w / 2; subst hx₃; wram_simp [z_half])
    (by show x₃.regs mFrontier = F₂; subst hx₃; wram_simp [z_fr])
    (by show x₃.regs mDd = d; subst hx₃; wram_simp [z_dd])
    (by show RatFamAt w x₃.mem (x₃.regs mPb) B F₂; rw [em₃]; subst hx₃; wram_simp [z_pb]; exact hB₂)
    (by show FVecListAt w x₃.mem (x₃.regs mPu) _ F₂; rw [em₃]; subst hx₃; wram_simp [z_pu]; exact hU₂)
    (by show x₃.regs mNz = _; rw [hlenι]; subst hx₃; wram_simp [z_nz])
    (by show ∀ (t' : ℕ) (ht : t' < _), x₃.mem (x₃.regs mPz + t') = _; rw [em₃]; subst hx₃; wram_simp [z_pzs]
        exact hzs₂)
    (by show x₃.regs mPz + _ ≤ F₂; rw [hlenι]; subst hx₃; wram_simp [z_pzs]; omega)
    hBb hUb (by rw [hlenι, hUlen]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hS₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs mFrontier = F := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ q, y₃.regs mRes = q := ⟨_, rfl⟩
  have hS₃' : FVecListAt w y₃.mem PS (wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d) L) F₃ := by
    rw [← hPS, ← hF₃]; exact hS₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + MapMulW.alloc m n d (p * (d * d)) (L.length + n * d) K := by
    rw [← hF₃, ← hlenι, ← hUlen]; exact hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 176, 147 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq => hout₃ q (natBank_ne _ (by omega))
  have k₃ : y₃.regs pb = PB ∧ y₃.regs dd = d ∧ y₃.regs pq = PQ ∧ y₃.regs pl = PL ∧ y₃.regs beta = radix w ∧
      y₃.regs half = w / 2 := by
    have r_pq : y₂.regs pq = PQ := by
      rw [g₂ pq (by decide) (by decide), y₀r pq (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), k₁q]
    have r_pl : y₂.regs pl = PL := by
      rw [g₂ pl (by decide) (by decide), y₀r pl (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), k₁l]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;>
      wram_simp [z_pb, z_dd, r_pq, r_pl, z_beta, z_half]
  obtain ⟨k₃b, k₃d, k₃q, k₃l, k₃β, k₃h⟩ := k₃
  -- the basis
  have hSb' : ∀ v ∈ wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d) L, ∀ j, RatHeightLE K (v j) :=
    fun v hv j => ratHeightLE_of_ratBits_le (hSb v hv j)
  wram_exec [hPS, k₃β, k₃h, hF₃]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (BasisListW.exec hw (x₄.comap (natBank (k := 138) (n := 176) (by norm_num)))
    (L := wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d) L) (b := K) (f := F₃)
    (by show x₄.regs bBeta = radix w; subst hx₄; wram_simp [k₃β])
    (by show x₄.regs bHalf = w / 2; subst hx₄; wram_simp [k₃h])
    (by show x₄.regs bFrontier = F₃; subst hx₄; wram_simp [hF₃])
    (by show FVecListAt w x₄.mem (x₄.regs bPl) _ F₃; rw [em₄]; subst hx₄; wram_simp [hPS]; exact hS₃')
    hSb' (by rw [hcα, hSlen]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hout₄', hlo₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs bFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₄, hR₄⟩ : ∃ q, y₄.regs bRes = q := ⟨_, rfl⟩
  have hres₄ : FVecListAt w y₄.mem R₄ (MaxMinorFinder.bareiss.basisList
      (wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d) L)) F₄ := by
    rw [← hR₄, ← hF₄]; exact hout₄'
  have hlo₄' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₃ + BasisListW.alloc (m * d) (p * (d * d) * (L.length + n * d)) K := by
    rw [← hF₄, ← hcα, ← hSlen]; exact hhi₄
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have g₄ : ∀ q : Fin 176, 138 ≤ q.val → y₄.regs q = x₄.regs q := fun q hq => hout₄ q (natBank_ne _ (by omega))
  have k₄ : y₄.regs pb = PB ∧ y₄.regs dd = d ∧ y₄.regs pq = PQ ∧ y₄.regs pl = PL ∧ y₄.regs beta = radix w ∧
      y₄.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₄ _ (by decide)] <;> subst hx₄ <;>
      wram_simp [k₃b, k₃d, k₃q, k₃l, k₃β, k₃h]
  obtain ⟨k₄b, k₄d, k₄q, k₄l, k₄β, k₄h⟩ := k₄
  wram_exec [hR₄, hF₄]
  refine ⟨?_, by wram_simp; exact hres₄, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by
      wram_simp
      rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha],
    by wram_simp [k₄β], by wram_simp [k₄h], by wram_simp [k₄b], by wram_simp [k₄d], by wram_simp [k₄q],
    by wram_simp [k₄l]⟩
  unfold time
  simp only [hSlen, hUlen, hlenι, hcα, hcβ]
  have e5 : p * (d * d) * (3 + 2) = 5 * (p * (d * d)) := by ring
  rw [e5]
  omega

/-- **One step of the second Wong sequence on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 176 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {K f : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    {L : List (Fin m × Fin d → ℚ)}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hdd : x.regs (g dd) = d) (hB : RatFamAt w x.mem (x.regs (g pb)) B f)
    (hQ : A0DataAt w x.mem (x.regs (g pq)) A₀ f) (hL : FVecListAt w x.mem (x.regs (g pl)) L f)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K) (hLb : ∀ v ∈ L, ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ u ∈ L.map (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (u j) ≤ K)
    (hSb : ∀ v ∈ wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d) L, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + alloc p m n d L.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p m n d L.length K) ∧
      FVecListAt w y.mem (y.regs (g res)) (MaxMinorFinder.bareiss.basisList (wongNextSpan MaxMinorFinder.bareiss A₀
        (blowup B d) L)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc p m n d L.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g dd) = d ∧ y.regs (g pq) = x.regs (g pq) ∧
      y.regs (g pl) = x.regs (g pl) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hB hQ hL hδb hadjb hBb hLb hUb hSb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end WongStepW

end ShortestVectorLIP.WordRAM.IqsW
