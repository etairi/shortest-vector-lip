import ShortestVectorLIP.WordRAM.IQS.ReduceCoeffsParts
import ShortestVectorLIP.WordRAM.IQS.BlowupMat
import ShortestVectorLIP.WordRAM.IQS.FinderW
import ShortestVectorLIP.WordRAM.IQS.BlowupCost

/-!
# [IQS18] on the word RAM, XV: the coefficient reduction of the main loop

The coefficient reduction `reduceCoeffs MaxMinorFinder.bareiss B N X` of a round of the main loop ([IQS18] Lemma 2.1 on
blow-up coefficients, `ShrunkSubspace/IQS/MainLoop.lean`) on the word RAM:
`reduceCoeffs F B N X = unflatCoeffs (dataReduce tf ((List.range (N + 1)).map Nat.cast) (flatCoeffs X))` with the test
`tf c = decide (N ≤ F.rk (Σᵢ Bᵢ ⊗ (unflatCoeffs c)ᵢ))`. It proves no numbered lemma of the paper.

* `CoeffTestW` (`320` registers, the test bank of `DataReduceW.core`): the family `Y = unflatCoeffs c` of the vector of
  pointers at `V` (`PtrFamW`), the blow-up matrix `Σᵢ Bᵢ ⊗ Yᵢ` (`BlowupMatW`), its rank (`FinderW`) and the flag
  `N ≤ rk`. It only allocates, so it satisfies the contract of the core (`coeffTest`).
* `ReduceCoeffsW` (`384` registers): the rationals `0, …, N` in slots (`RatSlotsW`), the table of their addresses
  (`ptrTab_exec`, the program of `AffFillW` with separate bounds on addresses and words), the vector of pointers to the
  entries of `X` (`FlatW`), data reduction with `CoeffTestW` (`DataReduceW.ratCore_exec`) and the output family
  (`PtrFamW`).

The sizes enter as one hypothesis `ReduceCoeffsHyp B N X β b`: the entries of `B` and `X` and the candidates `0, …, N`
have at most `β` bits, and every tested blow-up matrix (coefficients that are original entries of `X` or naturals at
most `N`, `CoeffOk`) has entries of height at most `2 ^ b` (for an integer family `B` and natural coefficients this is
`isIntLE_blowupMatrix_of_mem_reduceCoeffsTrace` of `BoundsBaseLoop`).

## Costs

`CoeffTestW.time p m n D β b = PtrFamW.time p D + BlowupMatW.time p m n D β β + FinderW.time (m D) (n D) b + 30`, with
`CoeffTestW.alloc p m n D β b` cells; `ReduceCoeffsW.time p m n D N β b` is the sum of the parts, the cells allocated
and one more run of the test (its scratch lies above the vector).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open SelMatW (famAlloc famTime famAlloc_mono famTime_mono)

/-! ### Sizes -/

/-- `ratBits k = log₂ k + 2` for a natural number `k`, at most `log₂ N + 2` for `k ≤ N`. -/
theorem rc_ratBits_natCast_le {k N : ℕ} (h : k ≤ N) : ratBits (k : ℚ) ≤ Nat.log 2 N + 2 := by
  unfold ratBits
  rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.log_one_right]
  have := Nat.log_mono_right (b := 2) h
  omega

/-- **The vectors tested by the coefficient reduction**: every coefficient is the original one or a natural number at
most `N` (the candidates `0, …, N`). -/
def CoeffOk {p D : ℕ} (X : Fin p → Matrix (Fin D) (Fin D) ℚ) (N : ℕ) (c : Fin (p * (D * D)) → ℚ) : Prop :=
  ∀ t, c t = flatCoeffs X t ∨ ∃ k : ℕ, k < N + 1 ∧ c t = k

/-- **The size hypothesis of the coefficient reduction**: the entries of `B`, of `X` and the candidates have at most
`β` bits, and every tested blow-up matrix has entries of height at most `2 ^ b`. -/
def ReduceCoeffsHyp {p m n D : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (N : ℕ)
    (X : Fin p → Matrix (Fin D) (Fin D) ℚ) (β b : ℕ) : Prop :=
  (∀ i a a', ratBits (B i a a') ≤ β) ∧ (∀ i j k, ratBits (X i j k) ≤ β) ∧ Nat.log 2 N + 2 ≤ β ∧
    ∀ c, CoeffOk X N c → ∀ x y, RatHeightLE b (blowupMatrix B (unflatCoeffs c) x y)

/-- The original coefficients are tested. -/
theorem coeffOk_flat {p D : ℕ} (X : Fin p → Matrix (Fin D) (Fin D) ℚ) (N : ℕ) : CoeffOk X N (flatCoeffs X) :=
  fun _ => Or.inl rfl

/-- Replacing a coefficient by a candidate keeps a tested vector. -/
theorem coeffOk_update {p D : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ} {N : ℕ} {c : Fin (p * (D * D)) → ℚ}
    (hc : CoeffOk X N c) (j : Fin (p * (D * D))) {k : ℕ} (hk : k < N + 1) :
    CoeffOk X N (Function.update c j (k : ℚ)) := by
  intro t
  by_cases h : t = j
  · subst h
    exact Or.inr ⟨k, hk, Function.update_self _ _ _⟩
  · rw [Function.update_of_ne h]
    exact hc t

/-- The bits of a tested vector. -/
theorem coeffOk_bits {p m n D N β b : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {X : Fin p → Matrix (Fin D) (Fin D) ℚ} (hyp : ReduceCoeffsHyp B N X β b) {c : Fin (p * (D * D)) → ℚ}
    (hc : CoeffOk X N c) (t : Fin (p * (D * D))) : ratBits (c t) ≤ β := by
  rcases hc t with e | ⟨k, hk, e⟩
  · rw [e]; exact hyp.2.1 _ _ _
  · rw [e]; exact (rc_ratBits_natCast_le (Nat.lt_succ_iff.mp hk)).trans hyp.2.2.1

/-- `ReduceCoeffsHyp` is monotone in the bounds. -/
theorem ReduceCoeffsHyp.mono {p m n D N β b β' b' : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {X : Fin p → Matrix (Fin D) (Fin D) ℚ} (hyp : ReduceCoeffsHyp B N X β b) (hβ : β ≤ β') (hb : b ≤ b') :
    ReduceCoeffsHyp B N X β' b' :=
  ⟨fun i a a' => (hyp.1 i a a').trans hβ, fun i j k => (hyp.2.1 i j k).trans hβ, hyp.2.2.1.trans hβ,
    fun c hc x y => (hyp.2.2.2 c hc x y).mono hb⟩

/-! ### The test -/

namespace CoeffTestW

/-- Role: the family `B` (`RatFamAt`). -/
abbrev ctPb : Fin 320 := 304
/-- Role: the base `V` of the vector of pointers. -/
abbrev ctV : Fin 320 := 305
/-- Role: `p`. -/
abbrev ctNp : Fin 320 := 306
/-- Role: `D`. -/
abbrev ctD : Fin 320 := 307
/-- Role: the threshold `N`. -/
abbrev ctN : Fin 320 := 308
/-- Role: the radix. -/
abbrev ctBeta : Fin 320 := 309
/-- Role: `w / 2`. -/
abbrev ctHalf : Fin 320 := 310
/-- `PtrFamW` bank: the frontier. -/
abbrev pfFr : Fin 320 := 0
/-- `PtrFamW` bank: the family. -/
abbrev pfRes : Fin 320 := 1
/-- `PtrFamW` bank: the rows. -/
abbrev pfNr : Fin 320 := 4
/-- `PtrFamW` bank: the columns. -/
abbrev pfNc : Fin 320 := 5
/-- `PtrFamW` bank: `p`. -/
abbrev pfNp : Fin 320 := 15
/-- `PtrFamW` bank: the vector. -/
abbrev pfV : Fin 320 := 23
/-- `BlowupMatW` bank: the family `B`. -/
abbrev bmPb : Fin 320 := 90
/-- `BlowupMatW` bank: the coefficients. -/
abbrev bmPx : Fin 320 := 91
/-- `BlowupMatW` bank: the radix. -/
abbrev bmBeta : Fin 320 := 92
/-- `BlowupMatW` bank: `w / 2`. -/
abbrev bmHalf : Fin 320 := 93
/-- `BlowupMatW` bank: the frontier. -/
abbrev bmFr : Fin 320 := 94
/-- `BlowupMatW` bank: the matrix. -/
abbrev bmRes : Fin 320 := 95
/-- `FinderW` bank: the matrix. -/
abbrev fwPm : Fin 320 := 111
/-- `FinderW` bank: the radix. -/
abbrev fwBeta : Fin 320 := 112
/-- `FinderW` bank: `w / 2`. -/
abbrev fwHalf : Fin 320 := 113
/-- `FinderW` bank: the frontier. -/
abbrev fwFr : Fin 320 := 114
/-- `FinderW` bank: the rank. -/
abbrev fwRk : Fin 320 := 116
/-- The family `Y`. -/
abbrev uY : Fin 320 := 290
/-- The frontier after `Y`. -/
abbrev uF1 : Fin 320 := 291
/-- The blow-up matrix. -/
abbrev uA : Fin 320 := 292
/-- The frontier after the matrix. -/
abbrev uF2 : Fin 320 := 293
/-- The rank. -/
abbrev uRk : Fin 320 := 294

/-- The bank of `PtrFamW`. -/
theorem h40 : 40 ≤ 320 := by norm_num
/-- The bank of `BlowupMatW` and `FinderW`. -/
theorem h120 : 120 ≤ 320 := by norm_num

/-- **The rank test of the coefficient reduction**: `N ≤ rk (Σᵢ Bᵢ ⊗ Yᵢ)` for the family `Y` of the vector of pointers
at `V`. -/
def program : Code .standard 320 := ram[
  pfFr ← tsFrontier; pfNp ← ctNp; pfNr ← ctD; pfNc ← ctD; pfV ← ctV;
  ⟪PtrFamW.program.rename (natBank h40)⟫;
  uY ← pfRes; uF1 ← pfFr;
  bmPb ← ctPb; bmPx ← uY; bmBeta ← ctBeta; bmHalf ← ctHalf; bmFr ← uF1;
  ⟪BlowupMatW.program.rename (natBank h120)⟫;
  uA ← bmRes; uF2 ← bmFr;
  fwPm ← uA; fwBeta ← ctBeta; fwHalf ← ctHalf; fwFr ← uF2;
  ⟪FinderW.program.rename (natBank h120)⟫;
  uRk ← fwRk;
  if uRk < ctN then [ tsFlag ← #0 ] else [ tsFlag ← #1 ] ]

/-- The instruction bound. -/
def time (p m n D β b : ℕ) : ℕ :=
  PtrFamW.time p D + BlowupMatW.time p m n D β β + FinderW.time (m * D) (n * D) b + 30

/-- The cells allocated at the frontier (an upper bound). -/
def alloc (p m n D β b : ℕ) : ℕ :=
  famAlloc p D D + BlowupMatW.alloc p m n D β β + FinderW.alloc (m * D) (n * D) b

set_option maxHeartbeats 4000000 in
/-- **The rank test on the word RAM.** For the family `B` at `PB` (below the frontier `F`), the vector at `V` of pointers
to the rationals `c t` (below `F`, `V + p D² ≤ F`), entries of `B` and `c` of at most `β` bits and a blow-up matrix with
entries of height at most `2 ^ b`, the program sets the flag to `1` iff `N ≤ rk (Σᵢ Bᵢ ⊗ (unflatCoeffs c)ᵢ)`, within
`time p m n D β b` instructions. It only allocates: memory below `F` is unchanged, and so are the registers from `295`
on except the flag (the roles). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 320) {p m n D N β b F PB V : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {c : Fin (p * (D * D)) → ℚ}
    (hbeta : x.regs ctBeta = radix w) (hhalf : x.regs ctHalf = w / 2) (hf : x.regs tsFrontier = F)
    (hpb : x.regs ctPb = PB) (hv : x.regs ctV = V) (hnp : x.regs ctNp = p) (hdr : x.regs ctD = D)
    (hnr : x.regs ctN = N) (hB : RatFamAt w x.mem PB B F) (hVF : V + p * (D * D) ≤ F)
    (hc : ∀ t : Fin (p * (D * D)), RatAt w x.mem (x.mem (V + t)) (c t) F)
    (hBb : ∀ i a a', ratBits (B i a a') ≤ β) (hcb : ∀ t, ratBits (c t) ≤ β)
    (hH : ∀ x y, RatHeightLE b (blowupMatrix B (unflatCoeffs c) x y))
    (hfit : Fits w (F + alloc p m n D β b)) :
    ∃ y, ExecWithin w program x y (time p m n D β b) ∧
      y.regs tsFlag = (decide (N ≤ MaxMinorFinder.bareiss.rk (blowupMatrix B (unflatCoeffs c)))).toNat ∧
      (∀ a < F, y.mem a = x.mem a) ∧ ∀ j : Fin 320, 295 ≤ j.val → j ≠ tsFlag → y.regs j = x.regs j := by
  have hal : alloc p m n D β b = famAlloc p D D + BlowupMatW.alloc p m n D β β +
      FinderW.alloc (m * D) (n * D) b := rfl
  rw [hal] at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hf, hnp, hdr, hv]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 320, 40 ≤ j.val → x₁.regs j = x.regs j := fun j hj => by
    have n₁ : j ≠ pfFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ pfNp := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ pfNr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ pfNc := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ pfV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have e₁ : x₁.regs pfFr = F := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs pfNp = p := by subst hx₁; wram_simp [hnp]
  have e₃ : x₁.regs pfNr = D := by subst hx₁; wram_simp [hdr]
  have e₄ : x₁.regs pfNc = D := by subst hx₁; wram_simp [hdr]
  have e₅ : x₁.regs pfV = V := by subst hx₁; wram_simp [hv]
  have hc₁ : ∀ t : Fin (p * (D * D)), RatAt w x₁.mem (x₁.mem (V + t)) (c t) F := by rw [hm₁]; exact hc
  wram_call (PtrFamW.exec (x₁.comap (natBank h40)) (F := F) (p := p) (D := D) (V := V) (c := c) e₁ e₂ e₃ e₄ e₅
    hVF hc₁ (hfit.of_le (by omega))) renamed (natBank_injective _) with y₁ ⟨⟨hfam₁, hlo₁, hhi₁, hmem₁⟩, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ v, y₁.regs pfRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs pfFr = v := ⟨_, rfl⟩
  have hfam : RatFamAt w y₁.mem PY (unflatCoeffs c) F₁ := by rw [← hPY, ← hF₁]; exact hfam₁
  have hlo : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi : F₁ ≤ F + famAlloc p D D := by rw [← hF₁]; exact hhi₁
  have hm₁' : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by
    rw [show y₁.mem a = x₁.mem a from hmem₁ a ha, hm₁]
  have k₁' : ∀ j : Fin 320, 40 ≤ j.val → y₁.regs j = x.regs j := fun j hj => by
    rw [hout₁ j (natBank_ne _ hj), k₁ j hj]
  have y₁pb : y₁.regs ctPb = PB := by rw [k₁' ctPb (by decide), hpb]
  have y₁β : y₁.regs ctBeta = radix w := by rw [k₁' ctBeta (by decide), hbeta]
  have y₁h : y₁.regs ctHalf = w / 2 := by rw [k₁' ctHalf (by decide), hhalf]
  wram_exec [hPY, hF₁, y₁pb, y₁β, y₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : ∀ j : Fin 320, 120 ≤ j.val → j ≠ uY → j ≠ uF1 → x₂.regs j = y₁.regs j := fun j hj n₆ n₇ => by
    have n₁ : j ≠ bmPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bmPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bmBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bmHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bmFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have x₂Y : x₂.regs uY = PY := by subst hx₂; wram_simp [hPY]
  have x₂F1 : x₂.regs uF1 = F₁ := by subst hx₂; wram_simp [hF₁]
  have hBF : RatFamAt w y₁.mem PB B F₁ := (hB.mono_mem fun a ha => hm₁' a ha).mono hlo
  have hcb' : ∀ i j k, ratBits (unflatCoeffs c i j k) ≤ β := fun i j k => by
    simp only [unflatCoeffs, Matrix.of_apply]; exact hcb _
  wram_call (BlowupMatW.exec_rename (natBank h120) (natBank_injective _) hw x₂ (B := B) (X := unflatCoeffs c)
    (f := F₁) (β := β) (ℓ := β) (by subst hx₂; wram_simp [y₁β]) (by subst hx₂; wram_simp [y₁h])
    (by subst hx₂; wram_simp [hF₁])
    (by
      have e : x₂.regs (natBank h120 BlowupMatW.pB) = PB := by subst hx₂; wram_simp [y₁pb]
      rw [e, hm₂]; exact hBF)
    (by
      have e : x₂.regs (natBank h120 BlowupMatW.pX) = PY := by subst hx₂; wram_simp [hPY]
      rw [e, hm₂]; exact hfam)
    hBb (fun i a a' => (iqs_ratDigits_le_ratBits hw _).trans (hBb i a a')) hcb'
    (fun i a a' => (iqs_ratDigits_le_ratBits hw _).trans (hcb' i a a')) (hfit.of_le (by omega)))
    with y₂ ⟨hA₂, -, hlo₂, hhi₂, hmem₂, -, -, -, -, hout₂⟩
  obtain ⟨PA, hPA⟩ : ∃ v, y₂.regs (natBank h120 BlowupMatW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (natBank h120 BlowupMatW.frontier) = v := ⟨_, rfl⟩
  have hA : FMatAt w y₂.mem PA (blowupMatrix B (unflatCoeffs c)) F₂ := by rw [← hPA, ← hF₂]; exact hA₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + BlowupMatW.alloc p m n D β β := by rw [← hF₂]; exact hhi₂
  have k₂' : ∀ j : Fin 320, 120 ≤ j.val → j ≠ uY → j ≠ uF1 → y₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    rw [hout₂ j fun i => natBank_ne _ hj i, k₂ j hj n₁ n₂]
  have y₂β : y₂.regs ctBeta = radix w := by rw [k₂' ctBeta (by decide) (by decide) (by decide), y₁β]
  have y₂h : y₂.regs ctHalf = w / 2 := by rw [k₂' ctHalf (by decide) (by decide) (by decide), y₁h]
  have hPA' : y₂.regs bmRes = PA := hPA
  have hF₂' : y₂.regs bmFr = F₂ := hF₂
  wram_exec [hPA', hF₂', y₂β, y₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have hm₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have k₃ : ∀ j : Fin 320, 120 ≤ j.val → j ≠ uA → j ≠ uF2 → x₃.regs j = y₂.regs j := fun j hj n₅ n₆ => by
    have n₁ : j ≠ fwPm := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ fwBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ fwHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ fwFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₃; wram_simp
  have hcardR : FinEnum.card (Fin m × Fin D) = m * D := finEnum_card_fin_prod m D
  have hcardC : FinEnum.card (Fin n × Fin D) = n * D := finEnum_card_fin_prod n D
  wram_call (FinderW.exec_rename (natBank h120) (natBank_injective _) hw x₃ (M := blowupMatrix B (unflatCoeffs c))
    (b := b) (f := F₂) (by subst hx₃; wram_simp [y₂β]) (by subst hx₃; wram_simp [y₂h])
    (by subst hx₃; wram_simp [hF₂'])
    (by
      have e : x₃.regs (natBank h120 FinderW.pm) = PA := by subst hx₃; wram_simp [hPA']
      rw [e, hm₃]; exact hA)
    hH (by rw [hcardR, hcardC]; exact hfit.of_le (by omega)))
    with y₃ ⟨-, hrk₃, -, -, hmem₃, -, -, -, hout₃⟩
  have hrk : y₃.regs fwRk = MaxMinorFinder.bareiss.rk (blowupMatrix B (unflatCoeffs c)) := by
    rw [FinderW.rk_eq] at hrk₃; exact hrk₃
  have k₃' : ∀ j : Fin 320, 120 ≤ j.val → j ≠ uY → j ≠ uF1 → j ≠ uA → j ≠ uF2 → y₃.regs j = x.regs j :=
    fun j hj n₁ n₂ n₃ n₄ => by
      rw [hout₃ j fun i => natBank_ne _ hj i, k₃ j hj n₃ n₄, k₂' j hj n₁ n₂, k₁' j (by omega)]
  have y₃N : y₃.regs ctN = N := by
    rw [k₃' ctN (by decide) (by decide) (by decide) (by decide) (by decide), hnr]
  have hT : time p m n D β b = PtrFamW.time p D + BlowupMatW.time p m n D β β +
      FinderW.time (m * D) (n * D) b + 30 := rfl
  have hmem : ∀ a < F, y₃.mem a = x.mem a := fun a ha => by
    rw [hmem₃ a (by omega), hm₃, hmem₂ a (by omega), hm₂, hm₁' a ha]
  have hFT : FinderW.time (FinEnum.card (Fin m × Fin D)) (FinEnum.card (Fin n × Fin D)) b =
      FinderW.time (m * D) (n * D) b := by rw [hcardR, hcardC]
  by_cases hlt : MaxMinorFinder.bareiss.rk (blowupMatrix B (unflatCoeffs c)) < N
  · wram_exec [hrk, y₃N, hlt]
    refine ⟨?_, fun a ha => by wram_simp; exact hmem a ha, fun j hj hjf => ?_⟩
    · wram_simp
      simp [Nat.not_le.mpr hlt]
    · have n₀ : j ≠ uRk := fun e => by rw [e] at hj; exact absurd hj (by decide)
      wram_simp
      exact k₃' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide))
  · wram_exec [hrk, y₃N, hlt]
    refine ⟨?_, fun a ha => by wram_simp; exact hmem a ha, fun j hj hjf => ?_⟩
    · wram_simp
      simp [Nat.not_lt.mp hlt]
    · have n₀ : j ≠ uRk := fun e => by rw [e] at hj; exact absurd hj (by decide)
      wram_simp
      exact k₃' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide))

/-- `CoeffTestW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 320 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {p m n D N β b F PB V : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {c : Fin (p * (D * D)) → ℚ}
    (hbeta : x.regs (g ctBeta) = radix w) (hhalf : x.regs (g ctHalf) = w / 2) (hf : x.regs (g tsFrontier) = F)
    (hpb : x.regs (g ctPb) = PB) (hv : x.regs (g ctV) = V) (hnp : x.regs (g ctNp) = p) (hdr : x.regs (g ctD) = D)
    (hnr : x.regs (g ctN) = N) (hB : RatFamAt w x.mem PB B F) (hVF : V + p * (D * D) ≤ F)
    (hc : ∀ t : Fin (p * (D * D)), RatAt w x.mem (x.mem (V + t)) (c t) F)
    (hBb : ∀ i a a', ratBits (B i a a') ≤ β) (hcb : ∀ t, ratBits (c t) ≤ β)
    (hH : ∀ x y, RatHeightLE b (blowupMatrix B (unflatCoeffs c) x y))
    (hfit : Fits w (F + alloc p m n D β b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p m n D β b) ∧
      y.regs (g tsFlag) = (decide (N ≤ MaxMinorFinder.bareiss.rk (blowupMatrix B (unflatCoeffs c)))).toNat ∧
      (∀ a < F, y.mem a = x.mem a) ∧ (∀ j : Fin 320, 295 ≤ j.val → j ≠ tsFlag → y.regs (g j) = x.regs (g j)) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃⟩, hframe⟩ := ExecWithin.rename_post hg
    (exec hw (x.comap g) hbeta hhalf hf hpb hv hnp hdr hnr hB hVF hc hBb hcb hH hfit)
  exact ⟨y, hy, h₁, h₂, h₃, hframe⟩

/-- **`time` is monotone** in all its arguments. -/
theorem time_mono {p m n D β b p' m' n' D' β' b' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hD : D ≤ D')
    (hβ : β ≤ β') (hb : b ≤ b') : time p m n D β b ≤ time p' m' n' D' β' b' := by
  unfold time PtrFamW.time
  have h1 := famTime_mono hp hD hD (le_refl 6)
  have h2 := BlowupMatW.time_mono hp hm hn hD hβ hβ
  have h3 := FinderW.time_mono (Nat.mul_le_mul hm hD) (Nat.mul_le_mul hn hD) hb
  omega

/-- **`alloc` is monotone** in all its arguments. -/
theorem alloc_mono {p m n D β b p' m' n' D' β' b' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hD : D ≤ D')
    (hβ : β ≤ β') (hb : b ≤ b') : alloc p m n D β b ≤ alloc p' m' n' D' β' b' := by
  unfold alloc
  have h1 := famAlloc_mono hp hD hD
  have h2 := BlowupMatW.alloc_mono hp hm hn hD hβ hβ
  have h3 := FinderW.alloc_mono (Nat.mul_le_mul hm hD) (Nat.mul_le_mul hn hD) hb
  omega

end CoeffTestW

/-! ### The coefficient reduction -/

namespace ReduceCoeffsW

/-- Role: the family `B` (`RatFamAt`). -/
abbrev rcPb : Fin 384 := 368
/-- Role: the bound `N` of the candidates. -/
abbrev rcN : Fin 384 := 369
/-- Role: the coefficients `X` (`RatFamAt`). -/
abbrev rcPx : Fin 384 := 370
/-- Role: the radix. -/
abbrev rcBeta : Fin 384 := 371
/-- Role: `w / 2`. -/
abbrev rcHalf : Fin 384 := 372
/-- Role: the frontier. -/
abbrev rcFrontier : Fin 384 := 373
/-- Role (output): the family `reduceCoeffs MaxMinorFinder.bareiss B N X` (`RatFamAt`). -/
abbrev rcRes : Fin 384 := 374
/-- `AffFillW` bank: the base. -/
abbrev bfA : Fin 384 := 0
/-- `AffFillW` bank: the count. -/
abbrev bfK : Fin 384 := 1
/-- `AffFillW` bank: the first word. -/
abbrev bfV : Fin 384 := 2
/-- `AffFillW` bank: the step. -/
abbrev bfS : Fin 384 := 3
/-- `RatSlotsW` bank: the base. -/
abbrev bsA : Fin 384 := 10
/-- `RatSlotsW` bank: the count. -/
abbrev bsK : Fin 384 := 11
/-- `RatSlotsW` bank: the radix. -/
abbrev bsBeta : Fin 384 := 12
/-- `FlatW` bank: the family. -/
abbrev flPx : Fin 384 := 0
/-- `FlatW` bank: the vector. -/
abbrev flV : Fin 384 := 1
/-- `FlatW` bank: the length. -/
abbrev flQ : Fin 384 := 2
/-- `FlatW` bank: `D²`. -/
abbrev flDD : Fin 384 := 3
/-- Core bank: the vector. -/
abbrev bdV : Fin 384 := 320
/-- Core bank: its length. -/
abbrev bdQ : Fin 384 := 321
/-- Core bank: the table. -/
abbrev bdT : Fin 384 := 322
/-- Core bank: the number of candidates. -/
abbrev bdN : Fin 384 := 323
/-- Core bank: the frontier of the tests. -/
abbrev bdFr : Fin 384 := 324
/-- Test bank: the family `B`. -/
abbrev btPb : Fin 384 := 304
/-- Test bank: the vector. -/
abbrev btV : Fin 384 := 305
/-- Test bank: `p`. -/
abbrev btNp : Fin 384 := 306
/-- Test bank: `D`. -/
abbrev btD : Fin 384 := 307
/-- Test bank: the threshold. -/
abbrev btN : Fin 384 := 308
/-- Test bank: the radix. -/
abbrev btBeta : Fin 384 := 309
/-- Test bank: `w / 2`. -/
abbrev btHalf : Fin 384 := 310
/-- `PtrFamW` bank: the frontier. -/
abbrev bpFr : Fin 384 := 0
/-- `PtrFamW` bank: the family. -/
abbrev bpRes : Fin 384 := 1
/-- `PtrFamW` bank: the rows. -/
abbrev bpNr : Fin 384 := 4
/-- `PtrFamW` bank: the columns. -/
abbrev bpNc : Fin 384 := 5
/-- `PtrFamW` bank: `p`. -/
abbrev bpNp : Fin 384 := 15
/-- `PtrFamW` bank: the vector. -/
abbrev bpV : Fin 384 := 23
/-- Constant one. -/
abbrev uOne : Fin 384 := 352
/-- Constant nine. -/
abbrev uNine : Fin 384 := 353
/-- `p`. -/
abbrev uP : Fin 384 := 354
/-- `D`. -/
abbrev uD : Fin 384 := 355
/-- `D²`. -/
abbrev uDD : Fin 384 := 356
/-- `q = p D²`. -/
abbrev uQ : Fin 384 := 357
/-- `K = N + 1`. -/
abbrev uK : Fin 384 := 358
/-- The slots `A`. -/
abbrev uA : Fin 384 := 359
/-- The table `T = A + 9 K`. -/
abbrev uT : Fin 384 := 360
/-- The vector `V = T + K`. -/
abbrev uV : Fin 384 := 361
/-- The frontier `Fr = V + q` of the tests. -/
abbrev uFr : Fin 384 := 362
/-- Scratch. -/
abbrev uTmp : Fin 384 := 363
/-- Scratch. -/
abbrev uS : Fin 384 := 364

/-- The bank of `AffFillW`. -/
theorem h8 : 8 ≤ 384 := by norm_num
/-- The bank of `FlatW`. -/
theorem h16 : 16 ≤ 384 := by norm_num
/-- The bank of `RatSlotsW`. -/
theorem h24 : 24 ≤ 384 := by norm_num
/-- The bank of `PtrFamW`. -/
theorem h40 : 40 ≤ 384 := by norm_num
/-- The bank of the core. -/
theorem h352 : 352 ≤ 384 := by norm_num

/-! ### The table of addresses -/

/-- `AffFillW.body` with separate bounds on the addresses and on the words. -/
theorem ptrTab_body_exec {w : ℕ} (x₀ : Data 8) {A K a b : ℕ} (hfA : Fits w (A + K)) (hfa : Fits w (a + b * K))
    (y : Data 8) (hy : AffFillW.P x₀ A K a b (y.regs AffFillW.fI) y) (hlt : y.regs AffFillW.fI < K) :
    ∃ z, ExecWithin w AffFillW.body y z 4 ∧ AffFillW.P x₀ A K a b (y.regs AffFillW.fI + 1) z ∧
      z.regs AffFillW.fI = y.regs AffFillW.fI + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs AffFillW.fI = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hK, hS, hO, hP, hV, hcells, hrest⟩ := hy
  have hb : b * (i + 1) ≤ b * K := Nat.mul_le_mul_left b hlt
  have hbi : b * (i + 1) = b * i + b := by ring
  have hf₁ : Fits w (a + b * i + b) := hfa.of_le (by omega)
  have hf₂ : Fits w (A + i + 1) := hfA.of_le (by omega)
  have hf₃ : Fits w (i + 1) := hfA.of_le (by omega)
  unfold AffFillW.body
  wram_exec [hK, hS, hO, hP, hV, hi]
  refine ⟨⟨by wram_simp [hK], by wram_simp [hS], by wram_simp [hO], by wram_simp; omega,
    by wram_simp; rw [hbi]; omega, fun k hk => ?_, fun c hc => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · have n : A + k ≠ A + i := by omega
      wram_simp
      exact hcells k hk'
    · wram_simp
  · have n : c ≠ A + i := by omega
    wram_simp
    exact hrest c (by omega)

/-- **The table of the addresses `a, a + b, …, a + (K − 1) b`** (the program of `AffFillW`), with separate bounds on the
addresses `A + K` and on the words `a + b K`. -/
theorem ptrTab_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 8) {A K a b : ℕ} (hA : x.regs AffFillW.fA = A)
    (hK : x.regs AffFillW.fK = K) (hV : x.regs AffFillW.fV = a) (hS : x.regs AffFillW.fS = b)
    (hfA : Fits w (A + K)) (hfa : Fits w (a + b * K)) :
    ∃ y, ExecWithin w AffFillW.program x y (AffFillW.time K) ∧ (∀ k < K, y.mem (A + k) = a + b * k) ∧
      ∀ c, ¬(A ≤ c ∧ c < A + K) → y.mem c = x.mem c := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hfA' : Fits w A := hfA.of_le (by omega)
  unfold AffFillW.program
  wram_exec [hA]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have x₀I : x₀.regs AffFillW.fI = 0 := by subst hx₀; wram_simp
  have hP₀ : AffFillW.P x₀ A K a b 0 x₀ := by
    refine ⟨by subst hx₀; wram_simp [hK], by subst hx₀; wram_simp [hS], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hA], by subst hx₀; wram_simp [hV]; omega, fun k hk => absurd hk (by omega),
      fun c _ => rfl⟩
  have hP₀' : AffFillW.P x₀ A K a b (x₀.regs AffFillW.fI) x₀ := by rw [x₀I]; exact hP₀
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := AffFillW.fI) (limit := AffFillW.fK) (N := K) (T := 4)
    (body := AffFillW.body) (AffFillW.P x₀ A K a b) (fun y hy => hy.1)
    (fun y hy hlt => ptrTab_body_exec x₀ hfA hfa y hy hlt) (by rw [x₀I]; omega) hP₀'
  rw [x₀I, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨-, -, -, -, -, hcells, hrest⟩ := hPy
  refine ⟨by unfold AffFillW.time; omega, hcells, fun c hc => by rw [hrest c hc, hm₀]⟩

/-! ### The program -/

/-- The sizes: `p` (from the header of `B`), `D` (from the header of `X`), `D²`, `q = p D²`, `K = N + 1`, and the base
`A = F` of the slots. -/
def setupCode : Code .standard 384 := ram[
  uP ← *rcPb; uS ← rcPx + uOne; uD ← *uS; uDD ← uD * uD; uQ ← uP * uDD; uK ← rcN + uOne; uA ← rcFrontier ]

/-- The slots of `0, …, N`, the table of their addresses and the vector of pointers to the entries of `X`. -/
def phaseA : Code .standard 384 := ram[
  bsA ← uA; bsK ← uK; bsBeta ← rcBeta;
  ⟪RatSlotsW.program.rename (natBank h24)⟫;
  uTmp ← uNine * uK; uT ← uA + uTmp;
  bfA ← uT; bfK ← uK; bfV ← uA; bfS ← uNine;
  ⟪AffFillW.program.rename (natBank h8)⟫;
  uV ← uT + uK;
  flPx ← rcPx; flV ← uV; flQ ← uQ; flDD ← uDD;
  ⟪FlatW.program.rename (natBank h16)⟫;
  uFr ← uV + uQ ]

/-- Data reduction with the rank test, and the output family. -/
def phaseB : Code .standard 384 := ram[
  bdV ← uV; bdQ ← uQ; bdT ← uT; bdN ← uK; bdFr ← uFr;
  btPb ← rcPb; btV ← uV; btNp ← uP; btD ← uD; btN ← rcN; btBeta ← rcBeta; btHalf ← rcHalf;
  ⟪(DataReduceW.core CoeffTestW.program).rename (natBank h352)⟫;
  bpFr ← uFr; bpNp ← uP; bpNr ← uD; bpNc ← uD; bpV ← uV;
  ⟪PtrFamW.program.rename (natBank h40)⟫;
  rcRes ← bpRes; rcFrontier ← bpFr ]

/-- **The coefficient reduction `reduceCoeffs MaxMinorFinder.bareiss B N X` on the word RAM.** -/
def program : Code .standard 384 := ram[
  uOne ← #1; uNine ← #9; ⟪setupCode⟫; ⟪phaseA⟫; ⟪phaseB⟫ ]

/-! ### The cost -/

/-- The instruction bound of the parts. -/
def partsTime (p m n D N β b : ℕ) : ℕ :=
  RatSlotsW.time (N + 1) + AffFillW.time (N + 1) + FlatW.time (p * (D * D)) +
    DataReduceW.time (p * (D * D)) (N + 1) (CoeffTestW.time p m n D β b) + PtrFamW.time p D

/-- The cells allocated (an upper bound), with the scratch of one test. -/
def cells (p m n D N β b : ℕ) : ℕ :=
  10 * (N + 1) + 9 + p * (D * D) + famAlloc p D D + CoeffTestW.alloc p m n D β b

/-- **The instruction bound of `ReduceCoeffsW`** (also the cell bound). -/
def time (p m n D N β b : ℕ) : ℕ := partsTime p m n D N β b + cells p m n D N β b + 60

/-! ### The setup -/

/-- The registers written by the setup. -/
def setupRegs : List (Fin 384) := [uP, uS, uD, uDD, uQ, uK, uA]

set_option maxHeartbeats 1000000 in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (x : Data 384) {p D N F PB PX T : ℕ} (hpb : x.regs rcPb = PB)
    (hpx : x.regs rcPx = PX) (hn : x.regs rcN = N) (hf : x.regs rcFrontier = F) (hone : x.regs uOne = 1)
    (hp : x.mem PB = p) (hD : x.mem (PX + 1) = D) (hPX : PX + 1 ≤ F)
    (hT : D * D + p * (D * D) + N + 1 ≤ T) (hfit : Fits w (F + T)) :
    ∃ y, ExecWithin w setupCode x y 7 ∧ y.regs uP = p ∧ y.regs uD = D ∧ y.regs uDD = D * D ∧
      y.regs uQ = p * (D * D) ∧ y.regs uK = N + 1 ∧ y.regs uA = F ∧ y.mem = x.mem ∧
      ∀ j : Fin 384, j ∉ setupRegs → y.regs j = x.regs j := by
  have hf₁ : Fits w (PX + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (D * D) := hfit.of_le (by omega)
  have hf₃ : Fits w (p * (D * D)) := hfit.of_le (by omega)
  have hf₄ : Fits w (N + 1) := hfit.of_le (by omega)
  unfold setupCode
  wram_exec [hpb, hp, hpx, hone, hD, hn, hf]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun j hj => ?_⟩
  simp only [setupRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := hj
  wram_simp

/-! ### The slots, the table and the vector -/

/-- The registers written by `phaseA` (besides the banks below `352`). -/
def regsA : List (Fin 384) := [uTmp, uT, uV, uFr]

set_option maxHeartbeats 4000000 in
/-- **The slots, the table and the vector**, from the frontier `F`: the rationals `0, …, K − 1` at `F + 9 k`, their
addresses at `T = F + 9 K`, and at `V = T + K` the pointers to the entries `flatCoeffs X t` of `X`. -/
theorem phaseA_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 384) {p D F K PX : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hA : x.regs uA = F) (hK : x.regs uK = K) (hQ : x.regs uQ = p * (D * D)) (hDD : x.regs uDD = D * D)
    (hNine : x.regs uNine = 9) (hpx : x.regs rcPx = PX) (hbeta : x.regs rcBeta = radix w)
    (hX : RatFamAt w x.mem PX X F) (hfit : Fits w (F + 10 * K + 9 + p * (D * D) + 3)) :
    ∃ y, ExecWithin w phaseA x y (RatSlotsW.time K + AffFillW.time K + FlatW.time (p * (D * D)) + 20) ∧
      y.regs uT = F + 9 * K ∧ y.regs uV = F + 9 * K + K ∧ y.regs uFr = F + 9 * K + K + p * (D * D) ∧
      (∀ k < K, RatAt w y.mem (F + 9 * k) (k : ℚ) (F + 9 * K)) ∧
      (∀ k < K, y.mem (F + 9 * K + k) = F + 9 * k) ∧
      (∀ t : Fin (p * (D * D)), RatAt w y.mem (y.mem (F + 9 * K + K + t)) (flatCoeffs X t) F) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 384, 352 ≤ j.val → j ∉ regsA → y.regs j = x.regs j := by
  have h9 : Fits w 9 := hfit.of_le (by omega)
  have hf9K : Fits w (9 * K) := hfit.of_le (by omega)
  have hfT : Fits w (F + 9 * K) := hfit.of_le (by omega)
  have hfV : Fits w (F + 9 * K + K) := hfit.of_le (by omega)
  have hfFr : Fits w (F + 9 * K + K + p * (D * D)) := hfit.of_le (by omega)
  unfold phaseA
  wram_exec [hA, hK, hbeta]
  refine WP.name fun x₁ hx₁ => ?_
  have b₁ : x₁.regs bsA = F := by subst hx₁; wram_simp [hA]
  have b₂ : x₁.regs bsK = K := by subst hx₁; wram_simp [hK]
  have b₃ : x₁.regs bsBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have k₁ : ∀ j : Fin 384, 24 ≤ j.val → x₁.regs j = x.regs j := fun j hj => by
    have n₁ : j ≠ bsA := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bsK := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bsBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (RatSlotsW.exec hw (x₁.comap (natBank h24)) (A := F) (K := K) b₁ b₂ b₃ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hslots₁, hlow₁⟩, hout₁⟩
  have k₁' : ∀ j : Fin 384, 24 ≤ j.val → y₁.regs j = x.regs j := fun j hj => by
    rw [hout₁ j (natBank_ne _ hj), k₁ j hj]
  have y₁A : y₁.regs uA = F := by rw [k₁' uA (by decide), hA]
  have y₁K : y₁.regs uK = K := by rw [k₁' uK (by decide), hK]
  have y₁N : y₁.regs uNine = 9 := by rw [k₁' uNine (by decide), hNine]
  wram_exec [y₁A, y₁K, y₁N]
  refine WP.name fun x₂ hx₂ => ?_
  have c₁ : x₂.regs bfA = F + 9 * K := by subst hx₂; wram_simp [y₁A, y₁K, y₁N]
  have c₂ : x₂.regs bfK = K := by subst hx₂; wram_simp [y₁K]
  have c₃ : x₂.regs bfV = F := by subst hx₂; wram_simp [y₁A]
  have c₄ : x₂.regs bfS = 9 := by subst hx₂; wram_simp [y₁N]
  have x₂T : x₂.regs uT = F + 9 * K := by subst hx₂; wram_simp [y₁A, y₁K, y₁N]
  have k₂ : ∀ j : Fin 384, 8 ≤ j.val → j ≠ uTmp → j ≠ uT → x₂.regs j = y₁.regs j := fun j hj n₅ n₆ => by
    have n₁ : j ≠ bfA := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bfK := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bfV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bfS := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ptrTab_exec hw (x₂.comap (natBank h8)) (A := F + 9 * K) (K := K) (a := F) (b := 9) c₁ c₂ c₃ c₄
    (hfit.of_le (by omega)) (hfit.of_le (by omega))) renamed (natBank_injective _)
    with y₂ ⟨⟨htab₂, hrest₂⟩, hout₂⟩
  have k₂' : ∀ j : Fin 384, 8 ≤ j.val → j ≠ uTmp → j ≠ uT → y₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    rw [hout₂ j (natBank_ne _ hj), k₂ j hj n₁ n₂]
  have y₂T : y₂.regs uT = F + 9 * K := by rw [hout₂ uT (natBank_ne _ (by decide)), x₂T]
  have y₂K : y₂.regs uK = K := by rw [k₂' uK (by decide) (by decide) (by decide), y₁K]
  have y₂Q : y₂.regs uQ = p * (D * D) := by
    rw [k₂' uQ (by decide) (by decide) (by decide), k₁' uQ (by decide), hQ]
  have y₂DD : y₂.regs uDD = D * D := by
    rw [k₂' uDD (by decide) (by decide) (by decide), k₁' uDD (by decide), hDD]
  have y₂px : y₂.regs rcPx = PX := by
    rw [k₂' rcPx (by decide) (by decide) (by decide), k₁' rcPx (by decide), hpx]
  wram_exec [y₂T, y₂K, y₂px, y₂Q, y₂DD]
  refine WP.name fun x₃ hx₃ => ?_
  have d₁ : x₃.regs flPx = PX := by subst hx₃; wram_simp [y₂px]
  have d₂ : x₃.regs flV = F + 9 * K + K := by subst hx₃; wram_simp [y₂T, y₂K]
  have d₃ : x₃.regs flQ = p * (D * D) := by subst hx₃; wram_simp [y₂Q]
  have d₄ : x₃.regs flDD = D * D := by subst hx₃; wram_simp [y₂DD]
  have x₃V : x₃.regs uV = F + 9 * K + K := by subst hx₃; wram_simp [y₂T, y₂K]
  have x₃T : x₃.regs uT = F + 9 * K := by subst hx₃; wram_simp [y₂T]
  have x₃Q : x₃.regs uQ = p * (D * D) := by subst hx₃; wram_simp [y₂Q]
  have k₃ : ∀ j : Fin 384, 16 ≤ j.val → j ≠ uV → x₃.regs j = y₂.regs j := fun j hj n₅ => by
    have n₁ : j ≠ flPx := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ flV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ flQ := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ flDD := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₃; wram_simp
  have hm₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hlowX : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by
    rw [hrest₂ a (by omega), hm₂, hlow₁ a ha, hm₁]
  have hX₃ : RatFamAt w x₃.mem PX X F := by rw [hm₃]; exact hX.mono_mem hlowX
  wram_call (FlatW.exec hw (x₃.comap (natBank h16)) (PX := PX) (V := F + 9 * K + K) (p := p) (D := D) (f := F)
    (X := X) d₁ d₂ d₃ d₄ hX₃ (by omega) (hfit.of_le (by omega))) renamed (natBank_injective _)
    with y₃ ⟨⟨hflat₃, hlow₃⟩, hout₃⟩
  have y₃V : y₃.regs uV = F + 9 * K + K := by rw [hout₃ uV (natBank_ne _ (by decide)), x₃V]
  have y₃Q : y₃.regs uQ = p * (D * D) := by rw [hout₃ uQ (natBank_ne _ (by decide)), x₃Q]
  have y₃T : y₃.regs uT = F + 9 * K := by rw [hout₃ uT (natBank_ne _ (by decide)), x₃T]
  have hlow₃' : ∀ a < F + 9 * K + K, y₃.mem a = y₂.mem a := fun a ha => by rw [hlow₃ a ha, hm₃]
  wram_exec [y₃V, y₃Q]
  refine ⟨by wram_simp [y₃T], by wram_simp [y₃V], by wram_simp, fun k hk => ?_, fun k hk => ?_,
    fun t => ?_, fun a ha => ?_, fun j hj hn => ?_⟩
  · wram_simp
    refine RatAt.mono_mem (hslots₁ k hk) fun c hc => ?_
    rw [hlow₃' c (by omega), hrest₂ c (by omega), hm₂]
  · wram_simp
    rw [hlow₃' _ (by omega), htab₂ k hk]
  · wram_simp
    exact hflat₃ t
  · wram_simp
    rw [hlow₃' a (by omega), hlowX a ha]
  · have hn' := hn
    simp only [regsA, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hn'
    wram_simp
    rw [hout₃ j (natBank_ne _ (by omega)), k₃ j (by omega) n₃, k₂' j (by omega) n₁ n₂, k₁' j (by omega)]

/-! ### Data reduction and the output -/

/-- The family `B` of the test (core bank register). -/
abbrev ePb : Fin 352 := 304
/-- The vector of the test (core bank register). -/
abbrev eV : Fin 352 := 305
/-- `p` of the test (core bank register). -/
abbrev eNp : Fin 352 := 306
/-- `D` of the test (core bank register). -/
abbrev eD : Fin 352 := 307
/-- The threshold of the test (core bank register). -/
abbrev eN : Fin 352 := 308
/-- The radix of the test (core bank register). -/
abbrev eBeta : Fin 352 := 309
/-- `w / 2` of the test (core bank register). -/
abbrev eHalf : Fin 352 := 310

/-- **The environment of the rank test**: its role registers and the family `B` below the vector. -/
def coeffEnv (w : ℕ) {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (PB V D N : ℕ) (y : Data 352) : Prop :=
  y.regs ePb = PB ∧ y.regs eV = V ∧ y.regs eNp = p ∧ y.regs eD = D ∧ y.regs eN = N ∧
    y.regs eBeta = radix w ∧ y.regs eHalf = w / 2 ∧ RatFamAt w y.mem PB B V

/-- The environment of the rank test is stable under the writes of the core. -/
theorem coeffEnv_stable (w : ℕ) {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (PB V D N q : ℕ) :
    DataReduceW.EnvStable (coeffEnv w B PB V D N) V q := by
  intro y y' hy hreg hmem
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, hB⟩ := hy
  have hm : ∀ a < V, y'.mem a = y.mem a := fun a ha => hmem a (by omega)
  exact ⟨by rw [hreg ePb (by decide) (by decide), e₁], by rw [hreg eV (by decide) (by decide), e₂],
    by rw [hreg eNp (by decide) (by decide), e₃], by rw [hreg eD (by decide) (by decide), e₄],
    by rw [hreg eN (by decide) (by decide), e₅], by rw [hreg eBeta (by decide) (by decide), e₆],
    by rw [hreg eHalf (by decide) (by decide), e₇], hB.mono_mem hm⟩

/-- **`CoeffTestW` is a test of the core**: on the vectors tested by the coefficient reduction (`CoeffOk`), it decides
`N ≤ rk (Σᵢ Bᵢ ⊗ (unflatCoeffs c)ᵢ)` within `CoeffTestW.time p m n D β b` instructions, from the frontier
`Fr ≥ V + p D²`. -/
theorem coeffTest {w : ℕ} (hw : 2 ≤ w) {p m n D N β b PB V f Fr : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (X : Fin p → Matrix (Fin D) (Fin D) ℚ) (hyp : ReduceCoeffsHyp B N X β b) (hVF : V + p * (D * D) ≤ Fr)
    (hfFr : f ≤ Fr) (hfit : Fits w (Fr + CoeffTestW.alloc p m n D β b)) :
    DataReduceW.TestContract CoeffTestW.program w
      (fun c => decide (N ≤ MaxMinorFinder.bareiss.rk (blowupMatrix B (unflatCoeffs c))))
      (DataReduceW.ratRep w f) (CoeffOk X N) (coeffEnv w B PB V D N) V Fr (CoeffTestW.time p m n D β b) := by
  intro y c hEnv hfr hOk hrep
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, hB⟩ := hEnv
  have hVle : V ≤ Fr := by omega
  obtain ⟨z, hrun, hflag, hmem, hroles, hout⟩ :=
    CoeffTestW.exec_rename (natBank (k := 320) (n := 352) (by norm_num)) (natBank_injective _) hw y
      (p := p) (m := m) (n := n) (D := D) (N := N) (β := β) (b := b) (F := Fr) (PB := PB) (V := V) (B := B) (c := c)
      e₆ e₇ hfr e₁ e₂ e₃ e₄ e₅ (hB.mono hVle) hVF (fun t => RatAt.mono (hrep t) hfFr) hyp.1 (coeffOk_bits hyp hOk)
      (hyp.2.2.2 c hOk) hfit
  have r : ∀ j : Fin 320, 295 ≤ j.val → j ≠ tsFlag →
      z.regs (natBank (k := 320) (n := 352) (by norm_num) j) = y.regs (natBank (k := 320) (n := 352) (by norm_num) j) :=
    hroles
  exact ⟨z, hrun, hflag, hmem, ⟨(r CoeffTestW.ctPb (by decide) (by decide)).trans e₁,
    (r CoeffTestW.ctV (by decide) (by decide)).trans e₂, (r CoeffTestW.ctNp (by decide) (by decide)).trans e₃,
    (r CoeffTestW.ctD (by decide) (by decide)).trans e₄, (r CoeffTestW.ctN (by decide) (by decide)).trans e₅,
    (r CoeffTestW.ctBeta (by decide) (by decide)).trans e₆, (r CoeffTestW.ctHalf (by decide) (by decide)).trans e₇,
    hB.mono_mem fun a ha => hmem a (by omega)⟩, fun j hj => hout j fun i => natBank_ne _ hj i⟩

set_option maxHeartbeats 8000000 in
/-- **Data reduction with the rank test and the output family**: from the slots at `F` (the rationals `0, …, N`), the
table `T` and the vector `V` of pointers to the entries of `X`, data reduction with `CoeffTestW` from the frontier
`Fr = V + q`, then the family `unflatCoeffs` of the reduced vector at `Fr` (`PtrFamW`). -/
theorem phaseB_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 384) {p m n D N β b F PB T V Fr : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hpb : x.regs rcPb = PB) (hn : x.regs rcN = N) (hbeta : x.regs rcBeta = radix w) (hhalf : x.regs rcHalf = w / 2)
    (hP : x.regs uP = p) (hD : x.regs uD = D) (hQ : x.regs uQ = p * (D * D)) (hK : x.regs uK = N + 1)
    (hT : x.regs uT = T) (hV : x.regs uV = V) (hFr : x.regs uFr = Fr)
    (hTV : T + (N + 1) = V) (hVF : V + p * (D * D) = Fr) (hFT : F ≤ T)
    (htab : ∀ k < N + 1, RatAt w x.mem (x.mem (T + k)) (k : ℚ) T)
    (hvec : ∀ t : Fin (p * (D * D)), RatAt w x.mem (x.mem (V + t)) (flatCoeffs X t) T)
    (hB : RatFamAt w x.mem PB B F) (hyp : ReduceCoeffsHyp B N X β b)
    (hfit : Fits w (Fr + CoeffTestW.alloc p m n D β b + famAlloc p D D)) :
    ∃ y, ExecWithin w phaseB x y (DataReduceW.time (p * (D * D)) (N + 1) (CoeffTestW.time p m n D β b) +
        PtrFamW.time p D + 20) ∧
      RatFamAt w y.mem (y.regs rcRes) (reduceCoeffs MaxMinorFinder.bareiss B N X) (y.regs rcFrontier) ∧
      Fr ≤ y.regs rcFrontier ∧ y.regs rcFrontier ≤ Fr + famAlloc p D D ∧ (∀ a < V, y.mem a = x.mem a) ∧
      ∀ j : Fin 384, 352 ≤ j.val → j ≠ rcRes → j ≠ rcFrontier → y.regs j = x.regs j := by
  have hfFr : Fits w Fr := hfit.of_le (by omega)
  unfold phaseB
  wram_exec [hV, hQ, hT, hK, hFr, hpb, hP, hD, hn, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs bdV = V := by subst hx₁; wram_simp [hV]
  have e₂ : x₁.regs bdQ = p * (D * D) := by subst hx₁; wram_simp [hQ]
  have e₃ : x₁.regs bdT = T := by subst hx₁; wram_simp [hT]
  have e₄ : x₁.regs bdN = N + 1 := by subst hx₁; wram_simp [hK]
  have e₅ : x₁.regs bdFr = Fr := by subst hx₁; wram_simp [hFr]
  have k₁ : ∀ j : Fin 384, 352 ≤ j.val → x₁.regs j = x.regs j := fun j hj => by
    have n₁ : j ≠ bdV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bdQ := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bdT := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bdN := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bdFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ btPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ btV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ btNp := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ btD := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₀ : j ≠ btN := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₁ : j ≠ btBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₂ : j ≠ btHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : x₁.regs btPb = PB := by subst hx₁; wram_simp [hpb]
  have g₂ : x₁.regs btV = V := by subst hx₁; wram_simp [hV]
  have g₃ : x₁.regs btNp = p := by subst hx₁; wram_simp [hP]
  have g₄ : x₁.regs btD = D := by subst hx₁; wram_simp [hD]
  have g₅ : x₁.regs btN = N := by subst hx₁; wram_simp [hn]
  have g₆ : x₁.regs btBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g₇ : x₁.regs btHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g₈ : RatFamAt w x₁.mem PB B V := by rw [hm₁]; exact hB.mono (by omega)
  have hEnv : coeffEnv w B PB V D N (x₁.comap (natBank h352)) := ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈⟩
  wram_call (DataReduceW.ratCore_exec CoeffTestW.program hw (x₁.comap (natBank h352)) (q := p * (D * D))
    (N := N + 1) (V := V) (T := T) (Fr := Fr) (Tt := CoeffTestW.time p m n D β b) (f := T)
    (fun c => decide (N ≤ MaxMinorFinder.bareiss.rk (blowupMatrix B (unflatCoeffs c)))) (flatCoeffs X)
    (CoeffOk X N) (coeffEnv w B PB V D N) e₁ e₂ e₃ e₄ e₅ (by omega) (by omega) hfFr (by omega)
    (fun j => by show RatAt w x₁.mem (x₁.mem (V + j)) _ T; rw [hm₁]; exact hvec j)
    (fun k hk => by show RatAt w x₁.mem (x₁.mem (T + k)) _ T; rw [hm₁]; exact htab k hk)
    (coeffOk_flat X N) (fun c j k hc hk => coeffOk_update hc j hk) hEnv
    (coeffEnv_stable w B PB V D N _)
    (coeffTest hw B X hyp (by omega) (by omega) (hfit.of_le (by omega))))
    renamed (natBank_injective _) with y₁ ⟨⟨hred₁, hmem₁, -, -⟩, hout₁⟩
  have hm₁' : ∀ a < V, y₁.mem a = x.mem a := fun a ha => by
    rw [show y₁.mem a = x₁.mem a from hmem₁ a (by omega) (by omega), hm₁]
  have k₁' : ∀ j : Fin 384, 352 ≤ j.val → y₁.regs j = x.regs j := fun j hj => by
    rw [hout₁ j (natBank_ne _ hj), k₁ j hj]
  have y₁Fr : y₁.regs uFr = Fr := by rw [k₁' uFr (by decide), hFr]
  have y₁P : y₁.regs uP = p := by rw [k₁' uP (by decide), hP]
  have y₁D : y₁.regs uD = D := by rw [k₁' uD (by decide), hD]
  have y₁V : y₁.regs uV = V := by rw [k₁' uV (by decide), hV]
  wram_exec [y₁Fr, y₁P, y₁D, y₁V]
  refine WP.name fun x₂ hx₂ => ?_
  have f₁ : x₂.regs bpFr = Fr := by subst hx₂; wram_simp [y₁Fr]
  have f₂ : x₂.regs bpNp = p := by subst hx₂; wram_simp [y₁P]
  have f₃ : x₂.regs bpNr = D := by subst hx₂; wram_simp [y₁D]
  have f₄ : x₂.regs bpNc = D := by subst hx₂; wram_simp [y₁D]
  have f₅ : x₂.regs bpV = V := by subst hx₂; wram_simp [y₁V]
  have k₂ : ∀ j : Fin 384, 352 ≤ j.val → x₂.regs j = y₁.regs j := fun j hj => by
    have n₁ : j ≠ bpFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bpNp := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bpNr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bpNc := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bpV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (PtrFamW.exec (x₂.comap (natBank h40)) (F := Fr) (p := p) (D := D) (V := V)
    (c := dataReduce (fun c => decide (N ≤ MaxMinorFinder.bareiss.rk (blowupMatrix B (unflatCoeffs c))))
      ((List.range (N + 1)).map (Nat.cast : ℕ → ℚ)) (flatCoeffs X))
    f₁ f₂ f₃ f₄ f₅ (by omega) (fun t => by
      show RatAt w x₂.mem (x₂.mem (V + t)) _ Fr
      rw [hm₂]; exact (hred₁ t).mono (by omega))
    (hfit.of_le (by omega))) renamed (natBank_injective _) with y₂ ⟨⟨hfam₂, hlo₂, hhi₂, hmem₂⟩, hout₂⟩
  obtain ⟨PR, hPR⟩ : ∃ v, y₂.regs bpRes = v := ⟨_, rfl⟩
  obtain ⟨Ff, hFf⟩ : ∃ v, y₂.regs bpFr = v := ⟨_, rfl⟩
  have hfam : RatFamAt w y₂.mem PR (reduceCoeffs MaxMinorFinder.bareiss B N X) Ff := by
    rw [← hPR, ← hFf]; exact hfam₂
  have hlo : Fr ≤ Ff := by rw [← hFf]; exact hlo₂
  have hhi : Ff ≤ Fr + famAlloc p D D := by rw [← hFf]; exact hhi₂
  have hm₂' : ∀ a < Fr, y₂.mem a = y₁.mem a := fun a ha => by rw [← hm₂]; exact hmem₂ a ha
  have k₂' : ∀ j : Fin 384, 352 ≤ j.val → y₂.regs j = x.regs j := fun j hj => by
    rw [hout₂ j (natBank_ne _ (by omega)), k₂ j hj, k₁' j hj]
  wram_exec [hPR, hFf]
  refine ⟨by wram_simp; exact hfam, by wram_simp; exact hlo, by wram_simp; exact hhi, fun a ha => ?_,
    fun j hj n₁ n₂ => ?_⟩
  · wram_simp
    rw [hm₂' a (by omega), hm₁' a ha]
  · wram_simp
    exact k₂' j hj

/-! ### The program -/

set_option maxHeartbeats 8000000 in
/-- **The coefficient reduction on the word RAM.** For the families `B` (`p` rational `m × n` matrices) and `X` (`p`
rational `D × D` matrices) below the frontier `F`, `N` in `rcN` and the size hypothesis `ReduceCoeffsHyp B N X β b`,
the program writes the family `reduceCoeffs MaxMinorFinder.bareiss B N X` (`RatFamAt`) within `time p m n D N β b`
instructions and cells; memory below `F` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 384) {p m n D N β b F PB PX : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hbeta : x.regs rcBeta = radix w) (hhalf : x.regs rcHalf = w / 2) (hf : x.regs rcFrontier = F)
    (hpb : x.regs rcPb = PB) (hn : x.regs rcN = N) (hpx : x.regs rcPx = PX)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F) (hyp : ReduceCoeffsHyp B N X β b)
    (hfit : Fits w (F + time p m n D N β b)) :
    ∃ y, ExecWithin w program x y (time p m n D N β b) ∧
      RatFamAt w y.mem (y.regs rcRes) (reduceCoeffs MaxMinorFinder.bareiss B N X) (y.regs rcFrontier) ∧
      F ≤ y.regs rcFrontier ∧ y.regs rcFrontier ≤ F + time p m n D N β b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs rcBeta = radix w ∧ y.regs rcHalf = w / 2 ∧
      y.regs rcPb = PB ∧ y.regs rcN = N ∧ y.regs rcPx = PX := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h9 : Fits w 9 := hfit.of_le (by unfold time; omega)
  have hTt : time p m n D N β b = partsTime p m n D N β b +
      (10 * (N + 1) + 9 + p * (D * D) + famAlloc p D D + CoeffTestW.alloc p m n D β b) + 60 := rfl
  have hdd : D * D ≤ famAlloc p D D := by
    unfold famAlloc
    have : D * D + 2 ≤ (p + 1) * (D * D + 2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hpPB : x.mem PB = p := hB.2.1
  have hDPX : x.mem (PX + 1) = D := hX.2.2.1
  have hPXF : PX + 2 + p < F := hX.1
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have k₁ : ∀ j : Fin 384, j ≠ uOne → j ≠ uNine → x₁.regs j = x.regs j := fun j n₁ n₂ => by
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (setup_exec x₁ (p := p) (D := D) (N := N) (F := F) (PB := PB) (PX := PX) (T := time p m n D N β b)
    (by rw [k₁ rcPb (by decide) (by decide), hpb]) (by rw [k₁ rcPx (by decide) (by decide), hpx])
    (by rw [k₁ rcN (by decide) (by decide), hn]) (by rw [k₁ rcFrontier (by decide) (by decide), hf])
    (by subst hx₁; wram_simp) (by rw [hm₁, hpPB]) (by rw [hm₁, hDPX]) (by omega) (by rw [hTt]; omega) hfit)
    with x₂ ⟨hP₂, hD₂, hDD₂, hQ₂, hK₂, hA₂, hm₂, hk₂⟩
  have k₂ : ∀ j : Fin 384, j ∉ setupRegs → j ≠ uOne → j ≠ uNine → x₂.regs j = x.regs j := fun j hj n₁ n₂ => by
    rw [hk₂ j hj, k₁ j n₁ n₂]
  have x₂Nine : x₂.regs uNine = 9 := by rw [hk₂ uNine (by decide)]; subst hx₁; wram_simp
  have x₂β : x₂.regs rcBeta = radix w := by rw [k₂ rcBeta (by decide) (by decide) (by decide), hbeta]
  have x₂px : x₂.regs rcPx = PX := by rw [k₂ rcPx (by decide) (by decide) (by decide), hpx]
  refine WP.seq ?_
  wram_call (phaseA_exec hw x₂ (p := p) (D := D) (F := F) (K := N + 1) (PX := PX) (X := X) hA₂ hK₂ hQ₂ hDD₂ x₂Nine
    x₂px x₂β (by rw [hm₂, hm₁]; exact hX) (hfit.of_le (by rw [hTt]; unfold partsTime; omega)))
    with x₃ ⟨hT₃, hV₃, hFr₃, hslots₃, htab₃, hvec₃, hlow₃, hk₃⟩
  have k₃ : ∀ j : Fin 384, 352 ≤ j.val → j ∉ regsA → x₃.regs j = x₂.regs j := hk₃
  have hm₃ : ∀ a < F, x₃.mem a = x.mem a := fun a ha => by rw [hlow₃ a ha, hm₂, hm₁]
  wram_call (phaseB_exec hw x₃ (p := p) (m := m) (n := n) (D := D) (N := N) (β := β) (b := b) (F := F) (PB := PB)
    (T := F + 9 * (N + 1)) (V := F + 9 * (N + 1) + (N + 1)) (Fr := F + 9 * (N + 1) + (N + 1) + p * (D * D))
    (B := B) (X := X)
    (by rw [k₃ rcPb (by decide) (by decide), k₂ rcPb (by decide) (by decide) (by decide), hpb])
    (by rw [k₃ rcN (by decide) (by decide), k₂ rcN (by decide) (by decide) (by decide), hn])
    (by rw [k₃ rcBeta (by decide) (by decide), x₂β])
    (by rw [k₃ rcHalf (by decide) (by decide), k₂ rcHalf (by decide) (by decide) (by decide), hhalf])
    (by rw [k₃ uP (by decide) (by decide), hP₂]) (by rw [k₃ uD (by decide) (by decide), hD₂])
    (by rw [k₃ uQ (by decide) (by decide), hQ₂]) (by rw [k₃ uK (by decide) (by decide), hK₂])
    hT₃ hV₃ hFr₃ rfl rfl (by omega)
    (fun k hk => by rw [htab₃ k hk]; exact hslots₃ k hk)
    (fun t => (hvec₃ t).mono (by omega))
    (hB.mono_mem fun a ha => hm₃ a ha) hyp (hfit.of_le (by rw [hTt]; omega)))
    with x₄ ⟨hfam₄, hlo₄, hhi₄, hlow₄, hk₄⟩
  have k₄ : ∀ j : Fin 384, 352 ≤ j.val → j ≠ rcRes → j ≠ rcFrontier → x₄.regs j = x₃.regs j := hk₄
  refine ⟨by rw [hTt]; unfold partsTime; omega, hfam₄, by omega, by rw [hTt]; omega, fun a ha => ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hlow₄ a (by omega), hm₃ a ha]
  · rw [k₄ rcBeta (by decide) (by decide) (by decide), k₃ rcBeta (by decide) (by decide), x₂β]
  · rw [k₄ rcHalf (by decide) (by decide) (by decide), k₃ rcHalf (by decide) (by decide),
      k₂ rcHalf (by decide) (by decide) (by decide), hhalf]
  · rw [k₄ rcPb (by decide) (by decide) (by decide), k₃ rcPb (by decide) (by decide),
      k₂ rcPb (by decide) (by decide) (by decide), hpb]
  · rw [k₄ rcN (by decide) (by decide) (by decide), k₃ rcN (by decide) (by decide),
      k₂ rcN (by decide) (by decide) (by decide), hn]
  · rw [k₄ rcPx (by decide) (by decide) (by decide), k₃ rcPx (by decide) (by decide), x₂px]

/-- `ReduceCoeffsW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 384 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {p m n D N β b F PB PX : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hbeta : x.regs (g rcBeta) = radix w) (hhalf : x.regs (g rcHalf) = w / 2) (hf : x.regs (g rcFrontier) = F)
    (hpb : x.regs (g rcPb) = PB) (hn : x.regs (g rcN) = N) (hpx : x.regs (g rcPx) = PX)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F) (hyp : ReduceCoeffsHyp B N X β b)
    (hfit : Fits w (F + time p m n D N β b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p m n D N β b) ∧
      RatFamAt w y.mem (y.regs (g rcRes)) (reduceCoeffs MaxMinorFinder.bareiss B N X) (y.regs (g rcFrontier)) ∧
      F ≤ y.regs (g rcFrontier) ∧ y.regs (g rcFrontier) ≤ F + time p m n D N β b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g rcBeta) = radix w ∧ y.regs (g rcHalf) = w / 2 ∧
      y.regs (g rcPb) = PB ∧ y.regs (g rcN) = N ∧ y.regs (g rcPx) = PX ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpb hn hpx hB hX hyp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-! ### Monotonicity -/

/-- `DataReduceW.time` is monotone. -/
theorem dataReduce_time_mono {q q' N N' T T' : ℕ} (hq : q ≤ q') (hN : N ≤ N') (hT : T ≤ T') :
    DataReduceW.time q N T ≤ DataReduceW.time q' N' T' := by
  unfold DataReduceW.time DataReduceW.outerTime
  have h1 : N * (T + 12) ≤ N' * (T' + 12) := Nat.mul_le_mul hN (by omega)
  have h2 := Nat.mul_le_mul hq (show N * (T + 12) + 14 + 2 ≤ N' * (T' + 12) + 14 + 2 by omega)
  omega

/-- `PtrFamW.time` is monotone. -/
theorem ptrFam_time_mono {p p' D D' : ℕ} (hp : p ≤ p') (hD : D ≤ D') : PtrFamW.time p D ≤ PtrFamW.time p' D' := by
  unfold PtrFamW.time
  have := famTime_mono hp hD hD (le_refl 6)
  omega

/-- **`time` is monotone** in all its arguments. -/
theorem time_mono {p m n D N β b p' m' n' D' N' β' b' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n')
    (hD : D ≤ D') (hN : N ≤ N') (hβ : β ≤ β') (hb : b ≤ b') : time p m n D N β b ≤ time p' m' n' D' N' β' b' := by
  unfold time partsTime cells
  have h1 := RatSlotsW.time_mono (show N + 1 ≤ N' + 1 by omega)
  have h2 := AffFillW.time_mono (show N + 1 ≤ N' + 1 by omega)
  have hq : p * (D * D) ≤ p' * (D' * D') := Nat.mul_le_mul hp (Nat.mul_le_mul hD hD)
  have h3 : FlatW.time (p * (D * D)) ≤ FlatW.time (p' * (D' * D')) := by unfold FlatW.time; omega
  have h4 := dataReduce_time_mono hq (show N + 1 ≤ N' + 1 by omega) (CoeffTestW.time_mono hp hm hn hD hβ hb)
  have h5 := ptrFam_time_mono hp hD
  have h6 := famAlloc_mono hp hD hD
  have h7 := CoeffTestW.alloc_mono hp hm hn hD hβ hb
  omega

end ReduceCoeffsW

end ShortestVectorLIP.WordRAM.IqsW
