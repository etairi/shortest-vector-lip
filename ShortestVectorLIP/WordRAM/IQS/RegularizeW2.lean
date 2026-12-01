import ShortestVectorLIP.WordRAM.IQS.RegularizeW

/-!
# [IQS18] on the word RAM, VIII (continued): the front of a round

The first part of a round of the window loop (`RegularizeW.front`): the masked family `iqsMask aR aC B` (`MaskW`), the
rank rounded up (`RoundUpRankSpec`), the blow-up matrix (`BlowupMatW`) and the minor of size `r d`
(`SizedMinorSpec`). `RegularizeW.front_bounds` gives the sizes these calls need (common denominators of size
`h + r + d`, bit sizes `bitsB h r d`, heights `2 ^ (p + h + r + d)`), from `IqsFracBound B h`; `RegularizeW.front_exec`
is the contract of the front. It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace RegularizeW

/-- Digits from bits: `ratDigits w q ≤ ratBits q`. -/
theorem regW_ratDigits_le_ratBits {w : ℕ} (hw : 2 ≤ w) (q : ℚ) : ratDigits w q ≤ ratBits q := by
  unfold ratDigits ratBits
  have := digitLen_le_log hw q.num.natAbs
  have := digitLen_le_log hw q.den
  omega

/-- `r d ≤ 2 ^ (r + d)`. -/
theorem mul_le_two_pow_add (r d : ℕ) : r * d ≤ 2 ^ (r + d) := by
  rw [pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

/-- **The sizes of the front of a round**: for a family `B` of fractions of size `h` (`IqsFracBound B h`), any masks
and coefficients `X`, the masked family has fractions of size `h + r + d` and entries of at most `bitsB h r d` bits;
the rounded coefficients `X' = roundUpRank (iqsMask aR aC B) d r X` are natural numbers at most `r d`, so fractions of
size `h + r + d` with entries of at most `bitsB h r d` bits; the entries of the blow-up matrix `Σᵢ (masked Bᵢ) ⊗ X'ᵢ`
have height at most `2 ^ (p + h + r + d)`. -/
theorem front_bounds {p m n d r h : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} (aR : Fin m → Bool)
    (aC : Fin n → Bool) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (hBs : IqsFracBound B h) :
    IqsFracBound (iqsMask aR aC B) (h + r + d) ∧ (∀ i a b, ratBits (iqsMask aR aC B i a b) ≤ bitsB h r d) ∧
      (∀ i a b, ratBits (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X i a b) ≤ bitsB h r d) ∧
      IqsFracBound (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X) (h + r + d) ∧
      ∀ x y, RatHeightLE (p + h + r + d)
        (blowupMatrix (iqsMask aR aC B) (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X) x y) := by
  obtain ⟨e, N, he, heh, hNh, hB⟩ := hBs
  have hrd := mul_le_two_pow_add r d
  have h2 : (2 : ℕ) ^ h ≤ 2 ^ (h + r + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℕ) ^ (r + d) ≤ 2 ^ (h + r + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmask := isFracLE_iqsMask B hB aR aC
  refine ⟨⟨e, N, he, heh.trans h2, hNh.trans h2, hmask⟩, fun i a b => ?_, fun i a b => ?_,
    ⟨1, r * d, Nat.one_pos, Nat.one_le_two_pow, hrd.trans h3, fun i a b => ?_⟩, fun x y => ?_⟩
  · have := ratBits_le_of_ratHeightLE ((hmask i a b).ratHeightLE he hNh heh)
    unfold bitsB
    omega
  · obtain ⟨t, ht, hte⟩ := roundUpRank_entry MaxMinorFinder.bareiss (iqsMask aR aC B) d r X i a b
    rw [hte]
    have := ratBits_le_of_ratHeightLE (ratHeightLE_natCast (h := r + d) (ht.trans hrd))
    unfold bitsB
    omega
  · obtain ⟨t, ht, hte⟩ := roundUpRank_entry MaxMinorFinder.bareiss (iqsMask aR aC B) d r X i a b
    rw [hte]
    exact isFracLE_natCast ht
  · have hf := isFracLE_iqsRoundMatrix MaxMinorFinder.bareiss (B := B) (d := d) (r := r) hB (aR, aC, X) x y
    refine hf.ratHeightLE he ?_ (heh.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    calc p * (N * (r * d)) ≤ 2 ^ p * (2 ^ h * 2 ^ (r + d)) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul hNh hrd)
      _ = 2 ^ (p + h + r + d) := by rw [← pow_add, ← pow_add]; ring_nf

/-- A register `≥ 384` is none of the bank registers. -/
theorem ne_bank {q c : Fin 448} (hq : 384 ≤ q.val) (hc : c.val < 384) : q ≠ c := fun e => by
  rw [e] at hq; omega

/-- The registers written by the front of a round, besides the banks. -/
def frontRegs : List (Fin 448) := [pBm, pXn, pM, pSm, flg, rgFrontier]

set_option maxHeartbeats 16000000 in
/-- **The front of a round.** For the family `B` at `rgPb` (`RatFamAt`), the masks `aR`, `aC` at `pR`, `pC`
(`MaskAt`) and the coefficients `X` at `pXc` (`RatFamAt`), all below the frontier `F`, `d`, `r` in `rgD`, `rgR` and
`r d` in `rd`, with `IqsFracBound B h` and `IqsFracBound X (h + r + d)`, the front writes the rounded coefficients
`X' = roundUpRank (iqsMask aR aC B) d r X` (at `pXn`) and the minor `iqsSizedMinor (Σᵢ (masked Bᵢ) ⊗ X'ᵢ) (r d)` (at
`pSm`, its flag in `flg`), within `frontTime RU SM p m n d r h` instructions and cells; memory below `F` and the
registers `≥ 384` outside `frontRegs` are unchanged. -/
theorem front_exec (RU : RoundUpRankSpec) (SM : SizedMinorSpec) {w : ℕ} (hw : 2 ≤ w) (y : Data 448)
    {p m n d r h F PB AR AC PX : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {aR : Fin m → Bool} {aC : Fin n → Bool}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hbeta : y.regs rgBeta = radix w) (hhalf : y.regs rgHalf = w / 2) (hf : y.regs rgFrontier = F)
    (hpb : y.regs rgPb = PB) (hd : y.regs rgD = d) (hr : y.regs rgR = r) (hpr : y.regs pR = AR)
    (hpc : y.regs pC = AC) (hpx : y.regs pXc = PX) (hrd : y.regs rd = r * d)
    (hB : RatFamAt w y.mem PB B F) (hR : MaskAt y.mem AR aR F) (hC : MaskAt y.mem AC aC F)
    (hX : RatFamAt w y.mem PX X F) (hBs : IqsFracBound B h) (hXs : IqsFracBound X (h + r + d))
    (hfit : Fits w (F + frontTime RU SM p m n d r h)) :
    ∃ z, ExecWithin w (front RU.program SM.program) y z (frontTime RU SM p m n d r h) ∧
      RatFamAt w z.mem (z.regs pXn) (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X)
        (z.regs rgFrontier) ∧
      OptIdxPairAt z.mem (z.regs pSm) (iqsSizedMinor MaxMinorFinder.bareiss
        (blowupMatrix (iqsMask aR aC B) (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X)) (r * d))
        (z.regs rgFrontier) ∧
      z.regs flg = z.mem (z.regs pSm) ∧ F ≤ z.regs rgFrontier ∧
      z.regs rgFrontier ≤ F + frontTime RU SM p m n d r h ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 448, 384 ≤ q.val → q ∉ frontRegs → z.regs q = y.regs q := by
  obtain ⟨hBms, hBmb, hXnb, -, hMh⟩ := front_bounds (r := r) aR aC X hBs
  set Bm := iqsMask aR aC B with hBmdef
  set Xn := roundUpRank MaxMinorFinder.bareiss Bm d r X with hXndef
  -- the costs
  obtain ⟨TM, hTM⟩ : ∃ T, MaskW.time p m n + MaskW.alloc p m n = T := ⟨_, rfl⟩
  obtain ⟨TU, hTU⟩ : ∃ T, RU.time p m n d r (h + r + d) = T := ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ T, BlowupMatW.time p m n d (bitsB h r d) (bitsB h r d) +
      BlowupMatW.alloc p m n d (bitsB h r d) (bitsB h r d) = T := ⟨_, rfl⟩
  obtain ⟨TS, hTS⟩ : ∃ T, SM.time (m * d) (n * d) (p + h + r + d) = T := ⟨_, rfl⟩
  have hFT : frontTime RU SM p m n d r h = TM + 2 * TU + TB + 2 * TS + 40 := by
    rw [frontTime, hTM, hTU, hTB, hTS]
  rw [hFT] at hfit ⊢
  have hMa : MaskW.alloc p m n ≤ TM := by omega
  have hMt : MaskW.time p m n ≤ TM := by omega
  have hBa : BlowupMatW.alloc p m n d (bitsB h r d) (bitsB h r d) ≤ TB := by omega
  have hBt : BlowupMatW.time p m n d (bitsB h r d) (bitsB h r d) ≤ TB := by omega
  -- the masked family
  unfold front
  wram_exec [hf, hpb, hpr, hpc]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin 448, 40 ≤ q.val → y₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ mwFr := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₂ : q ≠ mwPb := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₃ : q ≠ mwPi := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₄ : q ≠ mwPj := fun e => by rw [e] at hq; exact absurd hq (by decide)
    subst hy₁; wram_simp
  wram_call (MaskW.exec_rename (natBank (k := 40) (n := 448) (by norm_num)) (natBank_injective _) hw y₁
    (f := F) (PB := PB) (AR := AR) (AC := AC) (B := B) (aR := aR) (aC := aC)
    (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp [hpb]) (by subst hy₁; wram_simp [hpr])
    (by subst hy₁; wram_simp [hpc]) (by rw [em₁]; exact hB) (by rw [em₁]; exact hR) (by rw [em₁]; exact hC)
    (hfit.of_le (by omega)))
    with y₂ ⟨hBm₂, hF₂a, hF₂b, hm₂, -, -, -, hout₂⟩
  have k₂ : ∀ q : Fin 448, 40 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (natBank (k := 40) (n := 448) (by norm_num) SelMatW.frontier) = v := ⟨_, rfl⟩
  obtain ⟨PBm, hPBm⟩ : ∃ v, y₂.regs (natBank (k := 40) (n := 448) (by norm_num) SelMatW.res) = v := ⟨_, rfl⟩
  rw [hF₂] at hBm₂ hF₂a hF₂b
  rw [hPBm] at hBm₂
  have r₂F : y₂.regs mwFr = F₂ := hF₂
  have r₂B : y₂.regs mwRes = PBm := hPBm
  have hm₂' : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have y₂d : y₂.regs rgD = d := by rw [k₂ rgD (by decide), k₁ rgD (by decide), hd]
  have y₂r : y₂.regs rgR = r := by rw [k₂ rgR (by decide), k₁ rgR (by decide), hr]
  have y₂x : y₂.regs pXc = PX := by rw [k₂ pXc (by decide), k₁ pXc (by decide), hpx]
  have y₂β : y₂.regs rgBeta = radix w := by rw [k₂ rgBeta (by decide), k₁ rgBeta (by decide), hbeta]
  have y₂h : y₂.regs rgHalf = w / 2 := by rw [k₂ rgHalf (by decide), k₁ rgHalf (by decide), hhalf]
  -- the rank rounded up
  wram_exec [r₂F, r₂B, y₂d, y₂r, y₂x, y₂β, y₂h]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ q : Fin 448, 384 ≤ q.val → q ≠ pBm → q ≠ rgFrontier → y₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    have n₁ := ne_bank (c := uPb) hq (by decide)
    have n₂ := ne_bank (c := uD) hq (by decide)
    have n₃ := ne_bank (c := uR) hq (by decide)
    have n₄ := ne_bank (c := uPx) hq (by decide)
    have n₅ := ne_bank (c := uBeta) hq (by decide)
    have n₆ := ne_bank (c := uHalf) hq (by decide)
    have n₇ := ne_bank (c := uFr) hq (by decide)
    subst hy₃; wram_simp
  have y₃F : y₃.regs rgFrontier = F₂ := by subst hy₃; wram_simp [r₂F]
  have y₃Bm : y₃.regs pBm = PBm := by subst hy₃; wram_simp [r₂B]
  have hfU : Fits w (F₂ + RU.time p m n d r (h + r + d)) := hfit.of_le (by omega)
  wram_call (RU.exec_rename (natBank (k := 384) (n := 448) (by norm_num)) (natBank_injective _) hw y₃
    (p := p) (m := m) (n := n) (d := d) (r := r) (h := h + r + d) (F := F₂) (PB := PBm) (PX := PX)
    (B := Bm) (X := X) (by subst hy₃; wram_simp [y₂β]) (by subst hy₃; wram_simp [y₂h])
    (by subst hy₃; wram_simp [r₂F]) (by subst hy₃; wram_simp [r₂B]) (by subst hy₃; wram_simp [y₂d])
    (by subst hy₃; wram_simp [y₂r]) (by subst hy₃; wram_simp [y₂x]) (by rw [em₃]; exact hBm₂)
    (by rw [em₃]; exact (hX.mono_mem fun a ha => hm₂' a ha).mono (by omega)) hBms hXs hfU)
    with y₄ ⟨hXn₄, hF₄a, hF₄b, hm₄, -, -, -, -, -, -, hout₄⟩
  have k₄ : ∀ q : Fin 448, 384 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq => hout₄ q (natBank_ne _ hq)
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs (natBank (k := 384) (n := 448) (by norm_num) ruFrontier) = v := ⟨_, rfl⟩
  obtain ⟨PXn, hPXn⟩ : ∃ v, y₄.regs (natBank (k := 384) (n := 448) (by norm_num) ruRes) = v := ⟨_, rfl⟩
  rw [hF₄] at hXn₄ hF₄a hF₄b
  rw [hPXn] at hXn₄
  have r₄F : y₄.regs uFr = F₄ := hF₄
  have r₄X : y₄.regs uRes = PXn := hPXn
  have y₄β : y₄.regs rgBeta = radix w := by
    rw [k₄ rgBeta (by decide), k₃ rgBeta (by decide) (by decide) (by decide), y₂β]
  have y₄h : y₄.regs rgHalf = w / 2 := by
    rw [k₄ rgHalf (by decide), k₃ rgHalf (by decide) (by decide) (by decide), y₂h]
  have y₄Bm : y₄.regs pBm = PBm := by rw [k₄ pBm (by decide), y₃Bm]
  -- the blow-up matrix
  wram_exec [y₄Bm, r₄X, y₄β, y₄h, r₄F]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have k₅ : ∀ q : Fin 448, 384 ≤ q.val → q ≠ pXn → q ≠ rgFrontier → y₅.regs q = y₄.regs q := by
    intro q hq h₁ h₂
    have n₁ := ne_bank (c := bmPB) hq (by decide)
    have n₂ := ne_bank (c := bmPX) hq (by decide)
    have n₃ := ne_bank (c := bmBeta) hq (by decide)
    have n₄ := ne_bank (c := bmHalf) hq (by decide)
    have n₅ := ne_bank (c := bmFr) hq (by decide)
    subst hy₅; wram_simp
  have y₅Xn : y₅.regs pXn = PXn := by subst hy₅; wram_simp [r₄X]
  have hfB : Fits w (F₄ + BlowupMatW.alloc p m n d (bitsB h r d) (bitsB h r d)) := hfit.of_le (by omega)
  have hBmF₄ : RatFamAt w y₅.mem PBm Bm F₄ := by
    rw [em₅]; exact (hBm₂.mono_mem fun a ha => (hm₄ a ha).trans (by rw [em₃])).mono hF₄a
  wram_call (BlowupMatW.exec_rename (natBank (k := 120) (n := 448) (by norm_num)) (natBank_injective _) hw y₅
    (B := Bm) (X := Xn) (f := F₄) (β := bitsB h r d) (ℓ := bitsB h r d)
    (by subst hy₅; wram_simp [y₄β]) (by subst hy₅; wram_simp [y₄h]) (by subst hy₅; wram_simp [r₄F])
    (by
      have e : y₅.regs (natBank (k := 120) (n := 448) (by norm_num) BlowupMatW.pB) = PBm := by
        subst hy₅; wram_simp [y₄Bm]
      rw [e]; exact hBmF₄)
    (by
      have e : y₅.regs (natBank (k := 120) (n := 448) (by norm_num) BlowupMatW.pX) = PXn := by
        subst hy₅; wram_simp [r₄X]
      rw [e, em₅]; exact hXn₄)
    hBmb (fun i a b => (regW_ratDigits_le_ratBits hw _).trans (hBmb i a b)) hXnb
    (fun i a b => (regW_ratDigits_le_ratBits hw _).trans (hXnb i a b)) hfB)
    with y₆ ⟨hM₆, hres₆, hF₆a, hF₆b, hm₆, -, -, -, -, hout₆⟩
  have k₆ : ∀ q : Fin 448, 120 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq => hout₆ q (natBank_ne _ hq)
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs (natBank (k := 120) (n := 448) (by norm_num) BlowupMatW.frontier) = v :=
    ⟨_, rfl⟩
  obtain ⟨PM, hPM⟩ : ∃ v, y₆.regs (natBank (k := 120) (n := 448) (by norm_num) BlowupMatW.res) = v := ⟨_, rfl⟩
  rw [hF₆] at hM₆ hF₆a hF₆b
  rw [hPM] at hM₆
  have r₆F : y₆.regs bmFr = F₆ := hF₆
  have r₆M : y₆.regs bmRes = PM := hPM
  have y₆β : y₆.regs rgBeta = radix w := by
    rw [k₆ rgBeta (by decide), k₅ rgBeta (by decide) (by decide) (by decide), y₄β]
  have y₆h : y₆.regs rgHalf = w / 2 := by
    rw [k₆ rgHalf (by decide), k₅ rgHalf (by decide) (by decide) (by decide), y₄h]
  have y₆rd : y₆.regs rd = r * d := by
    rw [k₆ rd (by decide), k₅ rd (by decide) (by decide) (by decide), k₄ rd (by decide),
      k₃ rd (by decide) (by decide) (by decide), k₂ rd (by decide), k₁ rd (by decide), hrd]
  -- the minor
  wram_exec [r₆M, y₆rd, y₆β, y₆h, r₆F]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have k₇ : ∀ q : Fin 448, 384 ≤ q.val → q ≠ pM → q ≠ rgFrontier → y₇.regs q = y₆.regs q := by
    intro q hq h₁ h₂
    have n₁ := ne_bank (c := sPm) hq (by decide)
    have n₂ := ne_bank (c := sPs) hq (by decide)
    have n₃ := ne_bank (c := sBeta) hq (by decide)
    have n₄ := ne_bank (c := sHalf) hq (by decide)
    have n₅ := ne_bank (c := sFr) hq (by decide)
    subst hy₇; wram_simp
  have hcardR : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hcardC : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  have hfS : Fits w (F₆ + SM.time (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d))
      (p + h + r + d)) := by
    rw [hcardR, hcardC, hTS]; exact hfit.of_le (by omega)
  wram_call (SM.exec_rename (natBank (k := 144) (n := 448) (by norm_num)) (natBank_injective _) hw y₇
    (M := blowupMatrix Bm Xn) (s := r * d) (b := p + h + r + d) (F := F₆) (PM := PM)
    (by subst hy₇; wram_simp [y₆β]) (by subst hy₇; wram_simp [y₆h]) (by subst hy₇; wram_simp [r₆F])
    (by subst hy₇; wram_simp [r₆M]) (by subst hy₇; wram_simp [y₆rd]) (by rw [em₇]; exact hM₆) hMh hfS)
    with y₈ ⟨hS₈, hF₈a, hF₈b, hm₈, -, -, -, -, hout₈⟩
  have k₈ : ∀ q : Fin 448, 144 ≤ q.val → y₈.regs q = y₇.regs q := fun q hq => hout₈ q (natBank_ne _ hq)
  obtain ⟨F₈, hF₈⟩ : ∃ v, y₈.regs (natBank (k := 144) (n := 448) (by norm_num) smFrontier) = v := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ v, y₈.regs (natBank (k := 144) (n := 448) (by norm_num) smRes) = v := ⟨_, rfl⟩
  rw [hF₈] at hS₈ hF₈a hF₈b
  rw [hPS] at hS₈
  rw [hcardR, hcardC, hTS] at hF₈b
  have r₈F : y₈.regs sFr = F₈ := hF₈
  have r₈S : y₈.regs sRes = PS := hPS
  have hPS₈ : PS < F₈ := by
    cases hso : iqsSizedMinor MaxMinorFinder.bareiss (blowupMatrix Bm Xn) (r * d) with
    | none => rw [hso] at hS₈; have := hS₈.1; omega
    | some IJ => rw [hso] at hS₈; have := hS₈.1; omega
  have hSt : SM.time (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d)) (p + h + r + d) = TS := by
    rw [hcardR, hcardC, hTS]
  have y₈Xn : y₈.regs pXn = PXn := by
    rw [k₈ pXn (by decide), k₇ pXn (by decide) (by decide) (by decide), k₆ pXn (by decide), y₅Xn]
  -- the flag
  wram_exec [r₈S, r₈F]
  -- the conclusions
  have hXnF : RatFamAt w y₈.mem PXn Xn F₈ := by
    refine (hXn₄.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₈ a (by omega), em₇, hm₆ a ha, em₅]
  have kz : ∀ q : Fin 448, 384 ≤ q.val → q ∉ frontRegs → y₈.regs q = y.regs q := by
    intro q hq hn
    simp only [frontRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hn
    rw [k₈ q (by omega), k₇ q hq n₃ n₆, k₆ q (by omega), k₅ q hq n₂ n₆, k₄ q hq, k₃ q hq n₁ n₆, k₂ q (by omega),
      k₁ q (by omega)]
  refine ⟨?_, ?_, by wram_simp, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun q hq hn => ?_⟩
  · wram_simp [y₈Xn]; exact hXnF
  · wram_simp; exact hS₈
  · wram_simp
    rw [hm₈ a (by omega), em₇, hm₆ a (by omega), em₅, hm₄ a (by omega), em₃, hm₂' a ha]
  · simp only [frontRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hn
    wram_simp
    exact kz q hq (by simp only [frontRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact
      ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩)

end RegularizeW

end ShortestVectorLIP.WordRAM.IqsW
