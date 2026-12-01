import ShortestVectorLIP.WordRAM.IQS.EvTop

/-!
# [IQS18] on the word RAM: the evaluation at a grid point

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The program `EvW.program mode` computes the matrix
`iqsEvMat mode B d Y c a b` of the rank tests of [IQS17] Algorithm 1 (line 5 for `mode = false`, line 8 for
`mode = true`) in the registers of `EvSpec` (`IQS/Specs.lean`). It proves no numbered lemma of the paper.

* `EvW.facBits`, `EvW.bitsE`: the bit bounds of the factors of the terms and of the entries of the flat matrix;
* `EvW.tabStage_exec`: the number of terms and the flat matrix `evFlat (iqsEvAt mode B d Y c a b)` (`CycMatAt`);
* `EvW.exec`: the contract of `EvSpec`, including its hypothesis `Fits w (2 ^ l + 1)` (see below);
* `EvW.time`: the instruction and cell bound, monotone (`EvW.time_mono`).

## The word-size hypothesis

The values `a, b ≤ 2^l` and the code words `k + 1 ≤ 2^l + 1` are read as words, and turning them into rationals
(`RatOfWordW`, `KTabW`) needs arithmetic on them, which needs `Fits w (2 ^ l + 1)`. This does not follow from
`Fits w (F + time …)`, since the time is polynomial in `l`; so `EvSpec.exec` assumes it.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace EvW

/-! ### Sizes -/

/-- **Bits from heights**: a rational of height at most `2 ^ b` has at most `2 b + 2` bits. -/
theorem ratBits_le_of_height {q : ℚ} {b : ℕ} (h : RatHeightLE b q) : ratBits q ≤ 2 * b + 2 := by
  unfold ratBits
  have h₁ : Nat.log 2 q.num.natAbs ≤ b :=
    (Nat.log_mono_right h.1).trans (by rw [Nat.log_pow (by norm_num)])
  have h₂ : Nat.log 2 q.den ≤ b := (Nat.log_mono_right h.2).trans (by rw [Nat.log_pow (by norm_num)])
  omega

/-- The entries of a family of fractions of size `h` have at most `2 h + 2` bits. -/
theorem ratBits_le_of_fracBound {p a b h : ℕ} {X : Fin p → Matrix (Fin a) (Fin b) ℚ} (hX : IqsFracBound X h)
    (i : Fin p) (x : Fin a) (y : Fin b) : ratBits (X i x y) ≤ 2 * h + 2 := by
  obtain ⟨e, N, he, heh, hN, hXe⟩ := hX
  exact ratBits_le_of_height ((hXe i x y).ratHeightLE he hN heh)

/-- The entries of a family of natural numbers at most `2 ^ l` have at most `l + 2` bits. -/
theorem ratBits_le_of_natBound {p a b l : ℕ} {X : Fin p → Matrix (Fin a) (Fin b) ℚ} (hX : IqsNatBound X l)
    (i : Fin p) (x : Fin a) (y : Fin b) : ratBits (X i x y) ≤ l + 2 := by
  obtain ⟨t, ht, hX'⟩ := hX i x y
  rw [hX']; exact ratBits_natCast_le ht

/-- `ratBits 0 = 2`. -/
theorem ratBits_zero' : ratBits (0 : ℚ) = 2 := by simp [ratBits]

/-- `ratBits 1 = 2`. -/
theorem ratBits_one' : ratBits (1 : ℚ) = 2 := by simp [ratBits]

/-- The bound on the bits of the factors of the terms. -/
def facBits (d h l : ℕ) : ℕ := 2 * h + powBits d l + d + l + 8

/-- The bound on the bits of the entries of the flat matrix, for `N` terms. -/
def bitsE (N d h l : ℕ) : ℕ := 2 * N * (4 * facBits d h l + zetaBits d) + 3

/-- **The bits of a sum of terms**, entry by entry. -/
theorem ratBits_sum_smul_le {w : ℕ} (hw : 2 ≤ w) {N k βc βz : ℕ} (coef : Fin N → ℚ) (Z : Fin N → Fin k → ℚ)
    (hc : ∀ t, ratBits (coef t) ≤ βc) (hZ : ∀ t i, ratBits (Z t i) ≤ βz) (i : Fin k) :
    ratBits ((∑ t, coef t • Z t) i) ≤ 2 * N * (βc + βz) + 3 := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := (sizes_dot hw Finset.univ coef fun t => Z t i).1
  have hs : ∑ t ∈ Finset.univ, (ratBits (coef t) + ratBits (Z t i)) ≤ N * (βc + βz) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) (fun t => ratBits (coef t) + ratBits (Z t i))
      (βc + βz) fun t _ => Nat.add_le_add (hc t) (hZ t i)
    rwa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  calc ratBits (∑ t, coef t * Z t i) ≤ 2 * ∑ t ∈ Finset.univ, (ratBits (coef t) + ratBits (Z t i)) + 3 := h
    _ ≤ 2 * (N * (βc + βz)) + 3 := by gcongr
    _ = 2 * N * (βc + βz) + 3 := by ring

/-! ### The decoders and the matrices by mode -/

/-- The decoder of the mode. -/
def decOf : Bool → Code .standard 200
  | false => EvDec.dec1
  | true => EvDec.dec2

/-- The instruction bound of the decoder of the mode. -/
def decTime : Bool → ℕ
  | false => 80
  | true => 60

/-- **The flat matrix of line 5 is the matrix of the sums.** -/
theorem tabMat_eq_ev1 {p m n d : ℕ} [NeZero d] (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} {N₀ : ℕ}
    (hc : IqsCodesOK N₀ c) (a b : ℕ) :
    TabW.tabMat (fun e : Fin (m * d * (n * d)) => ∑ t, (ev1F1 B e t * ev1F2 (a : ℚ) b e t * ev1F3 c (a : ℚ) b e t *
      ev1F4 Y c (a : ℚ) b e t) • cycZetaPow d (ev1Row c e t)) = evFlat (iqsEvAt false B d Y c a b) := by
  rw [← tabMat_evXY]
  congr 1
  funext e
  simp only [iqsEvAt, Bool.false_eq_true, ↓reduceIte]
  rw [iqsEv1_eq_terms B Y hc (a := (a : ℚ)) (b := (b : ℚ)) rfl rfl e]

/-- **The flat matrix of line 8 is the matrix of the sums.** -/
theorem tabMat_eq_ev2 {p m n d : ℕ} [NeZero d] (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} {N₀ : ℕ}
    (hc : IqsCodesOK N₀ c) (a b : ℕ) :
    TabW.tabMat (fun e : Fin (m * d * (n * d)) => ∑ t, (ev2F1 B e t * ev2F2 Y c e t * ev2F3 c (a : ℚ) b e t * 1) •
      cycZetaPow d (ev2Row c e t)) = evFlat (iqsEvAt true B d Y c a b) := by
  rw [← tabMat_evXY]
  congr 1
  funext e
  simp only [iqsEvAt, ↓reduceIte]
  rw [iqsEv2_eq_terms B Y hc (a := (a : ℚ)) (b := (b : ℚ)) rfl rfl e]

/-! ### The sizes of the factors -/

/-- The value of a candidate code is at most `2 ^ l`. -/
theorem codeVal_bits {q l : ℕ} {c : Fin q → IqsCode q} (hc : IqsCodesOK (2 ^ l + 1) c) (j : Fin q)
    (hj : ¬ (c j).isLeft) : ratBits (iqsCodeVal (c j)) ≤ l + 2 := by
  rcases hc j with h | ⟨k, hk, h⟩
  · rw [h] at hj; exact absurd rfl hj
  · rw [h]; exact ratBits_natCast_le (by omega)

/-- **The factors of line 5 have at most `facBits d h l` bits.** -/
theorem ev1_facBits {w : ℕ} (hw : 2 ≤ w) {p m n d h l a b : ℕ} [NeZero d] {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {Y : Fin p → Matrix (Fin d) (Fin d) ℚ} {c : Fin (p * (d * d)) → IqsCode (p * (d * d))}
    (hBs : IqsFracBound B h) (hYs : IqsFracBound Y h) (hcs : IqsCodesOK (2 ^ l + 1) c) (hal : a ≤ 2 ^ l)
    (hbl : b ≤ 2 ^ l) (e : Fin (m * d * (n * d))) (t : Fin (p * d * d)) :
    ratBits (ev1F1 B e t) ≤ facBits d h l ∧ ratBits (ev1F2 (a : ℚ) b e t) ≤ facBits d h l ∧
      ratBits (ev1F3 c (a : ℚ) b e t) ≤ facBits d h l ∧ ratBits (ev1F4 Y c (a : ℚ) b e t) ≤ facBits d h l := by
  have hd : 0 < d := NeZero.pos d
  have hq := (t.divNat.modNat).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := ratBits_le_of_fracBound hBs t.divNat.divNat (evX e).1 (evY e).1
    unfold ev1F1 facBits; omega
  · obtain ⟨h₁, h₂⟩ := ratBits_natCast_pow_le hal hbl hq
    unfold ev1F2 facBits; split_ifs <;> omega
  · unfold ev1F3
    split_ifs with hc hle
    · have := (ratBits_natCast_pow_le hal hbl (show d - 1 - (t.divNat.modNat : ℕ) < d by omega)).2
      unfold facBits; omega
    · have := (ratBits_natCast_pow_le hal hbl (show d - 1 - (t.divNat.modNat : ℕ) < d by omega)).1
      unfold facBits; omega
    · have := codeVal_bits hcs (ev1Code e t) hc
      unfold facBits; omega
  · unfold ev1F4
    split_ifs with hc hj
    · have := ratBits_le_of_fracBound hYs t.divNat.divNat t.modNat (t.modNat - evH e)
      unfold facBits; omega
    · have h₁ := ratBits_natCast_le (show d ≤ 2 ^ d from (Nat.lt_two_pow_self).le)
      have h₂ := (ratBits_natCast_pow_le hal hbl (show d - 1 < d by omega)).2
      have h₃ := (sizes_rat_mul hw (d : ℚ) ((a : ℚ) ^ (d - 1) * b)).1
      unfold facBits; omega
    · rw [ratBits_zero']; unfold facBits; omega

/-- **The factors of line 8 have at most `facBits d h l` bits.** -/
theorem ev2_facBits {p m n d h l a b : ℕ} [NeZero d] {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {Y : Fin p → Matrix (Fin d) (Fin d) ℚ} {c : Fin (p * (d * d)) → IqsCode (p * (d * d))}
    (hBs : IqsFracBound B h) (hYs : IqsNatBound Y l) (hcs : IqsCodesOK (2 ^ l + 1) c) (hal : a ≤ 2 ^ l)
    (hbl : b ≤ 2 ^ l) (e : Fin (m * d * (n * d))) (t : Fin (p * d)) :
    ratBits (ev2F1 B e t) ≤ facBits d h l ∧ ratBits (ev2F2 Y c e t) ≤ facBits d h l ∧
      ratBits (ev2F3 c (a : ℚ) b e t) ≤ facBits d h l ∧ ratBits (1 : ℚ) ≤ facBits d h l := by
  have hg := (t.modNat).2
  refine ⟨?_, ?_, ?_, by rw [ratBits_one']; unfold facBits; omega⟩
  · have := ratBits_le_of_fracBound hBs t.divNat (evX e).1 (evY e).1
    unfold ev2F1 facBits; omega
  · unfold ev2F2
    split_ifs with hc
    · have := ratBits_le_of_natBound hYs t.divNat t.modNat (evH e)
      unfold facBits; omega
    · have := codeVal_bits hcs (ev2Code e t) hc
      unfold facBits; omega
  · unfold ev2F3
    split_ifs with hc hs h0
    · have := (ratBits_natCast_pow_le hal hbl hg).1
      unfold facBits; omega
    · have := (ratBits_natCast_pow_le hal hbl hg).2
      unfold facBits; omega
    · rw [ratBits_one']; unfold facBits; omega
    · rw [ratBits_zero']; unfold facBits; omega

/-! ### The flat matrix -/

/-- **The number of terms and the flat matrix of the sums.** -/
def stageTab (mode : Bool) : Code .standard 256 := ram[ ⟪stepNum mode⟫; ⟪stepTab (decOf mode)⟫ ]

set_option maxHeartbeats 4000000 in
/-- **The flat matrix `evFlat (iqsEvAt mode B d Y c a b)`** with the bound on the bits of its entries. -/
theorem tabStage_exec (mode : Bool) {w : ℕ} (hw : 2 ≤ w) (x : Data 256)
    {p m n d h l F a b PB PY PC PW K DZ ONE T : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {Y : Fin p → Matrix (Fin d) (Fin d) ℚ} {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hd : 0 < d)
    (hD : x.regs evD = d) (hP : x.regs sP = p) (hM : x.regs sM = m) (hN : x.regs sN = n)
    (hPhi : x.regs sPhi = d.totient) (hPB : x.regs evPb = PB) (hPY : x.regs evPy = PY) (hPC : x.regs evPc = PC)
    (hPW : x.regs sPW = PW) (hK : x.regs sK = K) (hDZ : x.regs sDZ = DZ) (hONE : x.regs sOne = ONE)
    (hT : x.regs sT = T) (hone : x.regs kone = 1) (hbeta : x.regs evBeta = radix w)
    (hhalf : x.regs evHalf = w / 2) (hF : x.regs evFrontier = F)
    (hB : RatFamAt w x.mem PB B F) (hY : RatFamAt w x.mem PY Y F) (hC : CodeVecAt x.mem PC c F)
    (hcs : IqsCodesOK (2 ^ l + 1) c)
    (hVP : VecAt w x.mem PW (fun k : Fin d => (a : ℚ) ^ (k : ℕ)) F)
    (hVB : VecAt w x.mem (PW + d + 1) (fun k : Fin d => (a : ℚ) ^ (k : ℕ) * b) F)
    (hVK : VecAt w x.mem K (fun j : Fin (p * (d * d)) => ((x.mem (PC + j) - 1 : ℕ) : ℚ)) F)
    (hDZ0 : RatAt w x.mem (x.mem DZ) (if mode then 1 else (d : ℚ) * ((a : ℚ) ^ (d - 1) * b)) F)
    (hDZ1 : RatAt w x.mem (x.mem (DZ + 1)) 0 F) (hDZb : DZ + 1 < F) (hR1 : RatAt w x.mem ONE 1 F)
    (hZT : ZTabAt w x.mem T d F)
    (hBs : IqsFracBound B h) (hYs : IqsCoeffBound mode Y h l) (hal : a ≤ 2 ^ l) (hbl : b ≤ 2 ^ l)
    (hfB : Fits w (EvDec.decBound F p m n d))
    (hf₁ : Fits w (m * d * (n * d))) (hf₂ : Fits w (n * d)) (hf₃ : Fits w (m * d)) (hf₄ : Fits w (d * d))
    (hf₅ : Fits w (d + 1)) (hf₆ : Fits w (p * d * d)) (hf₇ : Fits w (p * d))
    (hfit : Fits w (F + TabW.alloc (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d))) :
    ∃ y, ExecWithin w (stageTab mode) x y
        (TabW.time (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d) (decTime mode) + 35) ∧
      y.regs sE = F ∧ CycMatAt w y.mem F (evFlat (iqsEvAt mode B d Y c a b)) (y.regs evFrontier) ∧
      (∀ r s i, ratBits (evFlat (iqsEvAt mode B d Y c a b) r s i) ≤ bitsE (numTerms mode p d) d h l) ∧
      F ≤ y.regs evFrontier ∧
      y.regs evFrontier ≤ F + TabW.alloc (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d) ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ sE → q ≠ ta → q ≠ sNum → q ≠ evFrontier → y.regs q = x.regs q := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hBm, hYm, hPCb, hPWb, hKb, hTb⟩ := EvDec.decAddr hB hY hC hVB hVK hZT
  unfold stageTab
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (stepNum_exec mode x hP hD hf₆ hf₇) with x₁ ⟨hm₁, hnum₁, hk₁⟩
  have r : ∀ q : Fin 256, q ≠ ta → q ≠ sNum → x₁.regs q = x.regs q := hk₁
  have e_mem : ∀ a, x₁.mem a = x.mem a := fun a => by rw [hm₁]
  cases mode
  · -- line 5
    rw [show numTerms false p d = p * d * d from rfl] at hnum₁ hfit ⊢
    rw [show decTime false = 80 from rfl]
    have hYs' : IqsFracBound Y h := hYs
    have hDZ0' : RatAt w x.mem (x.mem DZ) ((d : ℚ) * ((a : ℚ) ^ (d - 1) * b)) F := by simpa using hDZ0
    have hdec : ∀ r₀ : Fin 200 → ℕ, r₀ EvDec.cD = d → r₀ EvDec.cN = n → r₀ EvDec.cND = n * d → r₀ EvDec.cDD = d * d → r₀ EvDec.cDm1 = d - 1 → r₀ EvDec.cDp1 = d + 1 → r₀ EvDec.cPB = PB → r₀ EvDec.cPY = PY → r₀ EvDec.cPC = PC → r₀ EvDec.cPW = PW → r₀ EvDec.cK = K → r₀ EvDec.cDZ = DZ → r₀ EvDec.cONE = ONE → r₀ EvDec.cT = T →
        SumProdW.DecOK (decOf false) w F 80 (m * d * (n * d)) (p * d * d) x₁.mem r₀
          (EvDec.dec1U x.mem n d PC T) (EvDec.dec1P1 x.mem n d PB) (EvDec.dec1P2 x.mem n d PW)
          (EvDec.dec1P3 x.mem n d PC PW K) (EvDec.dec1P4 x.mem n d PC PY DZ) := by
      intro r₀ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      rw [hm₁]
      exact EvDec.dec1_ok hd h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 hBm hYm hPCb hPWb hKb hDZb hTb hfB
    have hsem := fun e t => EvDec.dec1_sem (a := (a : ℚ)) (b := (b : ℚ)) hB hY hC hVP hVB hVK hDZ0' hDZ1 hZT e t
    have hsem' : ∀ (e : Fin (m * d * (n * d))) (t : Fin (p * d * d)), VecAt w x₁.mem (EvDec.dec1U x.mem n d PC T e t) (cycZetaPow d (ev1Row c e t)) F ∧
        RatAt w x₁.mem (EvDec.dec1P1 x.mem n d PB e t) (ev1F1 B e t) F ∧
        RatAt w x₁.mem (EvDec.dec1P2 x.mem n d PW e t) (ev1F2 (a : ℚ) b e t) F ∧
        RatAt w x₁.mem (EvDec.dec1P3 x.mem n d PC PW K e t) (ev1F3 c (a : ℚ) b e t) F ∧
        RatAt w x₁.mem (EvDec.dec1P4 x.mem n d PC PY DZ e t) (ev1F4 Y c (a : ℚ) b e t) F := by
      intro e t; rw [hm₁]; exact hsem e t
    wram_call (stepTab_exec hw (decOf false) x₁ (m := m) (n := n) (d := d) (N := p * d * d) (F := F)
        (PB := PB) (PY := PY) (PC := PC) (PW := PW) (K := K) (DZ := DZ) (ONE := ONE) (T := T) (Td := 80)
        (βf := facBits d h l) (βz := zetaBits d) hdec
        (by rw [r evD (by decide) (by decide), hD]) (by rw [r sN (by decide) (by decide), hN])
        (by rw [r sM (by decide) (by decide), hM]) hnum₁ (by rw [r sPhi (by decide) (by decide), hPhi])
        (by rw [r evPb (by decide) (by decide), hPB]) (by rw [r evPy (by decide) (by decide), hPY])
        (by rw [r evPc (by decide) (by decide), hPC]) (by rw [r sPW (by decide) (by decide), hPW])
        (by rw [r sK (by decide) (by decide), hK]) (by rw [r sDZ (by decide) (by decide), hDZ])
        (by rw [r sOne (by decide) (by decide), hONE]) (by rw [r sT (by decide) (by decide), hT])
        (by rw [r kone (by decide) (by decide), hone]) (by rw [r evBeta (by decide) (by decide), hbeta])
        (by rw [r evHalf (by decide) (by decide), hhalf]) (by rw [r evFrontier (by decide) (by decide), hF])
        (fun e t => (hsem' e t).1) (fun e t => (hsem' e t).2.1) (fun e t => (hsem' e t).2.2.1)
        (fun e t => (hsem' e t).2.2.2.1) (fun e t => (hsem' e t).2.2.2.2)
        (fun e t i => ratBits_cycZetaPow_le d _ i) (fun e t => ev1_facBits hw hBs hYs' hcs hal hbl e t)
        hf₁ hf₂ hf₃ hf₄ hf₅ hfit)
      with y ⟨hE, hEm, hlo, hhi, hmem, hkeep⟩
    rw [tabMat_eq_ev1 B Y hcs a b] at hEm
    refine ⟨by omega, hE, hEm, fun r' s' i => ?_, hlo, hhi, fun a' ha' => by rw [hmem a' ha', e_mem],
      fun q h₁ h₂ h₃ h₄ h₅ => by rw [hkeep q h₁ h₂ h₃ h₅, r q h₃ h₄]⟩
    rw [← tabMat_eq_ev1 B Y hcs a b]
    exact ratBits_sum_smul_le hw _ _ (fun t => by
        obtain ⟨b₁, b₂, b₃, b₄⟩ := ev1_facBits hw hBs hYs' hcs hal hbl _ t
        exact SumProdW.ratBits_mul4_le hw b₁ b₂ b₃ b₄) (fun t i => ratBits_cycZetaPow_le d _ i) i
  · -- line 8
    rw [show numTerms true p d = p * d from rfl] at hnum₁ hfit ⊢
    rw [show decTime true = 60 from rfl]
    have hYs' : IqsNatBound Y l := hYs
    have hDZ0' : RatAt w x.mem (x.mem DZ) 1 F := by simpa using hDZ0
    have hdec : ∀ r₀ : Fin 200 → ℕ, r₀ EvDec.cD = d → r₀ EvDec.cN = n → r₀ EvDec.cND = n * d → r₀ EvDec.cDD = d * d → r₀ EvDec.cDm1 = d - 1 → r₀ EvDec.cDp1 = d + 1 → r₀ EvDec.cPB = PB → r₀ EvDec.cPY = PY → r₀ EvDec.cPC = PC → r₀ EvDec.cPW = PW → r₀ EvDec.cK = K → r₀ EvDec.cDZ = DZ → r₀ EvDec.cONE = ONE → r₀ EvDec.cT = T →
        SumProdW.DecOK (decOf true) w F 60 (m * d * (n * d)) (p * d) x₁.mem r₀
          (EvDec.dec2U x.mem n d PC T) (EvDec.dec2P1 x.mem n d PB) (EvDec.dec2P2 x.mem n d PC PY K)
          (EvDec.dec2P3 x.mem n d PC PW DZ) (fun _ _ => ONE) := by
      intro r₀ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      rw [hm₁]
      exact EvDec.dec2_ok hd h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hBm hYm hPCb hPWb hKb hDZb hTb hfB
    have hsem := fun e t => EvDec.dec2_sem (a := (a : ℚ)) (b := (b : ℚ)) hB hY hC hVP hVB hVK hDZ0' hDZ1 hR1 hZT e t
    have hsem' : ∀ (e : Fin (m * d * (n * d))) (t : Fin (p * d)), VecAt w x₁.mem (EvDec.dec2U x.mem n d PC T e t) (cycZetaPow d (ev2Row c e t)) F ∧
        RatAt w x₁.mem (EvDec.dec2P1 x.mem n d PB e t) (ev2F1 B e t) F ∧
        RatAt w x₁.mem (EvDec.dec2P2 x.mem n d PC PY K e t) (ev2F2 Y c e t) F ∧
        RatAt w x₁.mem (EvDec.dec2P3 x.mem n d PC PW DZ e t) (ev2F3 c (a : ℚ) b e t) F ∧
        RatAt w x₁.mem ONE 1 F := by
      intro e t; rw [hm₁]; exact hsem e t
    wram_call (stepTab_exec hw (decOf true) x₁ (m := m) (n := n) (d := d) (N := p * d) (F := F)
        (PB := PB) (PY := PY) (PC := PC) (PW := PW) (K := K) (DZ := DZ) (ONE := ONE) (T := T) (Td := 60)
        (βf := facBits d h l) (βz := zetaBits d) (F₄ := fun _ _ => 1) hdec
        (by rw [r evD (by decide) (by decide), hD]) (by rw [r sN (by decide) (by decide), hN])
        (by rw [r sM (by decide) (by decide), hM]) hnum₁ (by rw [r sPhi (by decide) (by decide), hPhi])
        (by rw [r evPb (by decide) (by decide), hPB]) (by rw [r evPy (by decide) (by decide), hPY])
        (by rw [r evPc (by decide) (by decide), hPC]) (by rw [r sPW (by decide) (by decide), hPW])
        (by rw [r sK (by decide) (by decide), hK]) (by rw [r sDZ (by decide) (by decide), hDZ])
        (by rw [r sOne (by decide) (by decide), hONE]) (by rw [r sT (by decide) (by decide), hT])
        (by rw [r kone (by decide) (by decide), hone]) (by rw [r evBeta (by decide) (by decide), hbeta])
        (by rw [r evHalf (by decide) (by decide), hhalf]) (by rw [r evFrontier (by decide) (by decide), hF])
        (fun e t => (hsem' e t).1) (fun e t => (hsem' e t).2.1) (fun e t => (hsem' e t).2.2.1)
        (fun e t => (hsem' e t).2.2.2.1) (fun e t => (hsem' e t).2.2.2.2)
        (fun e t i => ratBits_cycZetaPow_le d _ i) (fun e t => ev2_facBits hBs hYs' hcs hal hbl e t)
        hf₁ hf₂ hf₃ hf₄ hf₅ hfit)
      with y ⟨hE, hEm, hlo, hhi, hmem, hkeep⟩
    rw [tabMat_eq_ev2 B Y hcs a b] at hEm
    refine ⟨by omega, hE, hEm, fun r' s' i => ?_, hlo, hhi, fun a' ha' => by rw [hmem a' ha', e_mem],
      fun q h₁ h₂ h₃ h₄ h₅ => by rw [hkeep q h₁ h₂ h₃ h₅, r q h₃ h₄]⟩
    rw [← tabMat_eq_ev2 B Y hcs a b]
    exact ratBits_sum_smul_le hw _ _ (fun t => by
        obtain ⟨b₁, b₂, b₃, b₄⟩ := ev2_facBits hBs hYs' hcs hal hbl _ t
        exact SumProdW.ratBits_mul4_le hw b₁ b₂ b₃ b₄) (fun t i => ratBits_cycZetaPow_le d _ i) i

/-! ### The cost -/

/-- `TabW.time` with `d` in place of `φ(d)` (monotone in `d`). -/
def tabTimeD (R C N d βf βz Td : ℕ) : ℕ := R * C * (SumProdW.time N d βf βz Td + 6) + 13

/-- `TabW.alloc` with `d` in place of `φ(d)` (monotone in `d`). -/
def tabAllocD (R C N d βf βz : ℕ) : ℕ := R * C + 3 + R * C * SumProdW.alloc N d βf βz

/-- `TabW.time` is at most `tabTimeD`. -/
theorem tabTime_le {R C N d βf βz Td : ℕ} (hT : Td ≤ 80) :
    TabW.time R C N d βf βz Td ≤ tabTimeD R C N d βf βz 80 := by
  have := TabW.sumProd_time_mono (N := N) (βf := βf) (βz := βz) le_rfl (Nat.totient_le d) le_rfl le_rfl hT
  unfold TabW.time tabTimeD
  gcongr

/-- `TabW.alloc` is at most `tabAllocD`. -/
theorem tabAlloc_le {R C N d βf βz : ℕ} : TabW.alloc R C N d βf βz ≤ tabAllocD R C N d βf βz := by
  have := TabW.sumProd_alloc_mono (N := N) (βf := βf) (βz := βz) le_rfl (Nat.totient_le d) le_rfl le_rfl
  unfold TabW.alloc tabAllocD
  gcongr

/-- **The instruction and cell bound of `EvW`.** -/
def time (mode : Bool) (p m n d h l : ℕ) : ℕ :=
  2 * CycFieldW.time d + 5 * (RatOfWordW.time (l + d) + RatOfWordW.alloc (l + d)) +
    (PowW.time d l + PowW.alloc d l) + (RatMul.time (dbpBits d l) (dbpBits d l) +
      RatMul.alloc (dbpBits d l) (dbpBits d l)) +
    (KTabW.time (p * (d * d)) l + KTabW.alloc (p * (d * d)) l) +
    (tabTimeD (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d) 80 +
      tabAllocD (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d)) +
    (RegRepW.time (m * d) (n * d) d (bitsE (numTerms mode p d) d h l) +
      RegRepW.alloc (m * d) (n * d) d (bitsE (numTerms mode p d) d h l)) +
    m * d * (n * d) + p * d * d + d * (d * d) + m * d + n * d + d + 200

/-! ### The program -/

/-- **The evaluation at a grid point**, in the registers of `EvSpec`. -/
def program (mode : Bool) : Code .standard 256 := ram[
  kone ← #1; kzero ← #0;
  ⟪stepField⟫;
  ⟪stepRat kzero sZero⟫; ⟪stepRat kone sOne⟫; ⟪stepRat evA sA⟫; ⟪stepRat evB sB⟫; ⟪stepRat evD sD⟫;
  ⟪stepPow⟫; ⟪stepDBP⟫; ⟪stepDZ (if mode then sOne else sDBP)⟫; ⟪stepK⟫;
  ⟪stageTab mode⟫; ⟪stepReg⟫ ]

end EvW

end ShortestVectorLIP.WordRAM.IqsW
