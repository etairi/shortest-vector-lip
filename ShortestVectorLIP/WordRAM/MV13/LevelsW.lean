import ShortestVectorLIP.WordRAM.MV13.MonoW

/-!
# [MV13] on the word RAM, XII: the levels of `VoronoiCell`

The loop of `VoronoiCell` ([MV13, Algorithm 3]) on the reduced basis `B' = lllInt B₀`: from the
list `V₁ = [b'₁, −b'₁]`, the levels `n = 2, …, k` each run `VRelevant` with the negations
(`VRelevantW`, with the Gram determinants `d_{n−1}`, `d_n` read from a vector of pointers) and
`VFilter` (a code `VS : VFilterSpec`), which gives `V_n = voronoiLevels B' n` exactly. It proves no
numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open ShortestVectorLIP.MV13
open ShortestVectorLIP.LLL (toK gsDet lllInt maxNormSq)

variable {m : ℕ}

/-- The squared norms of the input of `VFilter` at level `j + 2` are below the global bound. -/
theorem vRelevantCat_le_Qbd {k : ℕ} {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀)
    {j : ℕ} (hj : j + 2 ≤ k) {dI DI : ℤ}
    (hd : (dI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ) (j + 1))
    (hD : (DI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ)
      (j + 2)) :
    ∀ u ∈ vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1)) ++
      (vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1))).map Neg.neg,
      u ⬝ᵥ u ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
  have hN1 : 1 ≤ maxNormSq B₀ := ShortestVectorLIP.LLL.one_le_maxNormSq B₀
  have hU : ∀ u ∈ vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1)),
      u ⬝ᵥ u ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
    intro u hu
    rw [VRelevantW.vRelevantZ_eq_rrOut] at hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    have hi' : i < 2 ^ (j + 2) := List.mem_range.mp hi
    obtain ⟨-, -, -, -, -, hxx, -, -⟩ := rrFacts hB₀ hj hi' hd hD
    have hsq : (j + 2) * (j + 2) ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
      have h1 : (j + 2) * (j + 2) ≤ (k + 4) * (k + 4) := Nat.mul_le_mul (by omega) (by omega)
      have hk4 : (k + 4) ^ 2 = (k + 4) * (k + 4) := sq _
      have hk4' : (k + 4) ^ 2 ≤ (k + 4) ^ 2 * 2 ^ (k + 4) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have h8 : ((j + 2) * (j + 2) * Ebd k (maxNormSq B₀) : ℕ) ≤ Qbd k (maxNormSq B₀) :=
      mul_Ebd_le_Qbd hN1 hsq
    have h9 : (((j + 2) * (j + 2) * Ebd k (maxNormSq B₀) : ℕ) : ℤ) ≤ (Qbd k (maxNormSq B₀) : ℤ) :=
      by exact_mod_cast h8
    push_cast at h9
    unfold VRelevantW.rrOut
    linarith
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hU u hu
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [neg_dotProduct_neg]; exact hU v hv

namespace LevelsW

/-! ### Registers -/

/-- `VRelevantW.pb` in the bank. -/
abbrev vPb : Fin 330 := 260
/-- `VRelevantW.nn` in the bank. -/
abbrev vNn : Fin 330 := 261
/-- `VRelevantW.pv` in the bank. -/
abbrev vPv : Fin 330 := 262
/-- `VRelevantW.nv` in the bank. -/
abbrev vNv : Fin 330 := 263
/-- `VRelevantW.pD` in the bank. -/
abbrev vPD : Fin 330 := 264
/-- `VRelevantW.pd` in the bank. -/
abbrev vPd : Fin 330 := 265
/-- `VRelevantW.pz` in the bank. -/
abbrev vPz : Fin 330 := 266
/-- `VRelevantW.pzv` in the bank. -/
abbrev vPzv : Fin 330 := 267
/-- `VRelevantW.p1` in the bank. -/
abbrev vP1 : Fin 330 := 268
/-- `VRelevantW.pm1` in the bank. -/
abbrev vPm1 : Fin 330 := 269
/-- `VRelevantW.len` in the bank. -/
abbrev vLen : Fin 330 := 270
/-- `VRelevantW.pow2` in the bank. -/
abbrev vPow : Fin 330 := 271
/-- `VRelevantW.beta` in the bank. -/
abbrev vBeta : Fin 330 := 272
/-- `VRelevantW.half` in the bank. -/
abbrev vHalf : Fin 330 := 273
/-- `VRelevantW.frontier` in the bank. -/
abbrev vFrontier : Fin 330 := 274
/-- `VRelevantW.res` in the bank. -/
abbrev vRes : Fin 330 := 275
/-- `VRelevantW.nres` in the bank. -/
abbrev vNres : Fin 330 := 276
/-- `vfPu` of `VFilter` in the bank. -/
abbrev fPu : Fin 330 := 140
/-- `vfNu` of `VFilter` in the bank. -/
abbrev fNu : Fin 330 := 141
/-- `vfPz` of `VFilter` in the bank. -/
abbrev fPz : Fin 330 := 142
/-- `vfLen` of `VFilter` in the bank. -/
abbrev fLen : Fin 330 := 143
/-- `vfBeta` of `VFilter` in the bank. -/
abbrev fBeta : Fin 330 := 144
/-- `vfFrontier` of `VFilter` in the bank. -/
abbrev fFrontier : Fin 330 := 145
/-- `vfRes` of `VFilter` in the bank. -/
abbrev fRes : Fin 330 := 146
/-- `vfNres` of `VFilter` in the bank. -/
abbrev fNres : Fin 330 := 147
/-- Input: the address of row `0` of the reduced basis (preserved). -/
abbrev pb : Fin 330 := 300
/-- Input: `k + 1` (preserved). -/
abbrev kk1 : Fin 330 := 301
/-- Input: the address of the pointer to `d_0` (`d_l` at `pdv + l`; preserved). -/
abbrev pdv : Fin 330 := 302
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 330 := 303
/-- Input: the zero vector (preserved). -/
abbrev pzv : Fin 330 := 304
/-- Input: the integer `1` (preserved). -/
abbrev p1 : Fin 330 := 305
/-- Input: the integer `−1` (preserved). -/
abbrev pm1 : Fin 330 := 306
/-- Input: `m` (preserved). -/
abbrev len : Fin 330 := 307
/-- The radix (preserved). -/
abbrev beta : Fin 330 := 308
/-- `w / 2` (preserved). -/
abbrev half : Fin 330 := 309
/-- The frontier. -/
abbrev frontier : Fin 330 := 310
/-- State: the list `V_{n−1}`. -/
abbrev pv : Fin 330 := 311
/-- State: its length. -/
abbrev nv : Fin 330 := 312
/-- State: the level `n`. -/
abbrev nn : Fin 330 := 313
/-- State: `2^{n−1}`. -/
abbrev pow2 : Fin 330 := 314
/-- The pointer to `d_n`. -/
abbrev pD : Fin 330 := 315
/-- The pointer to `d_{n−1}`. -/
abbrev pd : Fin 330 := 316
/-- The list `U ++ (−U)`. -/
abbrev pu : Fin 330 := 317
/-- Its length. -/
abbrev nu : Fin 330 := 318
/-- Scratch. -/
abbrev t : Fin 330 := 319
/-- Constant one. -/
abbrev one : Fin 330 := 320

/-- A register of the program (`≥ 300`) is not in the bank. -/
theorem bank_ne {q : Fin 330} (hq : 300 ≤ q.val) :
    q ≠ vPb ∧ q ≠ vNn ∧ q ≠ vPv ∧ q ≠ vNv ∧ q ≠ vPD ∧ q ≠ vPd ∧ q ≠ vPz ∧ q ≠ vPzv ∧ q ≠ vP1 ∧
      q ≠ vPm1 ∧ q ≠ vLen ∧ q ≠ vPow ∧ q ≠ vBeta ∧ q ≠ vHalf ∧ q ≠ vFrontier ∧ q ≠ fPu ∧
      q ≠ fNu ∧ q ≠ fPz ∧ q ≠ fLen ∧ q ≠ fBeta ∧ q ≠ fFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! ### The program -/

/-- One level: `d_{n−1}`, `d_n`, `VRelevant` with the negations, `VFilter`. -/
def body (S : CvppSpec) (VS : VFilterSpec) : Code .standard 330 := ram[
  t ← pdv + nn; pD ← *t; t ← t - one; pd ← *t;
  vPb ← pb; vNn ← nn; vPv ← pv; vNv ← nv; vPD ← pD; vPd ← pd; vPz ← pz; vPzv ← pzv; vP1 ← p1;
  vPm1 ← pm1; vLen ← len; vPow ← pow2; vBeta ← beta; vHalf ← half; vFrontier ← frontier;
  ⟪(VRelevantW.program S).rename (natBank (by norm_num))⟫;
  frontier ← vFrontier; pu ← vRes; nu ← vNres;
  fPu ← pu; fNu ← nu; fPz ← pz; fLen ← len; fBeta ← beta; fFrontier ← frontier;
  ⟪VS.program.rename (natBank (by norm_num))⟫;
  frontier ← fFrontier; pv ← fRes; nv ← fNres;
  pow2 ← pow2 + pow2; nn ← nn + one ]

/-- **The levels `n = 2, …, k`** of `VoronoiCell`. -/
def program (S : CvppSpec) (VS : VFilterSpec) : Code .standard 330 := ram[
  one ← #1; while nn < kk1 do [ ⟪body S VS⟫ ] ]

/-- The instruction bound of one level, uniform over the levels of a run on `k` rows. -/
def levelTime (S : CvppSpec) (VS : VFilterSpec) (m k K : ℕ) : ℕ :=
  VRelevantW.time S m (k - 2) (2 ^ k) K + VS.time m (2 ^ k + 2 ^ k) K + 60

/-- The cells allocated by one level, uniform over the levels. -/
def levelAlloc (S : CvppSpec) (VS : VFilterSpec) (m k K : ℕ) : ℕ :=
  VRelevantW.alloc S m (k - 2) (2 ^ k) K + VS.time m (2 ^ k + 2 ^ k) K

/-- The instruction bound of the levels. -/
def time (S : CvppSpec) (VS : VFilterSpec) (m k K : ℕ) : ℕ :=
  (k - 1) * (levelTime S VS m k K + 2) + 3

/-- The cells allocated by the levels. -/
def alloc (S : CvppSpec) (VS : VFilterSpec) (m k K : ℕ) : ℕ := (k - 1) * levelAlloc S VS m k K

/-! ### The loop -/

/-- The registers written by the loop (besides the bank). -/
def loopRegs : List (Fin 330) := [frontier, pv, nv, nn, pow2, pD, pd, pu, nu, t]

/-- The invariant at level `n` (the lists `V_{n−1}` are done). -/
def Inv (w : ℕ) (x₀ : Data 330) (F₀ E : ℕ) {k : ℕ} (B₀ : Fin k → Fin m → ℤ) (n : ℕ)
    (y : Data 330) : Prop :=
  (∀ q : Fin 330, 300 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧ 2 ≤ n ∧
    y.regs nn = n ∧ y.regs pow2 = 2 ^ (n - 1) ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + (n - 2) * E ∧ (∀ a < F₀, y.mem a = x₀.mem a) ∧
    VNListAt w y.mem (y.regs pv) (voronoiLevels (lllInt B₀) (n - 1)) (y.regs frontier) ∧
    y.regs nv = (voronoiLevels (lllInt B₀) (n - 1)).length

set_option maxHeartbeats 4000000 in
/-- **One level.** -/
theorem body_step (S : CvppSpec) (VS : VFilterSpec) {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 330)
    {F₀ K k : ℕ} {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀)
    {Pb Pdv Pz Pzv P1 Pm1 : ℕ} {dv : ℕ → ℤ}
    (hdv : ∀ l ≤ k, (dv l : ℚ) = gsDet (toK (lllInt B₀) : Fin k → Fin m → ℚ) l)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2) (hpb : x₀.regs pb = Pb)
    (hpdv : x₀.regs pdv = Pdv) (hpz : x₀.regs pz = Pz) (hpzv : x₀.regs pzv = Pzv)
    (hp1 : x₀.regs p1 = P1) (hpm1 : x₀.regs pm1 = Pm1) (hlen : x₀.regs len = m)
    (hone : x₀.regs one = 1)
    (hrows : ∀ i < k, PVecAt w x₀.mem (Pb + i * m) (rowsOf (lllInt B₀) i) F₀)
    (hdA : ∀ l ≤ k, IntAt w x₀.mem (x₀.mem (Pdv + l)) (dv l) F₀) (hPdv : Pdv + k < F₀)
    (hzA : IntAt w x₀.mem Pz 0 F₀) (hzvA : PVecAt w x₀.mem Pzv (0 : Fin m → ℤ) F₀)
    (h1A : IntAt w x₀.mem P1 1 F₀) (hm1A : IntAt w x₀.mem Pm1 (-1) F₀)
    (hK : 2 * Qbd k (maxNormSq B₀) < 2 ^ K)
    (hfit : Fits w (F₀ + (k - 1) * levelAlloc S VS m k K)) (y : Data 330)
    (hy : Inv w x₀ F₀ (levelAlloc S VS m k K) B₀ (y.regs nn) y) (hlt : y.regs nn < k + 1) :
    ∃ z, ExecWithin w (body S VS) y z (levelTime S VS m k K) ∧
      Inv w x₀ F₀ (levelAlloc S VS m k K) B₀ (y.regs nn + 1) z ∧ z.regs nn = y.regs nn + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, y.regs nn = n := ⟨_, rfl⟩
  rw [hn] at hy hlt ⊢
  obtain ⟨hfr, h2n, hnn, hpow, hFy₀, hFy₁, hmy, hVA, hnv⟩ := hy
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have hj : j + 2 ≤ k := by omega
  simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega] at hpow hFy₁ hVA hnv
  set E := levelAlloc S VS m k K with hE
  obtain ⟨Fy, hFye⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨Pv, hPv⟩ : ∃ p, y.regs pv = p := ⟨_, rfl⟩
  rw [hFye] at hFy₀ hFy₁ hVA
  rw [hPv] at hVA
  have ky : ∀ q : Fin 330, 300 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hfr
  have hmF : ∀ a < F₀, y.mem a = x₀.mem a := hmy
  -- the lengths and the bounds
  obtain ⟨hlenU, hlenV, -, -, -⟩ := voronoiLevel_bounds hB₀ hj
  have hpowk : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj
  have h4j : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  have hV2 : (voronoiLevels (lllInt B₀) (j + 1)).length ≤ 2 ^ k := by omega
  have hVRt := mono_VR_time S (le_refl m) (show j ≤ k - 2 by omega) hV2 (le_refl K)
  have hVRa := mono_VR_alloc S (le_refl m) (show j ≤ k - 2 by omega) hV2 (le_refl K)
  have hVSt := VS.time_mono (le_refl m) (show 2 ^ (j + 2) + 2 ^ (j + 2) ≤ 2 ^ k + 2 ^ k by omega)
    (le_refl K)
  have hEdef : E = VRelevantW.alloc S m (k - 2) (2 ^ k) K + VS.time m (2 ^ k + 2 ^ k) K := rfl
  have hjE : (j + 1) * E ≤ (k - 1) * E := Nat.mul_le_mul_right _ (by omega)
  have hsE : (j + 1) * E = j * E + E := by ring
  -- the Gram determinants
  have hd : (dv (j + 1) : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) :
      Fin (j + 2) → Fin m → ℚ) (j + 1) := by
    rw [gsDet_prefixZ (lllInt B₀) hj (by omega)]; exact hdv (j + 1) (by omega)
  have hD : (dv (j + 2) : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) :
      Fin (j + 2) → Fin m → ℚ) (j + 2) := by
    rw [gsDet_prefixZ (lllInt B₀) hj le_rfl]; exact hdv (j + 2) hj
  have hdcell : y.mem (Pdv + (j + 2)) = x₀.mem (Pdv + (j + 2)) := hmF _ (by omega)
  have hdcell' : y.mem (Pdv + (j + 2) - 1) = x₀.mem (Pdv + (j + 1)) := by
    rw [show Pdv + (j + 2) - 1 = Pdv + (j + 1) by omega]; exact hmF _ (by omega)
  have kβ : y.regs beta = radix w := by rw [ky beta (by decide) (by decide), hbeta]
  have kh : y.regs half = w / 2 := by rw [ky half (by decide) (by decide), hhalf]
  have kpb : y.regs pb = Pb := by rw [ky pb (by decide) (by decide), hpb]
  have kpdv : y.regs pdv = Pdv := by rw [ky pdv (by decide) (by decide), hpdv]
  have kpz : y.regs pz = Pz := by rw [ky pz (by decide) (by decide), hpz]
  have kpzv : y.regs pzv = Pzv := by rw [ky pzv (by decide) (by decide), hpzv]
  have kp1 : y.regs p1 = P1 := by rw [ky p1 (by decide) (by decide), hp1]
  have kpm1 : y.regs pm1 = Pm1 := by rw [ky pm1 (by decide) (by decide), hpm1]
  have klen : y.regs len = m := by rw [ky len (by decide) (by decide), hlen]
  have kone : y.regs one = 1 := by rw [ky one (by decide) (by decide), hone]
  have hfa : Fits w (Pdv + (j + 2)) := hfit.of_le (by omega)
  unfold body
  wram_exec [kpdv, hnn, hdcell, kone, hdcell', kpb, hPv, hnv, kpz, kpzv, kp1, kpm1, klen, hpow, kβ,
    kh, hFye]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hmv : ∀ a < F₀, y₁.mem a = x₀.mem a := fun a ha => by rw [em₁, hmF a ha]
  -- `VRelevant`
  wram_call (VRelevantW.exec_rename S (natBank (k := 300) (n := 330) (by norm_num))
    (natBank_injective _) hw y₁ (F := Fy) (K := K) (k := k) (j := j) (B₀ := B₀) hB₀ hj
    (Pb := Pb) (Pv := Pv) (PD := x₀.mem (Pdv + (j + 2))) (Pd := x₀.mem (Pdv + (j + 1)))
    (Pz := Pz) (Pzv := Pzv) (P1 := P1) (Pm1 := Pm1) (dI := dv (j + 1)) (DI := dv (j + 2)) hd hD
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (fun i hi => ((hrows i (by omega)).mono_mem hmv).mono hFy₀)
    (by rw [em₁]; exact hVA)
    (((hdA (j + 2) hj).mono_mem hmv).mono hFy₀)
    (((hdA (j + 1) (by omega)).mono_mem hmv).mono hFy₀)
    ((hzA.mono_mem hmv).mono hFy₀) ((hzvA.mono_mem hmv).mono hFy₀)
    ((h1A.mono_mem hmv).mono hFy₀) ((hm1A.mono_mem hmv).mono hFy₀) hK
    (hfit.of_le (by omega)))
    with y₂ ⟨hU₂, hnres₂, hF₂, hF₂', hm₂, -, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs vFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Pu, hPu⟩ : ∃ p, y₂.regs vRes = p := ⟨_, rfl⟩
  replace hU₂ := hF₂e ▸ hPu ▸ hU₂
  replace hF₂ : Fy ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' := hF₂e ▸ hF₂'
  have hnres₂' : y₂.regs vNres = 2 ^ (j + 2) + 2 ^ (j + 2) := hnres₂
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 330, 300 ≤ q.val → q ≠ t → q ≠ pD → q ≠ pd → y₂.regs q = y.regs q :=
    fun q hq h₁ h₂ h₃ => by
      rw [hout₂ q (natBank_ne _ hq)]; subst hy₁
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
        c₁₉, c₂₀, c₂₁⟩ := bank_ne hq
      wram_simp
  set U := vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1)) with hUdef
  have hlenCat : (U ++ U.map Neg.neg).length = 2 ^ (j + 2) + 2 ^ (j + 2) := by
    rw [List.length_append, List.length_map, hUdef, length_vRelevantZ]
  wram_exec [hF₂e, hPu, hnres₂', k₂ pz (by decide) (by decide) (by decide) (by decide), kpz,
    k₂ len (by decide) (by decide) (by decide) (by decide), klen,
    k₂ beta (by decide) (by decide) (by decide) (by decide), kβ]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- `VFilter`
  wram_call (VS.exec_rename (natBank (k := 160) (n := 330) (by norm_num)) (natBank_injective _) hw
    y₃ (F := F₂) (b := K) (Pu := Pu) (Pz := Pz) (U := U ++ U.map Neg.neg)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp [hlenCat]) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by rw [em₃]; exact hU₂)
    (by rw [em₃]; exact (hzA.mono_mem fun a ha => by
      rw [hm₂' a (by omega), hmF a ha]).mono (by omega))
    (fun u hu => by
      have h1 := vRelevantCat_le_Qbd hB₀ hj hd hD u hu
      have h2 : ((Qbd k (maxNormSq B₀) : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at h2; linarith)
    (hfit.of_le (by rw [hlenCat]; omega)))
    with y₄ ⟨hV₄, hnv₄, hF₄, hF₄', hm₄, -, -, -, -, -, hout₄⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs fFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Pv', hPv'⟩ : ∃ p, y₄.regs fRes = p := ⟨_, rfl⟩
  replace hV₄ := hF₄e ▸ hPv' ▸ hV₄
  replace hF₄ : F₂ ≤ F₄ := hF₄e ▸ hF₄
  replace hF₄' := hF₄e ▸ hF₄'
  rw [hlenCat] at hF₄'
  have hnv₄' : y₄.regs fNres = (vFilterZ (U ++ U.map Neg.neg)).length := hnv₄
  have k₄ : ∀ q : Fin 330, 300 ≤ q.val → q ≠ t → q ≠ pD → q ≠ pd → q ≠ pu → q ≠ nu →
      q ≠ frontier → y₄.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [hout₄ q (natBank_ne _ (by omega))]; subst hy₃
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁⟩ := bank_ne hq
    wram_simp; exact k₂ q hq h₁ h₂ h₃
  have hE2 : 2 ^ (j + 2) ≤ E := by
    have h1 : 2 ^ (j + 2) ≤ 2 ^ (k - 2 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (k - 2 + 2) ≤ VRelevantW.alloc S m (k - 2) (2 ^ k) K := by
      unfold VRelevantW.alloc; omega
    rw [hEdef]; omega
  have hEk : E ≤ (k - 1) * E := Nat.le_mul_of_pos_left _ (by omega)
  have hfp : Fits w (2 ^ (j + 1) + 2 ^ (j + 1)) := hfit.of_le (by
    have : 2 ^ (j + 1) + 2 ^ (j + 1) = 2 ^ (j + 2) := by ring
    omega)
  have hfn : Fits w (j + 2 + 1) := hfit.of_le (by
    have h0 : j + 3 ≤ 2 ^ (j + 2) := by
      have := Nat.lt_two_pow_self (n := j + 2); omega
    omega)
  wram_exec [hF₄e, hPv', hnv₄', k₄ pow2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hpow, k₄ nn (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide), hnn, k₄ one (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), kone]
  have hVSt' : VS.time m (U ++ U.map Neg.neg).length K ≤ VS.time m (2 ^ k + 2 ^ k) K := by
    rw [hlenCat]; exact hVSt
  refine ⟨by unfold levelTime; omega, ⟨fun q hq hn' => ?_, by omega, by wram_simp, ?_, ?_, ?_,
    fun a ha => ?_, ?_, ?_⟩, by wram_simp⟩
  · have hn'' := hn'
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn''
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := hn''
    wram_simp
    rw [k₄ q hq n₁₀ n₆ n₇ n₈ n₉ n₁, ky q hq hn']
  · wram_simp
    show 2 ^ (j + 1) + 2 ^ (j + 1) = 2 ^ (j + 2 + 1 - 1)
    rw [show j + 2 + 1 - 1 = j + 2 by omega, ← two_mul, ← pow_succ']
  · wram_simp; omega
  · wram_simp
    rw [show j + 2 + 1 - 2 = j + 1 by omega]
    omega
  · wram_simp
    rw [hm₄ a (by omega), em₃, hm₂' a (by omega), hmF a ha]
  · wram_simp
    rw [voronoiLevels]
    exact hV₄
  · wram_simp
    rw [voronoiLevels]

/-- **The levels on the word RAM.** On the reduced basis `B' = lllInt B₀` of `k ≥ 1` linearly
independent rows: with the rows of `B'` at `Pb + i m`, the Gram determinants `d_l = dv l`
(`l ≤ k`) at the pointers `Pdv + l`, the list `V₁` in `pv` (`nn = 2`, `pow2 = 2`), the constants,
the codes `S`, `VS` and the global bound `2 Qbd k N₀ < 2 ^ K`, the program leaves in `pv` the list
`voronoiLevels B' k` and its length in `nv`, within `time S VS m k K` instructions and
`alloc S VS m k K` cells. -/
theorem exec (S : CvppSpec) (VS : VFilterSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 330) {F K k : ℕ}
    {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀) (hk : 1 ≤ k)
    {Pb Pdv Pz Pzv P1 Pm1 Pv : ℕ} {dv : ℕ → ℤ}
    (hdv : ∀ l ≤ k, (dv l : ℚ) = gsDet (toK (lllInt B₀) : Fin k → Fin m → ℚ) l)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpb : x.regs pb = Pb) (hkk1 : x.regs kk1 = k + 1) (hpdv : x.regs pdv = Pdv)
    (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv) (hp1 : x.regs p1 = P1)
    (hpm1 : x.regs pm1 = Pm1) (hlen : x.regs len = m) (hpv : x.regs pv = Pv)
    (hnv : x.regs nv = (voronoiLevels (lllInt B₀) 1).length) (hnn : x.regs nn = 2)
    (hpow : x.regs pow2 = 2)
    (hrows : ∀ i < k, PVecAt w x.mem (Pb + i * m) (rowsOf (lllInt B₀) i) F)
    (hdA : ∀ l ≤ k, IntAt w x.mem (x.mem (Pdv + l)) (dv l) F) (hPdv : Pdv + k < F)
    (hVA : VNListAt w x.mem Pv (voronoiLevels (lllInt B₀) 1) F)
    (hzA : IntAt w x.mem Pz 0 F) (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (h1A : IntAt w x.mem P1 1 F) (hm1A : IntAt w x.mem Pm1 (-1) F)
    (hK : 2 * Qbd k (maxNormSq B₀) < 2 ^ K)
    (hfit : Fits w (F + alloc S VS m k K)) :
    ∃ y, ExecWithin w (program S VS) x y (time S VS m k K) ∧
      VNListAt w y.mem (y.regs pv) (voronoiLevels (lllInt B₀) k) (y.regs frontier) ∧
      y.regs nv = (voronoiLevels (lllInt B₀) k).length ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S VS m k K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 330, 300 ≤ q.val → q ∉ one :: loopRegs → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hal : alloc S VS m k K = (k - 1) * levelAlloc S VS m k K := rfl
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have k₀ : ∀ q : Fin 330, q ≠ one → x₀.regs q = x.regs q := fun q hq => by
    subst hx₀; wram_simp
  have hone₀ : x₀.regs one = 1 := by subst hx₀; wram_simp
  have hf₀ : x₀.regs frontier = F := by rw [k₀ frontier (by decide), hf]
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := nn) (limit := kk1) (N := k + 1)
    (T := levelTime S VS m k K) (body := body S VS)
    (Inv w x₀ F (levelAlloc S VS m k K) B₀)
    (fun y hy => by rw [hy.1 kk1 (by decide) (by decide), k₀ kk1 (by decide), hkk1])
    (fun y hy hlt => body_step S VS hw x₀ (F₀ := F) (K := K) (k := k) (B₀ := B₀) hB₀
      (Pb := Pb) (Pdv := Pdv) (Pz := Pz) (Pzv := Pzv) (P1 := P1) (Pm1 := Pm1) (dv := dv) hdv
      (by rw [k₀ beta (by decide), hbeta]) (by rw [k₀ half (by decide), hhalf])
      (by rw [k₀ pb (by decide), hpb]) (by rw [k₀ pdv (by decide), hpdv])
      (by rw [k₀ pz (by decide), hpz]) (by rw [k₀ pzv (by decide), hpzv])
      (by rw [k₀ p1 (by decide), hp1]) (by rw [k₀ pm1 (by decide), hpm1])
      (by rw [k₀ len (by decide), hlen]) hone₀
      (fun i hi => by rw [em₀]; exact hrows i hi) (fun l hl => by rw [em₀]; exact hdA l hl) hPdv
      (by rw [em₀]; exact hzA) (by rw [em₀]; exact hzvA) (by rw [em₀]; exact h1A)
      (by rw [em₀]; exact hm1A) hK (by rw [← hal]; exact hfit) y hy hlt)
    (by rw [k₀ nn (by decide), hnn]; omega)
    (by
      rw [k₀ nn (by decide), hnn]
      refine ⟨fun q _ _ => rfl, le_refl _, by rw [k₀ nn (by decide), hnn],
        by rw [k₀ pow2 (by decide), hpow]; rfl, by rw [hf₀], by rw [hf₀]; omega, fun a _ => rfl,
        ?_, by rw [k₀ nv (by decide), hnv]⟩
      rw [k₀ pv (by decide), hpv, hf₀, em₀]
      exact hVA)
  rw [k₀ nn (by decide), hnn, show k + 1 - 2 = k - 1 by omega] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfr, -, -, -, hF₁, hF₂, hm, hV, hnv'⟩ := hyI
  rw [show k + 1 - 1 = k by omega] at hV hnv'
  rw [show k + 1 - 2 = k - 1 by omega] at hF₂
  refine ⟨by unfold time; omega, hV, hnv', hF₁, by rw [hal]; exact hF₂,
    fun a ha => by rw [hm a ha, em₀], fun q hq hn => ?_⟩
  simp only [List.mem_cons, not_or] at hn
  rw [hfr q hq hn.2, k₀ q hn.1]

/-- `LevelsW.exec` on renamed registers. -/
theorem exec_rename (S : CvppSpec) (VS : VFilterSpec) {r' w : ℕ} (g : Fin 330 → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {F K k : ℕ}
    {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀) (hk : 1 ≤ k)
    {Pb Pdv Pz Pzv P1 Pm1 Pv : ℕ} {dv : ℕ → ℤ}
    (hdv : ∀ l ≤ k, (dv l : ℚ) = gsDet (toK (lllInt B₀) : Fin k → Fin m → ℚ) l)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F) (hpb : x.regs (g pb) = Pb) (hkk1 : x.regs (g kk1) = k + 1)
    (hpdv : x.regs (g pdv) = Pdv) (hpz : x.regs (g pz) = Pz) (hpzv : x.regs (g pzv) = Pzv)
    (hp1 : x.regs (g p1) = P1) (hpm1 : x.regs (g pm1) = Pm1) (hlen : x.regs (g len) = m)
    (hpv : x.regs (g pv) = Pv) (hnv : x.regs (g nv) = (voronoiLevels (lllInt B₀) 1).length)
    (hnn : x.regs (g nn) = 2) (hpow : x.regs (g pow2) = 2)
    (hrows : ∀ i < k, PVecAt w x.mem (Pb + i * m) (rowsOf (lllInt B₀) i) F)
    (hdA : ∀ l ≤ k, IntAt w x.mem (x.mem (Pdv + l)) (dv l) F) (hPdv : Pdv + k < F)
    (hVA : VNListAt w x.mem Pv (voronoiLevels (lllInt B₀) 1) F)
    (hzA : IntAt w x.mem Pz 0 F) (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (h1A : IntAt w x.mem P1 1 F) (hm1A : IntAt w x.mem Pm1 (-1) F)
    (hK : 2 * Qbd k (maxNormSq B₀) < 2 ^ K)
    (hfit : Fits w (F + alloc S VS m k K)) :
    ∃ y, ExecWithin w ((program S VS).rename g) x y (time S VS m k K) ∧
      VNListAt w y.mem (y.regs (g pv)) (voronoiLevels (lllInt B₀) k) (y.regs (g frontier)) ∧
      y.regs (g nv) = (voronoiLevels (lllInt B₀) k).length ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc S VS m k K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      (∀ q : Fin 330, 300 ≤ q.val → q ∉ one :: loopRegs → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec S VS hw (x.comap g) hB₀ hk hdv hbeta hhalf hf hpb hkk1 hpdv
      hpz hpzv hp1 hpm1 hlen hpv hnv hnn hpow hrows hdA hPdv hVA hzA hzvA h1A hm1A hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end LevelsW

end ShortestVectorLIP.WordRAM.MV13W
