import ShortestVectorLIP.WordRAM.IQS.EvKTab
import ShortestVectorLIP.WordRAM.CostMono

/-!
# [IQS18] on the word RAM: sums of products of rationals times vectors

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. Every entry of the matrices of the rank tests at a grid
point is a sum `Σ_t (F₁ F₂ F₃ F₄)(t) • Z_t` of rows `Z_t` of the table of the powers of `ζ_d`, with four rational
factors read from the inputs (`IQS/EvForms.lean`). This module computes such sums, generically in a *decoder*: a
program that, from the index `e` of the entry and the index `t` of the term, finds the addresses of the four factors
and of the row. It proves no numbered lemma of the paper.

* `DecOK`: the contract of a decoder: from any data that agree with the inputs below `f₀` and on the context registers
  `130 … 159`, with `e < M` in `ee` and `t < N` in `tt`, it writes the addresses `U e t`, `P₁ e t, …, P₄ e t` into
  `uu, o₁, …, o₄` within `Td` instructions, changes no memory and no register below `160`.
* `SumProdW`: for one entry `e`, the vector `Σ_t (F₁ F₂ F₃ F₄)(t) • Z_t`: the list of the rows, the products (three
  `RatMul` per term), then `LinComb`.
* `TabW`: the matrix over `ℚ(ζ_d)` of these sums for the entries `e = r C + c` (`CycMatAt`).

All results are persistent and lie above the frontier at the start (`VecOver`).

## Registers

`RatMul` runs in the bank `0 … 76`, `LinComb` in `0 … 105`, `SumProdW` uses `106 … 119`, `TabW` `120 … 129`; the
context of a decoder is `130 … 159`, its outputs and scratch registers `160 … 199`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

/-! ### Vectors above a bound -/

section VecOver

variable {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {k : ℕ} {v : Fin k → ℚ} {L f : ℕ}

/-- A vector at `p ≥ L` whose entries are rationals above `L` (`RatAbove`): it survives writes below `L`. -/
def VecOver (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k : ℕ} (v : Fin k → ℚ) (L f : ℕ) : Prop :=
  L ≤ p ∧ VecAt w m p v f ∧ ∀ i : Fin k, RatAbove w m (m (p + 1 + i)) (v i) L f

/-- A write below `L` keeps a vector above `L`. -/
theorem VecOver.update_of_lt (h : VecOver w m p v L f) {a u : ℕ} (ha : a < L) :
    VecOver w (Function.update m a u) p v L f := by
  obtain ⟨hL, ⟨hp, hk, hv⟩, hR⟩ := h
  have e : ∀ i : Fin k, Function.update m a u (p + 1 + i) = m (p + 1 + i) := fun i =>
    Function.update_of_ne (by omega) _ _
  refine ⟨hL, ⟨hp, by rw [Function.update_of_ne (by omega)]; exact hk, fun i => ?_⟩, fun i => ?_⟩
  · rw [e i]; exact ((hR i).update_of_lt ha).2.2.2
  · rw [e i]; exact (hR i).update_of_lt ha

/-- **Frame.** -/
theorem VecOver.mono_mem (h : VecOver w m p v L f) (hm : ∀ a < f, m' a = m a) : VecOver w m' p v L f := by
  obtain ⟨hL, hV, hR⟩ := h
  refine ⟨hL, hV.mono_mem hm, fun i => ?_⟩
  rw [hm (p + 1 + i) (by have := hV.1; have := i.2; omega)]
  exact (hR i).mono_mem hm

/-- Raising the bound. -/
theorem VecOver.mono (h : VecOver w m p v L f) {f' : ℕ} (hf : f ≤ f') : VecOver w m p v L f' :=
  ⟨h.1, vecAt_mono h.2.1 hf, fun i => (h.2.2 i).mono hf⟩

/-- Lowering `L`. -/
theorem VecOver.anti (h : VecOver w m p v L f) {L' : ℕ} (hL : L' ≤ L) : VecOver w m p v L' f :=
  ⟨h.1.trans' hL, h.2.1, fun i => (h.2.2 i).anti hL⟩

end VecOver

/-! ### Registers and decoders -/

namespace SumProdW

/-- The first factor of `RatMul` (bank register `RatArith.pa`). -/
abbrev mPa : Fin 200 := 57
/-- The second factor of `RatMul` (bank register `RatArith.pb`). -/
abbrev mPb : Fin 200 := 58
/-- The radix of `RatMul` (bank register `RatArith.beta`). -/
abbrev mBeta : Fin 200 := 59
/-- The half width of `RatMul` (bank register `RatArith.half`). -/
abbrev mHalf : Fin 200 := 60
/-- The frontier of `RatMul` (bank register `RatArith.frontier`). -/
abbrev mFrontier : Fin 200 := 61
/-- The result of `RatMul` (bank register `RatArith.res`). -/
abbrev mRes : Fin 200 := 62
/-- The list of vectors of `LinComb` (bank register `LinComb.pv`). -/
abbrev lPv : Fin 200 := 90
/-- The coefficients of `LinComb` (bank register `LinComb.pc`). -/
abbrev lPc : Fin 200 := 91
/-- The radix of `LinComb` (bank register `LinComb.beta`). -/
abbrev lBeta : Fin 200 := 92
/-- The half width of `LinComb` (bank register `LinComb.half`). -/
abbrev lHalf : Fin 200 := 93
/-- The frontier of `LinComb` (bank register `LinComb.frontier`). -/
abbrev lFrontier : Fin 200 := 94
/-- The result of `LinComb` (bank register `LinComb.res`). -/
abbrev lRes : Fin 200 := 95
/-- Constant one. -/
abbrev one : Fin 200 := 106
/-- Constant two. -/
abbrev two : Fin 200 := 107
/-- Input: the number `N` of terms (preserved). -/
abbrev nn : Fin 200 := 108
/-- Input: the length `k` of the vectors (preserved). -/
abbrev kk : Fin 200 := 109
/-- The term `t`, read by the decoder. -/
abbrev tt : Fin 200 := 110
/-- The address `f` of the list of the rows. -/
abbrev pl : Fin 200 := 111
/-- The address `f + N + 2` of the vector of the coefficients. -/
abbrev pc : Fin 200 := 112
/-- The address of the current product. -/
abbrev acc : Fin 200 := 113
/-- Scratch. -/
abbrev ta : Fin 200 := 114
/-- Scratch. -/
abbrev sa : Fin 200 := 115
/-- The radix (preserved). -/
abbrev beta : Fin 200 := 116
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 200 := 117
/-- The frontier. -/
abbrev frontier : Fin 200 := 118
/-- Output: the address of the sum. -/
abbrev res : Fin 200 := 119
/-- The entry `e`, read by the decoder (a register of `TabW`). -/
abbrev ee : Fin 200 := 120
/-- Output of the decoder: the address of the row. -/
abbrev uu : Fin 200 := 160
/-- Output of the decoder: the address of the first factor. -/
abbrev o1 : Fin 200 := 161
/-- Output of the decoder: the address of the second factor. -/
abbrev o2 : Fin 200 := 162
/-- Output of the decoder: the address of the third factor. -/
abbrev o3 : Fin 200 := 163
/-- Output of the decoder: the address of the fourth factor. -/
abbrev o4 : Fin 200 := 164

/-- The bank of `RatMul`. -/
theorem h77 : 77 ≤ 200 := by norm_num

/-- The bank of `LinComb`. -/
theorem h106 : 106 ≤ 200 := by norm_num

/-- **The contract of a decoder** `dec`, for the inputs `m₀` below `f₀` and the context `r₀` on the registers
`130 … 159`: for `e < M` in `ee` and `t < N` in `tt`, it writes the addresses `U e t`, `P₁ e t, …, P₄ e t` into
`uu, o₁, …, o₄` within `Td` instructions, and changes no memory and no register below `160`. -/
def DecOK (dec : Code .standard 200) (w f₀ Td M N : ℕ) (m₀ : ℕ → ℕ) (r₀ : Fin 200 → ℕ)
    (U P₁ P₂ P₃ P₄ : ℕ → ℕ → ℕ) : Prop :=
  ∀ y : Data 200, (∀ a < f₀, y.mem a = m₀ a) → (∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → y.regs q = r₀ q) →
    y.regs ee < M → y.regs tt < N →
    ∃ z, ExecWithin w dec y z Td ∧ z.mem = y.mem ∧ (∀ q : Fin 200, q.val < 160 → z.regs q = y.regs q) ∧
      z.regs uu = U (y.regs ee) (y.regs tt) ∧ z.regs o1 = P₁ (y.regs ee) (y.regs tt) ∧
      z.regs o2 = P₂ (y.regs ee) (y.regs tt) ∧ z.regs o3 = P₃ (y.regs ee) (y.regs tt) ∧
      z.regs o4 = P₄ (y.regs ee) (y.regs tt)

/-! ### One entry -/

/-- Round `t`: the decoder, the address of the row into the cell `f + 2 + t`, the product of the four factors (three
`RatMul`), its address into the cell `f + N + 3 + t`. -/
def body (dec : Code .standard 200) : Code .standard 200 := ram[
  ⟪dec⟫;
  ta ← pl + two; ta ← ta + tt; *ta ← uu;
  mPa ← o1; mPb ← o2; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪RatMul.program.rename (natBank h77)⟫;
  acc ← mRes; frontier ← mFrontier;
  mPa ← acc; mPb ← o3; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪RatMul.program.rename (natBank h77)⟫;
  acc ← mRes; frontier ← mFrontier;
  mPa ← acc; mPb ← o4; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪RatMul.program.rename (natBank h77)⟫;
  acc ← mRes; frontier ← mFrontier;
  ta ← pc + one; ta ← ta + tt; *ta ← acc; tt ← tt + one ]

/-- **The sum of one entry** at the frontier `f`: the header `N, k` of the list of the rows at `f`, the length cell of
the coefficients at `f + N + 2`, `body` for `t = 0, …, N − 1`, then `LinComb`. -/
def program (dec : Code .standard 200) : Code .standard 200 := ram[
  one ← #1; two ← #2;
  pl ← frontier; *pl ← nn; ta ← pl + one; *ta ← kk;
  ta ← nn + two; pc ← pl + ta; *pc ← nn; ta ← nn + one; frontier ← pc + ta; tt ← #0;
  while tt < nn do [ ⟪body dec⟫ ];
  lPv ← pl; lPc ← pc; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename (natBank h106)⟫;
  res ← lRes; frontier ← lFrontier ]

/-- The bits of the operands of the products, for factors of at most `βf` bits. -/
def opBits (βf : ℕ) : ℕ := 4 * βf

/-- The bits of the entries of `LinComb`, for rows of at most `βz` bits. -/
def linBits (βf βz : ℕ) : ℕ := βz + 4 * βf

/-- The cells allocated by a round. -/
def roundAlloc (βf : ℕ) : ℕ := 3 * RatMul.alloc (opBits βf) (opBits βf)

/-- The instruction bound, for `N` terms, vectors of length `k`, factors of at most `βf` bits, rows of at most `βz` bits
and a decoder of `Td` instructions. -/
def time (N k βf βz Td : ℕ) : ℕ :=
  N * (Td + 3 * RatMul.time (opBits βf) (opBits βf) + 30) + LinComb.time k N (linBits βf βz) (linBits βf βz) + 21

/-- The cells allocated at the frontier. -/
def alloc (N k βf βz : ℕ) : ℕ :=
  2 * N + 3 + N * roundAlloc βf + LinComb.alloc k N (linBits βf βz) (linBits βf βz)

/-- The invariant after `t` rounds, for the data `x₀` at the start of the loop, the address `f` of the list, the
rows `U t`, the coefficients `c t`, `L = f + 2 N + 3` and the cells `A` allocated by a round. -/
def Inv (w : ℕ) (x₀ : Data 200) (U : ℕ → ℕ) (c : ℕ → ℚ) (f N A : ℕ) (t : ℕ) (y : Data 200) : Prop :=
  (∀ q : Fin 200, 106 ≤ q.val → q.val < 160 → q ≠ tt → q ≠ acc → q ≠ ta → q ≠ frontier →
      y.regs q = x₀.regs q) ∧
    f + 2 * N + 3 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 * N + 3 + t * A ∧
    (∀ t' < t, y.mem (f + 2 + t') = U t' ∧
      RatAbove w y.mem (y.mem (f + N + 3 + t')) (c t') (f + 2 * N + 3) (y.regs frontier)) ∧
    (∀ a < f + 2 * N + 3, (∀ t' < t, a ≠ f + 2 + t' ∧ a ≠ f + N + 3 + t') → y.mem a = x₀.mem a)

/-- `RatMul.time` at bounded operand sizes. -/
theorem ratMul_time_le {w : ℕ} (hw : 2 ≤ w) {x y : ℚ} {n : ℕ} (h : ratBits x + ratBits y ≤ n) :
    RatMul.time (ratBits x + ratBits y) (ratDigits w x + ratDigits w y) ≤ RatMul.time n n := by
  have := GramRealizeW.ratDigits_le_ratBits hw x
  have := GramRealizeW.ratDigits_le_ratBits hw y
  exact PowW.ratMul_time_mono' h (by omega)

/-- `RatMul.alloc` at bounded operand sizes. -/
theorem ratMul_alloc_le {w : ℕ} (hw : 2 ≤ w) {x y : ℚ} {n : ℕ} (h : ratBits x + ratBits y ≤ n) :
    RatMul.alloc (ratBits x + ratBits y) (ratDigits w x + ratDigits w y) ≤ RatMul.alloc n n := by
  have := GramRealizeW.ratDigits_le_ratBits hw x
  have := GramRealizeW.ratDigits_le_ratBits hw y
  exact PowW.ratMul_alloc_mono' h (by omega)

set_option maxHeartbeats 4000000 in
/-- **One round.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (dec : Code .standard 200) (x₀ : Data 200)
    {f₀ Td M N k f e βf βz : ℕ} {m₀ : ℕ → ℕ} {r₀ : Fin 200 → ℕ} {U P₁ P₂ P₃ P₄ : ℕ → ℕ → ℕ}
    {F₁ F₂ F₃ F₄ : ℕ → ℚ} (hdec : DecOK dec w f₀ Td M N m₀ r₀ U P₁ P₂ P₃ P₄)
    (x0_pl : x₀.regs pl = f) (x0_pc : x₀.regs pc = f + N + 2) (x0_one : x₀.regs one = 1)
    (x0_two : x₀.regs two = 2) (x0_beta : x₀.regs beta = radix w) (x0_half : x₀.regs half = w / 2)
    (x0_ee : x₀.regs ee = e) (he : e < M) (x0_ctx : ∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → x₀.regs q = r₀ q)
    (x0_m : ∀ a < f₀, x₀.mem a = m₀ a) (hf₀ : f₀ ≤ f)
    (hP₁ : ∀ t < N, RatAt w m₀ (P₁ e t) (F₁ t) f₀) (hP₂ : ∀ t < N, RatAt w m₀ (P₂ e t) (F₂ t) f₀)
    (hP₃ : ∀ t < N, RatAt w m₀ (P₃ e t) (F₃ t) f₀) (hP₄ : ∀ t < N, RatAt w m₀ (P₄ e t) (F₄ t) f₀)
    (hFb : ∀ t < N, ratBits (F₁ t) ≤ βf ∧ ratBits (F₂ t) ≤ βf ∧ ratBits (F₃ t) ≤ βf ∧ ratBits (F₄ t) ≤ βf)
    (hfit : Fits w (f + alloc N k βf βz)) (y : Data 200)
    (hy : Inv w x₀ (U e) (fun t => F₁ t * F₂ t * F₃ t * F₄ t) f N (roundAlloc βf) (y.regs tt) y)
    (hlt : y.regs tt < N) :
    ∃ z, ExecWithin w (body dec) y z (Td + 3 * RatMul.time (opBits βf) (opBits βf) + 28) ∧
      Inv w x₀ (U e) (fun t => F₁ t * F₂ t * F₃ t * F₄ t) f N (roundAlloc βf) (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [ht] at hy hlt ⊢
  obtain ⟨hregs, hFlo, hFhi, hcells, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hFlo hFhi hcells
  have hk : ∀ q : Fin 200, 106 ≤ q.val → q.val < 160 → q ≠ tt → q ≠ acc → q ≠ ta → q ≠ frontier →
      y.regs q = x₀.regs q := hregs
  have r_pl : y.regs pl = f := by
    rw [hk pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_pl]
  have r_pc : y.regs pc = f + N + 2 := by
    rw [hk pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_pc]
  have r_one : y.regs one = 1 := by
    rw [hk one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_one]
  have r_two : y.regs two = 2 := by
    rw [hk two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_two]
  have r_beta : y.regs beta = radix w := by
    rw [hk beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_beta]
  have r_half : y.regs half = w / 2 := by
    rw [hk half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_half]
  have r_ee : y.regs ee = e := by
    rw [hk ee (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_ee]
  have r_ctx : ∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → y.regs q = r₀ q := fun q h₁ h₂ => by
    rw [hk q (by omega) h₂ (fin_ne_of_lt h₁ (by decide)) (fin_ne_of_lt h₁ (by decide))
      (fin_ne_of_lt h₁ (by decide)) (fin_ne_of_lt h₁ (by decide)), x0_ctx q h₁ h₂]
  have r_m : ∀ a < f₀, y.mem a = m₀ a := fun a ha => by
    rw [hmem a (by omega) fun t' _ => ⟨by omega, by omega⟩, x0_m a ha]
  -- sizes
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hFb t hlt
  have s₁ := (sizes_rat_mul hw (F₁ t) (F₂ t)).1
  have s₂ := (sizes_rat_mul hw (F₁ t * F₂ t) (F₃ t)).1
  have hT₁ := ratMul_time_le hw (x := F₁ t) (y := F₂ t) (n := opBits βf) (by unfold opBits; omega)
  have hT₂ := ratMul_time_le hw (x := F₁ t * F₂ t) (y := F₃ t) (n := opBits βf) (by unfold opBits; omega)
  have hT₃ := ratMul_time_le hw (x := F₁ t * F₂ t * F₃ t) (y := F₄ t) (n := opBits βf) (by unfold opBits; omega)
  have hA₁ := ratMul_alloc_le hw (x := F₁ t) (y := F₂ t) (n := opBits βf) (by unfold opBits; omega)
  have hA₂ := ratMul_alloc_le hw (x := F₁ t * F₂ t) (y := F₃ t) (n := opBits βf) (by unfold opBits; omega)
  have hA₃ := ratMul_alloc_le hw (x := F₁ t * F₂ t * F₃ t) (y := F₄ t) (n := opBits βf) (by unfold opBits; omega)
  set A := roundAlloc βf with hA
  have hroundA : A = 3 * RatMul.alloc (opBits βf) (opBits βf) := rfl
  have hal : alloc N k βf βz = 2 * N + 3 + N * A + LinComb.alloc k N (linBits βf βz) (linBits βf βz) := rfl
  have htA : (t + 1) * A ≤ N * A := Nat.mul_le_mul_right _ hlt
  have hsA : (t + 1) * A = t * A + A := Nat.succ_mul _ _
  have hFA : F + A ≤ f + alloc N k βf βz := by rw [hal]; omega
  have hf₁ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2 + t) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + N + 2 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + N + 2 + 1 + t) := hfit.of_le (by omega)
  have hf₅ : Fits w (t + 1) := hfit.of_le (by omega)
  -- the decoder
  obtain ⟨z, hz, hzmem, hzregs, hzU, hz1, hz2, hz3, hz4⟩ :=
    hdec y r_m r_ctx (by rw [r_ee]; exact he) (by rw [ht]; exact hlt)
  rw [r_ee, ht] at hzU hz1 hz2 hz3 hz4
  have z_k : ∀ q : Fin 200, q.val < 160 → z.regs q = y.regs q := hzregs
  have z_pl : z.regs pl = f := by rw [z_k pl (by decide), r_pl]
  have z_pc : z.regs pc = f + N + 2 := by rw [z_k pc (by decide), r_pc]
  have z_one : z.regs one = 1 := by rw [z_k one (by decide), r_one]
  have z_two : z.regs two = 2 := by rw [z_k two (by decide), r_two]
  have z_beta : z.regs beta = radix w := by rw [z_k beta (by decide), r_beta]
  have z_half : z.regs half = w / 2 := by rw [z_k half (by decide), r_half]
  have z_tt : z.regs tt = t := by rw [z_k tt (by decide), ht]
  have z_fr : z.regs frontier = F := by rw [z_k frontier (by decide), hF]
  have hR₁ : RatAt w z.mem (P₁ e t) (F₁ t) F :=
    ((hP₁ t hlt).mono_mem fun a ha => by rw [hzmem, r_m a ha]).mono (by omega)
  unfold body
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hz ?_))
  wram_exec [z_pl, z_two, z_tt, hzU, hz1, hz2, z_beta, z_half, z_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update z.mem (f + 2 + t) (U e t) := by subst hx₁; rfl
  have g₁a : x₁.regs mPa = P₁ e t := by subst hx₁; wram_simp [hz1]
  have g₁b : x₁.regs mPb = P₂ e t := by subst hx₁; wram_simp [hz2]
  have g₁c : x₁.regs mBeta = radix w := by subst hx₁; wram_simp [z_beta]
  have g₁d : x₁.regs mHalf = w / 2 := by subst hx₁; wram_simp [z_half]
  have g₁e : x₁.regs mFrontier = F := by subst hx₁; wram_simp [z_fr]
  have g₁keep : ∀ q : Fin 200, 77 ≤ q.val → q ≠ ta → x₁.regs q = z.regs q := by
    intro q hq h₁
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hfr₁ : ∀ a < F, a ≠ f + 2 + t → x₁.mem a = y.mem a := fun a _ ha => by
    rw [em₁, Function.update_of_ne ha, hzmem]
  have hR₁' : RatAt w x₁.mem (P₁ e t) (F₁ t) F :=
    ((hP₁ t hlt).mono_mem fun a ha => by rw [hfr₁ a (by omega) (by omega), r_m a ha]).mono (by omega)
  have hR₂' : RatAt w x₁.mem (P₂ e t) (F₂ t) F :=
    ((hP₂ t hlt).mono_mem fun a ha => by rw [hfr₁ a (by omega) (by omega), r_m a ha]).mono (by omega)
  wram_call (RatMul.exec hw (x₁.comap (natBank h77)) (q₁ := F₁ t) (q₂ := F₂ t) (f := F)
    g₁c g₁d g₁e (by show RatAt w x₁.mem (x₁.regs mPa) _ F; rw [g₁a]; exact hR₁')
    (by show RatAt w x₁.mem (x₁.regs mPb) _ F; rw [g₁b]; exact hR₂') (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hS₁, -, -, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁', hF₁⟩ : ∃ F', y₁.regs mFrontier = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  have hS₁' : RatAt w y₁.mem F (F₁ t * F₂ t) F₁' := by rw [← hF₁]; exact hS₁
  have hhi₁' : F₁' ≤ F + RatMul.alloc (ratBits (F₁ t) + ratBits (F₂ t)) (ratDigits w (F₁ t) + ratDigits w (F₂ t)) := by
    rw [← hF₁]; exact hhi₁
  have hlo₁ : F + 1 < F₁' := hS₁'.1
  have hm₁ : ∀ a < F, y₁.mem a = x₁.mem a := hmem₁
  have k₁ : ∀ q : Fin 200, 77 ≤ q.val → q ≠ ta → y₁.regs q = z.regs q := fun q hq h₁ => by
    rw [hout₁ q (natBank_ne _ hq), g₁keep q hq h₁]
  have y₁o3 : y₁.regs o3 = P₃ e t := by rw [k₁ o3 (by decide) (by decide), hz3]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), z_beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide) (by decide), z_half]
  wram_exec [hres₁', hF₁, y₁o3, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂a : x₂.regs mPa = F := by subst hx₂; wram_simp [hres₁']
  have g₂b : x₂.regs mPb = P₃ e t := by subst hx₂; wram_simp [y₁o3]
  have g₂c : x₂.regs mBeta = radix w := by subst hx₂; wram_simp [y₁beta]
  have g₂d : x₂.regs mHalf = w / 2 := by subst hx₂; wram_simp [y₁half]
  have g₂e : x₂.regs mFrontier = F₁' := by subst hx₂; wram_simp [hF₁]
  have g₂keep : ∀ q : Fin 200, 77 ≤ q.val → q ≠ acc → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hR₃' : RatAt w x₂.mem (P₃ e t) (F₃ t) F₁' :=
    ((hP₃ t hlt).mono_mem fun a ha => by
      rw [em₂, hm₁ a (by omega), hfr₁ a (by omega) (by omega), r_m a ha]).mono (by omega)
  wram_call (RatMul.exec hw (x₂.comap (natBank h77)) (q₁ := F₁ t * F₂ t) (q₂ := F₃ t) (f := F₁')
    g₂c g₂d g₂e (by show RatAt w x₂.mem (x₂.regs mPa) _ F₁'; rw [g₂a, em₂]; exact hS₁')
    (by show RatAt w x₂.mem (x₂.regs mPb) _ F₁'; rw [g₂b]; exact hR₃') (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hS₂, -, -, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂', hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have hres₂' : y₂.regs mRes = F₁' := hres₂
  have hS₂' : RatAt w y₂.mem F₁' (F₁ t * F₂ t * F₃ t) F₂' := by rw [← hF₂]; exact hS₂
  have hhi₂' : F₂' ≤ F₁' + RatMul.alloc (ratBits (F₁ t * F₂ t) + ratBits (F₃ t))
      (ratDigits w (F₁ t * F₂ t) + ratDigits w (F₃ t)) := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F₁' + 1 < F₂' := hS₂'.1
  have hm₂ : ∀ a < F₁', y₂.mem a = x₂.mem a := hmem₂
  have k₂ : ∀ q : Fin 200, 77 ≤ q.val → q ≠ acc → q ≠ frontier → y₂.regs q = y₁.regs q := fun q hq h₁ h₂ => by
    rw [hout₂ q (natBank_ne _ hq), g₂keep q hq h₁ h₂]
  have y₂o4 : y₂.regs o4 = P₄ e t := by
    rw [k₂ o4 (by decide) (by decide) (by decide), k₁ o4 (by decide) (by decide), hz4]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide) (by decide) (by decide), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by decide) (by decide) (by decide), y₁half]
  wram_exec [hres₂', hF₂, y₂o4, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃a : x₃.regs mPa = F₁' := by subst hx₃; wram_simp [hres₂']
  have g₃b : x₃.regs mPb = P₄ e t := by subst hx₃; wram_simp [y₂o4]
  have g₃c : x₃.regs mBeta = radix w := by subst hx₃; wram_simp [y₂beta]
  have g₃d : x₃.regs mHalf = w / 2 := by subst hx₃; wram_simp [y₂half]
  have g₃e : x₃.regs mFrontier = F₂' := by subst hx₃; wram_simp [hF₂]
  have g₃keep : ∀ q : Fin 200, 77 ≤ q.val → q ≠ acc → q ≠ frontier → x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have hR₄' : RatAt w x₃.mem (P₄ e t) (F₄ t) F₂' :=
    ((hP₄ t hlt).mono_mem fun a ha => by
      rw [em₃, hm₂ a (by omega), em₂, hm₁ a (by omega), hfr₁ a (by omega) (by omega), r_m a ha]).mono (by omega)
  wram_call (RatMul.exec hw (x₃.comap (natBank h77)) (q₁ := F₁ t * F₂ t * F₃ t) (q₂ := F₄ t) (f := F₂')
    g₃c g₃d g₃e (by show RatAt w x₃.mem (x₃.regs mPa) _ F₂'; rw [g₃a, em₃]; exact hS₂')
    (by show RatAt w x₃.mem (x₃.regs mPb) _ F₂'; rw [g₃b]; exact hR₄') (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hS₃, hp₃, hq₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃', hF₃⟩ : ∃ F', y₃.regs mFrontier = F' := ⟨_, rfl⟩
  have hres₃' : y₃.regs mRes = F₂' := hres₃
  have hS₃' : RatAt w y₃.mem F₂' (F₁ t * F₂ t * F₃ t * F₄ t) F₃' := by rw [← hF₃]; exact hS₃
  have hhi₃' : F₃' ≤ F₂' + RatMul.alloc (ratBits (F₁ t * F₂ t * F₃ t) + ratBits (F₄ t))
      (ratDigits w (F₁ t * F₂ t * F₃ t) + ratDigits w (F₄ t)) := by rw [← hF₃]; exact hhi₃
  have hlo₃ : F₂' + 1 < F₃' := hS₃'.1
  have hm₃ : ∀ a < F₂', y₃.mem a = x₃.mem a := hmem₃
  have k₃ : ∀ q : Fin 200, 77 ≤ q.val → q ≠ acc → q ≠ frontier → y₃.regs q = y₂.regs q := fun q hq h₁ h₂ => by
    rw [hout₃ q (natBank_ne _ hq), g₃keep q hq h₁ h₂]
  have y₃pc : y₃.regs pc = f + N + 2 := by
    rw [k₃ pc (by decide) (by decide) (by decide), k₂ pc (by decide) (by decide) (by decide),
      k₁ pc (by decide) (by decide), z_pc]
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by decide) (by decide) (by decide), k₂ one (by decide) (by decide) (by decide),
      k₁ one (by decide) (by decide), z_one]
  have y₃tt : y₃.regs tt = t := by
    rw [k₃ tt (by decide) (by decide) (by decide), k₂ tt (by decide) (by decide) (by decide),
      k₁ tt (by decide) (by decide), z_tt]
  wram_exec [hres₃', hF₃, y₃pc, y₃one, y₃tt]
  -- the memory after the round
  have hmy : ∀ a < F, y₃.mem a = Function.update y.mem (f + 2 + t) (U e t) a := fun a ha => by
    rw [hm₃ a (by omega), em₃, hm₂ a (by omega), em₂, hm₁ a ha, em₁, hzmem]
  have htr : ∀ {P' : ℕ} {r : ℚ}, RatAbove w y.mem P' r (f + 2 * N + 3) F →
      RatAbove w (Function.update y₃.mem (f + N + 2 + 1 + t) F₂') P' r (f + 2 * N + 3) F₃' := fun h =>
    ((((h.update_of_lt (show f + 2 + t < f + 2 * N + 3 by omega)).mono_mem hmy).mono (by omega)).update_of_lt
      (show f + N + 2 + 1 + t < f + 2 * N + 3 by omega))
  have hnew : RatAbove w (Function.update y₃.mem (f + N + 2 + 1 + t) F₂') F₂' (F₁ t * F₂ t * F₃ t * F₄ t)
      (f + 2 * N + 3) F₃' := by
    have h₁ : RatAbove w y₃.mem F₂' (F₁ t * F₂ t * F₃ t * F₄ t) (f + 2 * N + 3) F₃' :=
      ⟨by omega, by omega, by omega, hS₃'⟩
    exact h₁.update_of_lt (show f + N + 2 + 1 + t < f + 2 * N + 3 by omega)
  have hA₁₂₃ : RatMul.alloc (ratBits (F₁ t) + ratBits (F₂ t)) (ratDigits w (F₁ t) + ratDigits w (F₂ t)) +
      RatMul.alloc (ratBits (F₁ t * F₂ t) + ratBits (F₃ t)) (ratDigits w (F₁ t * F₂ t) + ratDigits w (F₃ t)) +
      RatMul.alloc (ratBits (F₁ t * F₂ t * F₃ t) + ratBits (F₄ t))
        (ratDigits w (F₁ t * F₂ t * F₃ t) + ratDigits w (F₄ t)) ≤ A := by rw [hroundA]; omega
  unfold Inv
  refine ⟨⟨fun q h₀ h₀' h₁ h₂ h₃ h₄ => ?_, ?_, ?_, fun t' ht' => ?_, fun a ha hne => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₃ q (by omega) h₂ h₄, k₂ q (by omega) h₂ h₄, k₁ q (by omega) h₃, z_k q h₀']
    exact hregs q h₀ h₀' h₁ h₂ h₃ h₄
  · wram_simp; omega
  · wram_simp; omega
  · by_cases htt : t' = t
    · subst htt
      wram_simp
      refine ⟨?_, hnew⟩
      rw [hmy _ (by omega), Function.update_self]
    · have hc := hcells t' (by omega)
      wram_simp
      refine ⟨?_, ?_⟩
      · rw [hmy _ (by omega), Function.update_of_ne (by omega)]; exact hc.1
      · rw [hmy _ (by omega), Function.update_of_ne (by omega)]; exact htr hc.2
  · have hne₁ := (hne t (by omega)).1
    have hne₂ := (hne t (by omega)).2
    wram_simp
    rw [hmy a (by omega), Function.update_of_ne hne₁]
    exact hmem a ha fun t' ht' => hne t' (by omega)

/-- The bits of a product of four factors. -/
theorem ratBits_mul4_le {w : ℕ} (hw : 2 ≤ w) {a b c d : ℚ} {βf : ℕ} (ha : ratBits a ≤ βf) (hb : ratBits b ≤ βf)
    (hc : ratBits c ≤ βf) (hd : ratBits d ≤ βf) : ratBits (a * b * c * d) ≤ 4 * βf := by
  have s₁ := (sizes_rat_mul hw a b).1
  have s₂ := (sizes_rat_mul hw (a * b) c).1
  have s₃ := (sizes_rat_mul hw (a * b * c) d).1
  omega

set_option maxHeartbeats 4000000 in
/-- **The sum of one entry.** For `w ≥ 2`, a decoder `dec` with its contract (`DecOK`) for the inputs `m₀` below
`f₀ ≤ f`, `N` in `nn`, `k` in `kk`, `e < M` in `ee`, rows `Z_t` (vectors of length `k`, `VecAt`) at the addresses
`U e t` and factors `F_{i,t}` (`RatAt`) at the addresses `P_i e t`, of at most `βz` and `βf` bits, the program writes
`Σ_t (F₁ F₂ F₃ F₄)(t) • Z_t` above the frontier `f` (`VecOver`), leaves its address in `res` and advances the frontier,
at most to `f + alloc N k βf βz`, within `time N k βf βz Td` instructions. Memory below `f` and the registers
`120 … 159`, the radix, the half width, `nn` and `kk` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (dec : Code .standard 200) (x : Data 200)
    {f₀ Td M N k f e βf βz : ℕ} {m₀ : ℕ → ℕ} {r₀ : Fin 200 → ℕ} {U P₁ P₂ P₃ P₄ : ℕ → ℕ → ℕ}
    {Zv : Fin N → Fin k → ℚ} {F₁ F₂ F₃ F₄ : Fin N → ℚ}
    (hdec : DecOK dec w f₀ Td M N m₀ r₀ U P₁ P₂ P₃ P₄)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnn : x.regs nn = N) (hkk : x.regs kk = k) (hee : x.regs ee = e) (he : e < M)
    (hctx : ∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → x.regs q = r₀ q)
    (hm : ∀ a < f₀, x.mem a = m₀ a) (hf₀ : f₀ ≤ f)
    (hU : ∀ t : Fin N, VecAt w m₀ (U e t) (Zv t) f₀)
    (hP₁ : ∀ t : Fin N, RatAt w m₀ (P₁ e t) (F₁ t) f₀) (hP₂ : ∀ t : Fin N, RatAt w m₀ (P₂ e t) (F₂ t) f₀)
    (hP₃ : ∀ t : Fin N, RatAt w m₀ (P₃ e t) (F₃ t) f₀) (hP₄ : ∀ t : Fin N, RatAt w m₀ (P₄ e t) (F₄ t) f₀)
    (hZb : ∀ t i, ratBits (Zv t i) ≤ βz)
    (hFb : ∀ t, ratBits (F₁ t) ≤ βf ∧ ratBits (F₂ t) ≤ βf ∧ ratBits (F₃ t) ≤ βf ∧ ratBits (F₄ t) ≤ βf)
    (hfit : Fits w (f + alloc N k βf βz)) :
    ∃ y, ExecWithin w (program dec) x y (time N k βf βz Td) ∧
      VecOver w y.mem (y.regs res) (∑ t, (F₁ t * F₂ t * F₃ t * F₄ t) • Zv t) f (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N k βf βz ∧ (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin 200, 120 ≤ q.val → q.val < 160 → y.regs q = x.regs q) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs nn = N ∧ y.regs kk = k := by
  -- the factors on `ℕ`
  set G₁ : ℕ → ℚ := fun t => if h : t < N then F₁ ⟨t, h⟩ else 0 with hG₁
  set G₂ : ℕ → ℚ := fun t => if h : t < N then F₂ ⟨t, h⟩ else 0 with hG₂
  set G₃ : ℕ → ℚ := fun t => if h : t < N then F₃ ⟨t, h⟩ else 0 with hG₃
  set G₄ : ℕ → ℚ := fun t => if h : t < N then F₄ ⟨t, h⟩ else 0 with hG₄
  have eG : ∀ (t : Fin N), G₁ t = F₁ t ∧ G₂ t = F₂ t ∧ G₃ t = F₃ t ∧ G₄ t = F₄ t := fun t => by
    simp [hG₁, hG₂, hG₃, hG₄, t.2]
  have hQ₁ : ∀ t < N, RatAt w m₀ (P₁ e t) (G₁ t) f₀ := fun t ht => by
    have := hP₁ ⟨t, ht⟩; rwa [← (eG ⟨t, ht⟩).1] at this
  have hQ₂ : ∀ t < N, RatAt w m₀ (P₂ e t) (G₂ t) f₀ := fun t ht => by
    have := hP₂ ⟨t, ht⟩; rwa [← (eG ⟨t, ht⟩).2.1] at this
  have hQ₃ : ∀ t < N, RatAt w m₀ (P₃ e t) (G₃ t) f₀ := fun t ht => by
    have := hP₃ ⟨t, ht⟩; rwa [← (eG ⟨t, ht⟩).2.2.1] at this
  have hQ₄ : ∀ t < N, RatAt w m₀ (P₄ e t) (G₄ t) f₀ := fun t ht => by
    have := hP₄ ⟨t, ht⟩; rwa [← (eG ⟨t, ht⟩).2.2.2] at this
  have hGb : ∀ t < N, ratBits (G₁ t) ≤ βf ∧ ratBits (G₂ t) ≤ βf ∧ ratBits (G₃ t) ≤ βf ∧ ratBits (G₄ t) ≤ βf :=
    fun t ht => by
      obtain ⟨e₁, e₂, e₃, e₄⟩ := eG ⟨t, ht⟩
      rw [e₁, e₂, e₃, e₄]; exact hFb ⟨t, ht⟩
  have hal : alloc N k βf βz = 2 * N + 3 + N * roundAlloc βf + LinComb.alloc k N (linBits βf βz) (linBits βf βz) :=
    rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (N + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + (N + 2)) := hfit.of_le (by omega)
  have hf₄ : Fits w (N + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + (N + 2) + (N + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hnn, hkk]
  refine WP.name fun x₀ hx₀ => ?_
  have x0_tt : x₀.regs tt = 0 := by subst hx₀; wram_simp
  have x0_pl : x₀.regs pl = f := by subst hx₀; wram_simp [hf]
  have x0_pc : x₀.regs pc = f + N + 2 := by subst hx₀; wram_simp [hf, hnn]; omega
  have x0_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x0_two : x₀.regs two = 2 := by subst hx₀; wram_simp
  have x0_fr : x₀.regs frontier = f + 2 * N + 3 := by subst hx₀; wram_simp [hf, hnn]; omega
  have x0_nn : x₀.regs nn = N := by subst hx₀; wram_simp [hnn]
  have x0_kk : x₀.regs kk = k := by subst hx₀; wram_simp [hkk]
  have x0_beta : x₀.regs beta = radix w := by subst hx₀; wram_simp [hbeta]
  have x0_half : x₀.regs half = w / 2 := by subst hx₀; wram_simp [hhalf]
  have x0_ee : x₀.regs ee = e := by subst hx₀; wram_simp [hee]
  have x0_ctx : ∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → x₀.regs q = r₀ q := fun q h₁ h₂ => by
    have n₁ : q ≠ one := fin_ne_of_lt h₁ (by decide)
    have n₂ : q ≠ two := fin_ne_of_lt h₁ (by decide)
    have n₃ : q ≠ pl := fin_ne_of_lt h₁ (by decide)
    have n₄ : q ≠ ta := fin_ne_of_lt h₁ (by decide)
    have n₅ : q ≠ pc := fin_ne_of_lt h₁ (by decide)
    have n₆ : q ≠ frontier := fin_ne_of_lt h₁ (by decide)
    have n₇ : q ≠ tt := fin_ne_of_lt h₁ (by decide)
    rw [← hctx q h₁ h₂]; subst hx₀; wram_simp
  have x0_keep : ∀ q : Fin 200, 120 ≤ q.val → x₀.regs q = x.regs q := fun q h₁ => by
    have n₁ : q ≠ one := fin_ne_of_lt h₁ (by decide)
    have n₂ : q ≠ two := fin_ne_of_lt h₁ (by decide)
    have n₃ : q ≠ pl := fin_ne_of_lt h₁ (by decide)
    have n₄ : q ≠ ta := fin_ne_of_lt h₁ (by decide)
    have n₅ : q ≠ pc := fin_ne_of_lt h₁ (by decide)
    have n₆ : q ≠ frontier := fin_ne_of_lt h₁ (by decide)
    have n₇ : q ≠ tt := fin_ne_of_lt h₁ (by decide)
    subst hx₀; wram_simp
  have x0_f : x₀.mem f = N := by subst hx₀; wram_simp [hf, hnn]
  have x0_f1 : x₀.mem (f + 1) = k := by subst hx₀; wram_simp [hf, hkk]
  have x0_fN : x₀.mem (f + N + 2) = N := by subst hx₀; wram_simp [hf, hnn]
  have x0_lo : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have x0_m : ∀ a < f₀, x₀.mem a = m₀ a := fun a ha => by rw [x0_lo a (by omega), hm a ha]
  have hI₀ : Inv w x₀ (U e) (fun t => G₁ t * G₂ t * G₃ t * G₄ t) f N (roundAlloc βf) (x₀.regs tt) x₀ := by
    rw [x0_tt]
    exact ⟨fun _ _ _ _ _ _ _ => rfl, by omega, by omega, fun t' ht' => absurd ht' (Nat.not_lt_zero _),
      fun _ _ _ => rfl⟩
  obtain ⟨y, hrun, ⟨q_regs, q_lo, q_hi, q_cells, q_mem⟩, -⟩ := ExecWithin.loop_count (index := tt) (limit := nn)
    (N := N) (T := Td + 3 * RatMul.time (opBits βf) (opBits βf) + 28) (body := body dec)
    (Inv w x₀ (U e) (fun t => G₁ t * G₂ t * G₃ t * G₄ t) f N (roundAlloc βf))
    (fun z hz => by
      rw [hz.1 nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_nn])
    (fun z hz hlt => body_exec hw dec x₀ hdec x0_pl x0_pc x0_one x0_two x0_beta x0_half x0_ee he x0_ctx x0_m
      hf₀ hQ₁ hQ₂ hQ₃ hQ₄ hGb hfit z hz hlt)
    (by omega) hI₀
  rw [x0_tt, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at q_lo q_hi q_cells
  have k_reg : ∀ q : Fin 200, 106 ≤ q.val → q.val < 160 → q ≠ tt → q ≠ acc → q ≠ ta → q ≠ frontier →
      y.regs q = x₀.regs q := q_regs
  have y_pl : y.regs pl = f := by
    rw [k_reg pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_pl]
  have y_pc : y.regs pc = f + N + 2 := by
    rw [k_reg pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_pc]
  have y_beta : y.regs beta = radix w := by
    rw [k_reg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_beta]
  have y_half : y.regs half = w / 2 := by
    rw [k_reg half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_half]
  have y_lo : ∀ a < f, y.mem a = x.mem a := fun a ha => by
    rw [q_mem a (by omega) fun t' _ => ⟨by omega, by omega⟩, x0_lo a ha]
  have y_m : ∀ a < f₀, y.mem a = m₀ a := fun a ha => by rw [y_lo a (by omega), hm a ha]
  -- the list of the rows and the coefficients
  have hVL : VecListAt w y.mem f Zv F := by
    refine ⟨by omega, by rw [q_mem f (by omega) fun t' _ => ⟨by omega, by omega⟩, x0_f],
      by rw [q_mem (f + 1) (by omega) fun t' _ => ⟨by omega, by omega⟩, x0_f1], fun t => ?_⟩
    rw [(q_cells t t.2).1]
    exact vecAt_mono ((hU t).mono_mem y_m) (by omega)
  have hC : VecAt w y.mem (f + N + 2) (fun t : Fin N => F₁ t * F₂ t * F₃ t * F₄ t) F := by
    refine ⟨by omega, by rw [q_mem (f + N + 2) (by omega) fun t' _ => ⟨by omega, by omega⟩, x0_fN], fun t => ?_⟩
    have h := (q_cells t t.2).2.2.2.2
    obtain ⟨e₁, e₂, e₃, e₄⟩ := eG t
    simp only [e₁, e₂, e₃, e₄] at h
    rw [show f + N + 2 + 1 + (t : ℕ) = f + N + 3 + t by omega]
    exact h
  have hβz : βz ≤ linBits βf βz := by unfold linBits; omega
  have hβc : ∀ t : Fin N, ratBits (F₁ t * F₂ t * F₃ t * F₄ t) ≤ linBits βf βz := fun t => by
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hFb t
    have := ratBits_mul4_le hw b₁ b₂ b₃ b₄
    unfold linBits; omega
  have hFA : F + LinComb.alloc k N (linBits βf βz) (linBits βf βz) ≤ f + alloc N k βf βz := by rw [hal]; omega
  wram_exec [y_pl, y_pc, y_beta, y_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁a : x₁.regs lPv = f := by subst hx₁; wram_simp [y_pl]
  have g₁b : x₁.regs lPc = f + N + 2 := by subst hx₁; wram_simp [y_pc]
  have g₁c : x₁.regs lBeta = radix w := by subst hx₁; wram_simp [y_beta]
  have g₁d : x₁.regs lHalf = w / 2 := by subst hx₁; wram_simp [y_half]
  have g₁e : x₁.regs lFrontier = F := by subst hx₁; wram_simp [hF]
  have g₁keep : ∀ q : Fin 200, 106 ≤ q.val → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ lPv := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ lPc := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ lBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ lHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ lFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (LinComb.exec hw (x₁.comap (natBank h106)) (V := Zv) (c := fun t : Fin N => F₁ t * F₂ t * F₃ t * F₄ t)
    (f := F) (β := linBits βf βz) (ℓ := linBits βf βz) g₁c g₁d g₁e
    (by show VecListAt w x₁.mem (x₁.regs lPv) Zv F; rw [g₁a, em₁]; exact hVL)
    (by show VecAt w x₁.mem (x₁.regs lPc) _ F; rw [g₁b, em₁]; exact hC)
    (fun t i => (hZb t i).trans hβz)
    (fun t i => (GramRealizeW.ratDigits_le_ratBits hw _).trans ((hZb t i).trans hβz))
    hβc (fun t => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hβc t)) (hfit.of_le hFA))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hS₁, hptr₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁', hF₁⟩ : ∃ F', y₁.regs lFrontier = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs lRes = F := hres₁
  have hS₁' : VecAt w y₁.mem F (∑ t, (fun t : Fin N => F₁ t * F₂ t * F₃ t * F₄ t) t • Zv t) F₁' := by
    rw [← hF₁]; exact hS₁
  have hhi₁' : F₁' ≤ F + LinComb.alloc k N (linBits βf βz) (linBits βf βz) := by rw [← hF₁]; exact hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = x₁.mem a := hmem₁
  have k₁ : ∀ q : Fin 200, 106 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ hq), g₁keep q hq]
  have hT : N * (Td + 3 * RatMul.time (opBits βf) (opBits βf) + 28 + 2) =
      N * (Td + 3 * RatMul.time (opBits βf) (opBits βf) + 30) := by ring
  wram_exec [hres₁', hF₁]
  refine ⟨by unfold time; omega, ?_, ?_, ?_, fun a ha => ?_, fun q h₁ h₂ => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    refine ⟨by omega, hS₁', fun i => ?_⟩
    obtain ⟨p₁, p₂, p₃⟩ := hptr₁ i
    exact ⟨by omega, by omega, by omega, hS₁'.2.2 i⟩
  · wram_simp; have := hS₁'.1; omega
  · wram_simp; rw [hal]; omega
  · wram_simp; rw [hm₁ a (by omega), em₁, y_lo a ha]
  · have n₁ : q ≠ res := fin_ne_of_lt h₁ (by decide)
    have n₂ : q ≠ frontier := fin_ne_of_lt h₁ (by decide)
    wram_simp
    rw [k₁ q (by omega), k_reg q (by omega) h₂ (fin_ne_of_lt h₁ (by decide)) (fin_ne_of_lt h₁ (by decide))
      (fin_ne_of_lt h₁ (by decide)) n₂, x0_keep q h₁]
  · wram_simp; rw [k₁ beta (by decide), y_beta]
  · wram_simp; rw [k₁ half (by decide), y_half]
  · wram_simp
    rw [k₁ nn (by decide), k_reg nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_nn]
  · wram_simp
    rw [k₁ kk (by decide), k_reg kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_kk]

end SumProdW


/-! ### The matrix of the sums -/

namespace TabW

open SumProdW

/-- Input: the number `M = R C` of entries (preserved). -/
abbrev MM : Fin 200 := 121
/-- Input: the number `R` of rows (preserved). -/
abbrev RR : Fin 200 := 122
/-- Input: the number `C` of columns (preserved). -/
abbrev CC : Fin 200 := 123
/-- Input: `φ(d)` (preserved). -/
abbrev phT : Fin 200 := 124
/-- Output: the address `f` of the matrix. -/
abbrev base : Fin 200 := 125
/-- Constant one. -/
abbrev onet : Fin 200 := 126
/-- Constant three. -/
abbrev three : Fin 200 := 127
/-- Scratch. -/
abbrev ua : Fin 200 := 128

/-- Round `e`: the sum of the entry `e` (`SumProdW`), its address into the cell `f + 3 + e`. -/
def round (dec : Code .standard 200) : Code .standard 200 := ram[
  ⟪SumProdW.program dec⟫; ua ← base + three; ua ← ua + ee; *ua ← res; ee ← ee + onet ]

/-- **The matrix of the sums** at the frontier `f`: the header `R, C, φ(d)`, the `R C` pointer cells, then `round` for
`e = 0, …, R C − 1`. -/
def program (dec : Code .standard 200) : Code .standard 200 := ram[
  onet ← #1; three ← #3;
  base ← frontier; *base ← RR; ua ← base + onet; *ua ← CC; ua ← ua + onet; *ua ← phT;
  ua ← MM + three; frontier ← base + ua; ee ← #0;
  while ee < MM do [ ⟪round dec⟫ ] ]

/-- The instruction bound. -/
def time (R C N d βf βz Td : ℕ) : ℕ := R * C * (SumProdW.time N d.totient βf βz Td + 6) + 13

/-- The cells allocated at the frontier. -/
def alloc (R C N d βf βz : ℕ) : ℕ := R * C + 3 + R * C * SumProdW.alloc N d.totient βf βz

/-- The matrix of the vectors `Ev e` at the flat indices `e = r C + c`. -/
def tabMat {R C d : ℕ} (Ev : Fin (R * C) → CycVec d) : Matrix (Fin R) (Fin C) (CycVec d) :=
  fun r c => Ev ⟨r * C + c, flat_index_lt r c⟩

/-- The invariant after `e` rounds, for the data `x₀` at the start of the loop, the address `b` of the matrix,
`L = b + M + 3` and the cells `A` allocated by a round. -/
def Inv (w : ℕ) (x₀ : Data 200) {d : ℕ} (Ev : ℕ → CycVec d) (b M A : ℕ) (e : ℕ) (y : Data 200) : Prop :=
  (∀ q : Fin 200, 120 ≤ q.val → q.val < 160 → q ≠ ee → q ≠ ua → y.regs q = x₀.regs q) ∧
    y.regs beta = x₀.regs beta ∧ y.regs half = x₀.regs half ∧ y.regs nn = x₀.regs nn ∧ y.regs kk = x₀.regs kk ∧
    b + M + 3 ≤ y.regs frontier ∧ y.regs frontier ≤ b + M + 3 + e * A ∧
    (∀ e' < e, VecOver w y.mem (y.mem (b + 3 + e')) (Ev e') (b + M + 3) (y.regs frontier)) ∧
    (∀ a < b + M + 3, (∀ e' < e, a ≠ b + 3 + e') → y.mem a = x₀.mem a)

set_option maxHeartbeats 2000000 in
/-- **One round.** -/
theorem round_exec {w : ℕ} (hw : 2 ≤ w) (dec : Code .standard 200) (x₀ : Data 200)
    {f₀ Td M N d b βf βz : ℕ} {m₀ : ℕ → ℕ} {r₀ : Fin 200 → ℕ} {U P₁ P₂ P₃ P₄ : ℕ → ℕ → ℕ}
    {Zv : ℕ → Fin N → CycVec d} {F₁ F₂ F₃ F₄ : ℕ → Fin N → ℚ}
    (hdec : DecOK dec w f₀ Td M N m₀ r₀ U P₁ P₂ P₃ P₄)
    (x0_base : x₀.regs base = b) (x0_three : x₀.regs three = 3) (x0_one : x₀.regs onet = 1)
    (x0_beta : x₀.regs beta = radix w) (x0_half : x₀.regs half = w / 2)
    (x0_nn : x₀.regs nn = N) (x0_kk : x₀.regs kk = d.totient)
    (x0_ctx : ∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → x₀.regs q = r₀ q)
    (x0_m : ∀ a < f₀, x₀.mem a = m₀ a) (hf₀ : f₀ ≤ b)
    (hU : ∀ e < M, ∀ t : Fin N, VecAt w m₀ (U e t) (Zv e t) f₀)
    (hP₁ : ∀ e < M, ∀ t : Fin N, RatAt w m₀ (P₁ e t) (F₁ e t) f₀)
    (hP₂ : ∀ e < M, ∀ t : Fin N, RatAt w m₀ (P₂ e t) (F₂ e t) f₀)
    (hP₃ : ∀ e < M, ∀ t : Fin N, RatAt w m₀ (P₃ e t) (F₃ e t) f₀)
    (hP₄ : ∀ e < M, ∀ t : Fin N, RatAt w m₀ (P₄ e t) (F₄ e t) f₀)
    (hZb : ∀ e < M, ∀ t i, ratBits (Zv e t i) ≤ βz)
    (hFb : ∀ e < M, ∀ t, ratBits (F₁ e t) ≤ βf ∧ ratBits (F₂ e t) ≤ βf ∧ ratBits (F₃ e t) ≤ βf ∧
      ratBits (F₄ e t) ≤ βf)
    (hfit : Fits w (b + M + 3 + M * SumProdW.alloc N d.totient βf βz)) (y : Data 200)
    (hy : Inv w x₀ (fun e => ∑ t, (F₁ e t * F₂ e t * F₃ e t * F₄ e t) • Zv e t) b M
      (SumProdW.alloc N d.totient βf βz) (y.regs ee) y)
    (hlt : y.regs ee < M) :
    ∃ z, ExecWithin w (round dec) y z (SumProdW.time N d.totient βf βz Td + 4) ∧
      Inv w x₀ (fun e => ∑ t, (F₁ e t * F₂ e t * F₃ e t * F₄ e t) • Zv e t) b M
        (SumProdW.alloc N d.totient βf βz) (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hbeta, hhalf, hnn, hkk, hFlo, hFhi, hcells, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hFlo hFhi hcells
  set A := SumProdW.alloc N d.totient βf βz with hA
  have hk : ∀ q : Fin 200, 120 ≤ q.val → q.val < 160 → q ≠ ee → q ≠ ua → y.regs q = x₀.regs q := hregs
  have r_base : y.regs base = b := by rw [hk base (by decide) (by decide) (by decide) (by decide), x0_base]
  have r_three : y.regs three = 3 := by rw [hk three (by decide) (by decide) (by decide) (by decide), x0_three]
  have r_one : y.regs onet = 1 := by rw [hk onet (by decide) (by decide) (by decide) (by decide), x0_one]
  have r_ctx : ∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → y.regs q = r₀ q := fun q h₁ h₂ => by
    rw [hk q (by omega) h₂ (fin_ne_of_lt h₁ (by decide)) (fin_ne_of_lt h₁ (by decide)), x0_ctx q h₁ h₂]
  have r_m : ∀ a < f₀, y.mem a = m₀ a := fun a ha => by
    rw [hmem a (by omega) fun e' _ => by omega, x0_m a ha]
  have heA : (e + 1) * A ≤ M * A := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * A = e * A + A := Nat.succ_mul _ _
  have hf₁ : Fits w (b + 3) := hfit.of_le (by omega)
  have hf₂ : Fits w (b + 3 + e) := hfit.of_le (by omega)
  have hf₃ : Fits w (e + 1) := hfit.of_le (by omega)
  obtain ⟨z, hz, hS, hzlo, hzhi, hzmem, hzregs, hzbeta, hzhalf, hznn, hzkk⟩ :=
    SumProdW.exec hw dec y (f₀ := f₀) (Td := Td) (M := M) (f := F) (e := e) (βf := βf) (βz := βz) (m₀ := m₀)
      (r₀ := r₀) (U := U) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (P₄ := P₄) (Zv := Zv e)
      (F₁ := F₁ e) (F₂ := F₂ e) (F₃ := F₃ e) (F₄ := F₄ e) hdec (by rw [hbeta, x0_beta])
      (by rw [hhalf, x0_half]) hF (by rw [hnn, x0_nn]) (by rw [hkk, x0_kk]) he hlt r_ctx r_m (by omega)
      (hU e hlt) (hP₁ e hlt) (hP₂ e hlt) (hP₃ e hlt) (hP₄ e hlt) (hZb e hlt) (hFb e hlt) (hfit.of_le (by omega))
  obtain ⟨Rz, hRz⟩ : ∃ R, z.regs res = R := ⟨_, rfl⟩
  obtain ⟨Fz, hFz⟩ : ∃ F', z.regs frontier = F' := ⟨_, rfl⟩
  rw [hRz, hFz] at hS
  rw [hFz] at hzlo hzhi
  have z_k : ∀ q : Fin 200, 120 ≤ q.val → q.val < 160 → z.regs q = y.regs q := hzregs
  have z_base : z.regs base = b := by rw [z_k base (by decide) (by decide), r_base]
  have z_three : z.regs three = 3 := by rw [z_k three (by decide) (by decide), r_three]
  have z_one : z.regs onet = 1 := by rw [z_k onet (by decide) (by decide), r_one]
  have z_ee : z.regs ee = e := by rw [z_k ee (by decide) (by decide), he]
  unfold round
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hz ?_))
  wram_exec [z_base, z_three, z_ee, hRz, z_one]
  have hnew : VecOver w (Function.update z.mem (b + 3 + e) Rz) Rz
      (∑ t, (F₁ e t * F₂ e t * F₃ e t * F₄ e t) • Zv e t) (b + M + 3) Fz :=
    (hS.anti (by omega)).update_of_lt (by omega)
  unfold Inv
  refine ⟨⟨fun q h₀ h₁ h₂ h₃ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_, fun a ha hne => ?_⟩, by wram_simp⟩
  · have n₁ : q ≠ ua := h₃
    wram_simp
    rw [z_k q h₀ h₁]
    exact hregs q h₀ h₁ h₂ h₃
  · wram_simp; rw [hzbeta, x0_beta]
  · wram_simp; rw [hzhalf, x0_half]
  · wram_simp; rw [hznn, x0_nn]
  · wram_simp; rw [hzkk, x0_kk]
  · wram_simp; omega
  · wram_simp; omega
  · by_cases hee : e' = e
    · subst hee
      wram_simp [hFz]
      exact hnew
    · wram_simp [hFz]
      rw [hzmem _ (by omega)]
      exact (((hcells e' (by omega)).mono_mem hzmem).mono hzlo).update_of_lt (show b + 3 + e < b + M + 3 by omega)
  · have hne' := hne e (by omega)
    wram_simp
    rw [hzmem a (by omega)]
    exact hmem a ha fun e' he' => hne e' (by omega)

set_option maxHeartbeats 2000000 in
/-- **The matrix of the sums.** For `w ≥ 2`, a decoder with its contract for `M = R C` entries and `N` terms, `R C`
in `MM`, `R`, `C`, `φ(d)` in `RR`, `CC`, `phT` and `kk`, `N` in `nn`, rows `Z_{e,t}` (`CycVecAt`) and factors
`F_{i,e,t}` (`RatAt`) of at most `βz` and `βf` bits at the addresses given by the decoder, below `f₀ ≤ f`, the program
writes the matrix `(Σ_t (F₁ F₂ F₃ F₄)(e, t) • Z_{e,t})_{e = r C + c}` at the frontier `f` (`CycMatAt`), leaves `f` in
`base` and advances the frontier, at most to `f + alloc R C N d βf βz`, within `time R C N d βf βz Td` instructions.
Memory below `f`, the context registers, the radix and the half width are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (dec : Code .standard 200) (x : Data 200)
    {f₀ Td R C N d f βf βz : ℕ} {m₀ : ℕ → ℕ} {r₀ : Fin 200 → ℕ} {U P₁ P₂ P₃ P₄ : ℕ → ℕ → ℕ}
    {Zv : Fin (R * C) → Fin N → CycVec d} {F₁ F₂ F₃ F₄ : Fin (R * C) → Fin N → ℚ}
    (hdec : DecOK dec w f₀ Td (R * C) N m₀ r₀ U P₁ P₂ P₃ P₄)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnn : x.regs nn = N) (hkk : x.regs kk = d.totient) (hMM : x.regs MM = R * C) (hRR : x.regs RR = R)
    (hCC : x.regs CC = C) (hph : x.regs phT = d.totient)
    (hctx : ∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → x.regs q = r₀ q)
    (hm : ∀ a < f₀, x.mem a = m₀ a) (hf₀ : f₀ ≤ f)
    (hU : ∀ (e : Fin (R * C)) (t : Fin N), VecAt w m₀ (U e t) (Zv e t) f₀)
    (hP₁ : ∀ (e : Fin (R * C)) (t : Fin N), RatAt w m₀ (P₁ e t) (F₁ e t) f₀)
    (hP₂ : ∀ (e : Fin (R * C)) (t : Fin N), RatAt w m₀ (P₂ e t) (F₂ e t) f₀)
    (hP₃ : ∀ (e : Fin (R * C)) (t : Fin N), RatAt w m₀ (P₃ e t) (F₃ e t) f₀)
    (hP₄ : ∀ (e : Fin (R * C)) (t : Fin N), RatAt w m₀ (P₄ e t) (F₄ e t) f₀)
    (hZb : ∀ e t i, ratBits (Zv e t i) ≤ βz)
    (hFb : ∀ e t, ratBits (F₁ e t) ≤ βf ∧ ratBits (F₂ e t) ≤ βf ∧ ratBits (F₃ e t) ≤ βf ∧ ratBits (F₄ e t) ≤ βf)
    (hfit : Fits w (f + alloc R C N d βf βz)) :
    ∃ y, ExecWithin w (program dec) x y (time R C N d βf βz Td) ∧ y.regs base = f ∧
      CycMatAt w y.mem f (tabMat fun e => ∑ t, (F₁ e t * F₂ e t * F₃ e t * F₄ e t) • Zv e t) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc R C N d βf βz ∧ (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → y.regs q = x.regs q) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  -- the data on `ℕ`
  set Zv' : ℕ → Fin N → CycVec d := fun e => if h : e < R * C then Zv ⟨e, h⟩ else fun _ => 0 with hZv'
  set G₁ : ℕ → Fin N → ℚ := fun e => if h : e < R * C then F₁ ⟨e, h⟩ else fun _ => 0 with hG₁
  set G₂ : ℕ → Fin N → ℚ := fun e => if h : e < R * C then F₂ ⟨e, h⟩ else fun _ => 0 with hG₂
  set G₃ : ℕ → Fin N → ℚ := fun e => if h : e < R * C then F₃ ⟨e, h⟩ else fun _ => 0 with hG₃
  set G₄ : ℕ → Fin N → ℚ := fun e => if h : e < R * C then F₄ ⟨e, h⟩ else fun _ => 0 with hG₄
  have eG : ∀ (e : Fin (R * C)), Zv' e = Zv e ∧ G₁ e = F₁ e ∧ G₂ e = F₂ e ∧ G₃ e = F₃ e ∧ G₄ e = F₄ e :=
    fun e => by simp [hZv', hG₁, hG₂, hG₃, hG₄, e.2]
  set M := R * C with hM
  set A := SumProdW.alloc N d.totient βf βz with hA
  have hal : alloc R C N d βf βz = M + 3 + M * A := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (M + 3) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + (M + 3)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hRR, hCC, hph, hMM]
  refine WP.name fun x₀ hx₀ => ?_
  have x0_ee : x₀.regs ee = 0 := by subst hx₀; wram_simp
  have x0_base : x₀.regs base = f := by subst hx₀; wram_simp [hf]
  have x0_three : x₀.regs three = 3 := by subst hx₀; wram_simp
  have x0_one : x₀.regs onet = 1 := by subst hx₀; wram_simp
  have x0_fr : x₀.regs frontier = f + M + 3 := by subst hx₀; wram_simp [hf, hMM]; omega
  have x0_MM : x₀.regs MM = M := by subst hx₀; wram_simp [hMM]
  have x0_beta : x₀.regs beta = radix w := by subst hx₀; wram_simp [hbeta]
  have x0_half : x₀.regs half = w / 2 := by subst hx₀; wram_simp [hhalf]
  have x0_nn : x₀.regs nn = N := by subst hx₀; wram_simp [hnn]
  have x0_kk : x₀.regs kk = d.totient := by subst hx₀; wram_simp [hkk]
  have x0_keep : ∀ q : Fin 200, 130 ≤ q.val → x₀.regs q = x.regs q := fun q h₁ => by
    have n₁ : q ≠ onet := fin_ne_of_lt h₁ (by decide)
    have n₂ : q ≠ three := fin_ne_of_lt h₁ (by decide)
    have n₃ : q ≠ base := fin_ne_of_lt h₁ (by decide)
    have n₄ : q ≠ ua := fin_ne_of_lt h₁ (by decide)
    have n₅ : q ≠ frontier := fin_ne_of_lt h₁ (by decide)
    have n₆ : q ≠ ee := fin_ne_of_lt h₁ (by decide)
    subst hx₀; wram_simp
  have x0_ctx : ∀ q : Fin 200, 130 ≤ q.val → q.val < 160 → x₀.regs q = r₀ q := fun q h₁ h₂ => by
    rw [x0_keep q h₁, hctx q h₁ h₂]
  have x0_f : x₀.mem f = R := by subst hx₀; wram_simp [hf, hRR]
  have x0_f1 : x₀.mem (f + 1) = C := by subst hx₀; wram_simp [hf, hCC]
  have x0_f2 : x₀.mem (f + 2) = d.totient := by subst hx₀; wram_simp [hf, hph]
  have x0_lo : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have x0_m : ∀ a < f₀, x₀.mem a = m₀ a := fun a ha => by rw [x0_lo a (by omega), hm a ha]
  have hU' : ∀ e < M, ∀ t : Fin N, VecAt w m₀ (U e t) (Zv' e t) f₀ := fun e he t => by
    rw [(eG ⟨e, he⟩).1]; exact hU ⟨e, he⟩ t
  have hP₁' : ∀ e < M, ∀ t : Fin N, RatAt w m₀ (P₁ e t) (G₁ e t) f₀ := fun e he t => by
    rw [(eG ⟨e, he⟩).2.1]; exact hP₁ ⟨e, he⟩ t
  have hP₂' : ∀ e < M, ∀ t : Fin N, RatAt w m₀ (P₂ e t) (G₂ e t) f₀ := fun e he t => by
    rw [(eG ⟨e, he⟩).2.2.1]; exact hP₂ ⟨e, he⟩ t
  have hP₃' : ∀ e < M, ∀ t : Fin N, RatAt w m₀ (P₃ e t) (G₃ e t) f₀ := fun e he t => by
    rw [(eG ⟨e, he⟩).2.2.2.1]; exact hP₃ ⟨e, he⟩ t
  have hP₄' : ∀ e < M, ∀ t : Fin N, RatAt w m₀ (P₄ e t) (G₄ e t) f₀ := fun e he t => by
    rw [(eG ⟨e, he⟩).2.2.2.2]; exact hP₄ ⟨e, he⟩ t
  have hZb' : ∀ e < M, ∀ t i, ratBits (Zv' e t i) ≤ βz := fun e he t i => by
    rw [(eG ⟨e, he⟩).1]; exact hZb ⟨e, he⟩ t i
  have hFb' : ∀ e < M, ∀ t, ratBits (G₁ e t) ≤ βf ∧ ratBits (G₂ e t) ≤ βf ∧ ratBits (G₃ e t) ≤ βf ∧
      ratBits (G₄ e t) ≤ βf := fun e he t => by
    obtain ⟨_, e₁, e₂, e₃, e₄⟩ := eG ⟨e, he⟩
    rw [e₁, e₂, e₃, e₄]; exact hFb ⟨e, he⟩ t
  have hI₀ : Inv w x₀ (fun e => ∑ t, (G₁ e t * G₂ e t * G₃ e t * G₄ e t) • Zv' e t) f M A (x₀.regs ee) x₀ := by
    rw [x0_ee]
    exact ⟨fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, by omega, by omega,
      fun e' he' => absurd he' (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  obtain ⟨y, hrun, ⟨q_regs, q_beta, q_half, -, -, q_lo, q_hi, q_cells, q_mem⟩, -⟩ :=
    ExecWithin.loop_count (index := ee) (limit := MM) (N := M) (T := SumProdW.time N d.totient βf βz Td + 4)
    (body := round dec) (Inv w x₀ (fun e => ∑ t, (G₁ e t * G₂ e t * G₃ e t * G₄ e t) • Zv' e t) f M A)
    (fun z hz => by rw [hz.1 MM (by decide) (by decide) (by decide) (by decide), x0_MM])
    (fun z hz hlt => round_exec hw dec x₀ hdec x0_base x0_three x0_one x0_beta x0_half x0_nn x0_kk x0_ctx
      x0_m hf₀ hU' hP₁' hP₂' hP₃' hP₄' hZb' hFb' (hfit.of_le (by rw [hal, hA]; omega)) z hz hlt)
    (by omega) hI₀
  rw [x0_ee, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at q_lo q_hi q_cells
  have k_reg : ∀ q : Fin 200, 120 ≤ q.val → q.val < 160 → q ≠ ee → q ≠ ua → y.regs q = x₀.regs q := q_regs
  have hT : M * (SumProdW.time N d.totient βf βz Td + 4 + 2) = M * (SumProdW.time N d.totient βf βz Td + 6) := by
    ring
  have hT' : time R C N d βf βz Td = M * (SumProdW.time N d.totient βf βz Td + 6) + 13 := rfl
  refine ⟨by rw [hT'], ?_, ⟨by omega, ?_, ?_, ?_, fun r c => ?_⟩, by omega,
    by rw [hal]; omega, fun a ha => ?_, fun q h₁ h₂ => ?_, by rw [q_beta, x0_beta], by rw [q_half, x0_half]⟩
  · rw [k_reg base (by decide) (by decide) (by decide) (by decide), x0_base]
  · rw [q_mem f (by omega) fun e' _ => by omega, x0_f]
  · rw [q_mem (f + 1) (by omega) fun e' _ => by omega, x0_f1]
  · rw [q_mem (f + 2) (by omega) fun e' _ => by omega, x0_f2]
  · have hidx := flat_index_lt r c
    have h := (q_cells (r * C + c) hidx).2.1
    rw [show f + 3 + ((r : ℕ) * C + c) = f + 3 + (r * C + c) from rfl]
    have e₀ := eG ⟨r * C + c, hidx⟩
    simp only [e₀.1, e₀.2.1, e₀.2.2.1, e₀.2.2.2.1, e₀.2.2.2.2] at h
    rw [hF]
    exact h
  · rw [q_mem a (by omega) fun e' _ => by omega, x0_lo a ha]
  · rw [k_reg q (by omega) h₂ (fin_ne_of_lt h₁ (by decide)) (fin_ne_of_lt h₁ (by decide)), x0_keep q h₁]

/-- `SumProdW.time` is monotone. -/
theorem sumProd_time_mono {N N' k k' βf βf' βz βz' Td Td' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hf : βf ≤ βf')
    (hz : βz ≤ βz') (hT : Td ≤ Td') : SumProdW.time N k βf βz Td ≤ SumProdW.time N' k' βf' βz' Td' := by
  have h₁ : RatMul.time (opBits βf) (opBits βf) ≤ RatMul.time (opBits βf') (opBits βf') :=
    PowW.ratMul_time_mono' (by unfold opBits; omega) (by unfold opBits; omega)
  have h₂ : LinComb.time k N (linBits βf βz) (linBits βf βz) ≤ LinComb.time k' N' (linBits βf' βz') (linBits βf' βz') :=
    LinComb.time_mono hk hN (by unfold linBits; omega) (by unfold linBits; omega)
  unfold SumProdW.time
  gcongr

/-- `SumProdW.alloc` is monotone. -/
theorem sumProd_alloc_mono {N N' k k' βf βf' βz βz' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hf : βf ≤ βf')
    (hz : βz ≤ βz') : SumProdW.alloc N k βf βz ≤ SumProdW.alloc N' k' βf' βz' := by
  have h₁ : RatMul.alloc (opBits βf) (opBits βf) ≤ RatMul.alloc (opBits βf') (opBits βf') :=
    PowW.ratMul_alloc_mono' (by unfold opBits; omega) (by unfold opBits; omega)
  have h₂ : LinComb.alloc k N (linBits βf βz) (linBits βf βz) ≤
      LinComb.alloc k' N' (linBits βf' βz') (linBits βf' βz') :=
    LinComb.alloc_mono hk hN (by unfold linBits; omega) (by unfold linBits; omega)
  unfold SumProdW.alloc SumProdW.roundAlloc
  gcongr

end TabW

end ShortestVectorLIP.WordRAM.IqsW
