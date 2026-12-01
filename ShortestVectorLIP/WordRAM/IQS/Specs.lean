import ShortestVectorLIP.WordRAM.IQS.Data
import ShortestVectorLIP.WordRAM.IQS.FormsFReg
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsChainLoop

/-!
# [IQS18] on the word RAM, III: the contracts of the big subroutines

The word-RAM implementation of the shrunk-subspace oracle `Algorithm.iqsShrunkSubspaceOracle` (the construction of
[IQS18] Thm. 1.5 with the constructive regularity lemma [IQS18] Lemma 4.1) is assembled from five big subroutines,
each built in its own modules. This module states their contracts as structures, so that the programs calling them
can be written and verified against the contracts before the subroutines exist; the final program instantiates them
with the concrete codes, so it is one fixed program (the program is a field; no field depends on instance data). It
proves no numbered lemma of the paper.

Every contract refines a Level-F function exactly: the output in memory is the Level-F value, in the representations
of `WordRAM/IQS/Data.lean`. Every time bound is monotone and has a closed form with one exponent per parameter; it
depends on the data only through dimensions and bit sizes. The sizes enter as hypotheses in the form of the Level-F
bound theorems that will discharge them: common denominators (`IqsFracBound`, `IsFracLE` of `RoundUpBounds`) and
natural numbers (`IqsNatBound`) for the regularity lemma (Track B), and the trace bound `IncRankTraceLE` (`ratBits`
and `BareissBitsLE`, the shape of Track A's `iqsRound_wong_bits`, `iqsRound_increment_bits`, `iqsRound_bareiss_bits`)
for the rank increment.

* `EvSpec mode`: the rational matrix `iqsEvMat mode B d Y c a b` tested at the grid point `(a, b)` (the block regular
  representation of the specialized matrix of line 5 or line 8 of [IQS17] Algorithm 1), and `φ(d)`; `256` registers.
* `TestSpec mode`: the rank test `iqsTestAt mode B d r Y c` of line 5 or line 8 (a flag); `320` registers.
* `RoundUpRankSpec`: `roundUpRank MaxMinorFinder.bareiss B d r X` ([IQS17] Lemma 5.7, Algorithm 1); `384` registers.
* `RegularizeSpec`: `iqsRegularize MaxMinorFinder.bareiss B d r X` ([IQS18] Lemma 4.1: the coefficients and the
  optional window); `448` registers. It is `(iqsRoundUpOpt MaxMinorFinder.bareiss).run`.
* `IncRankSpec`: `incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' S` for `S = {0, …, k − 1}` ([IQS18] Thm. 5.1,
  first part); `384` registers.

The register files nest: an implementation of `TestSpec` may call `EvSpec` in a bank of its `320` registers, one of
`RoundUpRankSpec` may call `TestSpec`, one of `RegularizeSpec` may call `RoundUpRankSpec`. In every file the roles are
in the top `16` registers. Each contract comes with its form on renamed registers (`exec_rename`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Kronecker Matrix

/-! ### Size hypotheses -/

section Sizes

/-- **Common-denominator size of a rational family** (the hypotheses of `RoundUpBounds`): the entries of `X` are fractions
over a common denominator `0 < e ≤ 2 ^ h` with numerators at most `2 ^ h` (`IsFracLE e N`, `N ≤ 2 ^ h`). -/
def IqsFracBound {p a b : ℕ} (X : Fin p → Matrix (Fin a) (Fin b) ℚ) (h : ℕ) : Prop :=
  ∃ e N : ℕ, 0 < e ∧ e ≤ 2 ^ h ∧ N ≤ 2 ^ h ∧ ∀ i x y, IsFracLE e N (X i x y)

/-- **A family of natural numbers**: every entry is a natural number at most `2 ^ l`. -/
def IqsNatBound {p a b : ℕ} (X : Fin p → Matrix (Fin a) (Fin b) ℚ) (l : ℕ) : Prop :=
  ∀ i x y, ∃ t : ℕ, t ≤ 2 ^ l ∧ X i x y = t

/-- The size hypothesis on the coefficients `Y` of line 5 (`mode = false`: a common denominator, `IqsFracBound Y h`) and
of line 8 (`mode = true`: natural numbers, `IqsNatBound Y l`). -/
def IqsCoeffBound (mode : Bool) {p d : ℕ} (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (h l : ℕ) : Prop :=
  match mode with
  | false => IqsFracBound Y h
  | true => IqsNatBound Y l

/-- A common-denominator bound can be weakened. -/
theorem IqsFracBound.mono {p a b : ℕ} {X : Fin p → Matrix (Fin a) (Fin b) ℚ} {h h' : ℕ} (hX : IqsFracBound X h)
    (hh : h ≤ h') : IqsFracBound X h' := by
  obtain ⟨e, N, he, heh, hN, hXe⟩ := hX
  have h2 : 2 ^ h ≤ 2 ^ h' := Nat.pow_le_pow_right (by norm_num) hh
  exact ⟨e, N, he, heh.trans h2, hN.trans h2, hXe⟩

/-- A natural-number bound can be weakened. -/
theorem IqsNatBound.mono {p a b : ℕ} {X : Fin p → Matrix (Fin a) (Fin b) ℚ} {l l' : ℕ} (hX : IqsNatBound X l)
    (hl : l ≤ l') : IqsNatBound X l' := by
  intro i x y
  obtain ⟨t, ht, e⟩ := hX i x y
  exact ⟨t, ht.trans (Nat.pow_le_pow_right (by norm_num) hl), e⟩

/-- **The trace bound of the rank increment**: every number that `incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' S`
(`S = {0, …, k − 1}`) reads or computes has bit size (`ratBits`) at most `β`, and so has every number that the Bareiss
finder stores on the matrices whose ranks and minors it computes (`BareissBitsLE`):

* the entries of `B` and of `A₀`;
* the Wong phase and the backward selection: for `i + |cs| ≤ rk A₀ + 1`, the vectors `w` of
  `pathMapGens cs (wongGens i)` with `A₀♯ w`, `A₀ A₀♯ w` and `δ w` (the membership tests), the vectors `u` of
  `pre`-images and of `kerList A₀` with `Bᵢ ⊗ E_{jk} · u` (the next spanning lists), the spanning lists `wongSpanList k`,
  `k ≤ rk A₀`, and `δ`, `A₀♯`;
* the pencil phase: the entries of `pathPencil cs d'` and of `A₀ ⊗ I_{d'} + c · pathPencil cs d'`, `c ∈ S`;
* the Bareiss data of `A₀`, of the matrices with columns `wongSpanList k`, of `pathPencil cs d'` and of the pencils.

These are the conjuncts of Track A's `iqsRound_wong_bits`, `iqsRound_increment_bits` (its pencil part) and
`iqsRound_bareiss_bits`, for an arbitrary rectangular family `B` and matrix `A₀`. -/
def IncRankTraceLE {p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) (d' k β : ℕ) : Prop :=
  (∀ i x y, ratBits (B i x y) ≤ β) ∧ (∀ x y, ratBits (A₀ x y) ≤ β) ∧
  (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ MaxMinorFinder.bareiss.rk A₀ + 1 →
    ∀ w ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i),
      (∀ j, ratBits (w j) ≤ β) ∧ (∀ j, ratBits ((MaxMinorFinder.bareiss.pinv A₀ *ᵥ w) j) ≤ β) ∧
      (∀ j, ratBits ((A₀ *ᵥ (MaxMinorFinder.bareiss.pinv A₀ *ᵥ w)) j) ≤ β) ∧
      ∀ j, ratBits ((MaxMinorFinder.bareiss.delta A₀ • w) j) ≤ β) ∧
  (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ MaxMinorFinder.bareiss.rk A₀ + 1 →
    ∀ u ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i)).map (MaxMinorFinder.bareiss.pre A₀) ++
        MaxMinorFinder.bareiss.kerList A₀,
      (∀ j, ratBits (u j) ≤ β) ∧ ∀ z j, ratBits ((blowup B d z *ᵥ u) j) ≤ β) ∧
  (∀ k' ≤ MaxMinorFinder.bareiss.rk A₀, ∀ v ∈ wongSpanList MaxMinorFinder.bareiss A₀ (blowup B d) k',
    ∀ j, ratBits (v j) ≤ β) ∧
  ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ β ∧
  (∀ j i, ratBits (MaxMinorFinder.bareiss.pinv A₀ j i) ≤ β) ∧
  (∀ (cs : List (Fin p × Fin d × Fin d)) x y, ratBits (pathPencil (blowup B d) cs d' x y) ≤ β) ∧
  (∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range k).map (Nat.cast : ℕ → ℚ) → ∀ x y,
    ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • pathPencil (blowup B d) cs d') x y) ≤ β) ∧
  BareissBitsLE A₀ β ∧
  (∀ k' ≤ MaxMinorFinder.bareiss.rk A₀,
    BareissBitsLE (MaxMinorFinder.colMatrix (wongSpanList MaxMinorFinder.bareiss A₀ (blowup B d) k')) β) ∧
  (∀ cs : List (Fin p × Fin d × Fin d), BareissBitsLE (pathPencil (blowup B d) cs d') β) ∧
  (∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range k).map (Nat.cast : ℕ → ℚ) →
    BareissBitsLE (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • pathPencil (blowup B d) cs d') β)

end Sizes

/-! ### The evaluation at a grid point -/

/-- `Ev` input: the family `B` (`RatFamAt`). -/
abbrev evPb : Fin 256 := 240
/-- `Ev` input: the blow-up size `d`. -/
abbrev evD : Fin 256 := 241
/-- `Ev` input: the coefficients `Y` (`RatFamAt`). -/
abbrev evPy : Fin 256 := 242
/-- `Ev` input: the code vector `c` (`CodeVecAt`). -/
abbrev evPc : Fin 256 := 243
/-- `Ev` input: the first coordinate `a` of the grid point. -/
abbrev evA : Fin 256 := 244
/-- `Ev` input: the second coordinate `b` of the grid point. -/
abbrev evB : Fin 256 := 245
/-- `Ev`: the radix. -/
abbrev evBeta : Fin 256 := 246
/-- `Ev`: `w / 2`. -/
abbrev evHalf : Fin 256 := 247
/-- `Ev`: the frontier. -/
abbrev evFrontier : Fin 256 := 248
/-- `Ev` output: the matrix `iqsEvMat mode B d Y c a b` (`FMatAt`). -/
abbrev evRes : Fin 256 := 249
/-- `Ev` output: `φ(d)`. -/
abbrev evPhi : Fin 256 := 250

/-- **The contract of the evaluation at a grid point** ([IQS17] Algorithm 1, lines 5 and 8; Prop. 4.8, §4.4.1) on the word
RAM: a program of `256` registers that computes the rational matrix `iqsEvMat mode B d Y c a b` (the block regular
representation of the matrix of the code vector `c` at the point `(a, b)`, which the rank test passes to the finder)
exactly, and `φ(d)`, within `time p m n d h l` instructions (also the cell bound), for `d > 0`, a family `B` of
fractions of size `h` (`IqsFracBound`), coefficients `Y` of size `h` (line 5) or natural numbers at most `2 ^ l`
(line 8) (`IqsCoeffBound`), codes with values at most `2 ^ l` and a grid point with coordinates at most `2 ^ l`, on a
word size that holds `2 ^ l + 1` (`Fits w (2 ^ l + 1)`: the coordinates and the code words are turned into rationals,
which needs arithmetic on them; this does not follow from `Fits w (F + time …)`, since the time is polynomial in
`l`). -/
structure EvSpec (mode : Bool) where
  /-- The program. -/
  program : Code .standard 256
  /-- The instruction bound, in `p, m, n, d, h, l`. -/
  time : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {p m n d h l p' m' n' d' h' l' : ℕ}, p ≤ p' → m ≤ m' → n ≤ n' → d ≤ d' → h ≤ h' → l ≤ l' →
    time p m n d h l ≤ time p' m' n' d' h' l'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of `p`. -/
  eP : ℕ
  /-- The exponent of `m + n`. -/
  eMN : ℕ
  /-- The exponent of `d`. -/
  eD : ℕ
  /-- The exponent of `h`. -/
  eH : ℕ
  /-- The exponent of `l`. -/
  eL : ℕ
  /-- The closed form. -/
  time_le : ∀ p m n d h l : ℕ,
    time p m n d h l ≤ C * (p + 1) ^ eP * (m + n + 1) ^ eMN * (d + 1) ^ eD * (h + 1) ^ eH * (l + 1) ^ eL
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 256) {p m n d h l F PB PY PC a b : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))},
    0 < d →
    x.regs evBeta = radix w → x.regs evHalf = w / 2 → x.regs evFrontier = F →
    x.regs evPb = PB → x.regs evD = d → x.regs evPy = PY → x.regs evPc = PC → x.regs evA = a → x.regs evB = b →
    RatFamAt w x.mem PB B F → RatFamAt w x.mem PY Y F → CodeVecAt x.mem PC c F →
    IqsFracBound B h → IqsCoeffBound mode Y h l → IqsCodesOK (2 ^ l + 1) c → a ≤ 2 ^ l → b ≤ 2 ^ l →
    Fits w (2 ^ l + 1) → Fits w (F + time p m n d h l) →
    ∃ y, ExecWithin w program x y (time p m n d h l) ∧
      FMatAt w y.mem (y.regs evRes) (iqsEvMat mode B d Y c a b) (y.regs evFrontier) ∧
      y.regs evPhi = d.totient ∧
      F ≤ y.regs evFrontier ∧ y.regs evFrontier ≤ F + time p m n d h l ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧ y.regs evBeta = radix w ∧ y.regs evHalf = w / 2 ∧
      y.regs evPb = PB ∧ y.regs evD = d ∧ y.regs evPy = PY ∧ y.regs evPc = PC ∧ y.regs evA = a ∧ y.regs evB = b

/-- `EvSpec.exec` on renamed registers. -/
theorem EvSpec.exec_rename {mode : Bool} (S : EvSpec mode) {r' w : ℕ} (g : Fin 256 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {p m n d h l F PB PY PC a b : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hd : 0 < d)
    (hbeta : x.regs (g evBeta) = radix w) (hhalf : x.regs (g evHalf) = w / 2) (hf : x.regs (g evFrontier) = F)
    (hpb : x.regs (g evPb) = PB) (hdr : x.regs (g evD) = d) (hpy : x.regs (g evPy) = PY)
    (hpc : x.regs (g evPc) = PC) (ha : x.regs (g evA) = a) (hb : x.regs (g evB) = b)
    (hB : RatFamAt w x.mem PB B F) (hY : RatFamAt w x.mem PY Y F) (hc : CodeVecAt x.mem PC c F)
    (hBs : IqsFracBound B h) (hYs : IqsCoeffBound mode Y h l) (hcs : IqsCodesOK (2 ^ l + 1) c)
    (hal : a ≤ 2 ^ l) (hbl : b ≤ 2 ^ l) (hL : Fits w (2 ^ l + 1)) (hfit : Fits w (F + S.time p m n d h l)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time p m n d h l) ∧
      FMatAt w y.mem (y.regs (g evRes)) (iqsEvMat mode B d Y c a b) (y.regs (g evFrontier)) ∧
      y.regs (g evPhi) = d.totient ∧
      F ≤ y.regs (g evFrontier) ∧ y.regs (g evFrontier) ≤ F + S.time p m n d h l ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧ y.regs (g evBeta) = radix w ∧ y.regs (g evHalf) = w / 2 ∧
      y.regs (g evPb) = PB ∧ y.regs (g evD) = d ∧ y.regs (g evPy) = PY ∧ y.regs (g evPc) = PC ∧
      y.regs (g evA) = a ∧ y.regs (g evB) = b ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hd hbeta hhalf hf hpb hdr hpy hpc ha hb hB hY hc hBs hYs hcs
      hal hbl hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hframe⟩

/-! ### The rank tests -/

/-- `Test` input: the family `B` (`RatFamAt`). -/
abbrev tsPb : Fin 320 := 304
/-- `Test` input: the blow-up size `d`. -/
abbrev tsD : Fin 320 := 305
/-- `Test` input: the rank `r` to reach (`r₁` for line 5, `r₂` for line 8). -/
abbrev tsR : Fin 320 := 306
/-- `Test` input: the coefficients `Y` (`RatFamAt`). -/
abbrev tsPy : Fin 320 := 307
/-- `Test` input: the code vector `c` (`CodeVecAt`). -/
abbrev tsPc : Fin 320 := 308
/-- `Test`: the radix. -/
abbrev tsBeta : Fin 320 := 309
/-- `Test`: `w / 2`. -/
abbrev tsHalf : Fin 320 := 310
/-- `Test`: the frontier. -/
abbrev tsFrontier : Fin 320 := 311
/-- `Test` output: `1` if the test holds, `0` otherwise. -/
abbrev tsFlag : Fin 320 := 312

/-- **The contract of the rank tests of `RoundUpRank`** ([IQS17] Algorithm 1, lines 5 and 8, with Prop. 4.8 and
§4.4.1) on the word RAM: a program of `320` registers that computes the flag of `iqsTestAt mode B d r Y c` (`1` for
`true`) within `time p m n d r h l` instructions (also the cell bound), for `d > 0`, a family `B` of fractions of size
`h`, coefficients `Y` of size `h` (line 5) or natural numbers at most `2 ^ l` (line 8), and a code vector with values at
most `r` (the candidates `iqsRatCodes _ (r + 1)` of data reduction), on a word size that holds
`2 ^ (l + size (2 d r + 1 + r)) + 1`. By `iqsTestAt_eq_any`, an implementation may loop over the grid with `EvSpec mode`
and the Bareiss finder; it calls the evaluation at the bit size `l + size (2 d r + 1 + r)` (`gtBits`), which bounds the
grid coordinates and the code values, and that word-size hypothesis of `EvSpec` is the one assumed here. -/
structure TestSpec (mode : Bool) where
  /-- The program. -/
  program : Code .standard 320
  /-- The instruction bound, in `p, m, n, d, r, h, l`. -/
  time : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {p m n d r h l p' m' n' d' r' h' l' : ℕ}, p ≤ p' → m ≤ m' → n ≤ n' → d ≤ d' → r ≤ r' →
    h ≤ h' → l ≤ l' → time p m n d r h l ≤ time p' m' n' d' r' h' l'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of `p`. -/
  eP : ℕ
  /-- The exponent of `m + n`. -/
  eMN : ℕ
  /-- The exponent of `d`. -/
  eD : ℕ
  /-- The exponent of `r`. -/
  eR : ℕ
  /-- The exponent of `h`. -/
  eH : ℕ
  /-- The exponent of `l`. -/
  eL : ℕ
  /-- The closed form. -/
  time_le : ∀ p m n d r h l : ℕ, time p m n d r h l ≤
    C * (p + 1) ^ eP * (m + n + 1) ^ eMN * (d + 1) ^ eD * (r + 1) ^ eR * (h + 1) ^ eH * (l + 1) ^ eL
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 320) {p m n d r h l F PB PY PC : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))},
    0 < d →
    x.regs tsBeta = radix w → x.regs tsHalf = w / 2 → x.regs tsFrontier = F →
    x.regs tsPb = PB → x.regs tsD = d → x.regs tsR = r → x.regs tsPy = PY → x.regs tsPc = PC →
    RatFamAt w x.mem PB B F → RatFamAt w x.mem PY Y F → CodeVecAt x.mem PC c F →
    IqsFracBound B h → IqsCoeffBound mode Y h l → IqsCodesOK (r + 1) c →
    Fits w (2 ^ (l + Nat.size (r * (2 * d) + 1 + r)) + 1) → Fits w (F + time p m n d r h l) →
    ∃ y, ExecWithin w program x y (time p m n d r h l) ∧
      y.regs tsFlag = (iqsTestAt mode B d r Y c).toNat ∧
      F ≤ y.regs tsFrontier ∧ y.regs tsFrontier ≤ F + time p m n d r h l ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs tsBeta = radix w ∧ y.regs tsHalf = w / 2 ∧
      y.regs tsPb = PB ∧ y.regs tsD = d ∧ y.regs tsR = r ∧ y.regs tsPy = PY ∧ y.regs tsPc = PC

/-- `TestSpec.exec` on renamed registers. -/
theorem TestSpec.exec_rename {mode : Bool} (S : TestSpec mode) {r' w : ℕ} (g : Fin 320 → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {p m n d r h l F PB PY PC : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hd : 0 < d)
    (hbeta : x.regs (g tsBeta) = radix w) (hhalf : x.regs (g tsHalf) = w / 2) (hf : x.regs (g tsFrontier) = F)
    (hpb : x.regs (g tsPb) = PB) (hdr : x.regs (g tsD) = d) (hrr : x.regs (g tsR) = r)
    (hpy : x.regs (g tsPy) = PY) (hpc : x.regs (g tsPc) = PC)
    (hB : RatFamAt w x.mem PB B F) (hY : RatFamAt w x.mem PY Y F) (hc : CodeVecAt x.mem PC c F)
    (hBs : IqsFracBound B h) (hYs : IqsCoeffBound mode Y h l) (hcs : IqsCodesOK (r + 1) c)
    (hL : Fits w (2 ^ (l + Nat.size (r * (2 * d) + 1 + r)) + 1)) (hfit : Fits w (F + S.time p m n d r h l)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time p m n d r h l) ∧
      y.regs (g tsFlag) = (iqsTestAt mode B d r Y c).toNat ∧
      F ≤ y.regs (g tsFrontier) ∧ y.regs (g tsFrontier) ≤ F + S.time p m n d r h l ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g tsBeta) = radix w ∧ y.regs (g tsHalf) = w / 2 ∧
      y.regs (g tsPb) = PB ∧ y.regs (g tsD) = d ∧ y.regs (g tsR) = r ∧ y.regs (g tsPy) = PY ∧
      y.regs (g tsPc) = PC ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hd hbeta hhalf hf hpb hdr hrr hpy hpc hB hY hc hBs hYs hcs
      hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

/-! ### Rounding up the rank -/

/-- `RoundUpRank` input: the family `B` (`RatFamAt`). -/
abbrev ruPb : Fin 384 := 368
/-- `RoundUpRank` input: the blow-up size `d`. -/
abbrev ruD : Fin 384 := 369
/-- `RoundUpRank` input: the number `r` of blocks of the target rank `r d`. -/
abbrev ruR : Fin 384 := 370
/-- `RoundUpRank` input: the coefficients `X` (`RatFamAt`). -/
abbrev ruPx : Fin 384 := 371
/-- `RoundUpRank`: the radix. -/
abbrev ruBeta : Fin 384 := 372
/-- `RoundUpRank`: `w / 2`. -/
abbrev ruHalf : Fin 384 := 373
/-- `RoundUpRank`: the frontier. -/
abbrev ruFrontier : Fin 384 := 374
/-- `RoundUpRank` output: the coefficients `roundUpRank MaxMinorFinder.bareiss B d r X` (`RatFamAt`). -/
abbrev ruRes : Fin 384 := 375

/-- **The contract of `RoundUpRank`** ([IQS17] Lemma 5.7, Algorithm 1) on the word RAM: a program of `384` registers
that computes `roundUpRank MaxMinorFinder.bareiss B d r X` exactly (a family of `p` matrices `d × d`) within
`time p m n d r h` instructions (also the cell bound), for a family `B` and coefficients `X` of fractions of size `h`
(`IqsFracBound`). By `roundUpRank_eq_forms`, an implementation may run data reduction twice with `TestSpec false` and
`TestSpec true`. -/
structure RoundUpRankSpec where
  /-- The program. -/
  program : Code .standard 384
  /-- The instruction bound, in `p, m, n, d, r, h`. -/
  time : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {p m n d r h p' m' n' d' r' h' : ℕ}, p ≤ p' → m ≤ m' → n ≤ n' → d ≤ d' → r ≤ r' → h ≤ h' →
    time p m n d r h ≤ time p' m' n' d' r' h'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of `p`. -/
  eP : ℕ
  /-- The exponent of `m + n`. -/
  eMN : ℕ
  /-- The exponent of `d`. -/
  eD : ℕ
  /-- The exponent of `r`. -/
  eR : ℕ
  /-- The exponent of `h`. -/
  eH : ℕ
  /-- The closed form. -/
  time_le : ∀ p m n d r h : ℕ,
    time p m n d r h ≤ C * (p + 1) ^ eP * (m + n + 1) ^ eMN * (d + 1) ^ eD * (r + 1) ^ eR * (h + 1) ^ eH
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 384) {p m n d r h F PB PX : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ},
    x.regs ruBeta = radix w → x.regs ruHalf = w / 2 → x.regs ruFrontier = F →
    x.regs ruPb = PB → x.regs ruD = d → x.regs ruR = r → x.regs ruPx = PX →
    RatFamAt w x.mem PB B F → RatFamAt w x.mem PX X F → IqsFracBound B h → IqsFracBound X h →
    Fits w (F + time p m n d r h) →
    ∃ y, ExecWithin w program x y (time p m n d r h) ∧
      RatFamAt w y.mem (y.regs ruRes) (roundUpRank MaxMinorFinder.bareiss B d r X) (y.regs ruFrontier) ∧
      F ≤ y.regs ruFrontier ∧ y.regs ruFrontier ≤ F + time p m n d r h ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs ruBeta = radix w ∧ y.regs ruHalf = w / 2 ∧
      y.regs ruPb = PB ∧ y.regs ruD = d ∧ y.regs ruR = r ∧ y.regs ruPx = PX

/-- `RoundUpRankSpec.exec` on renamed registers. -/
theorem RoundUpRankSpec.exec_rename (S : RoundUpRankSpec) {r' w : ℕ} (g : Fin 384 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {p m n d r h F PB PX : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hbeta : x.regs (g ruBeta) = radix w) (hhalf : x.regs (g ruHalf) = w / 2) (hf : x.regs (g ruFrontier) = F)
    (hpb : x.regs (g ruPb) = PB) (hdr : x.regs (g ruD) = d) (hrr : x.regs (g ruR) = r)
    (hpx : x.regs (g ruPx) = PX) (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F)
    (hBs : IqsFracBound B h) (hXs : IqsFracBound X h) (hfit : Fits w (F + S.time p m n d r h)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time p m n d r h) ∧
      RatFamAt w y.mem (y.regs (g ruRes)) (roundUpRank MaxMinorFinder.bareiss B d r X) (y.regs (g ruFrontier)) ∧
      F ≤ y.regs (g ruFrontier) ∧ y.regs (g ruFrontier) ≤ F + S.time p m n d r h ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g ruBeta) = radix w ∧ y.regs (g ruHalf) = w / 2 ∧
      y.regs (g ruPb) = PB ∧ y.regs (g ruD) = d ∧ y.regs (g ruR) = r ∧ y.regs (g ruPx) = PX ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hbeta hhalf hf hpb hdr hrr hpx hB hX hBs hXs hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-! ### The regularity lemma with windows -/

/-- `Regularize` input: the family `B` (`RatFamAt`). -/
abbrev rgPb : Fin 448 := 432
/-- `Regularize` input: the blow-up size `d`. -/
abbrev rgD : Fin 448 := 433
/-- `Regularize` input: the size `r` of the window. -/
abbrev rgR : Fin 448 := 434
/-- `Regularize` input: the coefficients `X` (`RatFamAt`). -/
abbrev rgPx : Fin 448 := 435
/-- `Regularize`: the radix. -/
abbrev rgBeta : Fin 448 := 436
/-- `Regularize`: `w / 2`. -/
abbrev rgHalf : Fin 448 := 437
/-- `Regularize`: the frontier. -/
abbrev rgFrontier : Fin 448 := 438
/-- `Regularize` output: the coefficients `(iqsRegularize MaxMinorFinder.bareiss B d r X).1` (`RatFamAt`). -/
abbrev rgRes : Fin 448 := 439
/-- `Regularize` output: the optional window `(iqsRegularize MaxMinorFinder.bareiss B d r X).2` (`OptWindowAt`). -/
abbrev rgWin : Fin 448 := 440

/-- **The contract of the regularity lemma** ([IQS18] Lemma 4.1 over `ℚ`: `iqsRegularize`, which is
`(iqsRoundUpOpt MaxMinorFinder.bareiss).run`) on the word RAM: a program of `448` registers that computes
`iqsRegularize MaxMinorFinder.bareiss B d r X` exactly (the coefficients and the optional window `(I, J)`) within
`time p m n d r h` instructions (also the cell bound), for a family `B` and coefficients `X` of fractions of size `h`
(`IqsFracBound`). An implementation may call `RoundUpRankSpec` on the masked families of the window loop. -/
structure RegularizeSpec where
  /-- The program. -/
  program : Code .standard 448
  /-- The instruction bound, in `p, m, n, d, r, h`. -/
  time : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {p m n d r h p' m' n' d' r' h' : ℕ}, p ≤ p' → m ≤ m' → n ≤ n' → d ≤ d' → r ≤ r' → h ≤ h' →
    time p m n d r h ≤ time p' m' n' d' r' h'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of `p`. -/
  eP : ℕ
  /-- The exponent of `m + n`. -/
  eMN : ℕ
  /-- The exponent of `d`. -/
  eD : ℕ
  /-- The exponent of `r`. -/
  eR : ℕ
  /-- The exponent of `h`. -/
  eH : ℕ
  /-- The closed form. -/
  time_le : ∀ p m n d r h : ℕ,
    time p m n d r h ≤ C * (p + 1) ^ eP * (m + n + 1) ^ eMN * (d + 1) ^ eD * (r + 1) ^ eR * (h + 1) ^ eH
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 448) {p m n d r h F PB PX : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ},
    x.regs rgBeta = radix w → x.regs rgHalf = w / 2 → x.regs rgFrontier = F →
    x.regs rgPb = PB → x.regs rgD = d → x.regs rgR = r → x.regs rgPx = PX →
    RatFamAt w x.mem PB B F → RatFamAt w x.mem PX X F → IqsFracBound B h → IqsFracBound X h →
    Fits w (F + time p m n d r h) →
    ∃ y, ExecWithin w program x y (time p m n d r h) ∧
      RatFamAt w y.mem (y.regs rgRes) (iqsRegularize MaxMinorFinder.bareiss B d r X).1 (y.regs rgFrontier) ∧
      OptWindowAt y.mem (y.regs rgWin) (iqsRegularize MaxMinorFinder.bareiss B d r X).2 (y.regs rgFrontier) ∧
      F ≤ y.regs rgFrontier ∧ y.regs rgFrontier ≤ F + time p m n d r h ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs rgBeta = radix w ∧ y.regs rgHalf = w / 2 ∧
      y.regs rgPb = PB ∧ y.regs rgD = d ∧ y.regs rgR = r ∧ y.regs rgPx = PX

/-- `RegularizeSpec.exec` on renamed registers. -/
theorem RegularizeSpec.exec_rename (S : RegularizeSpec) {r' w : ℕ} (g : Fin 448 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {p m n d r h F PB PX : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hbeta : x.regs (g rgBeta) = radix w) (hhalf : x.regs (g rgHalf) = w / 2) (hf : x.regs (g rgFrontier) = F)
    (hpb : x.regs (g rgPb) = PB) (hdr : x.regs (g rgD) = d) (hrr : x.regs (g rgR) = r)
    (hpx : x.regs (g rgPx) = PX) (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F)
    (hBs : IqsFracBound B h) (hXs : IqsFracBound X h) (hfit : Fits w (F + S.time p m n d r h)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time p m n d r h) ∧
      RatFamAt w y.mem (y.regs (g rgRes)) (iqsRegularize MaxMinorFinder.bareiss B d r X).1
        (y.regs (g rgFrontier)) ∧
      OptWindowAt y.mem (y.regs (g rgWin)) (iqsRegularize MaxMinorFinder.bareiss B d r X).2
        (y.regs (g rgFrontier)) ∧
      F ≤ y.regs (g rgFrontier) ∧ y.regs (g rgFrontier) ≤ F + S.time p m n d r h ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g rgBeta) = radix w ∧ y.regs (g rgHalf) = w / 2 ∧
      y.regs (g rgPb) = PB ∧ y.regs (g rgD) = d ∧ y.regs (g rgR) = r ∧ y.regs (g rgPx) = PX ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hbeta hhalf hf hpb hdr hrr hpx hB hX hBs hXs hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

/-! ### The rank increment -/

/-- `IncRank` input: the family `B` (`RatFamAt`), spanning `ℬ`; the family of the increment is `blowup B d`. -/
abbrev irPb : Fin 384 := 368
/-- `IncRank` input: the blow-up size `d`. -/
abbrev irD : Fin 384 := 369
/-- `IncRank` input: the matrix `A₀ ∈ ℬ^{d}` (`FMatAt`, `(m d) × (n d)`). -/
abbrev irPa : Fin 384 := 370
/-- `IncRank` input: the blow-up size `d'` of the increment. -/
abbrev irDp : Fin 384 := 371
/-- `IncRank` input: the number `k` of scalars `S = {0, …, k − 1}`. -/
abbrev irK : Fin 384 := 372
/-- `IncRank`: the radix. -/
abbrev irBeta : Fin 384 := 373
/-- `IncRank`: `w / 2`. -/
abbrev irHalf : Fin 384 := 374
/-- `IncRank`: the frontier. -/
abbrev irFrontier : Fin 384 := 375
/-- `IncRank` output: the result `incrementRank …` (`IncResAt`). -/
abbrev irRes : Fin 384 := 376

/-- **The contract of the rank increment** ([IQS18] Thm. 5.1, first part; [IQS17] Algorithm 2, lines 1–25) on the word
RAM: a program of `384` registers that computes `incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' S` exactly,
`S = {0, …, k − 1}` (`natScalars N` is `k = N + 2`; the certificate branch does not depend on `d'` and `S`), within
`time p m n d d' k β` instructions (also the cell bound), when every number of its trace has bit size at most `β`
(`IncRankTraceLE`). -/
structure IncRankSpec where
  /-- The program. -/
  program : Code .standard 384
  /-- The instruction bound, in `p, m, n, d, d', k, β`. -/
  time : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {p m n d d' k β p₁ m₁ n₁ d₁ d₁' k₁ β₁ : ℕ}, p ≤ p₁ → m ≤ m₁ → n ≤ n₁ → d ≤ d₁ → d' ≤ d₁' →
    k ≤ k₁ → β ≤ β₁ → time p m n d d' k β ≤ time p₁ m₁ n₁ d₁ d₁' k₁ β₁
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of `p`. -/
  eP : ℕ
  /-- The exponent of `m + n`. -/
  eMN : ℕ
  /-- The exponent of `d`. -/
  eD : ℕ
  /-- The exponent of `d'`. -/
  eDp : ℕ
  /-- The exponent of `k`. -/
  eK : ℕ
  /-- The exponent of `β`. -/
  eB : ℕ
  /-- The closed form. -/
  time_le : ∀ p m n d d' k β : ℕ, time p m n d d' k β ≤
    C * (p + 1) ^ eP * (m + n + 1) ^ eMN * (d + 1) ^ eD * (d' + 1) ^ eDp * (k + 1) ^ eK * (β + 1) ^ eB
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 384) {p m n d d' k β F PB PA : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ},
    x.regs irBeta = radix w → x.regs irHalf = w / 2 → x.regs irFrontier = F →
    x.regs irPb = PB → x.regs irD = d → x.regs irPa = PA → x.regs irDp = d' → x.regs irK = k →
    RatFamAt w x.mem PB B F → FMatAt w x.mem PA A₀ F → IncRankTraceLE B A₀ d' k β →
    Fits w (F + time p m n d d' k β) →
    ∃ y, ExecWithin w program x y (time p m n d d' k β) ∧
      IncResAt w y.mem (y.regs irRes)
        (incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' ((List.range k).map (Nat.cast : ℕ → ℚ)))
        (y.regs irFrontier) ∧
      F ≤ y.regs irFrontier ∧ y.regs irFrontier ≤ F + time p m n d d' k β ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs irBeta = radix w ∧ y.regs irHalf = w / 2 ∧
      y.regs irPb = PB ∧ y.regs irD = d ∧ y.regs irPa = PA ∧ y.regs irDp = d' ∧ y.regs irK = k

/-- `IncRankSpec.exec` on renamed registers. -/
theorem IncRankSpec.exec_rename (S : IncRankSpec) {r' w : ℕ} (g : Fin 384 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {p m n d d' k β F PB PA : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (hbeta : x.regs (g irBeta) = radix w) (hhalf : x.regs (g irHalf) = w / 2) (hf : x.regs (g irFrontier) = F)
    (hpb : x.regs (g irPb) = PB) (hdr : x.regs (g irD) = d) (hpa : x.regs (g irPa) = PA)
    (hdp : x.regs (g irDp) = d') (hk : x.regs (g irK) = k) (hB : RatFamAt w x.mem PB B F)
    (hA : FMatAt w x.mem PA A₀ F) (htr : IncRankTraceLE B A₀ d' k β)
    (hfit : Fits w (F + S.time p m n d d' k β)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time p m n d d' k β) ∧
      IncResAt w y.mem (y.regs (g irRes))
        (incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' ((List.range k).map (Nat.cast : ℕ → ℚ)))
        (y.regs (g irFrontier)) ∧
      F ≤ y.regs (g irFrontier) ∧ y.regs (g irFrontier) ≤ F + S.time p m n d d' k β ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g irBeta) = radix w ∧ y.regs (g irHalf) = w / 2 ∧
      y.regs (g irPb) = PB ∧ y.regs (g irD) = d ∧ y.regs (g irPa) = PA ∧ y.regs (g irDp) = d' ∧
      y.regs (g irK) = k ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hbeta hhalf hf hpb hdr hpa hdp hk hB hA htr hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end ShortestVectorLIP.WordRAM.IqsW
