import SingleExponentialLIP.WordRAM.Groups.AltFactors
import SingleExponentialLIP.WordRAM.Groups.AltFactors2

/-!
# The bijections `β_{h,i}` and the action on `Ω_A` on the word RAM (Lemma 10, second paragraph)

The proof of Lemma 10 lets `h ∈ G` act on `Ω_A = ⊔_{i ∈ I_A} Ω_i` by `(i, ω) ↦ (hi, β_{h,i}(ω))`,
where `β_{h,i} : Ω_i → Ω_{hi}` is the unique bijection with
`β_{h,i} αᵢ(x) = α_{hi}(h x h⁻¹) β_{h,i}`
("Try all images of one point and propagate these equations under generators, using
transitivity"). The Level-F functions are in `Algorithm/AltFactors.lean`: `conjImgs` (the images
`α_{hi}(h x h⁻¹)` of the generators `x` of `S̃ᵢ`, by constructive membership in `S̃_{hi}` and
evaluation of the returned straight-line program over the images of [LST26, Thm. 2.11]), `betaF`
(`betaSearch` on the images of [LST26] for `S̃ᵢ` and on `conjImgs`) and `altActionF` (the action as
a permutation of `Fin altTotal`, through `altFun`). This file completes their word-RAM (Level W)
refinement, begun in `WordRAM/Groups/AltFactors.lean` (factor indices, `I_A`, degrees and offsets)
and `WordRAM/Groups/AltFactors2.lean` (`BetaSearchW`): the programs compute exactly the Level-F
values, calling the membership code `CM` and the [LST26] code `CQ` on the same arguments as the
Level-F functions call the oracles. It proves no new mathematics; correctness of the outputs is
`betaF_eq_some`, `altActionF_apply` and `altActionF_mul` (Level F).

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the initial
frontier is written, new data lie in `[f, frontier)`, and every cell read is written first. The
hazard of `docs/BIGNUM_BRIEF.md` (cited outputs may share any cell below the frontier of the call,
including reserved cells not yet written) is avoided as follows.

* `cjCode` reserves its output list before the loop. In each iteration the program returned by
  the membership code is consumed by `SLPEvalPerm` before anything else is written, and the value
  of `SLPEvalPerm` (whose address is not specified: it may be an image of [LST26]) is copied at
  once into a fresh block (`PermMul` by the identity) before its pointer is written; earlier blocks
  lie above the reserved list and below the frontier of every later call.
* `btCode` writes the generator lists `Tsᵢ ++ gR` and `Tsⱼ ++ gR` (the arguments) before the two
  calls of [LST26] and allocates everything else afterwards (the conjugate images, the β-search,
  the table of values), so both outputs stay valid; the values of `β` are copied from the
  output of `BetaSearchW` into a fresh table.
* `acCode` reserves the function table before the loop over the factors; the outputs of the calls
  of an iteration are used only before the iteration writes into the table (`btCode` leaves the
  values of `β` in a fresh table above it), and the tables of factor indices, degrees and offsets
  are fully written before any call of the loop.

## Level F (glue)

* `altF3_cjVals M Y imgs C`, `altF3_cjV`: the values written by the conjugate-image loop, and
  `altF3_cjVals_eq`: `altF3_cjVals M Y (O.run Y gR).2 (conjList h X) = conjImgs M O X Y gR h`.
* `altF3_betaVal_of_some`, `altF3_betaVal_of_none` (`betaVal` from `betaF`),
  `altF3_altDeg_eq_of_ne` (a nonzero block size is the degree of [LST26]), `altF3_sum_take_mono`.

## Programs (namespace `AltFactors3W`)

* `cjCode` (the shared register file `Fin (96 + bk CM CQ)` of `AltFactorsW`; inputs `cX 35` (the
  list `X`), `cY 36` (the list `Y`), `cQ 37` (the output of [LST26] for `(Y, gR)`,
  `DegPermListAt`), `ph 2` (`h`), `pHi 10` (`h⁻¹`), `beta 4`, `half 5`, frontier `19`; result
  `res 20`): `conjList h X` (`ConjListW`), the identity of the degree `t'` read from the degree
  cell (`PermOne`), then per entry one membership call on `(Y, h x h⁻¹)`, for a member the value
  of the returned program over the images (`SLPEvalPerm`), and a fresh copy (`PermMul` by the
  identity; for a non-member a fresh identity).
  `cjTime CM N lx ly t = ConjListW.time N lx + PermOne.time t + lx (cjIterTime CM N ly t + 2) + 30`
  with `cjIterTime CM N ly t = M + SLPEvalPerm.time t M + PermMul.time t + 40`,
  `M = (CM.c (N + ly + 1))^CM.c`; `cjAlloc CM N lx ly t = ConjListW.alloc N lx + (t + 1) +
  (1 + lx) + lx (M + SLPEvalPerm.alloc t M + t + 1)`.
* `btCode` (the same file; inputs `pT 0`, `pR 1`, `ph 2`, `pHi 10`, the indices `ii 12` and
  `jj 16`, `beta`, `half`, frontier; outputs `bFlag 46` and the table of `β` at `res`): the lists
  `Tsᵢ ++ gR`, `Tsⱼ ++ gR` (`PermListAppendW`), [LST26] on both, `cjCode`, `BetaSearchW` (in the
  shared bank) and the copy. With `Q = (CQ.c (N + 2 L + 1))^CQ.c` (it bounds the degrees and the
  numbers of images of [LST26], `run_size`):
  `btTime CM CQ N L = 2 (7 L + 18) + 2 Q + cjTime CM N L L Q + BetaSearchW.time Q Q Q + 10 Q + 80`,
  `btAlloc CM CQ N L = 2 (1 + L) + 2 Q + cjAlloc CM N L L Q + BetaSearchW.alloc Q Q Q + Q`.
* `acCode` (the file `Fin (32 + (96 + bk CM CQ))`: own registers `0–31`, the shared file embedded
  at `32 + j` (`ebank`); inputs the embedded `pT, pR, ph, nn, beta, half` (`uT 32` … `uHalf 37`),
  frontier `uFr 51`; result `zRes 21`): `h⁻¹` (`PermInv`), `AltFactorsW.factorPerm` (factor
  indices), `AltFactorsW.altIdx` (degrees and offsets), the function table (`altTotal ≤ k Q` cells,
  `altSum_le`), per factor with a nonempty block one `btCode` and the entries
  `off(i) + ω ↦ off(hi) + β(ω)` or `off(i) + ω` (`acInner`, as in `altF_altFun_val`), then
  `PermOfFunW`. With `k = |Ts|`:
  `acTime CM CQ N k L = PermInv.time N + factorPermTime CM N k L + altIdxTime CM CQ N k L +
  k (facTime CM CQ N L + 12) + PermOfFunW.time (k Q) + 30`, `facTime = btTime + 14 Q + 30`;
  `acAlloc CM CQ N k L = PermInv.alloc N + factorPermAlloc CM N k L + altIdxAlloc CM CQ N k L +
  k Q + btAlloc CM CQ N L + PermOfFunW.alloc (k Q)`.

All bounds are explicit polynomials in `N`, `k`, `L` and the contract bounds
`citedPolyBound CM.c (N + L)` and `citedPolyBound CQ.c (N + 2 L)`, through the cost functions of
the library (`ConjListW`, `SLPEvalPerm`, `BetaSearchW`, `PermOfFunW`, and `factorPermTime`,
`altIdxTime` of `WordRAM/Groups/AltFactors.lean`, which also involve the bounds of `IsAltTestW`).
Monotonicity: `cjTime_mono`, `cjAlloc_mono`, `bsTime_mono`, `bsAlloc_mono`.

## Main results

* `cj_exec`: `cjCode` writes `conjImgs OM OQ X Y gR h` (`PermListAt`); `cj_exec_rename`.
* `bt_exec` (any second index `j`) and `betaF_exec` (`j = factorIndex OM Ts gR h i`): `bFlag = 1`
  iff `betaF OM OQ Ts gR h i = some g`, and then `g ω` is at `res + ω`; `bt_exec_rename`.
* `ac_exec`: `acCode` writes `altActionF OM OQ Ts gR h` (`PermAt`); `ac_exec_rename`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Level F (glue for the remaining steps) -/

section AltF3

open Algorithm Algorithm.AltFactors

/-- The values written by the conjugate-image loop: for each `z` of a list `C`, the value over
`imgs` of the program for `z` returned by constructive membership in `⟨Y⟩`, and the identity if
`z ∉ ⟨Y⟩`. -/
def altF3_cjVals (M : MembershipOracle) {N t : ℕ} (Y : List (Equiv.Perm (Fin N)))
    (imgs : List (Equiv.Perm (Fin t))) (C : List (Equiv.Perm (Fin N))) :
    List (Equiv.Perm (Fin t)) :=
  C.map fun z => ((M.run Y z).map (SLP.eval imgs)).getD 1

/-- The value of entry `k` of `altF3_cjVals` (the identity past the end). -/
def altF3_cjV (M : MembershipOracle) {N t : ℕ} (Y : List (Equiv.Perm (Fin N)))
    (imgs : List (Equiv.Perm (Fin t))) (C : List (Equiv.Perm (Fin N))) (k : ℕ) :
    Equiv.Perm (Fin t) :=
  ((M.run Y (C.getD k 1)).map (SLP.eval imgs)).getD 1

/-- `altF3_cjVals` has one entry per entry of `C`. -/
theorem altF3_cjVals_length (M : MembershipOracle) {N t : ℕ} (Y : List (Equiv.Perm (Fin N)))
    (imgs : List (Equiv.Perm (Fin t))) (C : List (Equiv.Perm (Fin N))) :
    (altF3_cjVals M Y imgs C).length = C.length := by
  simp [altF3_cjVals]

/-- The entries of `altF3_cjVals` are the values `altF3_cjV`. -/
theorem altF3_cjVals_getElem (M : MembershipOracle) {N t : ℕ} (Y : List (Equiv.Perm (Fin N)))
    (imgs : List (Equiv.Perm (Fin t))) (C : List (Equiv.Perm (Fin N))) {k : ℕ}
    (hk : k < (altF3_cjVals M Y imgs C).length) :
    (altF3_cjVals M Y imgs C)[k] = altF3_cjV M Y imgs C k := by
  have hk' : k < C.length := by rwa [altF3_cjVals_length] at hk
  simp only [altF3_cjVals, List.getElem_map, altF3_cjV, List.getD_eq_getElem _ _ hk']

/-- **`conjImgs` by the conjugated list**: the images `α_Y(h x h⁻¹)` are the values over the
images `(O.run Y gR).2` of the membership programs of the entries of `conjList h X`. -/
theorem altF3_cjVals_eq (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (X Y gR : List (Equiv.Perm (Fin N))) (h : Equiv.Perm (Fin N)) :
    altF3_cjVals M Y (O.run Y gR).2 (conjList h X) = conjImgs M O X Y gR h := by
  simp only [altF3_cjVals, conjList, conjImgs, List.map_map]
  rfl

/-- `betaVal` when the search succeeds. -/
theorem altF3_betaVal_of_some (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N)))
    (h : Equiv.Perm (Fin N)) (i : Fin Ts.length)
    {g : Fin (repDeg O (factorGens Ts gR i) gR) →
      Fin (repDeg O (factorGens Ts gR (factorIndex M Ts gR h i)) gR)}
    (hg : betaF M O Ts gR h i = some g) {ω : ℕ} (hω : ω < repDeg O (factorGens Ts gR i) gR) :
    betaVal M O Ts gR h i ω = g ⟨ω, hω⟩ := by
  unfold betaVal
  rw [hg]
  simp [hω]

/-- `betaVal` when the search fails. -/
theorem altF3_betaVal_of_none (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N)))
    (h : Equiv.Perm (Fin N)) (i : Fin Ts.length) (hn : betaF M O Ts gR h i = none) (ω : ℕ) :
    betaVal M O Ts gR h i ω = ω := by
  unfold betaVal
  rw [hn]

/-- A nonzero block size is the degree from [LST26]. -/
theorem altF3_altDeg_eq_of_ne (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) (i : Fin Ts.length)
    (hne : altDeg M O Ts gR i ≠ 0) : altDeg M O Ts gR i = repDeg O (factorGens Ts gR i) gR := by
  unfold altDeg at hne ⊢
  split_ifs with hA
  · rfl
  · rw [ite_eq_right hA] at hne
    exact absurd rfl hne

/-- Prefix sums of a list of naturals are monotone in the length. -/
theorem altF3_sum_take_mono {k : ℕ} (d : Fin k → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((List.ofFn d).take a).sum ≤ ((List.ofFn d).take b).sum := by
  have h := List.take_append_drop a ((List.ofFn d).take b)
  rw [List.take_take, min_eq_left hab] at h
  rw [← h, List.sum_append]
  omega

end AltF3

/-! ### The conjugate images, the bijections `β_{h,i}` and the action on `Ω_A` -/

namespace AltFactors3W

open Algorithm Algorithm.AltFactors AltFactorsW

variable {OM : MembershipOracle} {OQ : SimpleQuotientRepOracle}

/-! #### Registers and sub-routines -/

/-- Input of `cjCode`: the address of the list `X` (`PermListAt`; preserved). -/
abbrev cX {K : ℕ} : Fin (96 + K) := ⟨35, by omega⟩
/-- Input of `cjCode`: the address of the list `Y` (`PermListAt`; preserved). -/
abbrev cY {K : ℕ} : Fin (96 + K) := ⟨36, by omega⟩
/-- Input of `cjCode`: the address of the output of [LST26] for `(Y, gR)` (`DegPermListAt`;
preserved). -/
abbrev cQ {K : ℕ} : Fin (96 + K) := ⟨37, by omega⟩
/-- The degree `t'` of the images. -/
abbrev cDeg {K : ℕ} : Fin (96 + K) := ⟨38, by omega⟩
/-- The address of the images. -/
abbrev cImg {K : ℕ} : Fin (96 + K) := ⟨39, by omega⟩
/-- The address of `conjList h X`. -/
abbrev cC {K : ℕ} : Fin (96 + K) := ⟨40, by omega⟩
/-- The address of the identity of degree `t'`. -/
abbrev cId {K : ℕ} : Fin (96 + K) := ⟨41, by omega⟩
/-- Loop index of `cjCode`. -/
abbrev cR {K : ℕ} : Fin (96 + K) := ⟨42, by omega⟩
/-- The length of `X`. -/
abbrev cLen {K : ℕ} : Fin (96 + K) := ⟨43, by omega⟩
/-- The address of the value to copy. -/
abbrev cSrc {K : ℕ} : Fin (96 + K) := ⟨44, by omega⟩
/-- The address of the first output of [LST26] in `btCode`. -/
abbrev bQ1 {K : ℕ} : Fin (96 + K) := ⟨45, by omega⟩
/-- Output of `btCode`: `1` iff the search succeeds. -/
abbrev bFlag {K : ℕ} : Fin (96 + K) := ⟨46, by omega⟩
/-- Loop index of the copy in `btCode`. -/
abbrev bOm {K : ℕ} : Fin (96 + K) := ⟨47, by omega⟩

/-- The fixed bank for `SLPEvalPerm`. -/
abbrev bank34 {K : ℕ} : Fin 34 → Fin (96 + K) := fbank (by norm_num)

/-- `PermOne` in the fixed bank. -/
def oneCode {K : ℕ} : Code .standard (96 + K) := PermOne.program.rename bank12
/-- `PermMul` in the fixed bank. -/
def mulCode {K : ℕ} : Code .standard (96 + K) := PermMul.program.rename bank12
/-- `SLPEvalPerm` in the fixed bank. -/
def evalCode {K : ℕ} : Code .standard (96 + K) := SLPEvalPerm.program.rename bank34

/-- Bank register `PermOne.n`. -/
abbrev oN {K : ℕ} : Fin (96 + K) := bank12 PermOne.n
/-- Bank register `PermOne.frontier` (and `PermMul.frontier`). -/
abbrev oFr {K : ℕ} : Fin (96 + K) := bank12 PermOne.frontier
/-- Bank register `PermOne.res` (and `PermMul.res`). -/
abbrev oRes {K : ℕ} : Fin (96 + K) := bank12 PermOne.res
/-- Bank register `PermMul.pa`. -/
abbrev mPa {K : ℕ} : Fin (96 + K) := bank12 PermMul.pa
/-- Bank register `PermMul.pb`. -/
abbrev mPb {K : ℕ} : Fin (96 + K) := bank12 PermMul.pb
/-- Bank register `SLPEvalPerm.pg`. -/
abbrev ePg {K : ℕ} : Fin (96 + K) := bank34 SLPEvalPerm.pg
/-- Bank register `SLPEvalPerm.pp`. -/
abbrev ePp {K : ℕ} : Fin (96 + K) := bank34 SLPEvalPerm.pp
/-- Bank register `SLPEvalPerm.nn`. -/
abbrev eNn {K : ℕ} : Fin (96 + K) := bank34 SLPEvalPerm.nn
/-- Bank register `SLPEvalPerm.frontier`. -/
abbrev eFr {K : ℕ} : Fin (96 + K) := bank34 SLPEvalPerm.frontier
/-- Bank register `SLPEvalPerm.res`. -/
abbrev eRes {K : ℕ} : Fin (96 + K) := bank34 SLPEvalPerm.res

/-! #### The conjugate images (`conjImgs`) -/

/-- The source of the next image: for a member (flag in `tmp`, program at `tmp2`) the value of the
program over the images (`SLPEvalPerm`, frontier from `cSrc`), and otherwise the identity. -/
def cjPick (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  if tmp = one then [ ePg ← cImg; ePp ← tmp2; eNn ← cDeg; eFr ← cSrc; ⟪evalCode⟫; cSrc ← eRes;
    frontier ← eFr ] else [ frontier ← cSrc; cSrc ← cId ] ]

/-- **One image**: the membership program of `h X[r] h⁻¹` in `⟨Y⟩`, its value over the images
(`cjPick`), copied at once into a fresh block (`PermMul` by the identity) whose address is
written into the output list. -/
def cjBody (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  tmp ← cC + one; tmp ← tmp + cR; tmp ← *tmp;
  cS ← cY; cG ← tmp; cBeta ← beta; cHalf ← half; cFr ← frontier; ⟪cmCode CM CQ⟫;
  tmp ← cFlag; tmp2 ← cRes; cSrc ← cFr; ⟪cjPick CM CQ⟫;
  mPa ← cSrc; mPb ← cId; oFr ← frontier; ⟪mulCode⟫;
  tmp ← res + one; tmp ← tmp + cR; tmp2 ← oRes; *tmp ← tmp2; frontier ← oFr; cR ← cR + one ]

/-- All images. -/
def cjLoop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := .loop (.lt cR cLen) (cjBody CM CQ)

/-- **The conjugate images** (refines `conjImgs`): `conjList h X` (`ConjListW`), the degree and
the images of the output of [LST26] at `cQ`, the identity of that degree (`PermOne`), the output
list reserved at the frontier, then one image per entry (`cjLoop`). -/
def cjCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  one ← #1;
  qH ← ph; qHi ← pHi; qX ← cX; qF ← frontier; ⟪conjCode⟫; cC ← qR; frontier ← qF;
  cDeg ← *cQ; tmp ← cQ + one; cImg ← *tmp;
  oN ← cDeg; oFr ← frontier; ⟪oneCode⟫; cId ← oRes; frontier ← oFr;
  res ← frontier; cLen ← *cX; *res ← cLen; tmp ← res + one; tmp ← tmp + cLen; frontier ← tmp;
  cR ← #0; ⟪cjLoop CM CQ⟫ ]

/-- The instruction bound of one image, for `|Y| = ly` generators of degree `N` and images of
degree `t`: one membership call, one evaluation of a program of at most `(CM.c (N + ly + 1))^CM.c`
instructions, one copy. -/
def cjIterTime (CM : MembershipCode OM) (N ly t : ℕ) : ℕ :=
  citedPolyBound CM.c (N + ly) + SLPEvalPerm.time t (citedPolyBound CM.c (N + ly)) +
    PermMul.time t + 40

/-- The cells used by one image. -/
def cjIterAlloc (CM : MembershipCode OM) (N ly t : ℕ) : ℕ :=
  citedPolyBound CM.c (N + ly) + SLPEvalPerm.alloc t (citedPolyBound CM.c (N + ly)) + (t + 1)

/-- **The instruction bound of `cjCode`** for `|X| = lx`, `|Y| = ly`, degree `N` and images of
degree `t`. -/
def cjTime (CM : MembershipCode OM) (N lx ly t : ℕ) : ℕ :=
  ConjListW.time N lx + PermOne.time t + lx * (cjIterTime CM N ly t + 2) + 30

/-- **The cells used by `cjCode`**. -/
def cjAlloc (CM : MembershipCode OM) (N lx ly t : ℕ) : ℕ :=
  ConjListW.alloc N lx + (t + 1) + (1 + lx) + lx * cjIterAlloc CM N ly t

/-- The instruction bound of `cjPick` for programs of at most `Lp` instructions over images of
degree `t`. -/
def pickTime (t Lp : ℕ) : ℕ := SLPEvalPerm.time t Lp + 10

/-- **The source of an image** (`cjPick`): from the flag and program left by a membership call,
the address in `cSrc` of `((M.run Y z).map (SLP.eval imgs)).getD 1`, below the new frontier. -/
theorem pick_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (96 + bk CM CQ)) {N t F Lp : ℕ} {Y : List (Equiv.Perm (Fin N))}
    {z : Equiv.Perm (Fin N)} {imgs : List (Equiv.Perm (Fin t))}
    (hF : y.regs cSrc = F) (hdeg : y.regs cDeg = t) (hone : y.regs one = 1)
    (hI : PermListAt w y.mem (y.regs cImg) imgs F)
    (hId : PermAt w y.mem (y.regs cId) (1 : Equiv.Perm (Fin t)) F)
    (hout : match OM.run Y z with
      | none => y.regs tmp = 0
      | some P => y.regs tmp = 1 ∧ SLPAt y.mem (y.regs tmp2) P F)
    (hP : ∀ P, OM.run Y z = some P → P.length ≤ Lp)
    (hfit : Fits w (F + SLPEvalPerm.alloc t Lp)) :
    ∃ y', ExecWithin w (cjPick CM CQ) y y' (pickTime t Lp) ∧
      PermAt w y'.mem (y'.regs cSrc) (((OM.run Y z).map (SLP.eval imgs)).getD 1)
        (y'.regs frontier) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + SLPEvalPerm.alloc t Lp ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ cSrc → q ≠ frontier → y'.regs q = y.regs q := by
  cases hrun : OM.run Y z with
  | none =>
    simp only [hrun] at hout
    unfold cjPick
    wram_exec [hout, hone, hF]
    refine ⟨by unfold pickTime; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun a _ => by wram_simp, fun q _ h1 h2 => by wram_simp⟩
    wram_simp
    simp only [Option.map_none, Option.getD_none]
    exact hId
  | some P =>
    simp only [hrun] at hout
    obtain ⟨hfl, hsl⟩ := hout
    have hPl := hP P hrun
    have hEA := BetaSearchW.evalAlloc_mono t hPl
    have hET := BetaSearchW.evalTime_mono t hPl
    have f2 : Fits w (F + SLPEvalPerm.alloc t P.length) := hfit.of_le (by omega)
    unfold cjPick
    wram_exec [hfl, hone, hF, hdeg]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (SLPEvalPerm.exec hw (y₁.comap bank34) (N := t) (S := imgs) (P := P) (f := F)
        (by show y₁.regs eFr = F; subst hy₁; wram_simp)
        (by show y₁.regs eNn = t; subst hy₁; wram_simp)
        (by show PermListAt w y₁.mem (y₁.regs ePg) imgs F; rw [em₁]; subst hy₁; wram_simp
            exact hI)
        (by show SLPAt y₁.mem (y₁.regs ePp) P F; rw [em₁]; subst hy₁; wram_simp; exact hsl)
        f2)
      renamed (fbank_injective _) with z₁ ⟨⟨hval₁, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hframe₁⟩
    obtain ⟨V, hV⟩ : ∃ v, z₁.regs eRes = v := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ v, z₁.regs eFr = v := ⟨_, rfl⟩
    have hval₁' : PermAt w z₁.mem V (SLP.eval imgs P) F₁ := by rw [← hV, ← hF₁]; exact hval₁
    have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
    have hhi₁' : F₁ ≤ F + SLPEvalPerm.alloc t P.length := by rw [← hF₁]; exact hhi₁
    have k₁ : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → z₁.regs q = y₁.regs q :=
      fun q hq => hframe₁ q fun j => fbank_ne _ j q (Or.inl hq)
    have m₁ : ∀ a < F, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
    clear hframe₁ hmem₁ hval₁ hlo₁ hhi₁
    wram_exec [hV, hF₁]
    refine ⟨by unfold pickTime; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => ?_, fun q hq h1 h2 => ?_⟩
    · wram_simp
      simp only [Option.map_some, Option.getD_some]
      exact hval₁'
    · wram_simp
      exact m₁ a ha
    · wram_simp
      rw [k₁ q hq]
      subst hy₁
      wram_simp

/-- The invariant of `cjLoop` after `r` images, from the state `y₀` at its start: the own
registers other than the scratch are unchanged; the frontier advanced by at most `r E` from the end
`R + 1 + n` of the output list; memory below the pointer cells is unchanged; the first `r` pointers
lead to blocks above the output list holding the values `V k`. -/
def CjInv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (w : ℕ)
    (y₀ : Data (96 + bk CM CQ)) {t : ℕ} (V : ℕ → Equiv.Perm (Fin t)) (R n E : ℕ) (r : ℕ)
    (y : Data (96 + bk CM CQ)) : Prop :=
  (∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ tmp → q ≠ tmp2 → q ≠ cSrc → q ≠ frontier →
      q ≠ cR → y.regs q = y₀.regs q) ∧
    R + 1 + n ≤ y.regs frontier ∧ y.regs frontier ≤ R + 1 + n + r * E ∧
    (∀ a < R + 1, y.mem a = y₀.mem a) ∧
    ∀ k < r, R + 1 + n ≤ y.mem (R + 1 + k) ∧
      PermAt w y.mem (y.mem (R + 1 + k)) (V k) (y.regs frontier)

/-- **One image**: the invariant `CjInv` advances by one entry. -/
theorem cj_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    {y₀ : Data (96 + bk CM CQ)} {N t R E : ℕ} {Y C : List (Equiv.Perm (Fin N))}
    {imgs : List (Equiv.Perm (Fin t))} (hE : E = cjIterAlloc CM N Y.length t)
    (hR : y₀.regs res = R) (hone : y₀.regs one = 1)
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hdeg : y₀.regs cDeg = t)
    (hC : PermListAt w y₀.mem (y₀.regs cC) C R) (hY : PermListAt w y₀.mem (y₀.regs cY) Y R)
    (hI : PermListAt w y₀.mem (y₀.regs cImg) imgs R)
    (hId : PermAt w y₀.mem (y₀.regs cId) (1 : Equiv.Perm (Fin t)) R)
    (hfit : Fits w (R + 1 + C.length + C.length * E)) (y : Data (96 + bk CM CQ))
    (hy : CjInv CM CQ w y₀ (altF3_cjV OM Y imgs C) R C.length E (y.regs cR) y)
    (hlt : y.regs cR < C.length) :
    ∃ z, ExecWithin w (cjBody CM CQ) y z (cjIterTime CM N Y.length t) ∧
      CjInv CM CQ w y₀ (altF3_cjV OM Y imgs C) R C.length E (y.regs cR + 1) z ∧
      z.regs cR = y.regs cR + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs cR = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ykeep, ylo, yhi, ymem, ytab⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at ylo yhi ytab
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := mroles CM CQ
  have hkE : (k + 1) * E ≤ C.length * E := Nat.mul_le_mul_right _ (by omega)
  have hk1 : (k + 1) * E = k * E + E := Nat.succ_mul _ _
  have hps : permListsSize [Y] = N + Y.length := PruneW.permListsSize_singleton Y
  have hMb : citedPolyBound CM.c (permListsSize [Y]) = citedPolyBound CM.c (N + Y.length) := by
    rw [hps]
  have hEe : E = citedPolyBound CM.c (N + Y.length) +
      SLPEvalPerm.alloc t (citedPolyBound CM.c (N + Y.length)) + (t + 1) := hE
  have yres : y.regs res = R :=
    (ykeep res (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hR
  have yone : y.regs one = 1 :=
    (ykeep one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hone
  have ybeta : y.regs beta = radix w :=
    (ykeep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 :=
    (ykeep half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf
  have yC : y.regs cC = y₀.regs cC :=
    ykeep cC (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have yY : y.regs cY = y₀.regs cY :=
    ykeep cY (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have ymemR : ∀ a < R, y.mem a = y₀.mem a := fun a ha => ymem a (by omega)
  have hCf := hC.1
  have hpk : y.mem (y₀.regs cC + 1 + k) = y₀.mem (y₀.regs cC + 1 + k) := ymem _ (by omega)
  have hCk : PermAt w y.mem (y₀.mem (y₀.regs cC + 1 + k)) C[k] F :=
    ((hC.2.2 k hlt).mono_mem ymemR).mono (by omega)
  have hYF : PermListAt w y.mem (y₀.regs cY) Y F := (hY.mono_mem ymemR).mono (by omega)
  have hIF : PermListAt w y.mem (y₀.regs cImg) imgs F := (hI.mono_mem ymemR).mono (by omega)
  have hIdF : PermAt w y.mem (y₀.regs cId) (1 : Equiv.Perm (Fin t)) F :=
    (hId.mono_mem ymemR).mono (by omega)
  have f1 : Fits w (y₀.regs cC + 1) := hfit.of_le (by omega)
  have f2 : Fits w (y₀.regs cC + 1 + k) := hfit.of_le (by omega)
  have fM : Fits w (F + citedPolyBound CM.c (permListsSize [Y])) :=
    hfit.of_le (by rw [hMb]; omega)
  unfold cjBody
  wram_exec [yC, yone, hk, hpk, yY, ybeta, yhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (CM.exec (y₁.comap obankM) (N := N) (f := F) (S := Y) (g := C[k]) hw
      (by show y₁.regs cBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs cHalf = w / 2; subst hy₁; wram_simp)
      (by show y₁.regs cFr = F; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs cS) Y F; rw [em₁]; subst hy₁; wram_simp; exact hYF)
      (by show PermAt w y₁.mem (y₁.regs cG) C[k] F; rw [em₁]; subst hy₁; wram_simp; exact hCk)
      fM)
    renamed (obank_injective _) with z₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -⟩, hframe₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, z₁.regs cFr = v := ⟨_, rfl⟩
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + citedPolyBound CM.c (permListsSize [Y]) := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin (96 + bk CM CQ), q.val < 96 → z₁.regs q = y₁.regs q :=
    fun q hq => hframe₁ q fun j => obank_ne _ j q hq
  have m₁ : ∀ a < F, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁keep : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ tmp → z₁.regs q = y.regs q := by
    intro q hq h1
    rw [k₁ q (by omega)]
    subst hy₁
    wram_simp
  have hP₁ : ∀ P, OM.run Y C[k] = some P → P.length ≤ citedPolyBound CM.c (N + Y.length) :=
    fun P hP => by rw [← hMb]; exact CM.run_size Y C[k] P hP
  clear hframe₁ hmem₁ hlo₁ hhi₁
  wram_exec [hF₁]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  have hout₂ : match OM.run Y C[k] with
      | none => y₂.regs tmp = 0
      | some P => y₂.regs tmp = 1 ∧ SLPAt y₂.mem (y₂.regs tmp2) P F₁ := by
    have e1 : y₂.regs tmp = z₁.regs cFlag := by subst hy₂; wram_simp
    have e2 : y₂.regs tmp2 = z₁.regs cRes := by subst hy₂; wram_simp
    rw [e1, e2, em₂, ← hF₁]
    exact hout₁
  have y₂keep : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ tmp → q ≠ tmp2 → q ≠ cSrc →
      y₂.regs q = y.regs q := by
    intro q hq h1 h2 h3
    subst hy₂
    wram_simp
    exact z₁keep q hq h1
  have y₂I : PermListAt w y₂.mem (y₂.regs cImg) imgs F₁ := by
    rw [em₂, y₂keep cImg (by simp) (by simp) (by simp) (by simp),
      ykeep cImg (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact (hIF.mono_mem m₁).mono hlo₁'
  have y₂Id : PermAt w y₂.mem (y₂.regs cId) (1 : Equiv.Perm (Fin t)) F₁ := by
    rw [em₂, y₂keep cId (by simp) (by simp) (by simp) (by simp),
      ykeep cId (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact (hIdF.mono_mem m₁).mono hlo₁'
  have y₂deg : y₂.regs cDeg = t := by
    rw [y₂keep cDeg (by simp) (by simp) (by simp) (by simp),
      ykeep cDeg (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hdeg
  have y₂one : y₂.regs one = 1 := by
    rw [y₂keep one (by simp) (by simp) (by simp) (by simp)]
    exact yone
  have y₂src : y₂.regs cSrc = F₁ := by subst hy₂; wram_simp [hF₁]
  have fP : Fits w (F₁ + SLPEvalPerm.alloc t (citedPolyBound CM.c (N + Y.length))) :=
    hfit.of_le (by rw [hMb] at hhi₁'; omega)
  wram_call (pick_exec CM CQ hw y₂ (N := N) (t := t) (F := F₁)
      (Lp := citedPolyBound CM.c (N + Y.length)) (Y := Y) (z := C[k]) (imgs := imgs)
      y₂src y₂deg y₂one y₂I y₂Id hout₂ hP₁ fP) with z₂ ⟨hval₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, z₂.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ v, z₂.regs cSrc = v := ⟨_, rfl⟩
  have hVk : altF3_cjV OM Y imgs C k = ((OM.run Y C[k]).map (SLP.eval imgs)).getD 1 := by
    simp only [altF3_cjV, List.getD_eq_getElem _ _ hlt]
  have hval₂' : PermAt w z₂.mem S₂ (altF3_cjV OM Y imgs C k) F₂ := by
    rw [← hS₂, ← hF₂, hVk]; exact hval₂
  rw [hF₂] at hlo₂ hhi₂
  have z₂keep : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ tmp → q ≠ tmp2 → q ≠ cSrc →
      q ≠ frontier → z₂.regs q = y.regs q := by
    intro q hq h1 h2 h3 h4
    rw [hkeep₂ q hq h3 h4]
    exact y₂keep q hq h1 h2 h3
  have z₂Id : z₂.regs cId = y₀.regs cId := by
    rw [z₂keep cId (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact ykeep cId (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have m₂ : ∀ a < F, z₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, m₁ a ha]
  have hIdF₂ : PermAt w z₂.mem (y₀.regs cId) (1 : Equiv.Perm (Fin t)) F₂ :=
    (hIdF.mono_mem m₂).mono (by omega)
  have fM₂ : Fits w (F₂ + PermMul.alloc t) := hfit.of_le (by unfold PermMul.alloc; omega)
  clear hkeep₂ hmem₂ hval₂
  wram_exec [hS₂, z₂Id, hF₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  wram_call (PermMul.exec (y₃.comap bank12) (σ := altF3_cjV OM Y imgs C k) (τ := 1) (f := F₂)
      (by show y₃.regs oFr = F₂; subst hy₃; wram_simp)
      (by show PermAt w y₃.mem (y₃.regs mPa) (altF3_cjV OM Y imgs C k) F₂; rw [em₃]; subst hy₃
          wram_simp; exact hval₂')
      (by show PermAt w y₃.mem (y₃.regs mPb) 1 F₂; rw [em₃]; subst hy₃; wram_simp; exact hIdF₂)
      fM₂)
    renamed (fbank_injective _) with z₃ ⟨⟨hres₃, hP₃, hfr₃, hmem₃, -, -⟩, hframe₃⟩
  have hres₃' : z₃.regs oRes = F₂ := hres₃
  have hP₃r : PermAt w z₃.mem F₂ (altF3_cjV OM Y imgs C k * 1) (z₃.regs oFr) := hP₃
  have hfr₃' : z₃.regs oFr ≤ F₂ + PermMul.alloc t := hfr₃
  have hfr₃e : z₃.regs oFr = F₂ + t + 1 := by
    have := hP₃r.1; unfold PermMul.alloc at hfr₃'; omega
  have hP₃' : PermAt w z₃.mem F₂ (altF3_cjV OM Y imgs C k) (F₂ + t + 1) := by
    rw [← hfr₃e, ← mul_one (altF3_cjV OM Y imgs C k)]; exact hP₃r
  have k₃ : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → z₃.regs q = y₃.regs q :=
    fun q hq => hframe₃ q fun j => fbank_ne _ j q (Or.inl hq)
  have keep₃ : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ tmp → q ≠ tmp2 → q ≠ cSrc →
      q ≠ frontier → z₃.regs q = y.regs q := by
    intro q hq h1 h2 h3 h4
    rw [k₃ q hq]
    subst hy₃
    wram_simp
    exact z₂keep q hq h1 h2 h3 h4
  have z₃res : z₃.regs res = R :=
    (keep₃ res (by simp) (by simp) (by simp) (by simp) (by simp)).trans yres
  have z₃one : z₃.regs one = 1 :=
    (keep₃ one (by simp) (by simp) (by simp) (by simp) (by simp)).trans yone
  have z₃cR : z₃.regs cR = k :=
    (keep₃ cR (by simp) (by simp) (by simp) (by simp) (by simp)).trans hk
  have m₃ : ∀ a < F, z₃.mem a = y.mem a := fun a ha => by
    rw [hmem₃ a (by omega), em₃, m₂ a ha]
  have f4 : Fits w (R + 1) := hfit.of_le (by omega)
  have f5 : Fits w (R + 1 + k) := hfit.of_le (by omega)
  have f6 : Fits w (k + 1) := hfit.of_le (by omega)
  clear hframe₃ hmem₃ hP₃ hfr₃ hres₃ hP₃r k₃
  wram_exec [z₃res, z₃one, z₃cR, hres₃', hfr₃e]
  refine ⟨by unfold cjIterTime pickTime at *; rw [hMb] at *; omega, ?_, by wram_simp⟩
  refine ⟨fun q hq h1 h2 h3 h4 h5 => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun k' hk' => ?_⟩
  · wram_simp
    rw [keep₃ q hq h1 h2 h3 h4]
    exact ykeep q hq h1 h2 h3 h4 h5
  · wram_simp
    rw [m₃ a (by omega)]
    exact ymem a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
    · obtain ⟨c0, c1⟩ := ytab k' hk'
      have hpos : y.mem (R + 1 + k') + 1 + t ≤ F := by have := c1.1; omega
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [m₃ _ (by omega)]
        exact c0
      · wram_simp
        rw [m₃ _ (by omega)]
        refine (c1.frame fun c hc₁ hc₂ => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), m₃ c (by omega)]
    · refine ⟨by wram_simp; omega, ?_⟩
      wram_simp
      exact hP₃'.frame fun c hc₁ hc₂ => by rw [Function.update_of_ne (by omega)]

/-- **The conjugate images, by the images of [LST26]** (the core of `cj_exec`): with the degree `t`
and the images `imgs` given by the cells of the record at `cQ`. -/
theorem cj_core (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (96 + bk CM CQ)) {N t f : ℕ} {X Y : List (Equiv.Perm (Fin N))}
    {imgs : List (Equiv.Perm (Fin t))} {h : Equiv.Perm (Fin N)} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hX : PermListAt w x.mem (x.regs cX) X f) (hY : PermListAt w x.mem (x.regs cY) Y f)
    (hQlt : x.regs cQ + 1 < f) (hdeg : x.mem (x.regs cQ) = t)
    (himg : PermListAt w x.mem (x.mem (x.regs cQ + 1)) imgs f)
    (hh : PermAt w x.mem (x.regs ph) h f) (hhi : PermAt w x.mem (x.regs pHi) h⁻¹ f)
    (hfit : Fits w (f + cjAlloc CM N X.length Y.length t)) :
    ∃ y, ExecWithin w (cjCode CM CQ) x y (cjTime CM N X.length Y.length t) ∧
      PermListAt w y.mem (y.regs res) (altF3_cjVals OM Y imgs (conjList h X)) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + cjAlloc CM N X.length Y.length t ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧
      ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ one → q ≠ tmp → q ≠ tmp2 → q ≠ frontier →
        q ≠ res → (q.val < 38 ∨ 45 ≤ q.val) → y.regs q = x.regs q := by
  have hXf := hX.1
  have hXlen := hX.2.1
  have hlenC : (conjList h X).length = X.length := by rw [conjList, List.length_map]
  have hal : cjAlloc CM N X.length Y.length t = ConjListW.alloc N X.length + (t + 1) +
      (1 + X.length) + X.length * cjIterAlloc CM N Y.length t := rfl
  have hCa : ConjListW.alloc N X.length = 1 + X.length + X.length * (2 * (N + 1)) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fC : Fits w (f + ConjListW.alloc N X.length) := hfit.of_le (by omega)
  unfold cjCode
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (ConjListW.exec (y₁.comap bank24) (N := N) (f := f) (X := X) (h := h)
      (by show y₁.regs qF = f; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs qH) h f; rw [em₁]; subst hy₁; wram_simp; exact hh)
      (by show PermAt w y₁.mem (y₁.regs qHi) h⁻¹ f; rw [em₁]; subst hy₁; wram_simp; exact hhi)
      (by show PermListAt w y₁.mem (y₁.regs qX) X f; rw [em₁]; subst hy₁; wram_simp; exact hX)
      fC)
    renamed (fbank_injective _) with z₁ ⟨⟨hres₁, hC₁, hfr₁, hmem₁, -, -, -⟩, hframe₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, f + ConjListW.alloc N X.length = v := ⟨_, rfl⟩
  have hres₁' : z₁.regs qR = f := hres₁
  have hfr₁' : z₁.regs qF = F₁ := by rw [← hF₁]; exact hfr₁
  have hC₁' : PermListAt w z₁.mem f (conjList h X) F₁ := by rw [← hfr₁']; exact hC₁
  have k₁ : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → z₁.regs q = y₁.regs q :=
    fun q hq => hframe₁ q fun j => fbank_ne _ j q (Or.inl hq)
  have m₁ : ∀ a < f, z₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁keep : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ one → z₁.regs q = x.regs q := by
    intro q hq h1'
    rw [k₁ q hq]
    subst hy₁
    wram_simp
  have z₁one : z₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hy₁; wram_simp
  have z₁cQ : z₁.regs cQ = x.regs cQ := z₁keep cQ (by simp) (by simp)
  have hdeg₁ : z₁.mem (x.regs cQ) = t := by rw [m₁ _ (by omega)]; exact hdeg
  have hq1 : z₁.mem (x.regs cQ + 1) = x.mem (x.regs cQ + 1) := m₁ _ (by omega)
  have fQ : Fits w (x.regs cQ + 1) := hfit.of_le (by omega)
  have fO : Fits w (F₁ + PermOne.alloc t) := hfit.of_le (by unfold PermOne.alloc; omega)
  clear hframe₁ hmem₁ hC₁ hfr₁ hres₁
  wram_exec [hres₁', hfr₁', z₁cQ, hdeg₁, hq1, z₁one]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (PermOne.exec (y₂.comap bank12) (N := t) (f := F₁)
      (by show y₂.regs oFr = F₁; subst hy₂; wram_simp)
      (by show y₂.regs oN = t; subst hy₂; wram_simp)
      fO)
    renamed (fbank_injective _) with z₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -⟩, hframe₂⟩
  have hres₂' : z₂.regs oRes = F₁ := hres₂
  have hP₂r : PermAt w z₂.mem F₁ (1 : Equiv.Perm (Fin t)) (z₂.regs oFr) := hP₂
  have hfr₂' : z₂.regs oFr ≤ F₁ + PermOne.alloc t := hfr₂
  have hfr₂e : z₂.regs oFr = F₁ + t + 1 := by
    have := hP₂r.1; unfold PermOne.alloc at hfr₂'; omega
  have hP₂' : PermAt w z₂.mem F₁ (1 : Equiv.Perm (Fin t)) (F₁ + t + 1) := by
    rw [← hfr₂e]; exact hP₂r
  have k₂ : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → z₂.regs q = y₂.regs q :=
    fun q hq => hframe₂ q fun j => fbank_ne _ j q (Or.inl hq)
  have m₂ : ∀ a < F₁, z₂.mem a = z₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have z₂keep : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ one → q ≠ tmp → q ≠ frontier →
      q ≠ cC → q ≠ cDeg → q ≠ cImg → z₂.regs q = x.regs q := by
    intro q hq h1' h2 h3 h4 h5 h6
    rw [k₂ q hq]
    subst hy₂
    wram_simp
    exact z₁keep q hq h1'
  have z₂cX : z₂.regs cX = x.regs cX :=
    z₂keep cX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have z₂one : z₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₂; wram_simp [z₁one]
  have z₂cC : z₂.regs cC = f := by rw [k₂ cC (by simp)]; subst hy₂; wram_simp
  have z₂cDeg : z₂.regs cDeg = t := by rw [k₂ cDeg (by simp)]; subst hy₂; wram_simp
  have z₂cImg : z₂.regs cImg = x.mem (x.regs cQ + 1) := by
    rw [k₂ cImg (by simp)]; subst hy₂; wram_simp
  have z₂cY : z₂.regs cY = x.regs cY :=
    z₂keep cY (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hlenX : z₂.mem (x.regs cX) = X.length := by
    rw [m₂ _ (by omega), m₁ _ (by omega)]; exact hXlen
  obtain ⟨R, hR⟩ : ∃ v, F₁ + t + 1 = v := ⟨_, rfl⟩
  rw [hR] at hfr₂e hP₂'
  have f3 : Fits w (R + 1) := hfit.of_le (by omega)
  have f4 : Fits w (R + 1 + X.length) := hfit.of_le (by omega)
  clear hframe₂ hmem₂ hP₂ hfr₂ hres₂ hP₂r k₂
  wram_exec [hres₂', hfr₂e, z₂cX, hlenX, z₂one]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃r : y₃.regs cR = 0 := by subst hy₃; wram_simp
  obtain ⟨E, hE⟩ : ∃ v, cjIterAlloc CM N Y.length t = v := ⟨_, rfl⟩
  have y₃res : y₃.regs res = R := by subst hy₃; wram_simp
  have y₃one : y₃.regs one = 1 := by subst hy₃; wram_simp [z₂one]
  have y₃beta : y₃.regs beta = radix w := by
    subst hy₃; wram_simp
    rw [z₂keep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hbeta
  have y₃half : y₃.regs half = w / 2 := by
    subst hy₃; wram_simp
    rw [z₂keep half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hhalf
  have y₃deg : y₃.regs cDeg = t := by subst hy₃; wram_simp [z₂cDeg]
  have y₃len : y₃.regs cLen = (conjList h X).length := by subst hy₃; wram_simp [hlenC]
  have y₃memR : ∀ a < R, y₃.mem a = z₂.mem a := fun a ha => by
    subst hy₃; wram_simp
  have y₃R : y₃.mem R = X.length := by subst hy₃; wram_simp
  have y₃f : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [y₃memR a (by omega), m₂ a (by omega), m₁ a ha]
  have y₃cC : y₃.regs cC = f := by subst hy₃; wram_simp [z₂cC]
  have y₃cY : y₃.regs cY = x.regs cY := by subst hy₃; wram_simp [z₂cY]
  have y₃cImg : y₃.regs cImg = x.mem (x.regs cQ + 1) := by subst hy₃; wram_simp [z₂cImg]
  have y₃cId : y₃.regs cId = F₁ := by subst hy₃; wram_simp
  have hC₃ : PermListAt w y₃.mem (y₃.regs cC) (conjList h X) R := by
    rw [y₃cC]
    exact (hC₁'.mono_mem fun a ha => by rw [y₃memR a (by omega), m₂ a (by omega)]).mono
      (by omega)
  have hY₃ : PermListAt w y₃.mem (y₃.regs cY) Y R := by
    rw [y₃cY]
    exact (hY.mono_mem y₃f).mono (by omega)
  have hI₃ : PermListAt w y₃.mem (y₃.regs cImg) imgs R := by
    rw [y₃cImg]
    exact (himg.mono_mem y₃f).mono (by omega)
  have hId₃ : PermAt w y₃.mem (y₃.regs cId) (1 : Equiv.Perm (Fin t)) R := by
    rw [y₃cId]
    exact hP₂'.mono_mem y₃memR
  have hfitL : Fits w (R + 1 + (conjList h X).length + (conjList h X).length * E) :=
    hfit.of_le (by rw [hlenC, ← hE]; omega)
  have hI₀ : CjInv CM CQ w y₃ (altF3_cjV OM Y imgs (conjList h X)) R (conjList h X).length E
      (y₃.regs cR) y₃ := by
    rw [hy₃r]
    refine ⟨fun q _ _ _ _ _ _ => rfl, ?_, ?_, fun a _ => rfl, fun k hk => absurd hk (by omega)⟩
    · subst hy₃; wram_simp; omega
    · subst hy₃; wram_simp; omega
  obtain ⟨z₃, hz₃, ⟨zkeep, zlo, zhi, zmem, ztab⟩, -⟩ := ExecWithin.loop_count (index := cR)
    (limit := cLen) (body := cjBody CM CQ)
    (CjInv CM CQ w y₃ (altF3_cjV OM Y imgs (conjList h X)) R (conjList h X).length E)
    (fun y hy => (hy.1 cLen (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      y₃len)
    (cj_step CM CQ hw hE.symm y₃res y₃one y₃beta y₃half y₃deg hC₃ hY₃ hI₃ hId₃ hfitL)
    (by omega) hI₀
  rw [hy₃r, Nat.sub_zero] at hz₃
  refine WP.of_execWithin hz₃ ?_
  have z₃res : z₃.regs res = R :=
    (zkeep res (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans y₃res
  have hvl := altF3_cjVals_length OM Y imgs (conjList h X)
  refine ⟨?_, ⟨?_, ?_, fun k hk => ?_⟩, ?_, ?_, fun a ha => ?_, ?_,
    fun q hq h1' h2 h3 h4 h5 h6 => ?_⟩
  · rw [hlenC] at *
    unfold cjTime
    omega
  · rw [z₃res, hvl]; omega
  · rw [z₃res, hvl, zmem R (by omega), y₃R, hlenC]
  · rw [hvl] at hk
    obtain ⟨-, c1⟩ := ztab k hk
    rw [z₃res, altF3_cjVals_getElem]
    exact c1
  · rw [z₃res]; omega
  · rw [hlenC] at zhi; rw [hal, hE]; omega
  · rw [zmem a (by omega)]; exact y₃f a ha
  · rw [zkeep one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact y₃one
  · have hq' : q ≠ cR := by
      intro e; subst e; simp at h6
    have hq'' : q ≠ cSrc := by
      intro e; subst e; simp at h6
    rw [zkeep q hq h2 h3 hq'' h4 hq']
    have h7 : q ≠ cId := by intro e; subst e; simp at h6
    have h8 : q ≠ cLen := by intro e; subst e; simp at h6
    have h9 : q ≠ cDeg := by intro e; subst e; simp at h6
    have h10 : q ≠ cImg := by intro e; subst e; simp at h6
    have h11 : q ≠ cC := by intro e; subst e; simp at h6
    subst hy₃
    wram_simp
    exact z₂keep q hq h1' h2 h4 h11 h9 h10

/-- **The conjugate images on the word RAM** (refines `conjImgs`). With lists `X` at `cX` and `Y`
at `cY` (`PermListAt`, degree `N`), the output of [LST26] for `(Y, gR)` at `cQ`
(`DegPermListAt`: the degree `t' = repDeg OQ Y gR` and the images `repImgs OQ Y gR`), `h` at `ph`
and `h⁻¹` at `pHi`, all below the frontier `f`, `radix w` in `beta`, `w / 2` in `half`, and
`f + cjAlloc CM N |X| |Y| t'` fitting a word, the program writes the list
`conjImgs OM OQ X Y gR h` (the values `α_Y(h x h⁻¹)`, `x ∈ X`) at the address in `res`, every entry
a fresh block, within `cjTime CM N |X| |Y| t'` instructions: per entry one membership call on
`(Y, h x h⁻¹)` and, for a member, the evaluation of the returned program over the images
(`SLPEvalPerm`), copied at once (`PermMul` by the identity); for a non-member a fresh identity. All
new cells lie in `[f, frontier)`; memory below `f` and the own registers other than the scratch
`one, tmp, tmp2, frontier, res` and `38–44` are unchanged. -/
theorem cj_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (96 + bk CM CQ)) {N f : ℕ} {X Y gR : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hX : PermListAt w x.mem (x.regs cX) X f)
    (hY : PermListAt w x.mem (x.regs cY) Y f)
    (hQ : DegPermListAt w x.mem (x.regs cQ) (OQ.run Y gR) f)
    (hh : PermAt w x.mem (x.regs ph) h f) (hhi : PermAt w x.mem (x.regs pHi) h⁻¹ f)
    (hfit : Fits w (f + cjAlloc CM N X.length Y.length (OQ.run Y gR).1)) :
    ∃ y, ExecWithin w (cjCode CM CQ) x y (cjTime CM N X.length Y.length (OQ.run Y gR).1) ∧
      PermListAt w y.mem (y.regs res) (conjImgs OM OQ X Y gR h) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + cjAlloc CM N X.length Y.length (OQ.run Y gR).1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧
      ∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ one → q ≠ tmp → q ≠ tmp2 → q ≠ frontier →
        q ≠ res → (q.val < 38 ∨ 45 ≤ q.val) → y.regs q = x.regs q := by
  obtain ⟨hlt, hd, hi⟩ := hQ
  have := cj_core CM CQ hw x hf hbeta hhalf hX hY hlt hd hi hh hhi hfit
  rwa [altF3_cjVals_eq] at this

/-- **The conjugate images on renamed registers.** -/
theorem cj_exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r' w : ℕ}
    (g : Fin (96 + bk CM CQ) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {N f : ℕ} {X Y gR : List (Equiv.Perm (Fin N))} {h : Equiv.Perm (Fin N)}
    (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hX : PermListAt w x.mem (x.regs (g cX)) X f)
    (hY : PermListAt w x.mem (x.regs (g cY)) Y f)
    (hQ : DegPermListAt w x.mem (x.regs (g cQ)) (OQ.run Y gR) f)
    (hh : PermAt w x.mem (x.regs (g ph)) h f) (hhi : PermAt w x.mem (x.regs (g pHi)) h⁻¹ f)
    (hfit : Fits w (f + cjAlloc CM N X.length Y.length (OQ.run Y gR).1)) :
    ∃ y, ExecWithin w ((cjCode CM CQ).rename g) x y
        (cjTime CM N X.length Y.length (OQ.run Y gR).1) ∧
      PermListAt w y.mem (y.regs (g res)) (conjImgs OM OQ X Y gR h) (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧
      y.regs (g frontier) ≤ f + cjAlloc CM N X.length Y.length (OQ.run Y gR).1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g one) = 1 ∧
      (∀ q : Fin (96 + bk CM CQ), q.val < 48 → q ≠ one → q ≠ tmp → q ≠ tmp2 → q ≠ frontier →
        q ≠ res → (q.val < 38 ∨ 45 ≤ q.val) → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (cj_exec CM CQ hw (x.comap g) hf hbeta hhalf hX hY hQ hh hhi hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-! #### The bijection `β_{h,i}` (`betaF`) -/

/-- `BetaSearchW` fits the shared bank. -/
theorem leB (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : 88 ≤ bk CM CQ := by
  unfold bk IsAltTestW.bkA OrderW.bk; omega

section RolesB

variable {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}

/-- `BetaSearchW` in the shared bank. -/
abbrev obankB : Fin 88 → Fin (96 + bk CM CQ) := obank (leB CM CQ)
/-- Bank register `BetaSearchW.pa`. -/
abbrev sPa : Fin (96 + bk CM CQ) := obankB BetaSearchW.pa
/-- Bank register `BetaSearchW.pb`. -/
abbrev sPb : Fin (96 + bk CM CQ) := obankB BetaSearchW.pb
/-- Bank register `BetaSearchW.tt`. -/
abbrev sTt : Fin (96 + bk CM CQ) := obankB BetaSearchW.tt
/-- Bank register `BetaSearchW.tt2`. -/
abbrev sTt2 : Fin (96 + bk CM CQ) := obankB BetaSearchW.tt2
/-- Bank register `BetaSearchW.frontier`. -/
abbrev sFr : Fin (96 + bk CM CQ) := obankB BetaSearchW.frontier
/-- Bank register `BetaSearchW.flag`. -/
abbrev sFlag : Fin (96 + bk CM CQ) := obankB BetaSearchW.flag
/-- Bank register `BetaSearchW.cf`. -/
abbrev sCf : Fin (96 + bk CM CQ) := obankB BetaSearchW.cf
/-- Bank register `BetaSearchW.sigB`. -/
abbrev sSig : Fin (96 + bk CM CQ) := obankB BetaSearchW.sigB

end RolesB

/-- The roles of `BetaSearchW` are distinct registers. -/
theorem sroles (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (sPa (CM := CM) (CQ := CQ)) ≠ sPb ∧ (sPa (CM := CM) (CQ := CQ)) ≠ sTt ∧
      (sPa (CM := CM) (CQ := CQ)) ≠ sTt2 ∧ (sPa (CM := CM) (CQ := CQ)) ≠ sFr ∧
      (sPb (CM := CM) (CQ := CQ)) ≠ sTt ∧ (sPb (CM := CM) (CQ := CQ)) ≠ sTt2 ∧
      (sPb (CM := CM) (CQ := CQ)) ≠ sFr ∧ (sTt (CM := CM) (CQ := CQ)) ≠ sTt2 ∧
      (sTt (CM := CM) (CQ := CQ)) ≠ sFr ∧ (sTt2 (CM := CM) (CQ := CQ)) ≠ sFr ∧
      (sSig (CM := CM) (CQ := CQ)) ≠ sCf ∧ (sSig (CM := CM) (CQ := CQ)) ≠ sTt ∧
      (sCf (CM := CM) (CQ := CQ)) ≠ sTt ∧ (sFlag (CM := CM) (CQ := CQ)) ≠ sFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro e; have := congrArg Fin.val e; simp [obank] at this)

/-- `BetaSearchW` in the shared bank. -/
def bsCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := BetaSearchW.program.rename obankB

/-- `cjTime` is monotone. -/
theorem cjTime_mono (CM : MembershipCode OM) (N : ℕ) {lx ly t L T : ℕ} (h1 : lx ≤ L)
    (h2 : ly ≤ L) (h3 : t ≤ T) : cjTime CM N lx ly t ≤ cjTime CM N L L T := by
  have hc := citedPolyBound_le_of_le CM.c (show N + ly ≤ N + L by omega)
  unfold cjTime cjIterTime ConjListW.time PermOne.time PermMul.time SLPEvalPerm.time
    SLPEvalPerm.bodyTime SLPEvalPerm.dispatchTime
  gcongr

/-- `cjAlloc` is monotone. -/
theorem cjAlloc_mono (CM : MembershipCode OM) (N : ℕ) {lx ly t L T : ℕ} (h1 : lx ≤ L)
    (h2 : ly ≤ L) (h3 : t ≤ T) : cjAlloc CM N lx ly t ≤ cjAlloc CM N L L T := by
  have hc := citedPolyBound_le_of_le CM.c (show N + ly ≤ N + L by omega)
  unfold cjAlloc cjIterAlloc ConjListW.alloc SLPEvalPerm.alloc
  gcongr

/-- `BetaSearchW.time` is monotone. -/
theorem bsTime_mono {t t' na T : ℕ} (h1 : t ≤ T) (h2 : t' ≤ T) (h3 : na ≤ T) :
    BetaSearchW.time t t' na ≤ BetaSearchW.time T T T := by
  unfold BetaSearchW.time BetaSearchW.frontTime BetaSearchW.entryTime BetaSearchW.testTime
    OrbitTransversalW.time SLPEvalPerm.time SLPEvalPerm.bodyTime SLPEvalPerm.dispatchTime
    PermOne.time PermMul.time
  gcongr

/-- `BetaSearchW.alloc` is monotone. -/
theorem bsAlloc_mono {t t' na T : ℕ} (h1 : t ≤ T) (h2 : t' ≤ T) (h3 : na ≤ T) :
    BetaSearchW.alloc t t' na ≤ BetaSearchW.alloc T T T := by
  unfold BetaSearchW.alloc BetaSearchW.frontAlloc BetaSearchW.entryAlloc
    OrbitTransversalW.alloc OrbitTransversalW.entryAlloc SLPEvalPerm.alloc
  gcongr

/-- One value of `β`: the entry `cf` of the permutation at the address in cell `sigB + ω`, copied
into the table at `res`. -/
def btCopyBody (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  tmp ← sSig + bOm; tmp ← *tmp; tmp ← tmp + one; tmp ← tmp + sCf; tmp ← *tmp;
  tmp2 ← res + bOm; *tmp2 ← tmp; bOm ← bOm + one ]

/-- All values. -/
def btCopyLoop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := .loop (.lt bOm sTt) (btCopyBody CM CQ)

/-- **The bijection `β_{h,i}`** (refines `betaF`, for any second index `j`): the generator lists
`Tsᵢ ++ gR` and `Tsⱼ ++ gR` (`PermListAppendW`), the two calls of [LST26] on them (everything
else is allocated afterwards, so both outputs stay valid), the conjugate images (`cjCode`), the
β-search (`BetaSearchW`) on the images of the first call and the conjugate images, and the
values of the bijection copied into a fresh table at `res`. -/
def btCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  one ← #1;
  tmp ← pT + one; tmp ← tmp + ii; tmp ← *tmp;
  aA ← tmp; aB ← pR; aF ← frontier; ⟪appendCode⟫; pXi ← aR; frontier ← aF;
  tmp ← pT + one; tmp ← tmp + jj; tmp ← *tmp;
  aA ← tmp; aB ← pR; aF ← frontier; ⟪appendCode⟫; pXj ← aR; frontier ← aF;
  rG ← pXi; rK ← pR; rB ← beta; rH ← half; rF ← frontier; ⟪cqCode CM CQ⟫;
  bQ1 ← rRes; frontier ← rF;
  rG ← pXj; rK ← pR; rB ← beta; rH ← half; rF ← frontier; ⟪cqCode CM CQ⟫;
  cQ ← rRes; frontier ← rF;
  cX ← pXi; cY ← pXj; ⟪cjCode CM CQ⟫;
  pAi ← res; tmp ← bQ1 + one; tmp ← *tmp; sPa ← tmp; sPb ← pAi; tmp ← *bQ1; sTt ← tmp;
  tmp ← *cQ; sTt2 ← tmp; sFr ← frontier; ⟪bsCode CM CQ⟫;
  bFlag ← sFlag; frontier ← sFr; res ← frontier; tmp ← sTt; tmp2 ← res + tmp; frontier ← tmp2;
  if bFlag = one then [ bOm ← #0; ⟪btCopyLoop CM CQ⟫ ] else [ tmp ← tmp ] ]

/-- **The instruction bound of `btCode`** for factors of degree `N` whose lists `Tsᵢ ++ gR` have
at most `L` entries, with `Q = (CQ.c (N + 2 L + 1))^CQ.c` bounding the degrees and image counts of
[LST26]: two concatenations, two calls of [LST26], the conjugate images, the β-search and the
copy. -/
def btTime (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N L : ℕ) : ℕ :=
  2 * (7 * L + 18) + 2 * citedPolyBound CQ.c (N + 2 * L) +
    cjTime CM N L L (citedPolyBound CQ.c (N + 2 * L)) +
    BetaSearchW.time (citedPolyBound CQ.c (N + 2 * L)) (citedPolyBound CQ.c (N + 2 * L))
      (citedPolyBound CQ.c (N + 2 * L)) +
    10 * citedPolyBound CQ.c (N + 2 * L) + 80

/-- **The cells used by `btCode`**. -/
def btAlloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N L : ℕ) : ℕ :=
  2 * (1 + L) + 2 * citedPolyBound CQ.c (N + 2 * L) +
    cjAlloc CM N L L (citedPolyBound CQ.c (N + 2 * L)) +
    BetaSearchW.alloc (citedPolyBound CQ.c (N + 2 * L)) (citedPolyBound CQ.c (N + 2 * L))
      (citedPolyBound CQ.c (N + 2 * L)) +
    citedPolyBound CQ.c (N + 2 * L)

/-- The invariant of the copy loop after `j` values, from the state `y₀` at its start (table at
`Rt`, `σ` table at `S`, entry `Cf`). -/
def CpInv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (y₀ : Data (96 + bk CM CQ))
    (Rt S Cf : ℕ) (j : ℕ) (y : Data (96 + bk CM CQ)) : Prop :=
  (∀ q : Fin (96 + bk CM CQ), q ≠ tmp → q ≠ tmp2 → q ≠ bOm → y.regs q = y₀.regs q) ∧
    (∀ k < j, y.mem (Rt + k) = y₀.mem (y₀.mem (S + k) + 1 + Cf)) ∧
    ∀ a, ¬(Rt ≤ a ∧ a < Rt + j) → y.mem a = y₀.mem a

/-- One value of the copy. -/
theorem cp_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    {y₀ : Data (96 + bk CM CQ)} {Rt S Cf T : ℕ} (hS : y₀.regs sSig = S) (hCf : y₀.regs sCf = Cf)
    (hR : y₀.regs res = Rt) (hone : y₀.regs one = 1)
    (haddr : ∀ ω < T, S + ω < Rt ∧ y₀.mem (S + ω) + 1 + Cf < Rt) (hfit : Fits w (Rt + T))
    (y : Data (96 + bk CM CQ)) (hy : CpInv CM CQ y₀ Rt S Cf (y.regs bOm) y)
    (hlt : y.regs bOm < T) :
    ∃ z, ExecWithin w (btCopyBody CM CQ) y z 8 ∧ CpInv CM CQ y₀ Rt S Cf (y.regs bOm + 1) z ∧
      z.regs bOm = y.regs bOm + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs bOm = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ykeep, ydone, yrest⟩ := hy
  obtain ⟨ha1, ha2⟩ := haddr k hlt
  have yS : y.regs sSig = S := (ykeep sSig (obank_ne _ _ _ (by simp)) (obank_ne _ _ _ (by simp))
    (obank_ne _ _ _ (by simp))).trans hS
  have yCf : y.regs sCf = Cf := (ykeep sCf (obank_ne _ _ _ (by simp)) (obank_ne _ _ _ (by simp))
    (obank_ne _ _ _ (by simp))).trans hCf
  have yR : y.regs res = Rt := (ykeep res (by simp) (by simp) (by simp)).trans hR
  have yone : y.regs one = 1 := (ykeep one (by simp) (by simp) (by simp)).trans hone
  have r1 : y.mem (S + k) = y₀.mem (S + k) := yrest _ (by omega)
  have r2 : y.mem (y₀.mem (S + k) + 1 + Cf) = y₀.mem (y₀.mem (S + k) + 1 + Cf) :=
    yrest _ (by omega)
  have f1 : Fits w (S + k) := hfit.of_le (by omega)
  have f2 : Fits w (y₀.mem (S + k) + 1) := hfit.of_le (by omega)
  have f3 : Fits w (y₀.mem (S + k) + 1 + Cf) := hfit.of_le (by omega)
  have f4 : Fits w (Rt + k) := hfit.of_le (by omega)
  have f5 : Fits w (k + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k => y₀.mem (y₀.mem (S + k) + 1 + Cf))
    ydone yrest rfl
  unfold btCopyBody
  wram_exec [yS, hk, r1, yone, yCf, r2, yR]
  refine ⟨?_, by wram_simp⟩
  exact ⟨fun q h1 h2 h3 => by wram_simp; exact ykeep q h1 h2 h3, hc', hr'⟩

set_option maxHeartbeats 2000000 in
/-- **The bijection `β_{h,i}` on the word RAM, for any second index `j`.** With the factor
generators `Ts` at `pT` (`PermListListAt`), `gR` at `pR`, `h` at `ph` and `h⁻¹` at `pHi`, all of
degree `N` below the frontier `f`, indices `i` in `ii` and `j` in `jj`, every `Tsₖ ++ gR` of at
most `L` entries, `radix w` in `beta`, `w / 2` in `half`, and `f + btAlloc CM CQ N L` fitting a
word, the program sets `bFlag = 1` iff
`betaSearch (repImgs OQ S̃ᵢ gR) (conjImgs OM OQ S̃ᵢ S̃ⱼ gR h)`
is some `g`, and then writes the values `g ω` at `res + ω` (a fresh table in `[f, frontier)`),
within `btTime CM CQ N L` instructions. -/
theorem bt_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (96 + bk CM CQ)) {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR : List (Equiv.Perm (Fin N))} {h : Equiv.Perm (Fin N)} (i j : Fin Ts.length)
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hh : PermAt w x.mem (x.regs ph) h f) (hhi : PermAt w x.mem (x.regs pHi) h⁻¹ f)
    (hi : x.regs ii = i) (hj : x.regs jj = j) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + btAlloc CM CQ N L)) :
    ∃ y, ExecWithin w (btCode CM CQ) x y (btTime CM CQ N L) ∧
      (betaSearch (repImgs OQ (factorGens Ts gR i) gR)
          (conjImgs OM OQ (factorGens Ts gR i) (factorGens Ts gR j) gR h) = none →
        y.regs bFlag = 0) ∧
      (∀ g, betaSearch (repImgs OQ (factorGens Ts gR i) gR)
          (conjImgs OM OQ (factorGens Ts gR i) (factorGens Ts gR j) gR h) = some g →
        y.regs bFlag = 1 ∧ ∀ ω : Fin (repDeg OQ (factorGens Ts gR i) gR),
          y.mem (y.regs res + ω) = g ω) ∧
      f ≤ y.regs res ∧ y.regs res + repDeg OQ (factorGens Ts gR i) gR ≤ y.regs frontier ∧
      y.regs frontier ≤ f + btAlloc CM CQ N L ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs one = 1 ∧ (∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → y.regs q = x.regs q) ∧
      y.regs jj = x.regs jj := by
  have hLi : Ts[(i : ℕ)].length + gR.length ≤ L := hL _ (List.getElem_mem i.2)
  have hLj : Ts[(j : ℕ)].length + gR.length ≤ L := hL _ (List.getElem_mem j.2)
  have hXil : (factorGens Ts gR i).length = Ts[(i : ℕ)].length + gR.length := by
    simp [factorGens]
  have hXjl : (factorGens Ts gR j).length = Ts[(j : ℕ)].length + gR.length := by
    simp [factorGens]
  generalize hXi : factorGens Ts gR i = Xi at hXil ⊢
  generalize hXj : factorGens Ts gR j = Xj at hXjl ⊢
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  rw [hPT] at hT
  have hTf := hT.1
  have hTlen := hT.2.1
  obtain ⟨Q, hQ⟩ : ∃ q, citedPolyBound CQ.c (N + 2 * L) = q := ⟨_, rfl⟩
  have hba : btAlloc CM CQ N L = 2 * (1 + L) + 2 * Q + cjAlloc CM N L L Q +
      BetaSearchW.alloc Q Q Q + Q := by unfold btAlloc; rw [hQ]
  have hpsi : permListsSize [Xi, gR] = N + Xi.length + gR.length :=
    SocleFactorsW.permListsSize_pair _ _
  have hpsj : permListsSize [Xj, gR] = N + Xj.length + gR.length :=
    SocleFactorsW.permListsSize_pair _ _
  have hQi : citedPolyBound CQ.c (permListsSize [Xi, gR]) ≤ Q := by
    rw [← hQ]; exact citedPolyBound_le_of_le _ (by rw [hpsi]; omega)
  have hQj : citedPolyBound CQ.c (permListsSize [Xj, gR]) ≤ Q := by
    rw [← hQ]; exact citedPolyBound_le_of_le _ (by rw [hpsj]; omega)
  have hsi := CQ.run_size Xi gR
  have hsj := CQ.run_size Xj gR
  have ht : (OQ.run Xi gR).1 ≤ Q := by omega
  have hna : (OQ.run Xi gR).2.length ≤ Q := by omega
  have ht' : (OQ.run Xj gR).1 ≤ Q := by omega
  have hCJT := cjTime_mono CM N (show Xi.length ≤ L by omega) (show Xj.length ≤ L by omega) ht'
  have hCJA := cjAlloc_mono CM N (show Xi.length ≤ L by omega) (show Xj.length ≤ L by omega) ht'
  have hBST := bsTime_mono ht ht' hna
  have hBSA := bsAlloc_mono ht ht' hna
  -- the first concatenation
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fT1 : Fits w (PT + 1) := hfit.of_le (by omega)
  have fT2 : Fits w (PT + 1 + (i : ℕ)) := hfit.of_le (by omega)
  have fA1 : Fits w (f + 1 + Ts[(i : ℕ)].length + gR.length) := hfit.of_le (by rw [hba]; omega)
  have hTi : PermListAt w x.mem (x.mem (PT + 1 + (i : ℕ))) Ts[(i : ℕ)] f := hT.2.2 i i.2
  unfold btCode
  wram_exec [hPT, hi, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermListAppendW.exec (y₁.comap bank12) (f := f) (l₁ := Ts[(i : ℕ)]) (l₂ := gR)
      (by show y₁.regs aF = f; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs aA) Ts[(i : ℕ)] f; rw [em₁]; subst hy₁; wram_simp
          exact hTi)
      (by show PermListAt w y₁.mem (y₁.regs aB) gR f; rw [em₁]; subst hy₁; wram_simp; exact hR)
      fA1)
    renamed (fbank_injective _) with z₁ ⟨⟨hres₁, hcat₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, f + 1 + Xi.length = v := ⟨_, rfl⟩
  have hres₁' : z₁.regs aR = f := hres₁
  have hfr₁e : z₁.regs aF = f + 1 + Ts[(i : ℕ)].length + gR.length := hfr₁
  have hfr₁' : z₁.regs aF = F₁ := by rw [← hF₁, hXil]; omega
  have hXi₁ : PermListAt w z₁.mem f Xi F₁ := by rw [← hfr₁', ← hXi]; exact hcat₁
  have k₁ : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → z₁.regs q = y₁.regs q :=
    fun q hq => hframe₁ q fun j' => fbank_ne _ j' q (Or.inl hq)
  have m₁ : ∀ a < f, z₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have keep₁ : ∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → z₁.regs q = x.regs q := by
    intro q hq h1'
    rw [k₁ q (by omega)]
    subst hy₁
    wram_simp
  have z₁one : z₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hy₁; wram_simp
  have z₁jj : z₁.regs jj = j := by rw [k₁ jj (by simp)]; subst hy₁; wram_simp [hj]
  have z₁pT : z₁.regs pT = PT := (keep₁ pT (by simp) (by simp)).trans hPT
  have hpj : z₁.mem (PT + 1 + (j : ℕ)) = x.mem (PT + 1 + (j : ℕ)) := m₁ _ (by omega)
  have fT3 : Fits w (PT + 1 + (j : ℕ)) := hfit.of_le (by omega)
  have fA2 : Fits w (F₁ + 1 + Ts[(j : ℕ)].length + gR.length) := hfit.of_le (by rw [hba]; omega)
  have hTj : PermListAt w z₁.mem (x.mem (PT + 1 + (j : ℕ))) Ts[(j : ℕ)] F₁ :=
    ((hT.2.2 j j.2).mono_mem m₁).mono (by omega)
  have hR₁ : PermListAt w z₁.mem (x.regs pR) gR F₁ := (hR.mono_mem m₁).mono (by omega)
  clear hframe₁ hmem₁ hcat₁ hfr₁ hres₁ hfr₁e
  -- the second concatenation
  wram_exec [hres₁', hfr₁', z₁pT, z₁one, z₁jj, hpj]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (PermListAppendW.exec (y₂.comap bank12) (f := F₁) (l₁ := Ts[(j : ℕ)]) (l₂ := gR)
      (by show y₂.regs aF = F₁; subst hy₂; wram_simp)
      (by show PermListAt w y₂.mem (y₂.regs aA) Ts[(j : ℕ)] F₁; rw [em₂]; subst hy₂; wram_simp
          exact hTj)
      (by show PermListAt w y₂.mem (y₂.regs aB) gR F₁; rw [em₂]; subst hy₂; wram_simp
          rw [keep₁ pR (by simp) (by simp)]; exact hR₁)
      fA2)
    renamed (fbank_injective _) with z₂ ⟨⟨hres₂, hcat₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, F₁ + 1 + Xj.length = v := ⟨_, rfl⟩
  have hres₂' : z₂.regs aR = F₁ := hres₂
  have hfr₂e : z₂.regs aF = F₁ + 1 + Ts[(j : ℕ)].length + gR.length := hfr₂
  have hfr₂' : z₂.regs aF = F₂ := by rw [← hF₂, hXjl]; omega
  have hXj₂ : PermListAt w z₂.mem F₁ Xj F₂ := by rw [← hfr₂', ← hXj]; exact hcat₂
  have k₂ : ∀ q : Fin (96 + bk CM CQ), q.val < 48 → z₂.regs q = y₂.regs q :=
    fun q hq => hframe₂ q fun j' => fbank_ne _ j' q (Or.inl hq)
  have m₂ : ∀ a < F₁, z₂.mem a = z₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have keep₂ : ∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → z₂.regs q = x.regs q := by
    intro q hq h1'
    rw [k₂ q (by omega)]
    subst hy₂
    wram_simp
    exact keep₁ q hq h1'
  have z₂pXi : z₂.regs pXi = f := by rw [k₂ pXi (by simp)]; subst hy₂; wram_simp [hres₁']
  have z₂one : z₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₂; wram_simp [z₁one]
  have z₂jj : z₂.regs jj = j := by rw [k₂ jj (by simp)]; subst hy₂; wram_simp [z₁jj]
  have hXi₂ : PermListAt w z₂.mem f Xi F₂ := (hXi₁.mono_mem m₂).mono (by omega)
  have hR₂ : PermListAt w z₂.mem (x.regs pR) gR F₂ := (hR₁.mono_mem m₂).mono (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := qroles CM CQ
  have fQ1 : Fits w (F₂ + citedPolyBound CQ.c (permListsSize [Xi, gR])) :=
    hfit.of_le (by rw [hba]; omega)
  clear hframe₂ hmem₂ hcat₂ hfr₂ hres₂ hfr₂e
  -- [LST26] on `(Xi, gR)`
  wram_exec [hres₂', hfr₂', z₂pXi, keep₂ pR (by simp) (by simp), keep₂ beta (by simp) (by simp),
    keep₂ half (by simp) (by simp), hbeta, hhalf]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  wram_call (CQ.exec (y₃.comap obankQ) (N := N) (f := F₂) (gG := Xi) (gK := gR) hw
      (by show y₃.regs rB = radix w; subst hy₃; wram_simp)
      (by show y₃.regs rH = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs rF = F₂; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs rG) Xi F₂; rw [em₃]; subst hy₃; wram_simp
          exact hXi₂)
      (by show PermListAt w y₃.mem (y₃.regs rK) gR F₂; rw [em₃]; subst hy₃; wram_simp
          exact hR₂)
      fQ1)
    renamed (obank_injective _) with z₃ ⟨⟨hout₃, hlo₃, hhi₃, hmem₃, -⟩, hframe₃⟩
  obtain ⟨P1, hP1⟩ : ∃ p, z₃.regs rRes = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, z₃.regs rF = v := ⟨_, rfl⟩
  have hout₃' : DegPermListAt w z₃.mem P1 (OQ.run Xi gR) F₃ := by
    rw [← hP1, ← hF₃]; exact hout₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + citedPolyBound CQ.c (permListsSize [Xi, gR]) := by
    rw [← hF₃]; exact hhi₃
  have k₃ : ∀ q : Fin (96 + bk CM CQ), q.val < 96 → z₃.regs q = y₃.regs q :=
    fun q hq => hframe₃ q fun j' => obank_ne _ j' q hq
  have m₃ : ∀ a < F₂, z₃.mem a = z₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have keep₃ : ∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → z₃.regs q = x.regs q := by
    intro q hq h1'
    rw [k₃ q (by omega)]
    subst hy₃
    wram_simp
    exact keep₂ q hq h1'
  have z₃pXi : z₃.regs pXi = f := by rw [k₃ pXi (by simp)]; subst hy₃; wram_simp [z₂pXi]
  have z₃pXj : z₃.regs pXj = F₁ := by rw [k₃ pXj (by simp)]; subst hy₃; wram_simp [hres₂']
  have z₃one : z₃.regs one = 1 := by rw [k₃ one (by simp)]; subst hy₃; wram_simp [z₂one]
  have z₃jj : z₃.regs jj = j := by rw [k₃ jj (by simp)]; subst hy₃; wram_simp [z₂jj]
  have hXj₃ : PermListAt w z₃.mem F₁ Xj F₃ := (hXj₂.mono_mem m₃).mono hlo₃'
  have hR₃ : PermListAt w z₃.mem (x.regs pR) gR F₃ := (hR₂.mono_mem m₃).mono hlo₃'
  have fQ2 : Fits w (F₃ + citedPolyBound CQ.c (permListsSize [Xj, gR])) :=
    hfit.of_le (by rw [hba]; omega)
  clear hframe₃ hmem₃ hout₃ hlo₃ hhi₃
  -- [LST26] on `(Xj, gR)`
  wram_exec [hP1, hF₃, z₃pXj, keep₃ pR (by simp) (by simp), keep₃ beta (by simp) (by simp),
    keep₃ half (by simp) (by simp), hbeta, hhalf]
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = z₃.mem := by subst hy₄; rfl
  wram_call (CQ.exec (y₄.comap obankQ) (N := N) (f := F₃) (gG := Xj) (gK := gR) hw
      (by show y₄.regs rB = radix w; subst hy₄; wram_simp)
      (by show y₄.regs rH = w / 2; subst hy₄; wram_simp)
      (by show y₄.regs rF = F₃; subst hy₄; wram_simp)
      (by show PermListAt w y₄.mem (y₄.regs rG) Xj F₃; rw [em₄]; subst hy₄; wram_simp
          exact hXj₃)
      (by show PermListAt w y₄.mem (y₄.regs rK) gR F₃; rw [em₄]; subst hy₄; wram_simp
          exact hR₃)
      fQ2)
    renamed (obank_injective _) with z₄ ⟨⟨hout₄, hlo₄, hhi₄, hmem₄, -⟩, hframe₄⟩
  obtain ⟨P2, hP2⟩ : ∃ p, z₄.regs rRes = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, z₄.regs rF = v := ⟨_, rfl⟩
  have hout₄' : DegPermListAt w z₄.mem P2 (OQ.run Xj gR) F₄ := by
    rw [← hP2, ← hF₄]; exact hout₄
  have hlo₄' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₃ + citedPolyBound CQ.c (permListsSize [Xj, gR]) := by
    rw [← hF₄]; exact hhi₄
  have k₄ : ∀ q : Fin (96 + bk CM CQ), q.val < 96 → z₄.regs q = y₄.regs q :=
    fun q hq => hframe₄ q fun j' => obank_ne _ j' q hq
  have m₄ : ∀ a < F₃, z₄.mem a = z₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have keep₄ : ∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → z₄.regs q = x.regs q := by
    intro q hq h1'
    rw [k₄ q (by omega)]
    subst hy₄
    wram_simp
    exact keep₃ q hq h1'
  have z₄pXi : z₄.regs pXi = f := by rw [k₄ pXi (by simp)]; subst hy₄; wram_simp [z₃pXi]
  have z₄pXj : z₄.regs pXj = F₁ := by rw [k₄ pXj (by simp)]; subst hy₄; wram_simp [z₃pXj]
  have z₄bQ1 : z₄.regs bQ1 = P1 := by rw [k₄ bQ1 (by simp)]; subst hy₄; wram_simp [hP1]
  have z₄one : z₄.regs one = 1 := by rw [k₄ one (by simp)]; subst hy₄; wram_simp [z₃one]
  have z₄jj : z₄.regs jj = j := by rw [k₄ jj (by simp)]; subst hy₄; wram_simp [z₃jj]
  have m₄x : ∀ a < f, z₄.mem a = x.mem a := fun a ha => by
    rw [m₄ a (by omega), m₃ a (by omega), m₂ a (by omega), m₁ a ha]
  have hXi₄ : PermListAt w z₄.mem f Xi F₄ :=
    (((hXi₂.mono_mem m₃).mono hlo₃').mono_mem m₄).mono hlo₄'
  have hXj₄ : PermListAt w z₄.mem F₁ Xj F₄ := (hXj₃.mono_mem m₄).mono hlo₄'
  have hh₄ : PermAt w z₄.mem (x.regs ph) h F₄ := (hh.mono_mem m₄x).mono (by omega)
  have hHi₄ : PermAt w z₄.mem (x.regs pHi) h⁻¹ F₄ := (hhi.mono_mem m₄x).mono (by omega)
  have fC : Fits w (F₄ + cjAlloc CM N Xi.length Xj.length (OQ.run Xj gR).1) :=
    hfit.of_le (by rw [hba]; omega)
  clear hframe₄ hmem₄ hout₄ hlo₄ hhi₄
  -- the conjugate images
  wram_exec [hP2, hF₄, z₄pXi, z₄pXj]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = z₄.mem := by subst hy₅; rfl
  wram_call (cj_exec CM CQ hw y₅ (N := N) (f := F₄) (X := Xi) (Y := Xj) (gR := gR) (h := h)
      (by subst hy₅; wram_simp)
      (by subst hy₅; wram_simp; rw [keep₄ beta (by simp) (by simp)]; exact hbeta)
      (by subst hy₅; wram_simp; rw [keep₄ half (by simp) (by simp)]; exact hhalf)
      (by rw [em₅]; subst hy₅; wram_simp; exact hXi₄)
      (by rw [em₅]; subst hy₅; wram_simp; exact hXj₄)
      (by rw [em₅]; subst hy₅; wram_simp; exact hout₄')
      (by rw [em₅]; subst hy₅; wram_simp; rw [keep₄ ph (by simp) (by simp)]; exact hh₄)
      (by rw [em₅]; subst hy₅; wram_simp; rw [keep₄ pHi (by simp) (by simp)]; exact hHi₄)
      fC) with z₅ ⟨hval₅, hres₅, hfr₅, hmem₅, hone₅, hkeep₅⟩
  obtain ⟨B5, hB5⟩ : ∃ p, z₅.regs res = p := ⟨_, rfl⟩
  obtain ⟨F₅, hF₅⟩ : ∃ v, z₅.regs frontier = v := ⟨_, rfl⟩
  have hval₅' : PermListAt w z₅.mem B5 (conjImgs OM OQ Xi Xj gR h) F₅ := by
    rw [← hB5, ← hF₅]; exact hval₅
  have hB5f := hval₅'.1
  rw [hB5] at hres₅
  rw [hF₅] at hfr₅
  have m₅ : ∀ a < F₄, z₅.mem a = z₄.mem a := fun a ha => by rw [hmem₅ a ha, em₅]
  have keep₅ : ∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → z₅.regs q = x.regs q := by
    intro q hq h1'
    rw [hkeep₅ q (by omega) h1' (by intro e; subst e; simp at hq)
      (by intro e; subst e; simp at hq) (by intro e; subst e; simp at hq)
      (by intro e; subst e; simp at hq) (by omega)]
    subst hy₅
    wram_simp
    exact keep₄ q hq h1'
  have z₅bQ1 : z₅.regs bQ1 = P1 := by
    rw [hkeep₅ bQ1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₅; wram_simp [z₄bQ1]
  have z₅cQ : z₅.regs cQ = P2 := by
    rw [hkeep₅ cQ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₅; wram_simp
  have z₅jj : z₅.regs jj = j := by
    rw [hkeep₅ jj (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₅; wram_simp [z₄jj]
  have hP1f := hout₃'.1
  have hP2f := hout₄'.1
  have ht₁ : z₅.mem P1 = (OQ.run Xi gR).1 := by
    rw [m₅ _ (by omega), m₄ _ (by omega)]; exact hout₃'.2.1
  have hp1 : z₅.mem (P1 + 1) = z₃.mem (P1 + 1) := by rw [m₅ _ (by omega), m₄ _ (by omega)]
  have ht₂ : z₅.mem P2 = (OQ.run Xj gR).1 := by rw [m₅ _ (by omega)]; exact hout₄'.2.1
  have ha₅ : PermListAt w z₅.mem (z₃.mem (P1 + 1)) (OQ.run Xi gR).2 F₅ :=
    (hout₃'.2.2.mono_mem fun a ha => by rw [m₅ a (by omega), m₄ a ha]).mono (by omega)
  have fB : Fits w (F₅ + BetaSearchW.alloc (OQ.run Xi gR).1 (OQ.run Xj gR).1
      (OQ.run Xi gR).2.length) := hfit.of_le (by rw [hba]; omega)
  have fP1 : Fits w (P1 + 1) := hfit.of_le (by omega)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := sroles CM CQ
  clear hkeep₅ hmem₅ hval₅
  -- the β-search
  wram_exec [hB5, z₅bQ1, hone₅, hp1, ht₁, z₅cQ, ht₂, hF₅]
  refine WP.name fun y₆ hy₆ => ?_
  have em₆ : y₆.mem = z₅.mem := by subst hy₆; rfl
  wram_call (BetaSearchW.exec hw (y₆.comap obankB) (t := (OQ.run Xi gR).1)
      (t' := (OQ.run Xj gR).1) (f := F₅) (a := (OQ.run Xi gR).2)
      (b := conjImgs OM OQ Xi Xj gR h)
      (by show y₆.regs sFr = F₅; subst hy₆; wram_simp)
      (by show y₆.regs sTt = (OQ.run Xi gR).1; subst hy₆; wram_simp)
      (by show y₆.regs sTt2 = (OQ.run Xj gR).1; subst hy₆; wram_simp)
      (by show PermListAt w y₆.mem (y₆.regs sPa) (OQ.run Xi gR).2 F₅; rw [em₆]; subst hy₆
          wram_simp; exact ha₅)
      (by show PermListAt w y₆.mem (y₆.regs sPb) (conjImgs OM OQ Xi Xj gR h) F₅; rw [em₆]
          subst hy₆; wram_simp; exact hval₅')
      fB)
    renamed (obank_injective _) with z₆ ⟨⟨hnone₆, hsome₆, hlo₆, hhi₆, hmem₆, -, -, htt₆, -⟩,
      hframe₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ v, z₆.regs sFr = v := ⟨_, rfl⟩
  rw [hF₆] at hlo₆ hhi₆
  have htt₆' : z₆.regs sTt = (OQ.run Xi gR).1 := htt₆
  have k₆ : ∀ q : Fin (96 + bk CM CQ), q.val < 96 → z₆.regs q = y₆.regs q :=
    fun q hq => hframe₆ q fun j' => obank_ne _ j' q hq
  have m₆ : ∀ a < F₅, z₆.mem a = z₅.mem a := fun a ha => by rw [hmem₆ a ha, em₆]
  have keep₆ : ∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → z₆.regs q = x.regs q := by
    intro q hq h1'
    rw [k₆ q (by omega)]
    subst hy₆
    wram_simp
    exact keep₅ q hq h1'
  have z₆one : z₆.regs one = 1 := by rw [k₆ one (by simp)]; subst hy₆; wram_simp [hone₅]
  have z₆jj : z₆.regs jj = j := by rw [k₆ jj (by simp)]; subst hy₆; wram_simp [z₅jj]
  have m₆x : ∀ a < f, z₆.mem a = x.mem a := fun a ha => by
    rw [m₆ a (by omega), m₅ a (by omega), m₄x a ha]
  have hrd : repDeg OQ Xi gR = (OQ.run Xi gR).1 := rfl
  have fT6 : Fits w (F₆ + (OQ.run Xi gR).1) := hfit.of_le (by rw [hba]; omega)
  clear hframe₆ hmem₆
  cases hbs : betaSearch (repImgs OQ Xi gR) (conjImgs OM OQ Xi Xj gR h) with
  | none =>
    have hfl : z₆.regs sFlag = 0 := hnone₆ hbs
    wram_exec [hfl, hF₆, htt₆', z₆one]
    refine ⟨by unfold btTime PermListAppendW.time at *; rw [hQ]; omega, fun _ => by wram_simp,
      fun g hg => by simp at hg, by wram_simp; omega, by wram_simp; rw [hrd],
      by wram_simp; rw [hba]; omega, fun a ha => by wram_simp; exact m₆x a ha,
      by wram_simp [z₆one], fun q hq h1' => by wram_simp; exact keep₆ q hq h1',
      by wram_simp [z₆jj, hj]⟩
  | some g₀ =>
    obtain ⟨hfl, hvals⟩ := hsome₆ g₀ hbs
    obtain ⟨S6, hS6⟩ : ∃ v, z₆.regs sSig = v := ⟨_, rfl⟩
    obtain ⟨C6, hC6⟩ : ∃ v, z₆.regs sCf = v := ⟨_, rfl⟩
    rw [hS6, hC6, hF₆] at hvals
    wram_exec [hfl, hF₆, htt₆', z₆one]
    refine WP.name fun y₇ hy₇ => ?_
    have hy₇o : y₇.regs bOm = 0 := by subst hy₇; wram_simp
    have em₇ : y₇.mem = z₆.mem := by subst hy₇; rfl
    have hI₀ : CpInv CM CQ y₇ F₆ S6 C6 (y₇.regs bOm) y₇ := by
      rw [hy₇o]
      exact ⟨fun q _ _ _ => rfl, fun k hk => absurd hk (by omega), fun a _ => rfl⟩
    obtain ⟨z₇, hz₇, ⟨zk7, zdone7, zrest7⟩, -⟩ := ExecWithin.loop_count (index := bOm)
      (limit := sTt) (body := btCopyBody CM CQ) (CpInv CM CQ y₇ F₆ S6 C6)
      (fun y hy => (hy.1 sTt (obank_ne _ _ _ (by simp)) (obank_ne _ _ _ (by simp))
        (obank_ne _ _ _ (by simp))).trans (by subst hy₇; wram_simp [htt₆']))
      (cp_step CM CQ (by subst hy₇; wram_simp [hS6]) (by subst hy₇; wram_simp [hC6])
        (by subst hy₇; wram_simp) (by subst hy₇; wram_simp [z₆one])
        (fun ω hω => by
          obtain ⟨-, c1, c2⟩ := hvals ⟨ω, hω⟩
          rw [em₇]
          exact ⟨c1, c2⟩) fT6)
      (by omega) hI₀
    rw [hy₇o, Nat.sub_zero] at hz₇
    refine WP.of_execWithin hz₇ ?_
    have zr : ∀ q : Fin (96 + bk CM CQ), q ≠ tmp → q ≠ tmp2 → q ≠ bOm → z₇.regs q = y₇.regs q :=
      zk7
    refine ⟨by unfold btTime PermListAppendW.time at *; rw [hQ]; omega,
      fun hn => by simp at hn, fun g hg => ?_, ?_, ?_, ?_, fun a ha => ?_, ?_,
      fun q hq h1' => ?_, ?_⟩
    · cases Option.some_injective _ hg
      refine ⟨by rw [zr bFlag (by simp) (by simp) (by simp)]; subst hy₇; wram_simp [hfl],
        fun ω => ?_⟩
      have hω := ω.2
      rw [zr res (by simp) (by simp) (by simp)]
      have e1 : y₇.regs res = F₆ := by subst hy₇; wram_simp
      rw [e1, zdone7 ω hω, em₇]
      exact (hvals ω).1
    · rw [zr res (by simp) (by simp) (by simp)]; subst hy₇; wram_simp; omega
    · rw [zr res (by simp) (by simp) (by simp), zr frontier (by simp) (by simp) (by simp)]
      subst hy₇; wram_simp; rw [hrd]
    · rw [zr frontier (by simp) (by simp) (by simp)]; subst hy₇; wram_simp; rw [hba]; omega
    · rw [zrest7 a (by omega), em₇]; exact m₆x a ha
    · rw [zr one (by simp) (by simp) (by simp)]; subst hy₇; wram_simp [z₆one]
    · rw [zr q (by intro e; subst e; simp at hq) (by intro e; subst e; simp at hq)
        (by intro e; subst e; simp at hq)]
      subst hy₇; wram_simp; exact keep₆ q hq h1'
    · rw [zr jj (by simp) (by simp) (by simp)]; subst hy₇; wram_simp [z₆jj, hj]

/-- **The bijection `β_{h,i}` on the word RAM** (refines `betaF`): `bt_exec` with the second index
the factor index `hi = factorIndex OM Ts gR h i` (as computed by `AltFactorsW.factorPerm`). The
program sets `bFlag = 1` iff `betaF OM OQ Ts gR h i` is some `g`, and then writes `g ω` at
`res + ω` for `ω < tᵢ = repDeg OQ S̃ᵢ gR`. -/
theorem betaF_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (96 + bk CM CQ)) {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR : List (Equiv.Perm (Fin N))} {h : Equiv.Perm (Fin N)} (i : Fin Ts.length)
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hh : PermAt w x.mem (x.regs ph) h f) (hhi : PermAt w x.mem (x.regs pHi) h⁻¹ f)
    (hi : x.regs ii = i) (hj : x.regs jj = factorIndex OM Ts gR h i)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L) (hfit : Fits w (f + btAlloc CM CQ N L)) :
    ∃ y, ExecWithin w (btCode CM CQ) x y (btTime CM CQ N L) ∧
      (betaF OM OQ Ts gR h i = none → y.regs bFlag = 0) ∧
      (∀ g, betaF OM OQ Ts gR h i = some g →
        y.regs bFlag = 1 ∧ ∀ ω : Fin (repDeg OQ (factorGens Ts gR i) gR),
          y.mem (y.regs res + ω) = g ω) ∧
      f ≤ y.regs res ∧ y.regs res + repDeg OQ (factorGens Ts gR i) gR ≤ y.regs frontier ∧
      y.regs frontier ≤ f + btAlloc CM CQ N L ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs one = 1 ∧ (∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → y.regs q = x.regs q) ∧
      y.regs jj = x.regs jj :=
  bt_exec CM CQ hw x i (factorIndex OM Ts gR h i) hf hbeta hhalf hT hR hh hhi hi hj hL hfit

/-- **The bijection `β_{h,i}` on renamed registers** (`bt_exec` for any second index `j`). -/
theorem bt_exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r' w : ℕ}
    (g' : Fin (96 + bk CM CQ) → Fin r') (hg : g'.Injective) (hw : 2 ≤ w) (x : Data r')
    {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} (i j : Fin Ts.length) (hf : x.regs (g' frontier) = f)
    (hbeta : x.regs (g' beta) = radix w) (hhalf : x.regs (g' half) = w / 2)
    (hT : PermListListAt w x.mem (x.regs (g' pT)) Ts f)
    (hR : PermListAt w x.mem (x.regs (g' pR)) gR f) (hh : PermAt w x.mem (x.regs (g' ph)) h f)
    (hhi : PermAt w x.mem (x.regs (g' pHi)) h⁻¹ f) (hi : x.regs (g' ii) = i)
    (hj : x.regs (g' jj) = j) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + btAlloc CM CQ N L)) :
    ∃ y, ExecWithin w ((btCode CM CQ).rename g') x y (btTime CM CQ N L) ∧
      (betaSearch (repImgs OQ (factorGens Ts gR i) gR)
          (conjImgs OM OQ (factorGens Ts gR i) (factorGens Ts gR j) gR h) = none →
        y.regs (g' bFlag) = 0) ∧
      (∀ g, betaSearch (repImgs OQ (factorGens Ts gR i) gR)
          (conjImgs OM OQ (factorGens Ts gR i) (factorGens Ts gR j) gR h) = some g →
        y.regs (g' bFlag) = 1 ∧ ∀ ω : Fin (repDeg OQ (factorGens Ts gR i) gR),
          y.mem (y.regs (g' res) + ω) = g ω) ∧
      f ≤ y.regs (g' res) ∧
      y.regs (g' res) + repDeg OQ (factorGens Ts gR i) gR ≤ y.regs (g' frontier) ∧
      y.regs (g' frontier) ≤ f + btAlloc CM CQ N L ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g' one) = 1 ∧
      (∀ q : Fin (96 + bk CM CQ), q.val < 13 → q ≠ one → y.regs (g' q) = x.regs (g' q)) ∧
      y.regs (g' jj) = x.regs (g' jj) ∧ ∀ k, (∀ k', g' k' ≠ k) → y.regs k = x.regs k := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (bt_exec CM CQ hw (x.comap g') i j hf hbeta hhalf hT hR hh hhi hi
      hj hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-! #### The action on `Ω_A` (`altActionF`) -/

/-- The embedding of the shared register file `Fin (96 + K)` into the file of `acCode`, above its
`32` own registers: register `j` is register `32 + j`. -/
def ebank {K : ℕ} (j : Fin (96 + K)) : Fin (32 + (96 + K)) := ⟨32 + j.val, by have := j.2; omega⟩

/-- The embedding is injective. -/
theorem ebank_injective {K : ℕ} : (ebank (K := K)).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [ebank] at this
  exact Fin.ext (by omega)

/-- The embedding avoids the own registers. -/
theorem ebank_ne {K : ℕ} (j : Fin (96 + K)) (q : Fin (32 + (96 + K))) (hq : q.val < 32) :
    ebank j ≠ q := by
  intro e
  have := congrArg Fin.val e
  simp only [ebank] at this
  omega

/-- `PermInv` in the fixed bank of the embedded file. -/
def eb12 {K : ℕ} (j : Fin 12) : Fin (32 + (96 + K)) := ebank (bank12 j)
/-- `PermOfFunW` in the fixed bank of the embedded file. -/
def eb13 {K : ℕ} (j : Fin 13) : Fin (32 + (96 + K)) := ebank (bank13 j)

/-- The embedded bank of `PermInv` is injective. -/
theorem eb12_injective {K : ℕ} : (eb12 (K := K)).Injective := fun _ _ e =>
  fbank_injective _ (ebank_injective e)

/-- The embedded bank of `PermOfFunW` is injective. -/
theorem eb13_injective {K : ℕ} : (eb13 (K := K)).Injective := fun _ _ e =>
  fbank_injective _ (ebank_injective e)

/-- The embedded bank of `PermInv` avoids the own registers. -/
theorem eb12_ne {K : ℕ} (j : Fin 12) (q : Fin (32 + (96 + K))) (hq : q.val < 32) : eb12 j ≠ q :=
  ebank_ne _ q hq

/-- The embedded bank of `PermOfFunW` avoids the own registers. -/
theorem eb13_ne {K : ℕ} (j : Fin 13) (q : Fin (32 + (96 + K))) (hq : q.val < 32) : eb13 j ≠ q :=
  ebank_ne _ q hq

/-- Constant one. -/
abbrev zO {K : ℕ} : Fin (32 + (96 + K)) := ⟨0, by omega⟩
/-- Constant zero. -/
abbrev zZ {K : ℕ} : Fin (32 + (96 + K)) := ⟨1, by omega⟩
/-- The address of `h⁻¹`. -/
abbrev zHi {K : ℕ} : Fin (32 + (96 + K)) := ⟨2, by omega⟩
/-- The address of the table of factor indices. -/
abbrev zFI {K : ℕ} : Fin (32 + (96 + K)) := ⟨3, by omega⟩
/-- The address of the degree table. -/
abbrev zDeg {K : ℕ} : Fin (32 + (96 + K)) := ⟨4, by omega⟩
/-- The address of the offset table. -/
abbrev zOff {K : ℕ} : Fin (32 + (96 + K)) := ⟨5, by omega⟩
/-- The number of factors. -/
abbrev zK {K : ℕ} : Fin (32 + (96 + K)) := ⟨6, by omega⟩
/-- The size `altTotal` of `Ω_A`. -/
abbrev zTot {K : ℕ} : Fin (32 + (96 + K)) := ⟨7, by omega⟩
/-- The address of the function table. -/
abbrev zFb {K : ℕ} : Fin (32 + (96 + K)) := ⟨8, by omega⟩
/-- The frontier after the function table. -/
abbrev zF0 {K : ℕ} : Fin (32 + (96 + K)) := ⟨9, by omega⟩
/-- The factor index `i` (outer loop index). -/
abbrev zI {K : ℕ} : Fin (32 + (96 + K)) := ⟨10, by omega⟩
/-- The factor index `hi`. -/
abbrev zJ {K : ℕ} : Fin (32 + (96 + K)) := ⟨11, by omega⟩
/-- The block size of `i`. -/
abbrev zTi {K : ℕ} : Fin (32 + (96 + K)) := ⟨12, by omega⟩
/-- The offset of `i`. -/
abbrev zOi {K : ℕ} : Fin (32 + (96 + K)) := ⟨13, by omega⟩
/-- The block size of `hi`. -/
abbrev zTj {K : ℕ} : Fin (32 + (96 + K)) := ⟨14, by omega⟩
/-- The offset of `hi`. -/
abbrev zOj {K : ℕ} : Fin (32 + (96 + K)) := ⟨15, by omega⟩
/-- The point `ω` (inner loop index). -/
abbrev zW {K : ℕ} : Fin (32 + (96 + K)) := ⟨16, by omega⟩
/-- The address of the table of `β`. -/
abbrev zB {K : ℕ} : Fin (32 + (96 + K)) := ⟨17, by omega⟩
/-- `1` iff the β-search succeeded. -/
abbrev zFl {K : ℕ} : Fin (32 + (96 + K)) := ⟨18, by omega⟩
/-- The value written. -/
abbrev zV {K : ℕ} : Fin (32 + (96 + K)) := ⟨19, by omega⟩
/-- Address scratch. -/
abbrev zA {K : ℕ} : Fin (32 + (96 + K)) := ⟨20, by omega⟩
/-- Output: the address of the permutation. -/
abbrev zRes {K : ℕ} : Fin (32 + (96 + K)) := ⟨21, by omega⟩

/-- Embedded `pT` (input; `= ebank pT`). -/
abbrev uT {K : ℕ} : Fin (32 + (96 + K)) := ⟨32, by omega⟩
/-- Embedded `pR` (input). -/
abbrev uR {K : ℕ} : Fin (32 + (96 + K)) := ⟨33, by omega⟩
/-- Embedded `ph` (input). -/
abbrev uH {K : ℕ} : Fin (32 + (96 + K)) := ⟨34, by omega⟩
/-- Embedded `nn` (input). -/
abbrev uN {K : ℕ} : Fin (32 + (96 + K)) := ⟨35, by omega⟩
/-- Embedded `beta` (input). -/
abbrev uBeta {K : ℕ} : Fin (32 + (96 + K)) := ⟨36, by omega⟩
/-- Embedded `half` (input). -/
abbrev uHalf {K : ℕ} : Fin (32 + (96 + K)) := ⟨37, by omega⟩
/-- Embedded `frontier`: the frontier. -/
abbrev uFr {K : ℕ} : Fin (32 + (96 + K)) := ⟨51, by omega⟩
/-- Embedded `pHi`. -/
abbrev uHi {K : ℕ} : Fin (32 + (96 + K)) := ⟨42, by omega⟩
/-- Embedded `ii`. -/
abbrev uII {K : ℕ} : Fin (32 + (96 + K)) := ⟨44, by omega⟩
/-- Embedded `jj`. -/
abbrev uJJ {K : ℕ} : Fin (32 + (96 + K)) := ⟨48, by omega⟩
/-- Embedded `tab`. -/
abbrev uTab {K : ℕ} : Fin (32 + (96 + K)) := ⟨40, by omega⟩
/-- Embedded `kk`. -/
abbrev uKk {K : ℕ} : Fin (32 + (96 + K)) := ⟨41, by omega⟩
/-- Embedded `res`. -/
abbrev uRes {K : ℕ} : Fin (32 + (96 + K)) := ⟨52, by omega⟩
/-- Embedded `bFlag`. -/
abbrev uFl {K : ℕ} : Fin (32 + (96 + K)) := ⟨78, by omega⟩
/-- `PermInv.pa` in the embedded fixed bank. -/
abbrev uiPa {K : ℕ} : Fin (32 + (96 + K)) := ⟨80, by omega⟩
/-- `PermInv.frontier` in the embedded fixed bank. -/
abbrev uiFr {K : ℕ} : Fin (32 + (96 + K)) := ⟨82, by omega⟩
/-- `PermInv.res` in the embedded fixed bank. -/
abbrev uiRes {K : ℕ} : Fin (32 + (96 + K)) := ⟨83, by omega⟩
/-- `PermOfFunW.pa` in the embedded fixed bank. -/
abbrev upPa {K : ℕ} : Fin (32 + (96 + K)) := ⟨80, by omega⟩
/-- `PermOfFunW.nn` in the embedded fixed bank. -/
abbrev upNn {K : ℕ} : Fin (32 + (96 + K)) := ⟨81, by omega⟩
/-- `PermOfFunW.frontier` in the embedded fixed bank. -/
abbrev upFr {K : ℕ} : Fin (32 + (96 + K)) := ⟨82, by omega⟩
/-- `PermOfFunW.res` in the embedded fixed bank. -/
abbrev upRes {K : ℕ} : Fin (32 + (96 + K)) := ⟨83, by omega⟩

/-- `PermInv` in the embedded fixed bank. -/
def uInvCode {K : ℕ} : Code .standard (32 + (96 + K)) := PermInv.program.rename eb12
/-- `PermOfFunW` in the embedded fixed bank. -/
def uPofCode {K : ℕ} : Code .standard (32 + (96 + K)) := PermOfFunW.program.rename eb13
/-- `AltFactorsW.factorPerm` embedded. -/
def uFpCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := (factorPerm CM CQ).rename ebank
/-- `AltFactorsW.altIdx` embedded. -/
def uAiCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := (altIdx CM CQ).rename ebank
/-- `btCode` embedded. -/
def uBtCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := (btCode CM CQ).rename ebank

/-- **One point `ω` of the block of `i`**: the value `β_{h,i}(ω)` from the table when the search
succeeded (flag), otherwise `ω`; the entry `off(i) + ω` of the function table is `off(hi) + β(ω)`
if that lies in the block of `hi`, and `off(i) + ω` otherwise (`altF_altFun_val`). -/
def acInnerBody {K : ℕ} : Code .standard (32 + (96 + K)) := ram[
  if zFl = zO then [ zA ← zB + zW; zV ← *zA ] else [ zV ← zW ];
  if zV < zTj then [ zV ← zOj + zV ] else [ zV ← zOi + zW ];
  zA ← zFb + zOi; zA ← zA + zW; *zA ← zV; zW ← zW + zO ]

/-- All points of the block. -/
def acInner {K : ℕ} : Code .standard (32 + (96 + K)) := .loop (.lt zW zTi) acInnerBody

/-- The value written at the point `k` of the block, from the memory `m` at the start of the
inner loop: `β(k)` read at `Bt + k` when `fl = 1`, otherwise `k`, mapped as in `altF_altFun_val`. -/
def acVal (m : ℕ → ℕ) (Bt fl Tj Oj Oi : ℕ) (k : ℕ) : ℕ :=
  if (if fl = 1 then m (Bt + k) else k) < Tj then Oj + (if fl = 1 then m (Bt + k) else k)
  else Oi + k

/-- The invariant of the inner loop after `j` points, from the state `y₀` at its start. -/
def InInv {K : ℕ} (y₀ : Data (32 + (96 + K))) (Fb Oi Bt fl Tj Oj : ℕ) (j : ℕ)
    (y : Data (32 + (96 + K))) : Prop :=
  (∀ q : Fin (32 + (96 + K)), q ≠ zA → q ≠ zV → q ≠ zW → y.regs q = y₀.regs q) ∧
    (∀ k < j, y.mem (Fb + Oi + k) = acVal y₀.mem Bt fl Tj Oj Oi k) ∧
    ∀ a, ¬(Fb + Oi ≤ a ∧ a < Fb + Oi + j) → y.mem a = y₀.mem a

/-- One more point, from the value written. -/
theorem inInv_succ {K : ℕ} {y₀ y z : Data (32 + (96 + K))} {Fb Oi Bt fl Tj Oj k v : ℕ}
    (hy : InInv y₀ Fb Oi Bt fl Tj Oj k y) (hv : acVal y₀.mem Bt fl Tj Oj Oi k = v)
    (hz : z.mem = Function.update y.mem (Fb + Oi + k) v)
    (hr : ∀ q : Fin (32 + (96 + K)), q ≠ zA → q ≠ zV → q ≠ zW → z.regs q = y.regs q) :
    InInv y₀ Fb Oi Bt fl Tj Oj (k + 1) z := by
  obtain ⟨ykeep, ydone, yrest⟩ := hy
  obtain ⟨hc', hr'⟩ := prefix_write_step (z := z.mem) (e := acVal y₀.mem Bt fl Tj Oj Oi) ydone
    yrest (by rw [hz, hv])
  exact ⟨fun q h1 h2 h3 => (hr q h1 h2 h3).trans (ykeep q h1 h2 h3), hc', hr'⟩

/-- **One point of the inner loop.** -/
theorem in_step {K w : ℕ} {y₀ : Data (32 + (96 + K))} {Fb Oi Oj Tj Bt fl Ti T : ℕ}
    (hFb : y₀.regs zFb = Fb) (hOi : y₀.regs zOi = Oi) (hOj : y₀.regs zOj = Oj)
    (hTj : y₀.regs zTj = Tj) (hB : y₀.regs zB = Bt) (hfl : y₀.regs zFl = fl)
    (hO : y₀.regs zO = 1) (hBt : Fb + Oi + Ti ≤ Bt) (hOiT : Oi + Ti ≤ T) (hOjT : Oj + Tj ≤ T)
    (hfit1 : Fits w (Bt + Ti)) (hfit2 : Fits w (Fb + T)) (y : Data (32 + (96 + K)))
    (hy : InInv y₀ Fb Oi Bt fl Tj Oj (y.regs zW) y) (hlt : y.regs zW < Ti) :
    ∃ z, ExecWithin w acInnerBody y z 12 ∧ InInv y₀ Fb Oi Bt fl Tj Oj (y.regs zW + 1) z ∧
      z.regs zW = y.regs zW + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs zW = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have hy' := hy
  obtain ⟨ykeep, -, yrest⟩ := hy
  have yFb : y.regs zFb = Fb := (ykeep zFb (by simp) (by simp) (by simp)).trans hFb
  have yOi : y.regs zOi = Oi := (ykeep zOi (by simp) (by simp) (by simp)).trans hOi
  have yOj : y.regs zOj = Oj := (ykeep zOj (by simp) (by simp) (by simp)).trans hOj
  have yTj : y.regs zTj = Tj := (ykeep zTj (by simp) (by simp) (by simp)).trans hTj
  have yB : y.regs zB = Bt := (ykeep zB (by simp) (by simp) (by simp)).trans hB
  have yfl : y.regs zFl = fl := (ykeep zFl (by simp) (by simp) (by simp)).trans hfl
  have yO : y.regs zO = 1 := (ykeep zO (by simp) (by simp) (by simp)).trans hO
  have rB : y.mem (Bt + k) = y₀.mem (Bt + k) := yrest _ (by omega)
  have f1 : Fits w (Bt + k) := hfit1.of_le (by omega)
  have f2 : Fits w (Fb + Oi) := hfit2.of_le (by omega)
  have f3 : Fits w (Fb + Oi + k) := hfit2.of_le (by omega)
  have f4 : Fits w (k + 1) := hfit2.of_le (by omega)
  have f5 : Fits w (Oi + k) := hfit2.of_le (by omega)
  unfold acInnerBody
  by_cases hf1 : fl = 1
  · wram_exec [yfl, yO, hf1, yB, hk, rB, yTj, yOj, yOi, yFb]
    · refine ⟨inInv_succ hy' (v := Oj + y₀.mem (Bt + k)) ?_ (by wram_simp)
        (fun q h1 h2 h3 => by wram_simp), by wram_simp⟩
      simp only [acVal, ite_eq_left hf1, ite_eq_left hc]
    · refine ⟨inInv_succ hy' (v := Oi + k) ?_ (by wram_simp)
        (fun q h1 h2 h3 => by wram_simp), by wram_simp⟩
      simp only [acVal, ite_eq_left hf1, ite_eq_right hc]
  · wram_exec [yfl, yO, hf1, hk, yTj, yOj, yOi, yFb]
    · refine ⟨inInv_succ hy' (v := Oj + k) ?_ (by wram_simp)
        (fun q h1 h2 h3 => by wram_simp), by wram_simp⟩
      simp only [acVal, ite_eq_right hf1, ite_eq_left hc]
    · refine ⟨inInv_succ hy' (v := Oi + k) ?_ (by wram_simp)
        (fun q h1 h2 h3 => by wram_simp), by wram_simp⟩
      simp only [acVal, ite_eq_right hf1, ite_eq_right hc]

/-- **One alternating factor `i`**: its factor index `hi`, the block sizes and offsets of `i` and
`hi` from the tables, the bijection `β_{h,i}` (`btCode`, with the frontier at `F0`), and the block
of `i` of the function table (`acInner`). -/
def acFactor (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := ram[
  zA ← zFI + zI; zJ ← *zA; zA ← zDeg + zJ; zTj ← *zA; zA ← zOff + zI; zOi ← *zA;
  zA ← zOff + zJ; zOj ← *zA;
  uII ← zI; uJJ ← zJ; uHi ← zHi; ⟪uBtCode CM CQ⟫; zB ← uRes; zFl ← uFl;
  zW ← #0; ⟪acInner⟫ ]

/-- The instruction bound of `acFactor`: the bijection and at most `Q` points. -/
def facTime (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N L : ℕ) : ℕ :=
  btTime CM CQ N L + 14 * citedPolyBound CQ.c (N + 2 * L) + 30

set_option maxHeartbeats 1000000 in
/-- **One alternating factor on the word RAM**: the block of `i` of the function table at `Fb`
receives the values of `altFun` (`altF_altFun_val`, the values of `β_{h,i}` from `betaF_exec`);
nothing else below `F0` changes. -/
theorem fac_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (32 + (96 + bk CM CQ))) {N L F0 Fb T1 T2 Hp : ℕ}
    {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} (I : ℕ) (hI : I < Ts.length)
    (hd : altDeg OM OQ Ts gR ⟨I, hI⟩ ≠ 0)
    (hzI : y.regs zI = I) (hzO : y.regs zO = 1) (hzFI : y.regs zFI = T1)
    (hzDeg : y.regs zDeg = T2) (hzOff : y.regs zOff = T2 + Ts.length) (hzFb : y.regs zFb = Fb)
    (hzHi : y.regs zHi = Hp) (hzTi : y.regs zTi = altDeg OM OQ Ts gR ⟨I, hI⟩)
    (hfr : y.regs uFr = F0) (hbeta : y.regs uBeta = radix w) (hhalf : y.regs uHalf = w / 2)
    (htab1 : ∀ i : Fin Ts.length, y.mem (T1 + i) = factorIndex OM Ts gR h i)
    (hdeg : ∀ i : Fin Ts.length, y.mem (T2 + i) = altDeg OM OQ Ts gR i)
    (hoff : ∀ j ≤ Ts.length,
      y.mem (T2 + Ts.length + j) = ((List.ofFn (altDeg OM OQ Ts gR)).take j).sum)
    (hT : PermListListAt w y.mem (y.regs uT) Ts F0) (hR : PermListAt w y.mem (y.regs uR) gR F0)
    (hh : PermAt w y.mem (y.regs uH) h F0) (hhi : PermAt w y.mem Hp h⁻¹ F0)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hF0 : Fb + altTotal OM OQ Ts gR ≤ F0) (hT1 : T1 + Ts.length ≤ F0)
    (hT2 : T2 + 2 * Ts.length + 1 ≤ F0) (hfit : Fits w (F0 + btAlloc CM CQ N L)) :
    ∃ z, ExecWithin w (acFactor CM CQ) y z (facTime CM CQ N L) ∧
      (∀ ω : Fin (altDeg OM OQ Ts gR ⟨I, hI⟩),
        z.mem (Fb + ((List.ofFn (altDeg OM OQ Ts gR)).take I).sum + ω) =
          altFun OM OQ Ts gR h (finSigmaFinEquiv ⟨⟨I, hI⟩, ω⟩)) ∧
      (∀ a < F0, ¬(Fb + ((List.ofFn (altDeg OM OQ Ts gR)).take I).sum ≤ a ∧
          a < Fb + ((List.ofFn (altDeg OM OQ Ts gR)).take I).sum + altDeg OM OQ Ts gR ⟨I, hI⟩) →
        z.mem a = y.mem a) ∧
      (∀ q : Fin (32 + (96 + bk CM CQ)), q.val < 11 → z.regs q = y.regs q) ∧
      (∀ q : Fin (96 + bk CM CQ), q.val < 6 → z.regs (ebank q) = y.regs (ebank q)) := by
  obtain ⟨Oi, hOi⟩ : ∃ v, ((List.ofFn (altDeg OM OQ Ts gR)).take I).sum = v := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, factorIndex OM Ts gR h ⟨I, hI⟩ = J := ⟨_, rfl⟩
  obtain ⟨Oj, hOj⟩ : ∃ v, ((List.ofFn (altDeg OM OQ Ts gR)).take J).sum = v := ⟨_, rfl⟩
  obtain ⟨Ti, hTi⟩ : ∃ v, altDeg OM OQ Ts gR ⟨I, hI⟩ = v := ⟨_, rfl⟩
  obtain ⟨Tj, hTj⟩ : ∃ v, altDeg OM OQ Ts gR J = v := ⟨_, rfl⟩
  rw [hTi] at hzTi
  have hJlt := J.2
  have hTot := altF_altTotal_eq OM OQ Ts gR
  have hsI := altF_sum_take_succ (altDeg OM OQ Ts gR) hI
  have hsJ := altF_sum_take_succ (altDeg OM OQ Ts gR) hJlt
  have hmI := altF3_sum_take_mono (altDeg OM OQ Ts gR) (show I + 1 ≤ Ts.length by omega)
  have hmJ := altF3_sum_take_mono (altDeg OM OQ Ts gR) (show (J : ℕ) + 1 ≤ Ts.length by omega)
  have hJe : (⟨(J : ℕ), hJlt⟩ : Fin Ts.length) = J := rfl
  rw [hJe] at hsJ
  have hOiT : Oi + Ti ≤ altTotal OM OQ Ts gR := by omega
  have hOjT : Oj + Tj ≤ altTotal OM OQ Ts gR := by omega
  have hTiQ : Ti ≤ citedPolyBound CQ.c (N + 2 * L) := by rw [← hTi]; exact altDeg_le CQ hL _
  have hdeq : Ti = repDeg OQ (factorGens Ts gR ⟨I, hI⟩) gR := by
    rw [← hTi]; exact altF3_altDeg_eq_of_ne OM OQ Ts gR ⟨I, hI⟩ hd
  have r1 : y.mem (T1 + I) = J := by rw [← hJ]; exact htab1 ⟨I, hI⟩
  have r2 : y.mem (T2 + (J : ℕ)) = Tj := by rw [← hTj]; exact hdeg J
  have r3 : y.mem (T2 + Ts.length + I) = Oi := by rw [← hOi]; exact hoff I hI.le
  have r4 : y.mem (T2 + Ts.length + (J : ℕ)) = Oj := by rw [← hOj]; exact hoff J hJlt.le
  have hbA := btAlloc CM CQ N L
  have f1 : Fits w (T1 + I) := hfit.of_le (by omega)
  have f2 : Fits w (T2 + (J : ℕ)) := hfit.of_le (by omega)
  have f3 : Fits w (T2 + Ts.length) := hfit.of_le (by omega)
  have f4 : Fits w (T2 + Ts.length + I) := hfit.of_le (by omega)
  have f5 : Fits w (T2 + Ts.length + (J : ℕ)) := hfit.of_le (by omega)
  unfold acFactor
  wram_exec [hzFI, hzI, r1, hzDeg, r2, hzOff, r3, r4, hzHi]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have a1 : y₁.regs uFr = F0 := by subst hy₁; wram_simp [hfr]
  have a2 : y₁.regs uBeta = radix w := by subst hy₁; wram_simp [hbeta]
  have a3 : y₁.regs uHalf = w / 2 := by subst hy₁; wram_simp [hhalf]
  have a4 : PermListListAt w y₁.mem (y₁.regs uT) Ts F0 := by
    rw [em₁]; subst hy₁; wram_simp; exact hT
  have a5 : PermListAt w y₁.mem (y₁.regs uR) gR F0 := by rw [em₁]; subst hy₁; wram_simp; exact hR
  have a6 : PermAt w y₁.mem (y₁.regs uH) h F0 := by rw [em₁]; subst hy₁; wram_simp; exact hh
  have a7 : PermAt w y₁.mem (y₁.regs uHi) h⁻¹ F0 := by rw [em₁]; subst hy₁; wram_simp; exact hhi
  have a8 : y₁.regs uII = I := by subst hy₁; wram_simp
  have a9 : y₁.regs uJJ = factorIndex OM Ts gR h ⟨I, hI⟩ := by subst hy₁; wram_simp [hJ]
  wram_call (betaF_exec CM CQ hw (y₁.comap ebank) (N := N) (f := F0) (L := L) (Ts := Ts)
      (gR := gR) (h := h) ⟨I, hI⟩ a1 a2 a3 a4 a5 a6 a7 a8 a9 hL hfit)
    renamed ebank_injective with z₁ ⟨⟨hnone₁, hsome₁, hres₁, hrf₁, hfr₁, hmem₁, -, hkeep₁, -⟩,
      hframe₁⟩
  obtain ⟨Bt, hBt⟩ : ∃ v, z₁.regs uRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, z₁.regs uFr = v := ⟨_, rfl⟩
  obtain ⟨fl, hfl⟩ : ∃ v, z₁.regs uFl = v := ⟨_, rfl⟩
  have hres₁' : F0 ≤ Bt := by rw [← hBt]; exact hres₁
  have hrf₁' : Bt + Ti ≤ F₁ := by rw [← hBt, ← hF₁, hdeq]; exact hrf₁
  have hfr₁' : F₁ ≤ F0 + btAlloc CM CQ N L := by rw [← hF₁]; exact hfr₁
  have k₁ : ∀ q : Fin (32 + (96 + bk CM CQ)), q.val < 32 → z₁.regs q = y₁.regs q :=
    fun q hq => hframe₁ q fun j' => ebank_ne _ q hq
  have m₁ : ∀ a < F0, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁keep : ∀ q : Fin (32 + (96 + bk CM CQ)), q.val < 11 → z₁.regs q = y.regs q := by
    intro q hq
    rw [k₁ q (by omega)]
    subst hy₁
    wram_simp
  have z₁e : ∀ q : Fin (96 + bk CM CQ), q.val < 6 → z₁.regs (ebank q) = y.regs (ebank q) := by
    intro q hq
    rw [hkeep₁ q (by omega) (by intro e; subst e; simp at hq)]
    have hne1 : ebank q ≠ uII := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    have hne2 : ebank q ≠ uJJ := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    have hne3 : ebank q ≠ uHi := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    have hne4 : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → ebank q ≠ r :=
      fun r hr => ebank_ne q r hr
    subst hy₁
    wram_simp
  have z₁Fb : z₁.regs zFb = Fb := (z₁keep zFb (by simp)).trans hzFb
  have z₁O : z₁.regs zO = 1 := (z₁keep zO (by simp)).trans hzO
  have z₁Ti : z₁.regs zTi = Ti := by rw [k₁ zTi (by simp)]; subst hy₁; wram_simp [hzTi]
  have z₁Oi : z₁.regs zOi = Oi := by rw [k₁ zOi (by simp)]; subst hy₁; wram_simp
  have z₁Oj : z₁.regs zOj = Oj := by rw [k₁ zOj (by simp)]; subst hy₁; wram_simp
  have z₁Tj : z₁.regs zTj = Tj := by rw [k₁ zTj (by simp)]; subst hy₁; wram_simp
  have hfitB : Fits w (Bt + Ti) := hfit.of_le (by omega)
  have hfitT : Fits w (Fb + altTotal OM OQ Ts gR) := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  clear hframe₁ hmem₁ hres₁ hrf₁ hfr₁ hkeep₁
  wram_exec [hBt, hfl]
  refine WP.name fun y₂ hy₂ => ?_
  have hy₂w : y₂.regs zW = 0 := by subst hy₂; wram_simp
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  have hI₀ : InInv y₂ Fb Oi Bt fl Tj Oj (y₂.regs zW) y₂ := by
    rw [hy₂w]
    exact ⟨fun q _ _ _ => rfl, fun k hk => absurd hk (by omega), fun a _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨zk2, zdone2, zrest2⟩, -⟩ := ExecWithin.loop_count (index := zW)
    (limit := zTi) (body := acInnerBody) (InInv y₂ Fb Oi Bt fl Tj Oj)
    (fun u hu => (hu.1 zTi (by simp) (by simp) (by simp)).trans
      (by subst hy₂; wram_simp [z₁Ti]))
    (in_step (T := altTotal OM OQ Ts gR) (Ti := Ti) (by subst hy₂; wram_simp [z₁Fb])
      (by subst hy₂; wram_simp [z₁Oi]) (by subst hy₂; wram_simp [z₁Oj])
      (by subst hy₂; wram_simp [z₁Tj]) (by subst hy₂; wram_simp)
      (by subst hy₂; wram_simp) (by subst hy₂; wram_simp [z₁O]) (by omega) hOiT hOjT
      hfitB hfitT)
    (by omega) hI₀
  rw [hy₂w, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ?_
  have hval : ∀ ω : Fin (altDeg OM OQ Ts gR ⟨I, hI⟩),
      acVal z₁.mem Bt fl Tj Oj Oi ω = altFun OM OQ Ts gR h (finSigmaFinEquiv ⟨⟨I, hI⟩, ω⟩) := by
    intro ω
    have hω' : (ω : ℕ) < repDeg OQ (factorGens Ts gR ⟨I, hI⟩) gR := by
      rw [← hdeq, ← hTi]; exact ω.2
    rw [altF_altFun_val, hJ, hOj, hOi, hTj]
    cases hbf : betaF OM OQ Ts gR h ⟨I, hI⟩ with
    | none =>
      have hfl0 : fl = 0 := by rw [← hfl]; exact hnone₁ hbf
      rw [altF3_betaVal_of_none OM OQ Ts gR h ⟨I, hI⟩ hbf]
      simp only [acVal, hfl0, zero_ne_one, ite_false]
    | some g =>
      obtain ⟨hfl1, hg⟩ := hsome₁ g hbf
      have hfl1' : fl = 1 := by rw [← hfl]; exact hfl1
      rw [altF3_betaVal_of_some OM OQ Ts gR h ⟨I, hI⟩ hbf hω']
      have hgω : z₁.mem (Bt + (ω : ℕ)) = g ⟨ω, hω'⟩ := by
        have := hg ⟨ω, hω'⟩
        rw [← hBt]
        exact this
      simp only [acVal, hfl1', ite_true, hgω]
  refine ⟨by unfold facTime; omega, fun ω => ?_, fun a ha hout => ?_, fun q hq => ?_,
    fun q hq => ?_⟩
  · rw [hOi, zdone2 ω (by rw [← hTi]; exact ω.2), em₂]
    exact hval ω
  · rw [zrest2 a (by rw [hOi, hTi] at hout; exact hout), em₂, m₁ a ha]
  · rw [zk2 q (by intro e; subst e; simp at hq) (by intro e; subst e; simp at hq)
      (by intro e; subst e; simp at hq)]
    subst hy₂
    wram_simp
    exact z₁keep q hq
  · have hne4 : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → ebank q ≠ r :=
      fun r hr => ebank_ne q r hr
    rw [zk2 (ebank q) (hne4 _ (by simp)) (hne4 _ (by simp)) (hne4 _ (by simp))]
    subst hy₂
    wram_simp
    exact z₁e q hq

/-- **One factor `i`** of the outer loop: the frontier reset to `F0`, and the block of `i` filled
(`acFactor`) unless it is empty. -/
def acBody (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := ram[
  uFr ← zF0; zA ← zDeg + zI; zTi ← *zA;
  if zTi = zZ then [ zA ← zA ] else [ ⟪acFactor CM CQ⟫ ]; zI ← zI + zO ]

/-- All factors. -/
def acLoop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := .loop (.lt zI zK) (acBody CM CQ)

/-- The invariant of the outer loop after the factors `i < I`, from the state `y₀` at its start:
the constants and the inputs are unchanged, memory below the function table `Fb` is unchanged, and
the blocks of the factors `i < I` hold the values of `altFun`. -/
def AcInv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ)
    (y₀ : Data (32 + (96 + bk CM CQ))) {N : ℕ} (Ts : List (List (Equiv.Perm (Fin N))))
    (gR : List (Equiv.Perm (Fin N))) (h : Equiv.Perm (Fin N)) (Fb : ℕ) (I : ℕ)
    (y : Data (32 + (96 + bk CM CQ))) : Prop :=
  (∀ q : Fin (32 + (96 + bk CM CQ)), q.val < 10 → y.regs q = y₀.regs q) ∧
    (∀ q : Fin (96 + bk CM CQ), q.val < 6 → y.regs (ebank q) = y₀.regs (ebank q)) ∧
    (∀ a < Fb, y.mem a = y₀.mem a) ∧
    ∀ i < I, ∀ (hi : i < Ts.length) (ω : Fin (altDeg OM OQ Ts gR ⟨i, hi⟩)),
      y.mem (Fb + ((List.ofFn (altDeg OM OQ Ts gR)).take i).sum + ω) =
        altFun OM OQ Ts gR h (finSigmaFinEquiv ⟨⟨i, hi⟩, ω⟩)

/-- **One factor of the outer loop**: the invariant `AcInv` advances by one factor. -/
theorem ac_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    {y₀ : Data (32 + (96 + bk CM CQ))} {N L F0 Fb T1 T2 Hp : ℕ}
    {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} (hzO : y₀.regs zO = 1) (hzZ : y₀.regs zZ = 0)
    (hzHi : y₀.regs zHi = Hp) (hzFI : y₀.regs zFI = T1) (hzDeg : y₀.regs zDeg = T2)
    (hzOff : y₀.regs zOff = T2 + Ts.length) (hzFb : y₀.regs zFb = Fb) (hzF0 : y₀.regs zF0 = F0)
    (hbeta : y₀.regs uBeta = radix w) (hhalf : y₀.regs uHalf = w / 2)
    (htab1 : ∀ i : Fin Ts.length, y₀.mem (T1 + i) = factorIndex OM Ts gR h i)
    (hdeg : ∀ i : Fin Ts.length, y₀.mem (T2 + i) = altDeg OM OQ Ts gR i)
    (hoff : ∀ j ≤ Ts.length,
      y₀.mem (T2 + Ts.length + j) = ((List.ofFn (altDeg OM OQ Ts gR)).take j).sum)
    (hT : PermListListAt w y₀.mem (y₀.regs uT) Ts Fb)
    (hR : PermListAt w y₀.mem (y₀.regs uR) gR Fb) (hh : PermAt w y₀.mem (y₀.regs uH) h Fb)
    (hhi : PermAt w y₀.mem Hp h⁻¹ Fb) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hF0 : Fb + altTotal OM OQ Ts gR = F0) (hT1 : T1 + Ts.length ≤ Fb)
    (hT2 : T2 + 2 * Ts.length + 1 ≤ Fb) (hfit : Fits w (F0 + btAlloc CM CQ N L))
    (y : Data (32 + (96 + bk CM CQ))) (hy : AcInv CM CQ y₀ Ts gR h Fb (y.regs zI) y)
    (hlt : y.regs zI < Ts.length) :
    ∃ z, ExecWithin w (acBody CM CQ) y z (facTime CM CQ N L + 10) ∧
      AcInv CM CQ y₀ Ts gR h Fb (y.regs zI + 1) z ∧ z.regs zI = y.regs zI + 1 := by
  obtain ⟨I, hI⟩ : ∃ I, y.regs zI = I := ⟨_, rfl⟩
  rw [hI] at hy hlt ⊢
  obtain ⟨ykeep, yE, ymem, ytab⟩ := hy
  have yO : y.regs zO = 1 := (ykeep zO (by simp)).trans hzO
  have yZ : y.regs zZ = 0 := (ykeep zZ (by simp)).trans hzZ
  have yDeg : y.regs zDeg = T2 := (ykeep zDeg (by simp)).trans hzDeg
  have yF0 : y.regs zF0 = F0 := (ykeep zF0 (by simp)).trans hzF0
  have rdeg : y.mem (T2 + I) = altDeg OM OQ Ts gR ⟨I, hlt⟩ := by
    rw [ymem _ (by omega)]; exact hdeg ⟨I, hlt⟩
  have hTot := altF_altTotal_eq OM OQ Ts gR
  have fI : Fits w (T2 + I) := hfit.of_le (by omega)
  have fI1 : Fits w (I + 1) := hfit.of_le (by omega)
  unfold acBody
  by_cases hd : altDeg OM OQ Ts gR ⟨I, hlt⟩ = 0
  · wram_exec [yF0, yDeg, hI, rdeg, hd, yZ, yO]
    refine ⟨⟨fun q hq => ?_, fun q hq => ?_, fun a ha => ?_, fun i hi hi' ω => ?_⟩, by wram_simp⟩
    · wram_simp; exact ykeep q hq
    · have hne : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → ebank q ≠ r :=
        fun r hr => ebank_ne q r hr
      have hne1 : ebank q ≠ uFr := fun e => by
        have := congrArg Fin.val e; simp [ebank] at this; omega
      wram_simp; exact yE q hq
    · wram_simp; exact ymem a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · wram_simp; exact ytab i hi hi' ω
      · have := ω.2
        simp only [hd] at this
        omega
  · wram_exec [yF0, yDeg, hI, rdeg, hd, yZ, yO]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have m₀ : ∀ a < Fb, y₁.mem a = y₀.mem a := fun a ha => by rw [em₁, ymem a ha]
    have yT : y.regs uT = y₀.regs uT := yE pT (by simp)
    have yR : y.regs uR = y₀.regs uR := yE pR (by simp)
    have yH : y.regs uH = y₀.regs uH := yE ph (by simp)
    have yB : y.regs uBeta = y₀.regs uBeta := yE beta (by simp)
    have yHf : y.regs uHalf = y₀.regs uHalf := yE half (by simp)
    wram_call (fac_exec CM CQ hw y₁ (N := N) (L := L) (F0 := F0) (Fb := Fb) (T1 := T1) (T2 := T2)
        (Hp := Hp) (Ts := Ts) (gR := gR) (h := h) I hlt hd
        (by subst hy₁; wram_simp [hI]) (by subst hy₁; wram_simp [yO])
        (by subst hy₁; wram_simp; rw [ykeep zFI (by simp)]; exact hzFI)
        (by subst hy₁; wram_simp [yDeg])
        (by subst hy₁; wram_simp; rw [ykeep zOff (by simp)]; exact hzOff)
        (by subst hy₁; wram_simp; rw [ykeep zFb (by simp)]; exact hzFb)
        (by subst hy₁; wram_simp; rw [ykeep zHi (by simp)]; exact hzHi)
        (by subst hy₁; wram_simp)
        (by subst hy₁; wram_simp [yF0])
        (by subst hy₁; wram_simp [yB, hbeta])
        (by subst hy₁; wram_simp [yHf, hhalf])
        (fun i => by rw [m₀ _ (by have := i.2; omega)]; exact htab1 i)
        (fun i => by rw [m₀ _ (by have := i.2; omega)]; exact hdeg i)
        (fun j hj => by rw [m₀ _ (by omega)]; exact hoff j hj)
        (by rw [show y₁.regs uT = y₀.regs uT by subst hy₁; wram_simp [yT]]
            exact altF_permListListAt_mono (hT.mono_mem m₀) (by omega))
        (by rw [show y₁.regs uR = y₀.regs uR by subst hy₁; wram_simp [yR]]
            exact (hR.mono_mem m₀).mono (by omega))
        (by rw [show y₁.regs uH = y₀.regs uH by subst hy₁; wram_simp [yH]]
            exact (hh.mono_mem m₀).mono (by omega))
        ((hhi.mono_mem m₀).mono (by omega)) hL (by omega) (by omega) (by omega) hfit)
      with z₁ ⟨hblk, hrest, hkeep, hE⟩
    have z₁I : z₁.regs zI = I := by rw [hkeep zI (by simp)]; subst hy₁; wram_simp [hI]
    have z₁O : z₁.regs zO = 1 := by rw [hkeep zO (by simp)]; subst hy₁; wram_simp [yO]
    wram_exec [z₁I, z₁O]
    refine ⟨⟨fun q hq => ?_, fun q hq => ?_, fun a ha => ?_, fun i hi hi' ω => ?_⟩,
      by wram_simp⟩
    · wram_simp
      rw [hkeep q (by omega)]
      subst hy₁
      wram_simp
      exact ykeep q hq
    · have hne : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → ebank q ≠ r :=
        fun r hr => ebank_ne q r hr
      have hne1 : ebank q ≠ uFr := fun e => by
        have := congrArg Fin.val e; simp [ebank] at this; omega
      wram_simp
      rw [hE q hq]
      subst hy₁
      wram_simp
      exact yE q hq
    · wram_simp
      rw [hrest a (by omega) (by omega), em₁]
      exact ymem a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have hsi := altF_sum_take_succ (altDeg OM OQ Ts gR) hi'
        have hmi := altF3_sum_take_mono (altDeg OM OQ Ts gR) (show i + 1 ≤ I by omega)
        have hmI := altF3_sum_take_mono (altDeg OM OQ Ts gR) (show I + 1 ≤ Ts.length by omega)
        have hsI := altF_sum_take_succ (altDeg OM OQ Ts gR) hlt
        have hω := ω.2
        wram_simp
        rw [hrest _ (by omega) (by omega), em₁]
        exact ytab i hi hi' ω
      · wram_simp
        exact hblk ω

/-- **The combined action on `Ω_A`** (refines `altActionF`): `h⁻¹` (`PermInv`), the factor
indices (`AltFactorsW.factorPerm`), the degrees and offsets (`AltFactorsW.altIdx`), the function
table of `altFun` reserved at the frontier and filled block by block (`acLoop`, one `btCode` per
alternating factor), and its permutation (`PermOfFunW`). -/
def acCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (96 + bk CM CQ)) := ram[
  zO ← #1; zZ ← #0;
  uiPa ← uH; uiFr ← uFr; ⟪uInvCode⟫; zHi ← uiRes; uFr ← uiFr;
  ⟪uFpCode CM CQ⟫; zFI ← uTab; zK ← uKk;
  ⟪uAiCode CM CQ⟫; zDeg ← uTab; zOff ← zDeg + zK;
  zA ← zOff + zK; zTot ← *zA; zFb ← uFr; zA ← zFb + zTot; uFr ← zA; zF0 ← zA;
  zI ← #0; ⟪acLoop CM CQ⟫;
  upPa ← zFb; upNn ← zTot; upFr ← zF0; ⟪uPofCode⟫; zRes ← upRes; uFr ← upFr ]

/-- **The instruction bound of `acCode`** for `k` factors of degree `N` whose lists `Tsᵢ ++ gR` have
at most `L` entries: `h⁻¹`, the factor indices, the degrees and offsets, per factor one
`btCode` and at most `Q = (CQ.c (N + 2 L + 1))^CQ.c` points, and the permutation of a table of
`altTotal ≤ k Q` entries. -/
def acTime (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N k L : ℕ) : ℕ :=
  PermInv.time N + factorPermTime CM N k L + altIdxTime CM CQ N k L +
    k * (facTime CM CQ N L + 12) + PermOfFunW.time (k * citedPolyBound CQ.c (N + 2 * L)) + 30

/-- **The cells used by `acCode`**. -/
def acAlloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N k L : ℕ) : ℕ :=
  PermInv.alloc N + factorPermAlloc CM N k L + altIdxAlloc CM CQ N k L +
    k * citedPolyBound CQ.c (N + 2 * L) + btAlloc CM CQ N L +
    PermOfFunW.alloc (k * citedPolyBound CQ.c (N + 2 * L))

set_option maxHeartbeats 4000000 in
/-- **The combined action of Lemma 10 on `Ω_A` on the word RAM** (refines `altActionF`). With the
factor generators `Ts` at `uT` (`PermListListAt`), `gR` at `uR` (`PermListAt`) and `h` at `uH`
(`PermAt`), of degree `N` (in `uN`), below the frontier `f` (in `uFr`), every `Tsᵢ ++ gR` of at most
`L` entries, `radix w` in `uBeta`, `w / 2` in `uHalf` (these six registers are the embedded inputs
`pT, pR, ph, nn, beta, half` of the shared register file), and `f + acAlloc CM CQ N |Ts| L`
fitting a word, the program writes the permutation `altActionF OM OQ Ts gR h` of
`Fin (altTotal OM OQ Ts gR)` at the address in `zRes` (a fresh block in `[f, frontier)`), within
`acTime CM CQ N |Ts| L` instructions. Memory below `f` and the six inputs are unchanged. -/
theorem ac_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (96 + bk CM CQ))) {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR : List (Equiv.Perm (Fin N))} {h : Equiv.Perm (Fin N)} (hf : x.regs uFr = f)
    (hn : x.regs uN = N) (hbeta : x.regs uBeta = radix w) (hhalf : x.regs uHalf = w / 2)
    (hT : PermListListAt w x.mem (x.regs uT) Ts f) (hR : PermListAt w x.mem (x.regs uR) gR f)
    (hh : PermAt w x.mem (x.regs uH) h f) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + acAlloc CM CQ N Ts.length L)) :
    ∃ y, ExecWithin w (acCode CM CQ) x y (acTime CM CQ N Ts.length L) ∧
      PermAt w y.mem (y.regs zRes) (altActionF OM OQ Ts gR h) (y.regs uFr) ∧
      f ≤ y.regs zRes ∧ y.regs uFr ≤ f + acAlloc CM CQ N Ts.length L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (96 + bk CM CQ), q.val < 6 → y.regs (ebank q) = x.regs (ebank q) := by
  obtain ⟨Q, hQ⟩ : ∃ q, citedPolyBound CQ.c (N + 2 * L) = q := ⟨_, rfl⟩
  have hal : acAlloc CM CQ N Ts.length L = PermInv.alloc N + factorPermAlloc CM N Ts.length L +
      altIdxAlloc CM CQ N Ts.length L + Ts.length * Q + btAlloc CM CQ N L +
      PermOfFunW.alloc (Ts.length * Q) := by unfold acAlloc; rw [hQ]
  have hPI : PermInv.alloc N = N + 1 := rfl
  have hPF : ∀ n, PermOfFunW.alloc n = 2 * n + 1 := fun n => rfl
  have hAIa : 3 * Ts.length + 2 ≤ altIdxAlloc CM CQ N Ts.length L := by unfold altIdxAlloc; omega
  have hTot := altF_altTotal_eq OM OQ Ts gR
  have hTotQ : altTotal OM OQ Ts gR ≤ Ts.length * Q := by
    rw [hTot, ← hQ]; exact altSum_le (OM := OM) CQ hL Ts.length le_rfl
  have hTf := hT.1
  have hfr0 : f ≤ f := le_rfl
  have h1 : Fits w 1 := hfit.of_le (by rw [hal]; omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have fI : Fits w (f + PermInv.alloc N) := hfit.of_le (by rw [hal]; omega)
  unfold acCode
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermInv.exec (y₁.comap eb12) (σ := h) (f := f)
      (by show y₁.regs uiFr = f; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs uiPa) h f; rw [em₁]; subst hy₁; wram_simp; exact hh)
      fI)
    renamed eb12_injective with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have hres₁' : z₁.regs uiRes = f := hres₁
  have hP₁r : PermAt w z₁.mem f h⁻¹ (z₁.regs uiFr) := hP₁
  have hfr₁' : z₁.regs uiFr ≤ f + PermInv.alloc N := hfr₁
  obtain ⟨F1, hF1⟩ : ∃ v, f + N + 1 = v := ⟨_, rfl⟩
  have hfr₁e : z₁.regs uiFr = F1 := by have := hP₁r.1; rw [hPI] at hfr₁'; omega
  have hP₁' : PermAt w z₁.mem f h⁻¹ F1 := by rw [← hfr₁e]; exact hP₁r
  have k₁o : ∀ q : Fin (32 + (96 + bk CM CQ)), q.val < 32 → z₁.regs q = y₁.regs q :=
    fun q hq => hframe₁ q fun j => eb12_ne j q hq
  have k₁e : ∀ q : Fin (96 + bk CM CQ), q.val < 6 → z₁.regs (ebank q) = x.regs (ebank q) := by
    intro q hq
    rw [hframe₁ (ebank q) fun j e => by
      have := congrArg Fin.val e; simp [eb12, ebank, fbank] at this; omega]
    subst hy₁
    wram_simp
  have m₁ : ∀ a < f, z₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁O : z₁.regs zO = 1 := by rw [k₁o zO (by simp)]; subst hy₁; wram_simp
  have z₁Z : z₁.regs zZ = 0 := by rw [k₁o zZ (by simp)]; subst hy₁; wram_simp
  have z₁B : z₁.regs uBeta = radix w :=
    (k₁e beta (by simp) : z₁.regs uBeta = x.regs uBeta).trans hbeta
  have z₁Hf : z₁.regs uHalf = w / 2 :=
    (k₁e half (by simp) : z₁.regs uHalf = x.regs uHalf).trans hhalf
  have z₁T : z₁.regs uT = x.regs uT := k₁e pT (by simp)
  have z₁R : z₁.regs uR = x.regs uR := k₁e pR (by simp)
  have z₁H : z₁.regs uH = x.regs uH := k₁e ph (by simp)
  have z₁N : z₁.regs uN = N := (k₁e nn (by simp) : z₁.regs uN = x.regs uN).trans hn
  have fF : Fits w (F1 + factorPermAlloc CM N Ts.length L) := hfit.of_le (by rw [hal]; omega)
  clear hframe₁ hmem₁ hP₁ hfr₁ hres₁ hP₁r
  -- the factor indices
  wram_exec [hres₁', hfr₁e]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (factorPerm_exec CM CQ hw (y₂.comap ebank) (N := N) (f := F1) (L := L) (Ts := Ts)
      (gR := gR) (h := h)
      (by show y₂.regs uFr = F1; subst hy₂; wram_simp)
      (by show y₂.regs uBeta = radix w; subst hy₂; wram_simp [z₁B])
      (by show y₂.regs uHalf = w / 2; subst hy₂; wram_simp [z₁Hf])
      (by show PermListListAt w y₂.mem (y₂.regs uT) Ts F1; rw [em₂]; subst hy₂; wram_simp [z₁T]
          exact altF_permListListAt_mono (hT.mono_mem m₁) (by omega))
      (by show PermListAt w y₂.mem (y₂.regs uR) gR F1; rw [em₂]; subst hy₂; wram_simp [z₁R]
          exact (hR.mono_mem m₁).mono (by omega))
      (by show PermAt w y₂.mem (y₂.regs uH) h F1; rw [em₂]; subst hy₂; wram_simp [z₁H]
          exact (hh.mono_mem m₁).mono (by omega))
      hL fF)
    renamed ebank_injective with z₂ ⟨⟨htab₂, hP₂, hres₂, hfr₂, hmem₂, htabr₂, hkk₂, -, -, hkeep₂⟩,
      hframe₂⟩
  obtain ⟨F2, hF2⟩ : ∃ v, z₂.regs uFr = v := ⟨_, rfl⟩
  have hP₂r : F1 + Ts.length + 1 + Ts.length ≤ F2 := by
    have hp := hP₂.1
    have hr : F1 + Ts.length ≤ z₂.regs uRes := hres₂
    have hp' : z₂.regs uRes + 1 + Ts.length ≤ z₂.regs uFr := hp
    omega
  have hfr₂' : F2 ≤ F1 + factorPermAlloc CM N Ts.length L := by rw [← hF2]; exact hfr₂
  have htabr₂' : z₂.regs uTab = F1 := htabr₂
  have hkk₂' : z₂.regs uKk = Ts.length := hkk₂
  have k₂o : ∀ q : Fin (32 + (96 + bk CM CQ)), q.val < 32 → z₂.regs q = y₂.regs q :=
    fun q hq => hframe₂ q fun j => ebank_ne j q hq
  have m₂ : ∀ a < F1, z₂.mem a = z₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have z₂e : ∀ q : Fin (96 + bk CM CQ), q.val < 6 → z₂.regs (ebank q) = x.regs (ebank q) := by
    intro q hq
    rw [hkeep₂ q hq]
    have hne1 : ebank q ≠ uiPa := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    have hne2 : ebank q ≠ uiFr := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    have hne3 : ebank q ≠ uFr := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    have hne4 : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → ebank q ≠ r :=
      fun r hr => ebank_ne q r hr
    subst hy₂
    wram_simp
    exact k₁e q hq
  have z₂O : z₂.regs zO = 1 := by rw [k₂o zO (by simp)]; subst hy₂; wram_simp [z₁O]
  have z₂Z : z₂.regs zZ = 0 := by rw [k₂o zZ (by simp)]; subst hy₂; wram_simp [z₁Z]
  have z₂Hi : z₂.regs zHi = f := by rw [k₂o zHi (by simp)]; subst hy₂; wram_simp [hres₁']
  have m₂x : ∀ a < f, z₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), m₁ a ha]
  have fA : Fits w (F2 + altIdxAlloc CM CQ N Ts.length L) := hfit.of_le (by rw [hal]; omega)
  have z₂T : z₂.regs uT = x.regs uT := z₂e pT (by simp)
  have z₂R : z₂.regs uR = x.regs uR := z₂e pR (by simp)
  have z₂H : z₂.regs uH = x.regs uH := z₂e ph (by simp)
  have z₂N : z₂.regs uN = N := (z₂e nn (by simp) : z₂.regs uN = x.regs uN).trans hn
  have z₂B : z₂.regs uBeta = radix w :=
    (z₂e beta (by simp) : z₂.regs uBeta = x.regs uBeta).trans hbeta
  have z₂Hf : z₂.regs uHalf = w / 2 :=
    (z₂e half (by simp) : z₂.regs uHalf = x.regs uHalf).trans hhalf
  clear hframe₂ hmem₂ hres₂ hfr₂ htabr₂ hkk₂ hkeep₂
  -- the degrees and the offsets
  wram_exec [htabr₂', hkk₂']
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  wram_call (altIdx_exec CM CQ hw (y₃.comap ebank) (N := N) (f := F2) (L := L) (Ts := Ts)
      (gR := gR)
      (by show y₃.regs uFr = F2; subst hy₃; wram_simp [hF2])
      (by show y₃.regs uN = N; subst hy₃; wram_simp [z₂N])
      (by show y₃.regs uBeta = radix w; subst hy₃; wram_simp [z₂B])
      (by show y₃.regs uHalf = w / 2; subst hy₃; wram_simp [z₂Hf])
      (by show PermListListAt w y₃.mem (y₃.regs uT) Ts F2; rw [em₃]; subst hy₃; wram_simp [z₂T]
          exact altF_permListListAt_mono (hT.mono_mem m₂x) (by omega))
      (by show PermListAt w y₃.mem (y₃.regs uR) gR F2; rw [em₃]; subst hy₃; wram_simp [z₂R]
          exact (hR.mono_mem m₂x).mono (by omega))
      hL fA)
    renamed ebank_injective with z₃ ⟨⟨hdeg₃, hoff₃, -, -, hfr₃, hmem₃, htab₃, hkk₃, -, -, hkeep₃⟩,
      hframe₃⟩
  have hfr₃' : z₃.regs uFr = F2 + 3 * Ts.length + 2 := hfr₃
  have htab₃' : z₃.regs uTab = F2 := htab₃
  have k₃o : ∀ q : Fin (32 + (96 + bk CM CQ)), q.val < 32 → z₃.regs q = y₃.regs q :=
    fun q hq => hframe₃ q fun j => ebank_ne j q hq
  have m₃ : ∀ a < F2, z₃.mem a = z₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have z₃e : ∀ q : Fin (96 + bk CM CQ), q.val < 6 → z₃.regs (ebank q) = x.regs (ebank q) := by
    intro q hq
    rw [hkeep₃ q hq]
    have hne4 : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → ebank q ≠ r :=
      fun r hr => ebank_ne q r hr
    subst hy₃
    wram_simp
    exact z₂e q hq
  have z₃K : z₃.regs zK = Ts.length := by rw [k₃o zK (by simp)]; subst hy₃; wram_simp
  have z₃O : z₃.regs zO = 1 := by rw [k₃o zO (by simp)]; subst hy₃; wram_simp [z₂O]
  have z₃Z : z₃.regs zZ = 0 := by rw [k₃o zZ (by simp)]; subst hy₃; wram_simp [z₂Z]
  have z₃Hi : z₃.regs zHi = f := by rw [k₃o zHi (by simp)]; subst hy₃; wram_simp [z₂Hi]
  have z₃FI : z₃.regs zFI = F1 := by rw [k₃o zFI (by simp)]; subst hy₃; wram_simp
  have hTotv : z₃.mem (F2 + Ts.length + Ts.length) = altTotal OM OQ Ts gR := by
    rw [hoff₃ Ts.length le_rfl, hTot]
  obtain ⟨Fb, hFb⟩ : ∃ v, F2 + 3 * Ts.length + 2 = v := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ v, Fb + altTotal OM OQ Ts gR = v := ⟨_, rfl⟩
  rw [hFb] at hfr₃'
  have f6 : Fits w (F2 + Ts.length) := hfit.of_le (by rw [hal]; omega)
  have f7 : Fits w (F2 + Ts.length + Ts.length) := hfit.of_le (by rw [hal]; omega)
  have f8 : Fits w F0 := hfit.of_le (by rw [hal]; omega)
  have m₃x : ∀ a < f, z₃.mem a = x.mem a := fun a ha => by rw [m₃ a (by omega), m₂x a ha]
  clear hframe₃ hmem₃ hfr₃ htab₃ hkk₃ hkeep₃
  -- the function table, then the loop over the factors
  wram_exec [htab₃', z₃K, hTotv, hfr₃', hF0]
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = z₃.mem := by subst hy₄; rfl
  have y₄I : y₄.regs zI = 0 := by subst hy₄; wram_simp
  have y₄K : y₄.regs zK = Ts.length := by subst hy₄; wram_simp [z₃K]
  have y₄e : ∀ q : Fin (96 + bk CM CQ), q.val < 6 → y₄.regs (ebank q) = x.regs (ebank q) := by
    intro q hq
    have hne4 : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → ebank q ≠ r :=
      fun r hr => ebank_ne q r hr
    have hne1 : ebank q ≠ uFr := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    subst hy₄
    wram_simp
    exact z₃e q hq
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [em₄, m₃x a ha]
  have y₄T : y₄.regs uT = x.regs uT := y₄e pT (by simp)
  have y₄R : y₄.regs uR = x.regs uR := y₄e pR (by simp)
  have y₄H : y₄.regs uH = x.regs uH := y₄e ph (by simp)
  have y₄B : y₄.regs uBeta = radix w :=
    (y₄e beta (by simp) : y₄.regs uBeta = x.regs uBeta).trans hbeta
  have y₄Hf : y₄.regs uHalf = w / 2 :=
    (y₄e half (by simp) : y₄.regs uHalf = x.regs uHalf).trans hhalf
  have hI₀ : AcInv CM CQ y₄ Ts gR h Fb (y₄.regs zI) y₄ := by
    rw [y₄I]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun i hi => absurd hi (by omega)⟩
  have fB : Fits w (F0 + btAlloc CM CQ N L) := hfit.of_le (by rw [hal]; omega)
  obtain ⟨z₄, hz₄, ⟨zk4, ze4, zm4, ztab4⟩, -⟩ := ExecWithin.loop_count (index := zI)
    (limit := zK) (body := acBody CM CQ) (AcInv CM CQ y₄ Ts gR h Fb)
    (fun u hu => (hu.1 zK (by simp)).trans y₄K)
    (ac_step CM CQ hw (L := L) (F0 := F0) (Fb := Fb) (T1 := F1) (T2 := F2) (Hp := f)
      (by subst hy₄; wram_simp [z₃O]) (by subst hy₄; wram_simp [z₃Z])
      (by subst hy₄; wram_simp [z₃Hi]) (by subst hy₄; wram_simp [z₃FI])
      (by subst hy₄; wram_simp) (by subst hy₄; wram_simp [z₃K])
      (by subst hy₄; wram_simp) (by subst hy₄; wram_simp) y₄B y₄Hf
      (fun i => by rw [em₄, m₃ _ (by have := i.2; omega)]; exact htab₂ i)
      (fun i => by rw [em₄]; exact hdeg₃ i)
      (fun j hj => by rw [em₄]; exact hoff₃ j hj)
      (by rw [y₄T]; exact altF_permListListAt_mono (hT.mono_mem m₄) (by omega))
      (by rw [y₄R]; exact (hR.mono_mem m₄).mono (by omega))
      (by rw [y₄H]; exact (hh.mono_mem m₄).mono (by omega))
      ((hP₁'.mono_mem fun a ha => by rw [em₄, m₃ a (by omega), m₂ a ha]).mono (by omega))
      hL hF0 (by omega) (by omega) fB)
    (by omega) hI₀
  rw [y₄I, Nat.sub_zero] at hz₄
  refine WP.of_execWithin hz₄ ?_
  have z₄Fb : z₄.regs zFb = Fb := by rw [zk4 zFb (by simp)]; subst hy₄; wram_simp
  have z₄Tot : z₄.regs zTot = altTotal OM OQ Ts gR := by
    rw [zk4 zTot (by simp)]; subst hy₄; wram_simp
  have z₄F0 : z₄.regs zF0 = F0 := by rw [zk4 zF0 (by simp)]; subst hy₄; wram_simp
  have fP : Fits w (F0 + PermOfFunW.alloc (altTotal OM OQ Ts gR)) :=
    hfit.of_le (by rw [hal, hPF, hPF]; omega)
  -- the permutation of the table
  wram_exec [z₄Fb, z₄Tot, z₄F0]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = z₄.mem := by subst hy₅; rfl
  have y₅pa : y₅.regs upPa = Fb := by subst hy₅; wram_simp
  wram_call (PermOfFunW.exec (y₅.comap eb13) (n := altTotal OM OQ Ts gR) (f := F0)
      (altFun OM OQ Ts gR h)
      (by show y₅.regs upFr = F0; subst hy₅; wram_simp)
      (by show y₅.regs upNn = altTotal OM OQ Ts gR; subst hy₅; wram_simp)
      (by show y₅.regs upPa + altTotal OM OQ Ts gR ≤ F0; rw [y₅pa]; omega)
      (fun p => by
        show y₅.mem (y₅.regs upPa + p) = altFun OM OQ Ts gR h p
        rw [y₅pa, em₅]
        obtain ⟨⟨i, ω⟩, rfl⟩ := (finSigmaFinEquiv (n := altDeg OM OQ Ts gR)).surjective p
        rw [altF_finSigma_val, ← Nat.add_assoc Fb]
        exact ztab4 i i.2 i.2 ω)
      fP)
    renamed eb13_injective with z₅ ⟨⟨hres₅, hP₅, hfr₅, hmem₅, -, -⟩, hframe₅⟩
  have hres₅' : z₅.regs upRes = F0 := hres₅
  have hfr₅' : z₅.regs upFr = F0 + 1 + altTotal OM OQ Ts gR := hfr₅
  have hP₅' : PermAt w z₅.mem F0 (altActionF OM OQ Ts gR h) (F0 + 1 + altTotal OM OQ Ts gR) := by
    rw [← hfr₅']; exact hP₅
  have m₅ : ∀ a < F0, z₅.mem a = z₄.mem a := fun a ha => by rw [hmem₅ a ha, em₅]
  have z₅e : ∀ q : Fin (96 + bk CM CQ), q.val < 6 → z₅.regs (ebank q) = x.regs (ebank q) := by
    intro q hq
    rw [hframe₅ (ebank q) fun j e => by
      have := congrArg Fin.val e; simp [eb13, ebank, fbank] at this; omega]
    have hne4 : ∀ r : Fin (32 + (96 + bk CM CQ)), r.val < 32 → ebank q ≠ r :=
      fun r hr => ebank_ne q r hr
    have hne1 : ebank q ≠ upPa := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    have hne2 : ebank q ≠ upNn := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    have hne3 : ebank q ≠ upFr := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    subst hy₅
    wram_simp
    rw [ze4 q hq]
    exact y₄e q hq
  clear hframe₅ hmem₅ hP₅ hfr₅ hres₅
  wram_exec [hres₅', hfr₅']
  refine ⟨?_, by wram_simp; exact hP₅', by wram_simp; omega, ?_, fun a ha => ?_,
    fun q hq => ?_⟩
  · unfold acTime facTime PermOfFunW.time at *
    rw [hQ]
    have e1 : Ts.length * (btTime CM CQ N L + 14 * Q + 30 + 10 + 2) =
        Ts.length * (btTime CM CQ N L + 14 * Q + 30 + 12) := by ring
    omega
  · wram_simp
    rw [hal, hPF]
    omega
  · wram_simp
    rw [m₅ a (by omega), zm4 a (by omega), m₄ a ha]
  · have hne1 : ebank q ≠ zRes := ebank_ne q zRes (by simp)
    have hne2 : ebank q ≠ uFr := fun e => by
      have := congrArg Fin.val e; simp [ebank] at this; omega
    wram_simp
    exact z₅e q hq

/-- **The combined action on `Ω_A` on renamed registers.** -/
theorem ac_exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r' w : ℕ}
    (g : Fin (32 + (96 + bk CM CQ)) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} (hf : x.regs (g uFr) = f) (hn : x.regs (g uN) = N)
    (hbeta : x.regs (g uBeta) = radix w) (hhalf : x.regs (g uHalf) = w / 2)
    (hT : PermListListAt w x.mem (x.regs (g uT)) Ts f)
    (hR : PermListAt w x.mem (x.regs (g uR)) gR f) (hh : PermAt w x.mem (x.regs (g uH)) h f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L) (hfit : Fits w (f + acAlloc CM CQ N Ts.length L)) :
    ∃ y, ExecWithin w ((acCode CM CQ).rename g) x y (acTime CM CQ N Ts.length L) ∧
      PermAt w y.mem (y.regs (g zRes)) (altActionF OM OQ Ts gR h) (y.regs (g uFr)) ∧
      f ≤ y.regs (g zRes) ∧ y.regs (g uFr) ≤ f + acAlloc CM CQ N Ts.length L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin (96 + bk CM CQ), q.val < 6 → y.regs (g (ebank q)) = x.regs (g (ebank q))) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (ac_exec CM CQ hw (x.comap g) hf hn hbeta hhalf hT hR hh hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end AltFactors3W

end SingleExponentialLIP.WordRAM
