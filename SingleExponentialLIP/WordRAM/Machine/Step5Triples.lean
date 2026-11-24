import SingleExponentialLIP.WordRAM.Machine.Step5Co
import SingleExponentialLIP.WordRAM.CostMono

/-!
# Step 5 of `Shell_D`: the level comparisons on the word RAM

Step 5 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3, "Spanning stars", in the proof of
Proposition 2) builds, for every greedy pivot `zᵢ` (Eq. (15)) and every eligible target pivot
`z'`, the coset `M_{zᵢ,z'}` of Eq. (16): the level test (`|F_{zᵢ,a}| = |F'_{z',a}|` at every level
value `a` of `zᵢ` or `z'`, Lemma 6), then one comparison `R_D(F_{zᵢ,a}, F'_{z',a})` per level value
`a` of `zᵢ`, which centers the two levels (Lemma 4) and calls `Shell_D` recursively when the
squared center norms agree. At Level F the executed recursive calls are the triples
`step5LevelTriplesF` (`Algorithm/Step5F.lean`), issued by the coroutine `step5Co` as the shell
requests `step5CoShellReq` (`Algorithm/Step5Co.lean`).

This file implements them on the word RAM: **`triplesCode G G' : Step5CoW.TriplesCode G G'`**, the
parameter of `Step5CoW.transitionCode` (`WordRAM/Machine/Step5Co.lean`). From the frame `fr` in
memory (`Step5CoW.FrameAt`: the shells, their correlation tables and thresholds, the indices of the
greedy pivots in `X` and of the eligible target pivots `Z'` in `X'`), the program writes the chain
`Step5CoW.TripChainAt G G' fr … (step5CoTriples G G' fr)`: one seven-cell node per executed level
comparison `(i, z', a)`, in the order of `step5LevelTriplesF`, whose first six cells are the shell
request `[1, D, →Y, →ρ_Y, →Y', →ρ_Y']` with `(Y, Y')` the centered levels
(`step5SolverArgsF`) and `ρ_Y = headRho2F G Y`, `ρ_Y' = headRho2F G' Y'`. No numbered statement
of the paper is proved here.

## Programs

All run on `229` registers: the called routines share the bank `0, …, 186`; the registers
`187, …, 206` hold the fixed data (`Ctx`) and `207, …, 228` the loop state.

* `levels`: the levels `F_{z,a}`, `F'_{z',a}` (`ShellW.LevelW` on both shells).
* `testBody`, `testLoop`, `levelTest`: the level test of a pair, as `List.all` over the level
  values of `z` and then of `z'` (`levelTestF_eq`).
* `rho` (`Form` on the first points: `headRho2F`), `nodeCode` (the chain node).
* `tripleBody`, `tripleLoop`: one level value `a` of a pair that passed the level test: the levels,
  the tests of `R_D` and the centered levels (`BaseCosetsW.RDPreW`), and, when the tests pass, the
  squared radii and the node; `tripF_eq_ite` (via `Step5CoW.rDTest_iff_of_levelTestF`) identifies
  the tests of `R_D` with the inner test of `step5LevelTriplesF`.
* `pairFront` (the level values of both pivots, `ShellW.LevelValuesW`, and the level test),
  `pairBody`, `pairLoop` (all target pivots of a pivot), `outerBody` (one pivot), `program`.

The three loops run backwards (the `k`-th iteration treats the `k`-th element from the end) and
prepend each node to the chain, so that the chain lists the comparisons in the order of
`step5LevelTriplesF`; the invariants are stated with suffixes (`List.drop`) of the lists of
`step5LevelTriplesF_eq` (`flatMap_drop_eq`, `filterMap_drop_eq`).

## Main results

* **`exec`** (the contract `TriplesCode.exec`) and **`triplesCode G G'`**; `transitionCode`,
  `coRepTransitionCode` (Step 5's `TransitionCode` with this code) and `transitionCode_startTime`.
* The explicit bound `time G G' w fr = |zs| (|X'| (pairTime + 2) + 20) + |zs| |X'| pairAlloc + 60`
  (independent of `w`), with `pairTime`, `pairAlloc` composed from the named bounds of the called
  routines at `n`, `n'`, `|X|`, `|X'|` and the bit bound `frβ G G' fr = 2 · dataHt` of the data
  (`sizes_frβ`). Each comparison is bounded uniformly: at most `|X|` level values and points per
  level (`length_levelValuesF_le`, `length_levelF_le`), at most `|X'|` target pivots, digits of the
  level values at most `cL n n' β` (`Sizes.lvd`), entries of the centered levels at most
  `cbF n |X| β` bits (`sizes_centered_le`, from `ShellW.sizes_centeredF` and `CostMono`'s
  `centerBits_mono`/`centerDigits_mono`), and `RDPreW`'s bounds monotone in the number of points
  (`rdPre_time_le`, `rdPre_alloc_le`, by `gcongr` with `CostMono`).

## Notes

* No cited program is called, and every write is at or above the current frontier (the nodes are
  written last, after the programs whose outputs they reference), so the hazard of shared cited
  outputs (`docs/BIGNUM_BRIEF.md`) does not arise; memory below the initial frontier is never
  written. The time functions also bound the cells allocated, as `CitedRun` requires.
* No Level-F definition was changed.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TriplesW

open Algorithm

variable {n n' : ℕ}

/-! ### Registers -/

/-- Bank register `LevelValuesW.pv`. -/
abbrev vPv : Fin 229 := 87
/-- Bank register `LevelValuesW.pt`. -/
abbrev vPt : Fin 229 := 88
/-- Bank register `LevelValuesW.ps`. -/
abbrev vPs : Fin 229 := 89
/-- Bank register `LevelValuesW.piv`. -/
abbrev vPiv : Fin 229 := 90
/-- Bank register `LevelValuesW.beta`. -/
abbrev vBeta : Fin 229 := 91
/-- Bank register `LevelValuesW.frontier`. -/
abbrev vFrontier : Fin 229 := 92
/-- Bank register `LevelValuesW.res`. -/
abbrev vRes : Fin 229 := 93
/-- Bank register `FilterW.pv` (`LevelW`). -/
abbrev fPv : Fin 229 := 87
/-- Bank register `FilterW.pt` (`LevelW`). -/
abbrev fPt : Fin 229 := 88
/-- Bank register `FilterW.pa` (`LevelW`). -/
abbrev fPa : Fin 229 := 89
/-- Bank register `FilterW.piv` (`LevelW`). -/
abbrev fPiv : Fin 229 := 90
/-- Bank register `FilterW.beta` (`LevelW`). -/
abbrev fBeta : Fin 229 := 92
/-- Bank register `FilterW.frontier` (`LevelW`). -/
abbrev fFrontier : Fin 229 := 93
/-- Bank register `FilterW.res` (`LevelW`). -/
abbrev fRes : Fin 229 := 94
/-- Bank register `RDPreW.pg`. -/
abbrev rPg : Fin 229 := 169
/-- Bank register `RDPreW.pg2`. -/
abbrev rPg2 : Fin 229 := 170
/-- Bank register `RDPreW.pf`. -/
abbrev rPf : Fin 229 := 171
/-- Bank register `RDPreW.pf2`. -/
abbrev rPf2 : Fin 229 := 172
/-- Bank register `RDPreW.beta`. -/
abbrev rBeta : Fin 229 := 173
/-- Bank register `RDPreW.half`. -/
abbrev rHalf : Fin 229 := 174
/-- Bank register `RDPreW.frontier`. -/
abbrev rFrontier : Fin 229 := 175
/-- Bank register `RDPreW.flag`. -/
abbrev rFlag : Fin 229 := 176
/-- Bank register `RDPreW.rc`. -/
abbrev rRc : Fin 229 := 179
/-- Bank register `RDPreW.rc2`. -/
abbrev rRc2 : Fin 229 := 180
/-- Bank register `Form.pg`. -/
abbrev mPg : Fin 229 := 103
/-- Bank register `Form.px`. -/
abbrev mPx : Fin 229 := 104
/-- Bank register `Form.py`. -/
abbrev mPy : Fin 229 := 105
/-- Bank register `Form.beta`. -/
abbrev mBeta : Fin 229 := 106
/-- Bank register `Form.half`. -/
abbrev mHalf : Fin 229 := 107
/-- Bank register `Form.frontier`. -/
abbrev mFrontier : Fin 229 := 108
/-- Bank register `Form.res`. -/
abbrev mRes : Fin 229 := 109
/-- Input: the frame (`FrameAt`). -/
abbrev pfr : Fin 229 := 187
/-- The environment `[→G, →G']` (preserved). -/
abbrev env : Fin 229 := 188
/-- The radix (preserved). -/
abbrev beta : Fin 229 := 189
/-- `w / 2` (preserved). -/
abbrev half : Fin 229 := 190
/-- The frontier. -/
abbrev frontier : Fin 229 := 207
/-- Output: the chain of level comparisons (`TripChainAt`). -/
abbrev ptr : Fin 229 := 208
/-- Constant one. -/
abbrev one : Fin 229 := 191
/-- Constant two. -/
abbrev two : Fin 229 := 192
/-- Constant zero. -/
abbrev zero : Fin 229 := 193
/-- The block `D`. -/
abbrev dd : Fin 229 := 194
/-- The shell `X`. -/
abbrev pX : Fin 229 := 195
/-- The shell `X'`. -/
abbrev pX2 : Fin 229 := 196
/-- The correlation table of `X`. -/
abbrev pT : Fin 229 := 197
/-- The correlation table of `X'`. -/
abbrev pT2 : Fin 229 := 198
/-- The threshold `s` of `X`. -/
abbrev ps : Fin 229 := 199
/-- The threshold `s'` of `X'`. -/
abbrev ps2 : Fin 229 := 200
/-- The indices of the pivots `zs` in `X`. -/
abbrev pzi : Fin 229 := 201
/-- The indices of the target pivots `Z'` in `X'`. -/
abbrev pzi2 : Fin 229 := 202
/-- The Gram matrix `G`. -/
abbrev pG : Fin 229 := 203
/-- The Gram matrix `G'`. -/
abbrev pG2 : Fin 229 := 204
/-- The number of pivots. -/
abbrev nz : Fin 229 := 205
/-- The number of target pivots. -/
abbrev nk : Fin 229 := 206
/-- The counter of the pivots. -/
abbrev ii : Fin 229 := 209
/-- The counter of the target pivots. -/
abbrev kk : Fin 229 := 210
/-- The counter of the level values. -/
abbrev jj : Fin 229 := 211
/-- The index of the pivot `z` in `X`. -/
abbrev ix : Fin 229 := 212
/-- The index of the target pivot `z'` in `X'`. -/
abbrev jx : Fin 229 := 213
/-- The level values of `z`. -/
abbrev pLV : Fin 229 := 214
/-- The level values of `z'`. -/
abbrev pLV2 : Fin 229 := 215
/-- The array of level values being tested. -/
abbrev pl : Fin 229 := 216
/-- The length of the array being scanned. -/
abbrev nl : Fin 229 := 217
/-- The result of the level test. -/
abbrev ok : Fin 229 := 218
/-- The current level value. -/
abbrev pa : Fin 229 := 219
/-- The level `F_{z,a}`. -/
abbrev pF : Fin 229 := 220
/-- The level `F'_{z',a}`. -/
abbrev pF2 : Fin 229 := 221
/-- The centered level `F_{z,a} − o`. -/
abbrev pY : Fin 229 := 222
/-- The centered level `F'_{z',a} − o'`. -/
abbrev pY2 : Fin 229 := 223
/-- Its squared radius. -/
abbrev prY : Fin 229 := 224
/-- Its squared radius. -/
abbrev prY2 : Fin 229 := 225
/-- The new node. -/
abbrev pn : Fin 229 := 226
/-- Scratch. -/
abbrev t : Fin 229 := 227
/-- Scratch. -/
abbrev s : Fin 229 := 228

/-- A register from `187` on is not a bank register. -/
theorem ne_bank {q b : Fin 229} (hq : 187 ≤ q.val) (hb : b.val < 187) : q ≠ b := fun e => by
  rw [e] at hq; omega

/-! ### Registers kept, the fixed data, and the sizes -/

/-- **Registers kept**: every register from `187` on outside `S` has the same value in `z` as in
`y`. -/
def Keeps (S : List (Fin 229)) (y z : Data 229) : Prop :=
  ∀ q : Fin 229, 187 ≤ q.val → q ∉ S → z.regs q = y.regs q

/-- Kept registers compose. -/
theorem Keeps.trans {S : List (Fin 229)} {x y z : Data 229} (h₁ : Keeps S x y)
    (h₂ : Keeps S y z) : Keeps S x z :=
  fun q hq hS => (h₂ q hq hS).trans (h₁ q hq hS)

/-- Kept registers for a smaller set of changed registers. -/
theorem Keeps.mono {S S' : List (Fin 229)} {y z : Data 229} (h : Keeps S y z)
    (hS : ∀ q ∈ S, q ∈ S') : Keeps S' y z :=
  fun q hq hS' => h q hq fun hm => hS' (hS q hm)

/-- No register changes. -/
theorem Keeps.refl (S : List (Fin 229)) (y : Data 229) : Keeps S y y := fun _ _ _ => rfl

/-- The eligible target pivots `Z' = eligibleF G' X' ρ' s'` of a frame. -/
abbrev tgtF (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') : List (Vec n') :=
  eligibleF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')

/-- **The fixed data** of the level comparisons, read off the frame and the environment into the
registers `187, …, 206`: constants, the block `D`, the counts `|zs|`, `|Z'|`, and pointers to `X`,
`X'`, the correlation tables, the thresholds, the indices of `zs` in `X` and of `Z'` in `X'`, and
`G`, `G'`, all below `F0`. -/
structure Ctx (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ)
    (fr : Step5CoFrame n n') (F0 : ℕ) (y : Data 229) : Prop where
  /-- The radix. -/
  hbeta : y.regs beta = radix w
  /-- Half the word size. -/
  hhalf : y.regs half = w / 2
  /-- Constant one. -/
  hone : y.regs one = 1
  /-- Constant two. -/
  htwo : y.regs two = 2
  /-- Constant zero. -/
  hzero : y.regs zero = 0
  /-- The block `D`. -/
  hdd : y.regs dd = fr.D
  /-- The number of pivots. -/
  hnz : y.regs nz = fr.zs.length
  /-- The number of target pivots. -/
  hnk : y.regs nk = (tgtF G' fr).length
  /-- The shell `X`. -/
  hX : VecListAt w y.mem (y.regs pX) fr.X.get F0
  /-- The shell `X'`. -/
  hX2 : VecListAt w y.mem (y.regs pX2) fr.X'.get F0
  /-- The correlation table of `X`. -/
  hT : RatTableAt w y.mem (y.regs pT) (ShellW.corrTable G fr.X fr.rho2) F0
  /-- The correlation table of `X'`. -/
  hT2 : RatTableAt w y.mem (y.regs pT2) (ShellW.corrTable G' fr.X' fr.rho2') F0
  /-- The threshold of `X`. -/
  hs : RatAt w y.mem (y.regs ps) (thresholdF G fr.X fr.rho2) F0
  /-- The threshold of `X'`. -/
  hs2 : RatAt w y.mem (y.regs ps2) (thresholdF G' fr.X' fr.rho2') F0
  /-- The indices of the pivots in `X`. -/
  hzi : Step5CoW.IdxArrAt y.mem (y.regs pzi) fr.X fr.zs F0
  /-- The indices of the target pivots in `X'`. -/
  hzi2 : Step5CoW.IdxArrAt y.mem (y.regs pzi2) fr.X' (tgtF G' fr) F0
  /-- The Gram matrix `G`. -/
  hG : MatAt w y.mem (y.regs pG) G F0
  /-- The Gram matrix `G'`. -/
  hG2 : MatAt w y.mem (y.regs pG2) G' F0

/-- **The fixed data persist** when the registers `187, …, 206` and the memory below `F0` are
unchanged. -/
theorem Ctx.of_eq {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    {fr : Step5CoFrame n n'} {F0 : ℕ} {y z : Data 229} (h : Ctx G G' w fr F0 y)
    (e : ∀ q : Fin 229, 187 ≤ q.val → q.val ≤ 206 → z.regs q = y.regs q)
    (hm : ∀ c < F0, z.mem c = y.mem c) : Ctx G G' w fr F0 z where
  hbeta := by rw [e beta (by decide) (by decide)]; exact h.hbeta
  hhalf := by rw [e half (by decide) (by decide)]; exact h.hhalf
  hone := by rw [e one (by decide) (by decide)]; exact h.hone
  htwo := by rw [e two (by decide) (by decide)]; exact h.htwo
  hzero := by rw [e zero (by decide) (by decide)]; exact h.hzero
  hdd := by rw [e dd (by decide) (by decide)]; exact h.hdd
  hnz := by rw [e nz (by decide) (by decide)]; exact h.hnz
  hnk := by rw [e nk (by decide) (by decide)]; exact h.hnk
  hX := by rw [e pX (by decide) (by decide)]; exact h.hX.mono_mem hm
  hX2 := by rw [e pX2 (by decide) (by decide)]; exact h.hX2.mono_mem hm
  hT := by rw [e pT (by decide) (by decide)]; exact h.hT.mono_mem hm
  hT2 := by rw [e pT2 (by decide) (by decide)]; exact h.hT2.mono_mem hm
  hs := by rw [e ps (by decide) (by decide)]; exact h.hs.mono_mem hm
  hs2 := by rw [e ps2 (by decide) (by decide)]; exact h.hs2.mono_mem hm
  hzi := by rw [e pzi (by decide) (by decide)]; exact h.hzi.mono_mem hm
  hzi2 := by rw [e pzi2 (by decide) (by decide)]; exact h.hzi2.mono_mem hm
  hG := by rw [e pG (by decide) (by decide)]; exact h.hG.mono_mem hm
  hG2 := by rw [e pG2 (by decide) (by decide)]; exact h.hG2.mono_mem hm

/-- The fixed data persist through code that changes only registers from `207` on and no memory
below `F0`. -/
theorem Ctx.of_keeps {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    {fr : Step5CoFrame n n'} {F0 : ℕ} {y z : Data 229} {S : List (Fin 229)}
    (h : Ctx G G' w fr F0 y) (hk : Keeps S y z) (hS : ∀ q ∈ S, 207 ≤ q.val)
    (hm : ∀ c < F0, z.mem c = y.mem c) : Ctx G G' w fr F0 z :=
  h.of_eq (fun q h₁ h₂ => hk q h₁ fun hq => by have := hS q hq; omega) hm

/-- **The sizes of the data**: the entries of `G`, `G'`, of the points of `X`, `X'` and the
squared radii have at most `β` bits. -/
structure Sizes (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ) (β : ℕ) : Prop where
  /-- The entries of `G`. -/
  Gb : ∀ i j, ratBits (G i j) ≤ β
  /-- The entries of `G'`. -/
  G'b : ∀ i j, ratBits (G' i j) ≤ β
  /-- The entries of the points of `X`. -/
  Xb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β
  /-- The entries of the points of `X'`. -/
  X'b : ∀ v ∈ X', ∀ i, ratBits (v i) ≤ β
  /-- The squared radius of `X`. -/
  rb : ratBits rho2 ≤ β
  /-- The squared radius of `X'`. -/
  r'b : ratBits rho2' ≤ β

/-- The digit bound of the correlations, thresholds and level values of both shells. -/
abbrev cL (n n' β : ℕ) : ℕ := ShellW.corrDigits (n + n') β

/-- `corrDigits n β ≤ cL n n' β`. -/
theorem corrDigits_le_cL (n n' β : ℕ) : ShellW.corrDigits n β ≤ cL n n' β :=
  ShellW.corrDigits_mono (by omega) le_rfl

/-- `corrDigits n' β ≤ cL n n' β`. -/
theorem corrDigits_le_cL' (n n' β : ℕ) : ShellW.corrDigits n' β ≤ cL n n' β :=
  ShellW.corrDigits_mono (by omega) le_rfl

namespace Sizes

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)}
  {X' : List (Vec n')} {rho2 rho2' : ℚ} {β w : ℕ}

/-- The entries of `G` have at most `β` digits. -/
theorem Gd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) : ∀ i j, ratDigits w (G i j) ≤ β :=
  fun i j => (DichotomyW.ratDigits_le_ratBits hw _).trans (h.Gb i j)

/-- The entries of `G'` have at most `β` digits. -/
theorem G'd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) : ∀ i j, ratDigits w (G' i j) ≤ β :=
  fun i j => (DichotomyW.ratDigits_le_ratBits hw _).trans (h.G'b i j)

/-- The entries of the points of `X` have at most `β` digits. -/
theorem Xd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) :
    ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ β :=
  fun v hv i => (DichotomyW.ratDigits_le_ratBits hw _).trans (h.Xb v hv i)

/-- The entries of the points of `X'` have at most `β` digits. -/
theorem X'd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) :
    ∀ v ∈ X', ∀ i, ratDigits w (v i) ≤ β :=
  fun v hv i => (DichotomyW.ratDigits_le_ratBits hw _).trans (h.X'b v hv i)

/-- `ρ` has at most `β` digits. -/
theorem rd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) : ratDigits w rho2 ≤ β :=
  (DichotomyW.ratDigits_le_ratBits hw _).trans h.rb

/-- `ρ'` has at most `β` digits. -/
theorem r'd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) : ratDigits w rho2' ≤ β :=
  (DichotomyW.ratDigits_le_ratBits hw _).trans h.r'b

/-- The correlations of `X` have at most `cL n n' β` digits. -/
theorem Td (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) :
    ∀ z ∈ X, ∀ x ∈ X, ratDigits w (corrF G rho2 z x) ≤ cL n n' β := fun z hz x hx =>
  (ShellW.corrDigits_le hw h.Gb (h.Gd hw) h.Xb (h.Xd hw) h.rb (h.rd hw) z hz x hx).trans
    (corrDigits_le_cL n n' β)

/-- The correlations of `X'` have at most `cL n n' β` digits. -/
theorem T'd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) :
    ∀ z ∈ X', ∀ x ∈ X', ratDigits w (corrF G' rho2' z x) ≤ cL n n' β := fun z hz x hx =>
  (ShellW.corrDigits_le hw h.G'b (h.G'd hw) h.X'b (h.X'd hw) h.r'b (h.r'd hw) z hz x hx).trans
    (corrDigits_le_cL' n n' β)

/-- The threshold of `X` has at most `cL n n' β` digits. -/
theorem sd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) :
    ratDigits w (thresholdF G X rho2) ≤ cL n n' β :=
  (ShellW.sizes_thresholdF hw h.Gb (h.Gd hw) h.Xb (h.Xd hw) h.rb (h.rd hw)).2.trans
    (corrDigits_le_cL n n' β)

/-- The threshold of `X'` has at most `cL n n' β` digits. -/
theorem s'd (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) :
    ratDigits w (thresholdF G' X' rho2') ≤ cL n n' β :=
  (ShellW.sizes_thresholdF hw h.G'b (h.G'd hw) h.X'b (h.X'd hw) h.r'b (h.r'd hw)).2.trans
    (corrDigits_le_cL' n n' β)

end Sizes

/-! ### Level F: the level comparisons in the order of the loops -/

section LevelF

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The level value `a` of `z` gives a level comparison `(i, z', a)` when the squared center norms
agree (the inner test of `step5LevelTriplesF`). -/
def tripF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) (zs : List (Vec n)) (i : ℕ) (z' : Vec n') (a : ℚ) :
    Option (ℕ × Vec n' × ℚ) :=
  if form G (centerF G (levelF G X rho2 a (zs.getD i 0)))
      (centerF G (levelF G X rho2 a (zs.getD i 0))) =
    form G' (centerF G' (levelF G' X' rho2' a z')) (centerF G' (levelF G' X' rho2' a z'))
  then some (i, z', a) else none

/-- The level comparisons of the pair `(zᵢ, z')`: none if the level test fails, otherwise one per
level value of `zᵢ` passing the center test. -/
def pairTripsF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ) (zs : List (Vec n)) (i : ℕ)
    (z' : Vec n') : List (ℕ × Vec n' × ℚ) :=
  if levelTestF G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2')
      (zs.getD i 0) z' then
    (levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD i 0)).filterMap
      (tripF G G' X X' rho2 rho2' zs i z')
  else []

/-- `step5LevelTriplesF` as nested `flatMap`s of `pairTripsF`. -/
theorem step5LevelTriplesF_eq (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ)
    (zs : List (Vec n)) :
    step5LevelTriplesF G G' X X' rho2 rho2' zs =
      (List.range zs.length).flatMap fun i =>
        (eligibleF G' X' rho2' (thresholdF G' X' rho2')).flatMap
          (pairTripsF G G' X X' rho2 rho2' zs i) := rfl

/-- One more element at the front of a suffix of a `flatMap`. -/
theorem flatMap_drop_eq {α β : Type*} (L : List α) (g : α → List β) {j : ℕ} (hj : j < L.length) :
    (L.drop j).flatMap g = g L[j] ++ (L.drop (j + 1)).flatMap g := by
  rw [List.drop_eq_getElem_cons hj, List.flatMap_cons]

/-- One more element at the front of a suffix of a `filterMap`. -/
theorem filterMap_drop_eq {α β : Type*} (L : List α) (φ : α → Option β) {j : ℕ}
    (hj : j < L.length) :
    (L.drop j).filterMap φ = (φ L[j]).toList ++ (L.drop (j + 1)).filterMap φ := by
  rw [List.drop_eq_getElem_cons hj, List.filterMap_cons]
  cases φ L[j] <;> rfl

/-- `List.all` on a prefix one longer. -/
theorem all_take_succ {α : Type*} (p : α → Bool) (L : List α) {j : ℕ} (hj : j < L.length) :
    (L.take (j + 1)).all p = ((L.take j).all p && p L[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.all_append,
    List.all_cons, List.all_nil, Bool.and_true]

/-- The test of a level value in the level test: equal sizes of the two levels. -/
def lvEq (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) (z : Vec n) (z' : Vec n') (a : ℚ) : Bool :=
  decide ((levelF G X rho2 a z).length = (levelF G' X' rho2' a z').length)

/-- The level test as `List.all` of `lvEq`. -/
theorem levelTestF_eq (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' s s' : ℚ) (z : Vec n)
    (z' : Vec n') :
    levelTestF G G' X X' rho2 rho2' s s' z z' =
      (levelValuesF G X rho2 s z ++ levelValuesF G' X' rho2' s' z').all
        (lvEq G G' X X' rho2 rho2' z z') := rfl

/-- A level value is a correlation with a point. -/
theorem exists_of_mem_levelValuesF {X : List (Vec n)} {rho2 s a : ℚ} {z : Vec n}
    (ha : a ∈ levelValuesF G X rho2 s z) : ∃ x ∈ X, a = corrF G rho2 z x := by
  unfold levelValuesF at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ha)
  exact ⟨x, List.mem_of_mem_filter hx, rfl⟩

/-- At most `|X|` level values. -/
theorem length_levelValuesF_le (X : List (Vec n)) (rho2 s : ℚ) (z : Vec n) :
    (levelValuesF G X rho2 s z).length ≤ X.length := by
  unfold levelValuesF
  calc _ ≤ ((neighborsF G X rho2 s z).map (corrF G rho2 z)).length :=
        (List.dedup_sublist _).length_le
    _ = (neighborsF G X rho2 s z).length := List.length_map _
    _ ≤ X.length := List.length_filter_le _ _

/-- The points of a level are points. -/
theorem mem_of_mem_levelF {X : List (Vec n)} {rho2 a : ℚ} {z v : Vec n}
    (hv : v ∈ levelF G X rho2 a z) : v ∈ X :=
  List.mem_of_mem_filter hv

/-- At most `|X|` points in a level. -/
theorem length_levelF_le (X : List (Vec n)) (rho2 a : ℚ) (z : Vec n) :
    (levelF G X rho2 a z).length ≤ X.length :=
  List.length_filter_le _ _

/-- The squared radius read off a nonempty configuration. -/
theorem headRho2F_eq {Y : List (Vec n)} (hY : 0 < Y.length) :
    headRho2F G Y = form G Y[0] Y[0] := by
  cases Y with
  | nil => simp at hY
  | cons y Y => rfl

end LevelF

/-- The level values of a pivot have at most `cL n n' β` digits. -/
theorem Sizes.lvd {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ} {β w : ℕ}
    (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) {s : ℚ} {z : Vec n} (hz : z ∈ X) :
    ∀ a ∈ levelValuesF G X rho2 s z, ratDigits w a ≤ cL n n' β := fun a ha => by
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_levelValuesF ha
  exact h.Td hw z hz x hx

/-- The level values of a target pivot have at most `cL n n' β` digits. -/
theorem Sizes.lv'd {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ} {β w : ℕ}
    (h : Sizes G G' X X' rho2 rho2' β) (hw : 2 ≤ w) {s : ℚ} {z : Vec n'} (hz : z ∈ X') :
    ∀ a ∈ levelValuesF G' X' rho2' s z, ratDigits w a ≤ cL n n' β := fun a ha => by
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_levelValuesF ha
  exact h.T'd hw z hz x hx
/-! ### The two levels at a level value -/

/-- The instruction bound of `levels`. -/
def levelsTime (n n' A A' β L : ℕ) : ℕ :=
  ShellW.LevelW.time n A β L + ShellW.LevelW.time n' A' β L + 20

/-- The cells used by `levels`. -/
def levelsAlloc (A A' β L : ℕ) : ℕ := ShellW.FilterW.alloc A β L + ShellW.FilterW.alloc A' β L

/-- **The levels** `F_{z,a}` of `z = X[ix]` and `F'_{z',a}` of `z' = X'[jx]` at the level value
`a` at `pa` (`LevelW` on both shells). -/
def levels : Code .standard 229 := ram[
  fPv ← pX; fPt ← pT; fPa ← pa; fPiv ← ix; fBeta ← beta; fFrontier ← frontier;
  ⟪ShellW.LevelW.program.rename (natBank (by norm_num))⟫;
  pF ← fRes; frontier ← fFrontier;
  fPv ← pX2; fPt ← pT2; fPa ← pa; fPiv ← jx; fBeta ← beta; fFrontier ← frontier;
  ⟪ShellW.LevelW.program.rename (natBank (by norm_num))⟫;
  pF2 ← fRes; frontier ← fFrontier ]

set_option maxHeartbeats 1600000 in
/-- **The levels on the word RAM.** -/
theorem levels_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' a : ℚ}
    {F i j β L : ℕ} (hi : i < X.length) (hj : j < X'.length)
    (hbeta : y.regs beta = radix w) (hF : y.regs frontier = F) (hix : y.regs ix = i)
    (hjx : y.regs jx = j)
    (hpX : VecListAt w y.mem (y.regs pX) X.get F) (hpX2 : VecListAt w y.mem (y.regs pX2) X'.get F)
    (hpT : RatTableAt w y.mem (y.regs pT) (ShellW.corrTable G X rho2) F)
    (hpT2 : RatTableAt w y.mem (y.regs pT2) (ShellW.corrTable G' X' rho2') F)
    (hpa : RatAt w y.mem (y.regs pa) a F)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ β) (hX'd : ∀ v ∈ X', ∀ k, ratDigits w (v k) ≤ β)
    (had : ratDigits w a ≤ L)
    (hTd : ∀ x' ∈ X, ratDigits w (corrF G rho2 X[i] x') ≤ L)
    (hT'd : ∀ x' ∈ X', ratDigits w (corrF G' rho2' X'[j] x') ≤ L)
    (hfit : Fits w (F + levelsAlloc X.length X'.length β L)) :
    ∃ z, ExecWithin w levels y z (levelsTime n n' X.length X'.length β L) ∧
      z.regs pF = F ∧ z.regs pF2 = F + X.length + 2 ∧
      VecListAt w z.mem F (levelF G X rho2 a X[i]).get (z.regs frontier) ∧
      VecListAt w z.mem (F + X.length + 2) (levelF G' X' rho2' a X'[j]).get (z.regs frontier) ∧
      z.regs frontier = F + X.length + 2 + (X'.length + 2) ∧
      (∀ c < F, z.mem c = y.mem c) ∧ Keeps [pF, pF2, frontier] y z := by
  have hfa : X.length + 2 ≤ ShellW.FilterW.alloc X.length β L := by
    unfold ShellW.FilterW.alloc; omega
  have hal : levelsAlloc X.length X'.length β L =
      ShellW.FilterW.alloc X.length β L + ShellW.FilterW.alloc X'.length β L := rfl
  unfold levels
  wram_exec [hF]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁pv, x₁pt, x₁pa, x₁piv, x₁beta, x₁fr, k₁⟩ : x₁.mem = y.mem ∧
      x₁.regs fPv = y.regs pX ∧ x₁.regs fPt = y.regs pT ∧ x₁.regs fPa = y.regs pa ∧
      x₁.regs fPiv = y.regs ix ∧ x₁.regs fBeta = y.regs beta ∧ x₁.regs fFrontier = F ∧
      ∀ q : Fin 229, 187 ≤ q.val → x₁.regs q = y.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, fun q hq => ?_⟩
    have n₁ : q ≠ fPv := ne_bank hq (by decide)
    have n₂ : q ≠ fPt := ne_bank hq (by decide)
    have n₃ : q ≠ fPa := ne_bank hq (by decide)
    have n₄ : q ≠ fPiv := ne_bank hq (by decide)
    have n₅ : q ≠ fBeta := ne_bank hq (by decide)
    have n₆ : q ≠ fFrontier := ne_bank hq (by decide)
    wram_simp
  wram_call (ShellW.LevelW.exec hw (x₁.comap (natBank (k := 104) (n := 229) (by norm_num)))
    (G := G) (X := X) (rho2 := rho2) (a := a) (i := i) (f := F) (ℓ := β) (L := L) hi
    (by show x₁.regs fBeta = radix w; rw [x₁beta, hbeta])
    (by show x₁.regs fFrontier = F; exact x₁fr)
    (by show x₁.regs fPiv = i; rw [x₁piv, hix])
    (by show VecListAt w x₁.mem (x₁.regs fPv) X.get F; rw [em₁, x₁pv]; exact hpX)
    (by show RatTableAt w x₁.mem (x₁.regs fPt) _ F; rw [em₁, x₁pt]; exact hpT)
    (by show RatAt w x₁.mem (x₁.regs fPa) a F; rw [em₁, x₁pa]; exact hpa)
    hXd had hTd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, -, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs fRes = F := hres₁
  have hfr₁' : y₁.regs fFrontier = F + X.length + 2 := hfr₁
  replace hV₁ : VecListAt w y₁.mem F (levelF G X rho2 a X[i]).get (F + X.length + 2) := by
    rw [← hfr₁']; exact hV₁
  have k₂ : ∀ q : Fin 229, 187 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pX2 : y₁.regs pX2 = y.regs pX2 := by rw [k₂ pX2 (by decide), k₁ pX2 (by decide)]
  have y₁pT2 : y₁.regs pT2 = y.regs pT2 := by rw [k₂ pT2 (by decide), k₁ pT2 (by decide)]
  have y₁pa : y₁.regs pa = y.regs pa := by rw [k₂ pa (by decide), k₁ pa (by decide)]
  have y₁jx : y₁.regs jx = j := by rw [k₂ jx (by decide), k₁ jx (by decide), hjx]
  have y₁beta : y₁.regs beta = radix w := by rw [k₂ beta (by decide), k₁ beta (by decide), hbeta]
  wram_exec [hres₁', hfr₁', y₁pX2, y₁pT2, y₁pa, y₁jx, y₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂pv, x₂pt, x₂pa, x₂piv, x₂beta, x₂fr, x₂pF, k₃⟩ : x₂.mem = y₁.mem ∧
      x₂.regs fPv = y.regs pX2 ∧ x₂.regs fPt = y.regs pT2 ∧ x₂.regs fPa = y.regs pa ∧
      x₂.regs fPiv = j ∧ x₂.regs fBeta = radix w ∧ x₂.regs fFrontier = F + X.length + 2 ∧
      x₂.regs pF = F ∧
      ∀ q : Fin 229, 187 ≤ q.val → q ≠ pF → q ≠ frontier → x₂.regs q = y₁.regs q := by
    subst hx₂
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, fun q hq h₁ h₂ => ?_⟩
    have n₁ : q ≠ fPv := ne_bank hq (by decide)
    have n₂ : q ≠ fPt := ne_bank hq (by decide)
    have n₃ : q ≠ fPa := ne_bank hq (by decide)
    have n₄ : q ≠ fPiv := ne_bank hq (by decide)
    have n₅ : q ≠ fBeta := ne_bank hq (by decide)
    have n₆ : q ≠ fFrontier := ne_bank hq (by decide)
    wram_simp
  wram_call (ShellW.LevelW.exec hw (x₂.comap (natBank (k := 104) (n := 229) (by norm_num)))
    (G := G') (X := X') (rho2 := rho2') (a := a) (i := j) (f := F + X.length + 2) (ℓ := β)
    (L := L) hj
    (by show x₂.regs fBeta = radix w; exact x₂beta)
    (by show x₂.regs fFrontier = _; exact x₂fr)
    (by show x₂.regs fPiv = j; exact x₂piv)
    (by show VecListAt w x₂.mem (x₂.regs fPv) X'.get _; rw [em₂, x₂pv]
        exact Proj.vecListAt_mono (hpX2.mono_mem hm₁) (by omega))
    (by show RatTableAt w x₂.mem (x₂.regs fPt) _ _; rw [em₂, x₂pt]
        exact (hpT2.mono_mem hm₁).mono (by omega))
    (by show RatAt w x₂.mem (x₂.regs fPa) a _; rw [em₂, x₂pa]
        exact (hpa.mono_mem hm₁).mono (by omega))
    hX'd had hT'd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, -, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs fRes = F + X.length + 2 := hres₂
  have hfr₂' : y₂.regs fFrontier = F + X.length + 2 + X'.length + 2 := hfr₂
  have k₄ : ∀ q : Fin 229, 187 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have y₂pF : y₂.regs pF = F := by rw [k₄ pF (by decide), x₂pF]
  replace hV₂ : VecListAt w y₂.mem (F + X.length + 2) (levelF G' X' rho2' a X'[j]).get
      (F + X.length + 2 + (X'.length + 2)) := by
    rw [show F + X.length + 2 + (X'.length + 2) = F + X.length + 2 + X'.length + 2 by omega,
      ← hfr₂']
    exact hV₂
  wram_exec [hres₂', hfr₂']
  refine ⟨by unfold levelsTime; omega, by wram_simp [y₂pF], by wram_simp, ?_, ?_,
    by wram_simp; omega, fun c hc => ?_, fun q hq hS => ?_⟩
  · wram_simp
    exact Proj.vecListAt_mono (hV₁.mono_mem fun c hc => by rw [hmem₂ c hc, em₂]) (by omega)
  · wram_simp
    rw [show F + X.length + 2 + X'.length + 2 = F + X.length + 2 + (X'.length + 2) by omega]
    exact hV₂
  · wram_simp; rw [hmem₂ c (by omega), em₂, hm₁ c hc]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨h₁, h₂, h₃⟩ := hS
    wram_simp
    rw [k₄ q hq, k₃ q hq h₁ h₃, k₂ q hq, k₁ q hq]

/-! ### The level test -/

/-- The instruction bound of one step of the level test. -/
def testTime (n n' A A' β : ℕ) : ℕ := levelsTime n n' A A' β (cL n n' β) + 20

/-- **One step of the level test**, at the `jj`-th value `a` of the array at `pl`: the levels
`F_{z,a}`, `F'_{z',a}` (`levels`), and `ok` cleared if their sizes differ. -/
def testBody : Code .standard 229 := ram[
  t ← pl + one; t ← t + jj; pa ← *t;
  ⟪levels⟫;
  t ← *pF; s ← *pF2;
  if t = s then [ t ← t ] else [ ok ← zero ];
  jj ← jj + one ]

set_option maxHeartbeats 1600000 in
/-- **One step of the level test on the word RAM.** -/
theorem testBody_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F i j J β : ℕ} {V : List ℚ}
    {b : Bool} (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hi : i < fr.X.length) (hj : j < fr.X'.length)
    (hix : y.regs ix = i) (hjx : y.regs jx = j) (hJ : y.regs jj = J) (hJV : J < V.length)
    (hpl : VecAt w y.mem (y.regs pl) V.get F) (hVd : ∀ a ∈ V, ratDigits w a ≤ cL n n' β)
    (hok : y.regs ok = if (b && (V.take J).all
      (lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i] fr.X'[j])) then 1 else 0)
    (hfit : Fits w (F + levelsAlloc fr.X.length fr.X'.length β (cL n n' β))) :
    ∃ z, ExecWithin w testBody y z (testTime n n' fr.X.length fr.X'.length β) ∧
      z.regs jj = J + 1 ∧
      z.regs ok = (if (b && (V.take (J + 1)).all
        (lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i] fr.X'[j])) then 1 else 0) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + levelsAlloc fr.X.length fr.X'.length β (cL n n' β) ∧
      (∀ c < F, z.mem c = y.mem c) ∧ Keeps [t, pa, s, ok, jj, pF, pF2, frontier] y z := by
  obtain ⟨PL, hPL⟩ : ∃ p, y.regs pl = p := ⟨_, rfl⟩
  rw [hPL] at hpl
  obtain ⟨hplf, -, hent⟩ := hpl
  have ha : RatAt w y.mem (y.mem (PL + 1 + J)) V[J] F := by simpa using hent ⟨J, hJV⟩
  have hla : fr.X.length + 2 + (fr.X'.length + 2) ≤
      levelsAlloc fr.X.length fr.X'.length β (cL n n' β) := by
    unfold levelsAlloc ShellW.FilterW.alloc; omega
  have f1 : Fits w (PL + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PL + 1 + J) := hfit.of_le (by omega)
  have f3 : Fits w (J + 1) := hfit.of_le (by omega)
  unfold testBody
  wram_exec [hPL, hc.hone, hJ]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁pa, k₁⟩ : x₁.mem = y.mem ∧ x₁.regs pa = y.mem (PL + 1 + J) ∧
      ∀ q : Fin 229, q ≠ t → q ≠ pa → x₁.regs q = y.regs q := by
    subst hx₁
    exact ⟨rfl, by wram_simp, fun q h₁ h₂ => by wram_simp⟩
  wram_call (levels_exec hw x₁ (G := G) (G' := G') (X := fr.X) (X' := fr.X') (rho2 := fr.rho2)
    (rho2' := fr.rho2') (a := V[J]) (F := F) (i := i) (j := j) (β := β) (L := cL n n' β) hi hj
    (by rw [k₁ beta (by decide) (by decide)]; exact hc.hbeta)
    (by rw [k₁ frontier (by decide) (by decide)]; exact hF)
    (by rw [k₁ ix (by decide) (by decide)]; exact hix)
    (by rw [k₁ jx (by decide) (by decide)]; exact hjx)
    (by rw [em₁, k₁ pX (by decide) (by decide)]; exact Proj.vecListAt_mono hc.hX hF0)
    (by rw [em₁, k₁ pX2 (by decide) (by decide)]; exact Proj.vecListAt_mono hc.hX2 hF0)
    (by rw [em₁, k₁ pT (by decide) (by decide)]; exact hc.hT.mono hF0)
    (by rw [em₁, k₁ pT2 (by decide) (by decide)]; exact hc.hT2.mono hF0)
    (by rw [em₁, x₁pa]; exact ha)
    (hsz.Xd hw) (hsz.X'd hw) (hVd _ (List.getElem_mem hJV))
    (hsz.Td hw _ (List.getElem_mem hi)) (hsz.T'd hw _ (List.getElem_mem hj)) hfit)
    with y₁ ⟨hpF₁, hpF2₁, hV₁, hV2₁, hfr₁, hmem₁, hk₁⟩
  have hlen₁ : y₁.mem F = (levelF G fr.X fr.rho2 V[J] fr.X[i]).length := hV₁.2.1
  have hlen₂ : y₁.mem (F + fr.X.length + 2) = (levelF G' fr.X' fr.rho2' V[J] fr.X'[j]).length :=
    hV2₁.2.1
  have kk₁ : ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ pa → q ≠ pF → q ≠ pF2 → q ≠ frontier →
      y₁.regs q = y.regs q := fun q hq a₁ a₂ a₃ a₄ a₅ => by
    rw [hk₁ q hq (by simp [a₃, a₄, a₅]), k₁ q a₁ a₂]
  have y₁ok : y₁.regs ok = y.regs ok :=
    kk₁ ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have y₁jj : y₁.regs jj = J := by
    rw [kk₁ jj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hJ]
  have y₁one : y₁.regs one = 1 := by
    rw [kk₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hc.hone]
  have y₁zero : y₁.regs zero = 0 := by
    rw [kk₁ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hc.hzero]
  have hstep := all_take_succ (lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i] fr.X'[j]) V hJV
  have hT : testTime n n' fr.X.length fr.X'.length β =
      levelsTime n n' fr.X.length fr.X'.length β (cL n n' β) + 20 := rfl
  by_cases heq : (levelF G fr.X fr.rho2 V[J] fr.X[i]).length =
      (levelF G' fr.X' fr.rho2' V[J] fr.X'[j]).length
  · have hp : lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i] fr.X'[j] V[J] = true := by
      unfold lvEq; exact decide_eq_true heq
    wram_exec [hpF₁, hpF2₁, hlen₁, hlen₂, heq, y₁jj, y₁one]
    refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [hmem₁ c hc, em₁], fun q hq hS => ?_⟩
    · wram_simp
      rw [y₁ok, hok, hstep, hp, Bool.and_true]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := hS
      wram_simp
      exact kk₁ q hq a₁ a₂ a₆ a₇ a₈
  · have hp : lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i] fr.X'[j] V[J] = false := by
      unfold lvEq; exact decide_eq_false heq
    wram_exec [hpF₁, hpF2₁, hlen₁, hlen₂, heq, y₁jj, y₁one, y₁zero]
    refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [hmem₁ c hc, em₁], fun q hq hS => ?_⟩
    · wram_simp
      rw [hstep, hp, Bool.and_false, Bool.and_false]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := hS
      wram_simp
      exact kk₁ q hq a₁ a₂ a₆ a₇ a₈

/-- **The level test over one array** of level values at `pl`. -/
def testLoop : Code .standard 229 := ram[
  jj ← #0; nl ← *pl;
  while jj < nl do [ ⟪testBody⟫ ] ]

set_option maxHeartbeats 1600000 in
/-- **The level test over one array on the word RAM**: `ok` becomes `0` unless it was `1` and
every value `a` of the array has levels of equal sizes. -/
theorem testLoop_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F i j β : ℕ} {V : List ℚ}
    {b : Bool} (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hi : i < fr.X.length) (hj : j < fr.X'.length)
    (hix : y.regs ix = i) (hjx : y.regs jx = j)
    (hpl : VecAt w y.mem (y.regs pl) V.get F) (hVd : ∀ a ∈ V, ratDigits w a ≤ cL n n' β)
    (hok : y.regs ok = if b then 1 else 0)
    (hfit : Fits w (F + V.length * levelsAlloc fr.X.length fr.X'.length β (cL n n' β))) :
    ∃ z, ExecWithin w testLoop y z
        (V.length * (testTime n n' fr.X.length fr.X'.length β + 2) + 4) ∧
      z.regs ok = (if (b && V.all (lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i] fr.X'[j]))
        then 1 else 0) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + V.length * levelsAlloc fr.X.length fr.X'.length β (cL n n' β) ∧
      (∀ c < F, z.mem c = y.mem c) ∧ Keeps [jj, nl, t, pa, s, ok, pF, pF2, frontier] y z := by
  obtain ⟨PL, hPL⟩ : ∃ p, y.regs pl = p := ⟨_, rfl⟩
  have hlen : y.mem PL = V.length := by rw [← hPL]; exact hpl.2.1
  unfold testLoop
  wram_exec [hPL, hlen]
  refine WP.name fun y₀ hy₀ => ?_
  obtain ⟨em₀, y₀jj, y₀nl, k₀⟩ : y₀.mem = y.mem ∧ y₀.regs jj = 0 ∧ y₀.regs nl = V.length ∧
      ∀ q : Fin 229, q ≠ jj → q ≠ nl → y₀.regs q = y.regs q := by
    subst hy₀
    exact ⟨rfl, by wram_simp, by wram_simp, fun q h₁ h₂ => by wram_simp⟩
  let P : ℕ → Data 229 → Prop := fun K z =>
    Keeps [jj, nl, t, pa, s, ok, pF, pF2, frontier] y z ∧ z.regs nl = V.length ∧
      z.regs ok = (if (b && (V.take K).all (lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i]
        fr.X'[j])) then 1 else 0) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + K * levelsAlloc fr.X.length fr.X'.length β
        (cL n n' β) ∧ (∀ c < F, z.mem c = y.mem c)
  have hP₀ : P (y₀.regs jj) y₀ := by
    rw [y₀jj]
    refine ⟨fun q hq hS => ?_, y₀nl, ?_, ?_, ?_, fun c hc => by rw [em₀]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      exact k₀ q hS.1 hS.2.1
    · rw [k₀ ok (by decide) (by decide), hok, List.take_zero, List.all_nil, Bool.and_true]
    · rw [k₀ frontier (by decide) (by decide), hF]
    · rw [k₀ frontier (by decide) (by decide), hF]; omega
  obtain ⟨y₁, hrun, ⟨k₁, -, hok₁, hF0₁, hF1₁, hm₁⟩, -⟩ := ExecWithin.loop_count (index := jj)
    (limit := nl) (N := V.length) (body := testBody) P (fun z hz => hz.2.1)
    (fun z hz hzK => by
      obtain ⟨kz, hnlz, hokz, hF0z, hF1z, hmz⟩ := hz
      have hK1 : (z.regs jj + 1) * levelsAlloc fr.X.length fr.X'.length β (cL n n' β) ≤
          V.length * levelsAlloc fr.X.length fr.X'.length β (cL n n' β) :=
        Nat.mul_le_mul_right _ hzK
      obtain ⟨z', hz', hjj', hok', hF0', hF1', hm', kz'⟩ := testBody_exec hw z (G := G) (G' := G')
        (fr := fr) (F0 := F0) (F := z.regs frontier) (i := i) (j := j) (J := z.regs jj) (β := β)
        (V := V) (b := b)
        (hc.of_keeps kz (by simp) fun c hc => hmz c (by omega)) hsz (by omega) rfl hi hj
        (by rw [kz ix (by decide) (by decide), hix]) (by rw [kz jx (by decide) (by decide), hjx])
        rfl hzK
        (by rw [kz pl (by decide) (by decide)]; exact (hpl.mono_mem hmz).mono hF0z)
        hVd hokz (hfit.of_le (by rw [Nat.add_mul, Nat.one_mul] at hK1; omega))
      refine ⟨z', hz', ⟨(kz.trans (kz'.mono (by simp))), ?_, hok', by omega,
        by rw [Nat.add_mul, Nat.one_mul]; omega, fun c hc => by rw [hm' c (by omega), hmz c hc]⟩,
        hjj'⟩
      rw [kz' nl (by decide) (by decide), hnlz])
    (by rw [y₀jj]; exact Nat.zero_le _) hP₀
  rw [y₀jj, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨by omega, ?_, hF0₁, hF1₁, hm₁, k₁⟩
  rw [hok₁, List.take_length]

/-- **The level test** of the pair `(z, z')`: the test over the level values of `z`, then over
those of `z'`. -/
def levelTest : Code .standard 229 := ram[
  ok ← one; pl ← pLV; ⟪testLoop⟫; pl ← pLV2; ⟪testLoop⟫ ]

set_option maxHeartbeats 1600000 in
/-- **The level test on the word RAM**: `ok` is `1` exactly when every level value of `z` or of
`z'` has levels of equal sizes (`levelTestF`, as `List.all`). -/
theorem levelTest_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F i j β : ℕ}
    {V V' : List ℚ} (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hi : i < fr.X.length) (hj : j < fr.X'.length)
    (hix : y.regs ix = i) (hjx : y.regs jx = j)
    (hV : VecAt w y.mem (y.regs pLV) V.get F) (hV' : VecAt w y.mem (y.regs pLV2) V'.get F)
    (hVd : ∀ a ∈ V, ratDigits w a ≤ cL n n' β) (hV'd : ∀ a ∈ V', ratDigits w a ≤ cL n n' β)
    (hfit : Fits w (F + (V.length + V'.length) *
      levelsAlloc fr.X.length fr.X'.length β (cL n n' β))) :
    ∃ z, ExecWithin w levelTest y z
        ((V.length + V'.length) * (testTime n n' fr.X.length fr.X'.length β + 2) + 16) ∧
      z.regs ok = (if (V ++ V').all (lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i] fr.X'[j])
        then 1 else 0) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + (V.length + V'.length) *
        levelsAlloc fr.X.length fr.X'.length β (cL n n' β) ∧
      (∀ c < F, z.mem c = y.mem c) ∧ Keeps [pl, jj, nl, t, pa, s, ok, pF, pF2, frontier] y z := by
  have hmul : (V.length + V'.length) * levelsAlloc fr.X.length fr.X'.length β (cL n n' β) =
      V.length * levelsAlloc fr.X.length fr.X'.length β (cL n n' β) +
        V'.length * levelsAlloc fr.X.length fr.X'.length β (cL n n' β) := Nat.add_mul _ _ _
  have hmulT : (V.length + V'.length) * (testTime n n' fr.X.length fr.X'.length β + 2) =
      V.length * (testTime n n' fr.X.length fr.X'.length β + 2) +
        V'.length * (testTime n n' fr.X.length fr.X'.length β + 2) := Nat.add_mul _ _ _
  unfold levelTest
  wram_exec [hc.hone]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁ok, x₁pl, k₁⟩ : x₁.mem = y.mem ∧ x₁.regs ok = 1 ∧ x₁.regs pl = y.regs pLV ∧
      ∀ q : Fin 229, q ≠ ok → q ≠ pl → x₁.regs q = y.regs q := by
    subst hx₁
    exact ⟨rfl, by wram_simp, by wram_simp, fun q h₁ h₂ => by wram_simp⟩
  wram_call (testLoop_exec hw x₁ (G := G) (G' := G') (fr := fr) (F0 := F0) (F := F) (i := i)
    (j := j) (β := β) (V := V) (b := true)
    (hc.of_eq (fun q h₁ h₂ => k₁ q (fun h => by subst h; simp at h₂)
      (fun h => by subst h; simp at h₂)) fun c _ => by rw [em₁]) hsz hF0
    (by rw [k₁ frontier (by decide) (by decide), hF]) hi hj
    (by rw [k₁ ix (by decide) (by decide), hix]) (by rw [k₁ jx (by decide) (by decide), hjx])
    (by rw [em₁, x₁pl]; exact hV) hVd (by rw [x₁ok]; rfl) (hfit.of_le (by omega)))
    with y₁ ⟨hok₁, hF0₁, hF1₁, hm₁, k₂⟩
  have y₁pLV2 : y₁.regs pLV2 = y.regs pLV2 := by
    rw [k₂ pLV2 (by decide) (by decide), k₁ pLV2 (by decide) (by decide)]
  wram_exec [y₁pLV2]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂pl, k₃⟩ : x₂.mem = y₁.mem ∧ x₂.regs pl = y.regs pLV2 ∧
      ∀ q : Fin 229, q ≠ pl → x₂.regs q = y₁.regs q := by
    subst hx₂
    exact ⟨rfl, by wram_simp, fun q h₁ => by wram_simp⟩
  have kk₂ : ∀ q : Fin 229, 187 ≤ q.val → q.val ≤ 206 → x₂.regs q = y.regs q := by
    intro q h₁ h₂
    rw [k₃ q (fun h => by subst h; simp at h₂), k₂ q h₁ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at h₂)),
      k₁ q (fun h => by subst h; simp at h₂) (fun h => by subst h; simp at h₂)]
  wram_call (testLoop_exec hw x₂ (G := G) (G' := G') (fr := fr) (F0 := F0) (F := y₁.regs frontier)
    (i := i) (j := j) (β := β) (V := V') (b := V.all (lvEq G G' fr.X fr.X' fr.rho2 fr.rho2'
      fr.X[i] fr.X'[j]))
    (hc.of_eq kk₂ fun c hc => by rw [em₂, hm₁ c (by omega), em₁]) hsz (by omega)
    (by rw [k₃ frontier (by decide)]) hi hj
    (by rw [k₃ ix (by decide), k₂ ix (by decide) (by decide), k₁ ix (by decide) (by decide), hix])
    (by rw [k₃ jx (by decide), k₂ jx (by decide) (by decide), k₁ jx (by decide) (by decide), hjx])
    (by rw [em₂, x₂pl]; exact (hV'.mono_mem fun c hc => by rw [hm₁ c hc, em₁]).mono hF0₁)
    hV'd (by rw [k₃ ok (by decide), hok₁, Bool.true_and])
    (hfit.of_le (by omega)))
    with y₂ ⟨hok₂, hF0₂, hF1₂, hm₂, k₄⟩
  refine ⟨by omega, by rw [hok₂, List.all_append], by omega, by omega,
    fun c hc => by rw [hm₂ c (by omega), em₂, hm₁ c hc, em₁], fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ := hS
  rw [k₄ q hq (by simp [a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀]), k₃ q a₁,
    k₂ q hq (by simp [a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀]), k₁ q a₇ a₁]

/-! ### The squared radii of the centered levels and the chain node -/

/-- The bound on the bits of the entries of a centered level of at most `A` points
(`ShellW.sizes_centeredF`). -/
def cbF (n A β : ℕ) : ℕ := 2 * (β + ShellW.centerBits n A β)

/-- The bound on the digits of the entries of a centered level of at most `A` points. -/
def cdF (n A β : ℕ) : ℕ := 2 * (β + ShellW.centerDigits n A β β) + 1

/-- `β ≤ cbF n A β`. -/
theorem le_cbF (n A β : ℕ) : β ≤ cbF n A β := by unfold cbF; omega

/-- `β ≤ cdF n A β`. -/
theorem le_cdF (n A β : ℕ) : β ≤ cdF n A β := by unfold cdF; omega

/-- **Sizes of a centered level**: for a level `Fl` of at most `A` points with entries of at most
`β` bits, the entries of `centeredF G Fl` have at most `cbF n A β` bits and `cdF n A β` digits. -/
theorem sizes_centered_le {w : ℕ} (hw : 2 ≤ w) {G : Matrix (Fin n) (Fin n) ℚ}
    {Fl : List (Vec n)} {A β : ℕ} (hGb : ∀ i j, ratBits (G i j) ≤ β)
    (hFb : ∀ v ∈ Fl, ∀ i, ratBits (v i) ≤ β) (hA : Fl.length ≤ A) :
    (∀ v ∈ centeredF G Fl, ∀ i, ratBits (v i) ≤ cbF n A β) ∧
      ∀ v ∈ centeredF G Fl, ∀ i, ratDigits w (v i) ≤ cdF n A β := by
  have hGd : ∀ i j, ratDigits w (G i j) ≤ β :=
    fun i j => (DichotomyW.ratDigits_le_ratBits hw _).trans (hGb i j)
  have hFd : ∀ v ∈ Fl, ∀ i, ratDigits w (v i) ≤ β :=
    fun v hv i => (DichotomyW.ratDigits_le_ratBits hw _).trans (hFb v hv i)
  obtain ⟨h₁, h₂⟩ := ShellW.sizes_centeredF hw hGb hGd hFb hFd
  have m₁ : ShellW.centerBits n Fl.length β ≤ ShellW.centerBits n A β :=
    ShellW.centerBits_mono le_rfl hA le_rfl
  have m₂ : ShellW.centerDigits n Fl.length β β ≤ ShellW.centerDigits n A β β :=
    ShellW.centerDigits_mono le_rfl hA le_rfl le_rfl
  refine ⟨fun v hv i => (h₁ v hv i).trans ?_, fun v hv i => (h₂ v hv i).trans ?_⟩
  · unfold cbF; omega
  · unfold cdF; omega

/-- The instruction bound of `rho`. -/
def rhoTime (n n' A A' β : ℕ) : ℕ :=
  Form.time n (cbF n A β) (cdF n A β) + Form.time n' (cbF n' A' β) (cdF n' A' β) + 30

/-- The cells used by `rho`. -/
def rhoAlloc (n n' A A' β : ℕ) : ℕ :=
  Form.alloc n (cbF n A β) (cdF n A β) + Form.alloc n' (cbF n' A' β) (cdF n' A' β)

/-- **The squared radii** `headRho2F G Y = form G Y[0] Y[0]` and `headRho2F G' Y'` of the centered
levels at `pY`, `pY2` (`Form` on their first points). -/
def rho : Code .standard 229 := ram[
  t ← pY + two; t ← *t;
  mPg ← pG; mPx ← t; mPy ← t; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪Form.program.rename (natBank (by norm_num))⟫;
  prY ← mRes; frontier ← mFrontier;
  t ← pY2 + two; t ← *t;
  mPg ← pG2; mPx ← t; mPy ← t; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪Form.program.rename (natBank (by norm_num))⟫;
  prY2 ← mRes; frontier ← mFrontier ]

set_option maxHeartbeats 1600000 in
/-- **The squared radii on the word RAM.** -/
theorem rho_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {Y : List (Vec n)} {Y' : List (Vec n')}
    {F β₁ ℓ₁ β₂ ℓ₂ : ℕ} (hY0 : 0 < Y.length) (hY'0 : 0 < Y'.length)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (htwo : y.regs two = 2)
    (hF : y.regs frontier = F)
    (hpG : MatAt w y.mem (y.regs pG) G F) (hpG2 : MatAt w y.mem (y.regs pG2) G' F)
    (hpY : VecListAt w y.mem (y.regs pY) Y.get F)
    (hpY2 : VecListAt w y.mem (y.regs pY2) Y'.get F)
    (hGb : ∀ i j, ratBits (G i j) ≤ β₁) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ₁)
    (hYb : ∀ v ∈ Y, ∀ i, ratBits (v i) ≤ β₁) (hYd : ∀ v ∈ Y, ∀ i, ratDigits w (v i) ≤ ℓ₁)
    (hG'b : ∀ i j, ratBits (G' i j) ≤ β₂) (hG'd : ∀ i j, ratDigits w (G' i j) ≤ ℓ₂)
    (hY'b : ∀ v ∈ Y', ∀ i, ratBits (v i) ≤ β₂)
    (hY'd : ∀ v ∈ Y', ∀ i, ratDigits w (v i) ≤ ℓ₂)
    (hfit : Fits w (F + Form.alloc n β₁ ℓ₁ + Form.alloc n' β₂ ℓ₂)) :
    ∃ z, ExecWithin w rho y z (Form.time n β₁ ℓ₁ + Form.time n' β₂ ℓ₂ + 30) ∧
      RatAt w z.mem (z.regs prY) (headRho2F G Y) (z.regs frontier) ∧
      RatAt w z.mem (z.regs prY2) (headRho2F G' Y') (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + Form.alloc n β₁ ℓ₁ + Form.alloc n' β₂ ℓ₂ ∧
      (∀ c < F, z.mem c = y.mem c) ∧ Keeps [t, prY, prY2, frontier] y z := by
  obtain ⟨PY, hPY⟩ : ∃ p, y.regs pY = p := ⟨_, rfl⟩
  obtain ⟨PY2, hPY2⟩ : ∃ p, y.regs pY2 = p := ⟨_, rfl⟩
  rw [hPY] at hpY
  rw [hPY2] at hpY2
  have hv₁ : VecAt w y.mem (y.mem (PY + 2)) Y[0] F := by simpa using hpY.2.2.2 ⟨0, hY0⟩
  have hv₂ : VecAt w y.mem (y.mem (PY2 + 2)) Y'[0] F := by simpa using hpY2.2.2.2 ⟨0, hY'0⟩
  have hY0m : Y[0] ∈ Y := List.getElem_mem hY0
  have hY'0m : Y'[0] ∈ Y' := List.getElem_mem hY'0
  have hfa₁ : 2 ≤ Form.alloc n β₁ ℓ₁ := by unfold Form.alloc; omega
  have f₁ : Fits w (PY + 2) := hfit.of_le (by have := hpY.1; omega)
  have f₂ : Fits w (PY2 + 2) := hfit.of_le (by have := hpY2.1; omega)
  unfold rho
  wram_exec [hPY, htwo, hF]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁g, x₁x, x₁y, x₁beta, x₁half, x₁fr, k₁⟩ : x₁.mem = y.mem ∧
      x₁.regs mPg = y.regs pG ∧ x₁.regs mPx = y.mem (PY + 2) ∧ x₁.regs mPy = y.mem (PY + 2) ∧
      x₁.regs mBeta = y.regs beta ∧ x₁.regs mHalf = y.regs half ∧ x₁.regs mFrontier = F ∧
      ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → x₁.regs q = y.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, fun q hq h₁ => ?_⟩
    have n₁ : q ≠ mPg := ne_bank hq (by decide)
    have n₂ : q ≠ mPx := ne_bank hq (by decide)
    have n₃ : q ≠ mPy := ne_bank hq (by decide)
    have n₄ : q ≠ mBeta := ne_bank hq (by decide)
    have n₅ : q ≠ mHalf := ne_bank hq (by decide)
    have n₆ : q ≠ mFrontier := ne_bank hq (by decide)
    wram_simp
  wram_call (Form.exec hw (x₁.comap (natBank (k := 113) (n := 229) (by norm_num)))
    (G := G) (u := Y[0]) (v := Y[0]) (f := F) (β := β₁) (ℓ := ℓ₁)
    (by show x₁.regs mBeta = radix w; rw [x₁beta, hbeta])
    (by show x₁.regs mHalf = w / 2; rw [x₁half, hhalf])
    (by show x₁.regs mFrontier = F; exact x₁fr)
    (by show MatAt w x₁.mem (x₁.regs mPg) G F; rw [em₁, x₁g]; exact hpG)
    (by show VecAt w x₁.mem (x₁.regs mPx) Y[0] F; rw [em₁, x₁x]; exact hv₁)
    (by show VecAt w x₁.mem (x₁.regs mPy) Y[0] F; rw [em₁, x₁y]; exact hv₁)
    hGb hGd (hYb _ hY0m) (hYd _ hY0m) (hYb _ hY0m) (hYd _ hY0m) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hq₁, -, -, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs mFrontier = v := ⟨_, rfl⟩
  have hfr₁' : F₁ ≤ F + Form.alloc n β₁ ℓ₁ := hF₁ ▸ hfr₁
  replace hq₁ : RatAt w y₁.mem F (form G Y[0] Y[0]) F₁ := by rw [← hF₁]; exact hq₁
  have hFF₁ : F + 1 < F₁ := hq₁.1
  have k₂ : ∀ q : Fin 229, 187 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pY2 : y₁.regs pY2 = PY2 := by
    rw [k₂ pY2 (by decide), k₁ pY2 (by decide) (by decide), hPY2]
  have y₁two : y₁.regs two = 2 := by rw [k₂ two (by decide), k₁ two (by decide) (by decide), htwo]
  have y₁m : y₁.mem (PY2 + 2) = y.mem (PY2 + 2) := hm₁ _ (by have := hpY2.1; omega)
  have y₁pG2 : y₁.regs pG2 = y.regs pG2 := by
    rw [k₂ pG2 (by decide), k₁ pG2 (by decide) (by decide)]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₂ beta (by decide), k₁ beta (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₂ half (by decide), k₁ half (by decide) (by decide), hhalf]
  wram_exec [hres₁', hF₁, y₁pY2, y₁two, y₁m, y₁pG2, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂g, x₂x, x₂y, x₂beta, x₂half, x₂fr, x₂prY, k₃⟩ : x₂.mem = y₁.mem ∧
      x₂.regs mPg = y.regs pG2 ∧ x₂.regs mPx = y.mem (PY2 + 2) ∧
      x₂.regs mPy = y.mem (PY2 + 2) ∧ x₂.regs mBeta = radix w ∧ x₂.regs mHalf = w / 2 ∧
      x₂.regs mFrontier = F₁ ∧ x₂.regs prY = F ∧
      ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ prY → q ≠ frontier → x₂.regs q = y₁.regs q := by
    subst hx₂
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, fun q hq h₁ h₂ h₃ => ?_⟩
    have n₁ : q ≠ mPg := ne_bank hq (by decide)
    have n₂ : q ≠ mPx := ne_bank hq (by decide)
    have n₃ : q ≠ mPy := ne_bank hq (by decide)
    have n₄ : q ≠ mBeta := ne_bank hq (by decide)
    have n₅ : q ≠ mHalf := ne_bank hq (by decide)
    have n₆ : q ≠ mFrontier := ne_bank hq (by decide)
    wram_simp
  wram_call (Form.exec hw (x₂.comap (natBank (k := 113) (n := 229) (by norm_num)))
    (G := G') (u := Y'[0]) (v := Y'[0]) (f := F₁) (β := β₂) (ℓ := ℓ₂)
    (by show x₂.regs mBeta = radix w; exact x₂beta)
    (by show x₂.regs mHalf = w / 2; exact x₂half)
    (by show x₂.regs mFrontier = F₁; exact x₂fr)
    (by show MatAt w x₂.mem (x₂.regs mPg) G' F₁; rw [em₂, x₂g]
        exact RatVec.matAt_mono (hpG2.mono_mem hm₁) (by omega))
    (by show VecAt w x₂.mem (x₂.regs mPx) Y'[0] F₁; rw [em₂, x₂x]
        exact (hv₂.mono_mem hm₁).mono (by omega))
    (by show VecAt w x₂.mem (x₂.regs mPy) Y'[0] F₁; rw [em₂, x₂y]
        exact (hv₂.mono_mem hm₁).mono (by omega))
    hG'b hG'd (hY'b _ hY'0m) (hY'd _ hY'0m) (hY'b _ hY'0m) (hY'd _ hY'0m)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hq₂, -, -, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs mRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs mFrontier = v := ⟨_, rfl⟩
  have hfr₂' : F₂ ≤ F₁ + Form.alloc n' β₂ ℓ₂ := hF₂ ▸ hfr₂
  replace hq₂ : RatAt w y₂.mem F₁ (form G' Y'[0] Y'[0]) F₂ := by rw [← hF₂]; exact hq₂
  have hF₁₂ : F₁ + 1 < F₂ := hq₂.1
  have k₄ : ∀ q : Fin 229, 187 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have y₂prY : y₂.regs prY = F := by rw [k₄ prY (by decide), x₂prY]
  wram_exec [hres₂', hF₂]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    fun q hq hS => ?_⟩
  · wram_simp
    rw [y₂prY, headRho2F_eq hY0]
    exact (hq₁.mono_mem fun c hc => by rw [hmem₂ c hc, em₂]).mono (by omega)
  · wram_simp
    rw [headRho2F_eq hY'0]
    exact hq₂
  · wram_simp; rw [hmem₂ c (by omega), em₂, hm₁ c hc]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hS
    wram_simp
    rw [k₄ q hq, k₃ q hq a₁ a₂ a₄, k₂ q hq, k₁ q hq a₁]

/-- **The chain node** at the frontier: the shell request `[1, D, →Y, →ρ_Y, →Y', →ρ_Y']` followed
by the pointer to the chain so far, which it heads. -/
def nodeCode : Code .standard 229 := ram[
  pn ← frontier; *pn ← one; t ← pn + one; *t ← dd; t ← t + one; *t ← pY;
  t ← t + one; *t ← prY; t ← t + one; *t ← pY2; t ← t + one; *t ← prY2;
  t ← t + one; *t ← ptr; ptr ← pn; frontier ← t + one ]

/-- **The chain node on the word RAM**: seven cells at the frontier `F`. -/
theorem nodeCode_exec {w : ℕ} (y : Data 229) {F : ℕ} (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hfit : Fits w (F + 7)) :
    ∃ z, ExecWithin w nodeCode y z 20 ∧ z.regs ptr = F ∧ z.regs frontier = F + 7 ∧
      z.mem F = 1 ∧ z.mem (F + 1) = y.regs dd ∧ z.mem (F + 2) = y.regs pY ∧
      z.mem (F + 3) = y.regs prY ∧ z.mem (F + 4) = y.regs pY2 ∧ z.mem (F + 5) = y.regs prY2 ∧
      z.mem (F + 6) = y.regs ptr ∧ (∀ c < F, z.mem c = y.mem c) ∧
      Keeps [pn, t, ptr, frontier] y z := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have f4 : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f5 : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f6 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f7 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold nodeCode
  wram_exec [hF, hone]
  refine ⟨by wram_simp, by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_,
    fun q hq hS => ?_⟩
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hS
    wram_simp

/-! ### One level value of a pair that passed the level test -/

/-- `RDPreW.time` grows with the number of points. -/
theorem rdPre_time_le {n n' k k' β ℓ : ℕ} (hk : k ≤ k') :
    BaseCosetsW.RDPreW.time n n' k β ℓ ≤ BaseCosetsW.RDPreW.time n n' k' β ℓ := by
  unfold BaseCosetsW.RDPreW.time BaseCosetsW.RDPreW.mainTime BaseCosetsW.RDPreW.tailTime
  simp only [BaseCosetsW.RDPreW.cβ, BaseCosetsW.RDPreW.cℓ]
  gcongr

/-- `RDPreW.alloc` grows with the number of points. -/
theorem rdPre_alloc_le {n n' k k' β ℓ : ℕ} (hk : k ≤ k') :
    BaseCosetsW.RDPreW.alloc n n' k β ℓ ≤ BaseCosetsW.RDPreW.alloc n n' k' β ℓ := by
  unfold BaseCosetsW.RDPreW.alloc BaseCosetsW.RDPreW.tailAlloc
  simp only [BaseCosetsW.RDPreW.cβ, BaseCosetsW.RDPreW.cℓ]
  gcongr

/-- **The inner test as the test of `R_D`**: under the level test, a level value `a` of `z` gives a
level comparison exactly when the tests of `R_D` (`BaseCosetsW.rDTest`, computed by
`BaseCosetsW.RDPreW`) pass on the two levels. -/
theorem tripF_eq_ite {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' a : ℚ} {zs : List (Vec n)} {i : ℕ}
    {z : Vec n} {z' : Vec n'} (hz : zs.getD i 0 = z)
    (ht : levelTestF G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2') z z' =
      true)
    (ha : a ∈ levelValuesF G X rho2 (thresholdF G X rho2) z) :
    tripF G G' X X' rho2 rho2' zs i z' a =
      if BaseCosetsW.rDTest G G' (levelF G X rho2 a z) (levelF G' X' rho2' a z') = true then
        some (i, z', a) else none := by
  unfold tripF
  rw [hz]
  exact if_congr (Step5CoW.rDTest_iff_of_levelTestF ht ha).symm rfl rfl

/-- The instruction bound of one level value of a pair that passed the level test. -/
def tripleTime (n n' A A' β : ℕ) : ℕ :=
  levelsTime n n' A A' β (cL n n' β) + BaseCosetsW.RDPreW.time n n' A β β + rhoTime n n' A A' β +
    60

/-- The cells used for one level value. -/
def tripleAlloc (n n' A A' β : ℕ) : ℕ :=
  levelsAlloc A A' β (cL n n' β) + BaseCosetsW.RDPreW.alloc n n' A β β + rhoAlloc n n' A A' β +
    7

/-- **One level value** `a` (the `jj`-th from the end of the level values at `pLV`) of the pair
`(z, z')`: the levels (`levels`), the tests of `R_D` and the centered levels (`RDPreW`), and, if
the tests pass, the squared radii (`rho`) and the chain node of the request (`nodeCode`). -/
def tripleBody : Code .standard 229 := ram[
  t ← nl - one; t ← t - jj; s ← pLV + one; t ← s + t; pa ← *t;
  ⟪levels⟫;
  rPg ← pG; rPg2 ← pG2; rPf ← pF; rPf2 ← pF2; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪BaseCosetsW.RDPreW.program.rename (natBank (by norm_num))⟫;
  frontier ← rFrontier; t ← rFlag;
  if t = one then [ pY ← rRc; pY2 ← rRc2; ⟪rho⟫; ⟪nodeCode⟫ ] else [ t ← t ];
  jj ← jj + one ]

set_option maxHeartbeats 3200000 in
/-- **One level value on the word RAM**: the chain gains the request of the level comparison
`(i, z', a)` exactly when `tripF` keeps it. -/
theorem tripleBody_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F i0 j0 i J β : ℕ}
    {LV : List ℚ} {R : List (ℕ × Vec n' × ℚ)}
    (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hi : i0 < fr.X.length) (hj : j0 < fr.X'.length)
    (hix : y.regs ix = i0) (hjx : y.regs jx = j0) (hz : fr.zs.getD i 0 = fr.X[i0])
    (htest : levelTestF G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
      (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[j0] = true)
    (hLVe : LV = levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
    (hLV : VecAt w y.mem (y.regs pLV) LV.get F) (hnl : y.regs nl = LV.length)
    (hJ : y.regs jj = J) (hJV : J < LV.length)
    (hch : Step5CoW.TripChainAt G G' fr w y.mem (y.regs ptr)
      ((LV.drop (LV.length - J)).filterMap
        (tripF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i fr.X'[j0]) ++ R) F)
    (hfit : Fits w (F + tripleAlloc n n' fr.X.length fr.X'.length β)) :
    ∃ z, ExecWithin w tripleBody y z (tripleTime n n' fr.X.length fr.X'.length β) ∧
      z.regs jj = J + 1 ∧
      Step5CoW.TripChainAt G G' fr w z.mem (z.regs ptr)
        ((LV.drop (LV.length - (J + 1))).filterMap
          (tripF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i fr.X'[j0]) ++ R) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + tripleAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      Keeps [t, s, pa, pF, pF2, frontier, pY, pY2, prY, prY2, pn, ptr, jj] y z := by
  obtain ⟨PLV, hPLV⟩ : ∃ p, y.regs pLV = p := ⟨_, rfl⟩
  rw [hPLV] at hLV
  obtain ⟨hLVf, -, hLVent⟩ := hLV
  obtain ⟨j, hjdef⟩ : ∃ j, LV.length - 1 - J = j := ⟨_, rfl⟩
  have hjL : j < LV.length := by omega
  have hd1 : LV.length - J = j + 1 := by omega
  have hd2 : LV.length - (J + 1) = j := by omega
  have ha : RatAt w y.mem (y.mem (PLV + 1 + j)) LV[j] F := by simpa using hLVent ⟨j, hjL⟩
  have haLV : LV[j] ∈ levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0] := by
    rw [← hLVe]; exact List.getElem_mem hjL
  have hzX : fr.X[i0] ∈ fr.X := List.getElem_mem hi
  have hz'X : fr.X'[j0] ∈ fr.X' := List.getElem_mem hj
  have had : ratDigits w LV[j] ≤ cL n n' β := hsz.lvd hw hzX _ haLV
  obtain ⟨Fl, hFl⟩ : ∃ L, levelF G fr.X fr.rho2 LV[j] fr.X[i0] = L := ⟨_, rfl⟩
  obtain ⟨Fl', hFl'⟩ : ∃ L, levelF G' fr.X' fr.rho2' LV[j] fr.X'[j0] = L := ⟨_, rfl⟩
  have hFlX : ∀ v ∈ Fl, v ∈ fr.X := fun v hv => mem_of_mem_levelF (hFl ▸ hv)
  have hFl'X : ∀ v ∈ Fl', v ∈ fr.X' := fun v hv => mem_of_mem_levelF (hFl' ▸ hv)
  have hFlA : Fl.length ≤ fr.X.length := hFl ▸ length_levelF_le _ _ _ _
  have hFl'A : Fl'.length ≤ fr.X'.length := hFl' ▸ length_levelF_le _ _ _ _
  have hFl0 : 0 < Fl.length :=
    List.length_pos_of_ne_nil (hFl ▸ Step5CoW.levelF_ne_nil_of_mem_levelValuesF haLV)
  have hφ := tripF_eq_ite (G := G) (G' := G') (i := i) (zs := fr.zs) (z' := fr.X'[j0]) hz htest
    haLV
  rw [hFl, hFl'] at hφ
  have hTA : tripleAlloc n n' fr.X.length fr.X'.length β =
      levelsAlloc fr.X.length fr.X'.length β (cL n n' β) +
        BaseCosetsW.RDPreW.alloc n n' fr.X.length β β + rhoAlloc n n' fr.X.length fr.X'.length β +
          7 := rfl
  have hTT : tripleTime n n' fr.X.length fr.X'.length β =
      levelsTime n n' fr.X.length fr.X'.length β (cL n n' β) +
        BaseCosetsW.RDPreW.time n n' fr.X.length β β + rhoTime n n' fr.X.length fr.X'.length β +
          60 := rfl
  have hRA : rhoAlloc n n' fr.X.length fr.X'.length β =
      Form.alloc n (cbF n fr.X.length β) (cdF n fr.X.length β) +
        Form.alloc n' (cbF n' fr.X'.length β) (cdF n' fr.X'.length β) := rfl
  have hRT : rhoTime n n' fr.X.length fr.X'.length β =
      Form.time n (cbF n fr.X.length β) (cdF n fr.X.length β) +
        Form.time n' (cbF n' fr.X'.length β) (cdF n' fr.X'.length β) + 30 := rfl
  have hla : fr.X.length + 2 + (fr.X'.length + 2) ≤
      levelsAlloc fr.X.length fr.X'.length β (cL n n' β) := by
    unfold levelsAlloc ShellW.FilterW.alloc; omega
  have hra := rdPre_alloc_le (n := n) (n' := n') (β := β) (ℓ := β) hFlA
  have hrt := rdPre_time_le (n := n) (n' := n') (β := β) (ℓ := β) hFlA
  have fL : Fits w LV.length := hfit.of_le (by omega)
  have f1 : Fits w (PLV + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PLV + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (J + 1) := hfit.of_le (by omega)
  unfold tripleBody
  wram_exec [hnl, hc.hone, hJ, hjdef, hPLV]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁pa, k₁⟩ : x₁.mem = y.mem ∧ x₁.regs pa = y.mem (PLV + 1 + j) ∧
      ∀ q : Fin 229, q ≠ t → q ≠ s → q ≠ pa → x₁.regs q = y.regs q := by
    subst hx₁
    exact ⟨rfl, by wram_simp, fun q h₁ h₂ h₃ => by wram_simp⟩
  -- 1. the levels
  wram_call (levels_exec hw x₁ (G := G) (G' := G') (X := fr.X) (X' := fr.X') (rho2 := fr.rho2)
    (rho2' := fr.rho2') (a := LV[j]) (F := F) (i := i0) (j := j0) (β := β) (L := cL n n' β) hi hj
    (by rw [k₁ beta (by decide) (by decide) (by decide)]; exact hc.hbeta)
    (by rw [k₁ frontier (by decide) (by decide) (by decide)]; exact hF)
    (by rw [k₁ ix (by decide) (by decide) (by decide)]; exact hix)
    (by rw [k₁ jx (by decide) (by decide) (by decide)]; exact hjx)
    (by rw [em₁, k₁ pX (by decide) (by decide) (by decide)]; exact Proj.vecListAt_mono hc.hX hF0)
    (by rw [em₁, k₁ pX2 (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono hc.hX2 hF0)
    (by rw [em₁, k₁ pT (by decide) (by decide) (by decide)]; exact hc.hT.mono hF0)
    (by rw [em₁, k₁ pT2 (by decide) (by decide) (by decide)]; exact hc.hT2.mono hF0)
    (by rw [em₁, x₁pa]; exact ha)
    (hsz.Xd hw) (hsz.X'd hw) had (hsz.Td hw _ hzX) (hsz.T'd hw _ hz'X) (hfit.of_le (by omega)))
    with y₁ ⟨hpF₁, hpF2₁, hV₁, hV2₁, hfr₁, hmem₁, hk₁⟩
  rw [hFl, hfr₁] at hV₁
  rw [hFl', hfr₁] at hV2₁
  have kk₁ : ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ s → q ≠ pa → q ≠ pF → q ≠ pF2 →
      q ≠ frontier → y₁.regs q = y.regs q := fun q hq a₁ a₂ a₃ a₄ a₅ a₆ => by
    rw [hk₁ q hq (by simp [a₄, a₅, a₆]), k₁ q a₁ a₂ a₃]
  have y₁pG : y₁.regs pG = y.regs pG :=
    kk₁ pG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have y₁pG2 : y₁.regs pG2 = y.regs pG2 :=
    kk₁ pG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have y₁beta : y₁.regs beta = radix w := by
    rw [kk₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hc.hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [kk₁ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hc.hhalf]
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  -- 2. the tests of `R_D` and the centered levels
  wram_exec [hpF₁, hpF2₁, hfr₁, y₁pG, y₁pG2, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂g, x₂g2, x₂f, x₂f2, x₂beta, x₂half, x₂fr, k₂⟩ : x₂.mem = y₁.mem ∧
      x₂.regs rPg = y.regs pG ∧ x₂.regs rPg2 = y.regs pG2 ∧ x₂.regs rPf = F ∧
      x₂.regs rPf2 = F + fr.X.length + 2 ∧ x₂.regs rBeta = radix w ∧ x₂.regs rHalf = w / 2 ∧
      x₂.regs rFrontier = F + fr.X.length + 2 + (fr.X'.length + 2) ∧
      ∀ q : Fin 229, 187 ≤ q.val → x₂.regs q = y₁.regs q := by
    subst hx₂
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, fun q hq => ?_⟩
    have n₁ : q ≠ rPg := ne_bank hq (by decide)
    have n₂ : q ≠ rPg2 := ne_bank hq (by decide)
    have n₃ : q ≠ rPf := ne_bank hq (by decide)
    have n₄ : q ≠ rPf2 := ne_bank hq (by decide)
    have n₅ : q ≠ rBeta := ne_bank hq (by decide)
    have n₆ : q ≠ rHalf := ne_bank hq (by decide)
    have n₇ : q ≠ rFrontier := ne_bank hq (by decide)
    wram_simp
  have hmG : ∀ c < F0, x₂.mem c = y.mem c := fun c hc => by rw [em₂, hm₁ c (by omega)]
  wram_call (BaseCosetsW.RDPreW.exec hw (x₂.comap (natBank (k := 187) (n := 229) (by norm_num)))
    (G := G) (G' := G') (F := Fl) (F' := Fl') (f := F + fr.X.length + 2 + (fr.X'.length + 2))
    (β := β) (ℓ := β)
    (by show x₂.regs rBeta = radix w; exact x₂beta)
    (by show x₂.regs rHalf = w / 2; exact x₂half)
    (by show x₂.regs rFrontier = _; exact x₂fr)
    (by show MatAt w x₂.mem (x₂.regs rPg) G _; rw [x₂g]
        exact RatVec.matAt_mono (hc.hG.mono_mem hmG) (by omega))
    (by show MatAt w x₂.mem (x₂.regs rPg2) G' _; rw [x₂g2]
        exact RatVec.matAt_mono (hc.hG2.mono_mem hmG) (by omega))
    (by show VecListAt w x₂.mem (x₂.regs rPf) Fl.get _; rw [em₂, x₂f]; exact hV₁)
    (by show VecListAt w x₂.mem (x₂.regs rPf2) Fl'.get _; rw [em₂, x₂f2]; exact hV2₁)
    hsz.Gb (hsz.Gd hw) hsz.G'b (hsz.G'd hw)
    (fun v hv => hsz.Xb v (hFlX v hv)) (fun v hv => hsz.Xd hw v (hFlX v hv))
    (fun v hv => hsz.X'b v (hFl'X v hv)) (fun v hv => hsz.X'd hw v (hFl'X v hv))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hflag₂, hres₂, hF0₂, hF1₂, hmem₂, -⟩, hout₂⟩
  have hflag₂' : y₂.regs rFlag = if BaseCosetsW.rDTest G G' Fl Fl' = true then 1 else 0 := hflag₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs rFrontier = v := ⟨_, rfl⟩
  have hF0₂' : F + fr.X.length + 2 + (fr.X'.length + 2) ≤ F₂ := hF₂ ▸ hF0₂
  have hF1₂' : F₂ ≤ F + fr.X.length + 2 + (fr.X'.length + 2) +
      BaseCosetsW.RDPreW.alloc n n' Fl.length β β := hF₂ ▸ hF1₂
  have k₃ : ∀ q : Fin 229, 187 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have kk₂ : ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ s → q ≠ pa → q ≠ pF → q ≠ pF2 →
      q ≠ frontier → y₂.regs q = y.regs q := fun q hq a₁ a₂ a₃ a₄ a₅ a₆ => by
    rw [k₃ q hq, k₂ q hq, kk₁ q hq a₁ a₂ a₃ a₄ a₅ a₆]
  have hm₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by
    rw [hmem₂ c (by omega), em₂, hm₁ c hc]
  have y₂one : y₂.regs one = 1 := by
    rw [kk₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hc.hone]
  have y₂jj : y₂.regs jj = J := by
    rw [kk₂ jj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hJ]
  have hch' : Step5CoW.TripChainAt G G' fr w y₂.mem (y₂.regs ptr)
      ((LV.drop (j + 1)).filterMap (tripF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i fr.X'[j0]) ++ R)
      F := by
    rw [kk₂ ptr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), ← hd1]
    exact Step5CoW.TripChainAt.mono_mem hm₂ hch
  rw [hd2, filterMap_drop_eq LV _ hjL]
  by_cases hrd : BaseCosetsW.rDTest G G' Fl Fl' = true
  · -- the tests of `R_D` pass: the request is added to the chain
    have hflag : y₂.regs rFlag = 1 := by rw [hflag₂']; simp [hrd]
    have hφ1 : tripF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i fr.X'[j0] LV[j] =
        some (i, fr.X'[j0], LV[j]) := by rw [hφ]; simp [hrd]
    obtain ⟨-, -, hY, hY'⟩ := hres₂ hrd
    replace hY : VecListAt w y₂.mem (y₂.regs rRc) (centeredF G Fl).get F₂ := by
      rw [← hF₂]; exact hY
    replace hY' : VecListAt w y₂.mem (y₂.regs rRc2) (centeredF G' Fl').get F₂ := by
      rw [← hF₂]; exact hY'
    have hlenEq : Fl.length = Fl'.length := by
      have h := hrd
      simp only [BaseCosetsW.rDTest, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have hY0 : 0 < (centeredF G Fl).length := by
      unfold centeredF; rw [List.length_map]; exact hFl0
    have hY'0 : 0 < (centeredF G' Fl').length := by
      unfold centeredF; rw [List.length_map]; omega
    obtain ⟨hYb, hYd⟩ := sizes_centered_le hw (A := fr.X.length) hsz.Gb
      (fun v hv => hsz.Xb v (hFlX v hv)) hFlA
    obtain ⟨hY'b, hY'd⟩ := sizes_centered_le hw (A := fr.X'.length) hsz.G'b
      (fun v hv => hsz.X'b v (hFl'X v hv)) hFl'A
    wram_exec [hflag, y₂one, hF₂]
    refine WP.name fun x₃ hx₃ => ?_
    obtain ⟨em₃, x₃Y, x₃Y2, x₃fr, k₄⟩ : x₃.mem = y₂.mem ∧ x₃.regs pY = y₂.regs rRc ∧
        x₃.regs pY2 = y₂.regs rRc2 ∧ x₃.regs frontier = F₂ ∧
        ∀ q : Fin 229, q ≠ frontier → q ≠ t → q ≠ pY → q ≠ pY2 → x₃.regs q = y₂.regs q := by
      subst hx₃
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun q h₁ h₂ h₃ h₄ => by wram_simp⟩
    have kk₃ : ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ s → q ≠ pa → q ≠ pF → q ≠ pF2 →
        q ≠ frontier → q ≠ pY → q ≠ pY2 → x₃.regs q = y.regs q :=
      fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => by
        rw [k₄ q a₆ a₁ a₇ a₈, kk₂ q hq a₁ a₂ a₃ a₄ a₅ a₆]
    have hmG₃ : ∀ c < F0, x₃.mem c = y.mem c := fun c hc => by
      rw [em₃, hm₂ c (by omega)]
    wram_call (rho_exec hw x₃ (G := G) (G' := G') (Y := centeredF G Fl) (Y' := centeredF G' Fl')
      (F := F₂) (β₁ := cbF n fr.X.length β) (ℓ₁ := cdF n fr.X.length β)
      (β₂ := cbF n' fr.X'.length β) (ℓ₂ := cdF n' fr.X'.length β) hY0 hY'0
      (by rw [kk₃ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]; exact hc.hbeta)
      (by rw [kk₃ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]; exact hc.hhalf)
      (by rw [kk₃ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]; exact hc.htwo)
      x₃fr
      (by rw [kk₃ pG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
          exact RatVec.matAt_mono (hc.hG.mono_mem hmG₃) (by omega))
      (by rw [kk₃ pG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
          exact RatVec.matAt_mono (hc.hG2.mono_mem hmG₃) (by omega))
      (by rw [em₃, x₃Y]; exact hY) (by rw [em₃, x₃Y2]; exact hY')
      (fun i j => (hsz.Gb i j).trans (le_cbF _ _ _))
      (fun i j => (hsz.Gd hw i j).trans (le_cdF _ _ _)) hYb hYd
      (fun i j => (hsz.G'b i j).trans (le_cbF _ _ _))
      (fun i j => (hsz.G'd hw i j).trans (le_cdF _ _ _)) hY'b hY'd
      (hfit.of_le (by omega)))
      with y₃ ⟨hq₃, hq2₃, hF0₃, hF1₃, hm₃, k₅⟩
    obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
    rw [hF₃] at hq₃ hq2₃ hF0₃ hF1₃
    have kk₄ : ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ s → q ≠ pa → q ≠ pF → q ≠ pF2 →
        q ≠ frontier → q ≠ pY → q ≠ pY2 → q ≠ prY → q ≠ prY2 → y₃.regs q = y.regs q :=
      fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ => by
        rw [k₅ q hq (by simp [a₁, a₆, a₉, a₁₀]), kk₃ q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈]
    have y₃one : y₃.regs one = 1 := by
      rw [kk₄ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), hc.hone]
    wram_call (nodeCode_exec (w := w) y₃ (F := F₃) hF₃ y₃one (hfit.of_le (by omega)))
      with y₄ ⟨hptr₄, hfr₄, c₀, c₁, c₂, c₃, c₄, c₅, c₆, hm₄, k₆⟩
    have y₄jj : y₄.regs jj = J := by
      rw [k₆ jj (by decide) (by decide), kk₄ jj (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hJ]
    have hm₄' : ∀ c < F, y₄.mem c = y.mem c := fun c hc => by
      rw [hm₄ c (by omega), hm₃ c (by omega), em₃, hm₂ c hc]
    have y₄one : y₄.regs one = 1 := by rw [k₆ one (by decide) (by decide), y₃one]
    wram_exec [y₄jj, y₄one]
    refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hm₄' c hc, fun q hq hS => ?_⟩
    · wram_simp
      rw [hptr₄, hfr₄, hφ1, Option.toList_some, List.singleton_append, List.cons_append]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have hreqE : step5CoShellReq G G' fr (i, fr.X'[j0], LV[j]) =
            .shell fr.D (centeredF G Fl) (headRho2F G (centeredF G Fl)) (centeredF G' Fl')
              (headRho2F G' (centeredF G' Fl')) := by
          simp only [step5CoShellReq, step5SolverArgsF, hz, hFl, hFl']
        rw [hreqE]
        have hmY : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by
          rw [hm₄ c (by omega), hm₃ c hc, em₃]
        refine ⟨c₀, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [c₁, kk₄ dd (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hc.hdd]
        · rw [c₂, k₅ pY (by decide) (by decide), x₃Y]
          exact Proj.vecListAt_mono (hY.mono_mem hmY) (by omega)
        · rw [c₃]
          exact (hq₃.mono_mem fun c hc => hm₄ c hc).mono (by omega)
        · rw [c₄, k₅ pY2 (by decide) (by decide), x₃Y2]
          exact Proj.vecListAt_mono (hY'.mono_mem hmY) (by omega)
        · rw [c₅]
          exact (hq2₃.mono_mem fun c hc => hm₄ c hc).mono (by omega)
      · rw [c₆, kk₄ ptr (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        have h := Step5CoW.TripChainAt.mono_mem (fun c hc => (hm₄' c hc).trans (hm₂ c hc).symm)
          hch'
        rw [kk₂ ptr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)] at h
        exact Step5CoW.TripChainAt.mono (by omega) h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃⟩ := hS
      wram_simp
      rw [k₆ q hq (by simp [a₆, a₁, a₁₁, a₁₂]),
        kk₄ q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀]
  · -- the tests fail: the chain is unchanged
    have hflag : y₂.regs rFlag = 0 := by rw [hflag₂']; simp [hrd]
    have hφ0 : tripF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i fr.X'[j0] LV[j] = none := by
      rw [hφ]; simp [hrd]
    wram_exec [hflag, y₂one, hF₂, y₂jj]
    refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hm₂ c hc, fun q hq hS => ?_⟩
    · wram_simp
      rw [hφ0, Option.toList_none, List.nil_append]
      exact Step5CoW.TripChainAt.mono (by omega) hch'
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃⟩ := hS
      wram_simp
      exact kk₂ q hq a₁ a₂ a₃ a₄ a₅ a₆

/-- **The level values of a pair that passed the level test**, from the last to the first, so that
the requests are prepended to the chain in the order of `step5LevelTriplesF`. -/
def tripleLoop : Code .standard 229 := ram[
  jj ← #0; nl ← *pLV;
  while jj < nl do [ ⟪tripleBody⟫ ] ]

set_option maxHeartbeats 1600000 in
/-- **The level values of a pair on the word RAM**: the chain gains the requests of
`LV.filterMap (tripF … i z')` in front. -/
theorem tripleLoop_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F i0 j0 i β : ℕ}
    {LV : List ℚ} {R : List (ℕ × Vec n' × ℚ)}
    (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hi : i0 < fr.X.length) (hj : j0 < fr.X'.length)
    (hix : y.regs ix = i0) (hjx : y.regs jx = j0) (hz : fr.zs.getD i 0 = fr.X[i0])
    (htest : levelTestF G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
      (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[j0] = true)
    (hLVe : LV = levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
    (hLV : VecAt w y.mem (y.regs pLV) LV.get F)
    (hch : Step5CoW.TripChainAt G G' fr w y.mem (y.regs ptr) R F)
    (hfit : Fits w (F + LV.length * tripleAlloc n n' fr.X.length fr.X'.length β)) :
    ∃ z, ExecWithin w tripleLoop y z
        (LV.length * (tripleTime n n' fr.X.length fr.X'.length β + 2) + 4) ∧
      Step5CoW.TripChainAt G G' fr w z.mem (z.regs ptr)
        (LV.filterMap (tripF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i fr.X'[j0]) ++ R)
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + LV.length * tripleAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      Keeps [nl, jj, t, s, pa, pF, pF2, frontier, pY, pY2, prY, prY2, pn, ptr] y z := by
  obtain ⟨PLV, hPLV⟩ : ∃ p, y.regs pLV = p := ⟨_, rfl⟩
  have hlen : y.mem PLV = LV.length := by rw [← hPLV]; exact hLV.2.1
  unfold tripleLoop
  wram_exec [hPLV, hlen]
  refine WP.name fun y₀ hy₀ => ?_
  obtain ⟨em₀, y₀jj, y₀nl, k₀⟩ : y₀.mem = y.mem ∧ y₀.regs jj = 0 ∧ y₀.regs nl = LV.length ∧
      ∀ q : Fin 229, q ≠ jj → q ≠ nl → y₀.regs q = y.regs q := by
    subst hy₀
    exact ⟨rfl, by wram_simp, by wram_simp, fun q h₁ h₂ => by wram_simp⟩
  let P : ℕ → Data 229 → Prop := fun K z =>
    Keeps [nl, jj, t, s, pa, pF, pF2, frontier, pY, pY2, prY, prY2, pn, ptr] y z ∧
      z.regs nl = LV.length ∧
      Step5CoW.TripChainAt G G' fr w z.mem (z.regs ptr)
        ((LV.drop (LV.length - K)).filterMap
          (tripF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i fr.X'[j0]) ++ R) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + K * tripleAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ c < F, z.mem c = y.mem c)
  have hP₀ : P (y₀.regs jj) y₀ := by
    rw [y₀jj]
    refine ⟨fun q hq hS => ?_, y₀nl, ?_, ?_, ?_, fun c hc => by rw [em₀]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      exact k₀ q hS.2.1 hS.1
    · rw [Nat.sub_zero, List.drop_length, List.filterMap_nil, List.nil_append,
        k₀ ptr (by decide) (by decide), k₀ frontier (by decide) (by decide), hF, em₀]
      exact hch
    · rw [k₀ frontier (by decide) (by decide), hF]
    · rw [k₀ frontier (by decide) (by decide), hF]; omega
  obtain ⟨y₁, hrun, ⟨k₁, -, hch₁, hF0₁, hF1₁, hm₁⟩, -⟩ := ExecWithin.loop_count (index := jj)
    (limit := nl) (N := LV.length) (body := tripleBody) P (fun z hz => hz.2.1)
    (fun z hz hzK => by
      obtain ⟨kz, hnlz, hchz, hF0z, hF1z, hmz⟩ := hz
      have hK1 : (z.regs jj + 1) * tripleAlloc n n' fr.X.length fr.X'.length β ≤
          LV.length * tripleAlloc n n' fr.X.length fr.X'.length β := Nat.mul_le_mul_right _ hzK
      obtain ⟨z', hz', hjj', hch', hF0', hF1', hm', kz'⟩ := tripleBody_exec hw z (G := G)
        (G' := G') (fr := fr) (F0 := F0) (F := z.regs frontier) (i0 := i0) (j0 := j0) (i := i)
        (J := z.regs jj) (β := β) (LV := LV) (R := R)
        (hc.of_keeps kz (by simp) fun c hc => hmz c (by omega)) hsz (by omega) rfl hi hj
        (by rw [kz ix (by decide) (by decide), hix]) (by rw [kz jx (by decide) (by decide), hjx])
        hz htest hLVe
        (by rw [kz pLV (by decide) (by decide)]; exact (hLV.mono_mem hmz).mono hF0z)
        hnlz rfl hzK hchz
        (hfit.of_le (by rw [Nat.add_mul, Nat.one_mul] at hK1; omega))
      refine ⟨z', hz', ⟨kz.trans (kz'.mono (by simp)),
        by rw [kz' nl (by decide) (by decide), hnlz], hch', by omega,
        by rw [Nat.add_mul, Nat.one_mul]; omega, fun c hc => by rw [hm' c (by omega), hmz c hc]⟩,
        hjj'⟩)
    (by rw [y₀jj]; exact Nat.zero_le _) hP₀
  rw [y₀jj, Nat.sub_zero] at hrun
  rw [Nat.sub_self, List.drop_zero] at hch₁
  exact WP.of_execWithin hrun ⟨by omega, hch₁, hF0₁, hF1₁, hm₁, k₁⟩

/-! ### One pair of a pivot and a target pivot -/

/-- `pairTripsF` at a pivot given as a point. -/
theorem pairTripsF_eq {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ} {zs : List (Vec n)} {i : ℕ}
    {z : Vec n} (z' : Vec n') (hz : zs.getD i 0 = z) :
    pairTripsF G G' X X' rho2 rho2' zs i z' =
      if levelTestF G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2') z z' then
        (levelValuesF G X rho2 (thresholdF G X rho2) z).filterMap
          (tripF G G' X X' rho2 rho2' zs i z')
      else [] := by
  unfold pairTripsF
  rw [hz]

/-- **The front of one pair** `(z, z')`, `z = X[ix]`, `z'` the `kk`-th target pivot from the end
(`z' = X'[jx]`): the level values of both (`LevelValuesW`) and the level test (`levelTest`). -/
def pairFront : Code .standard 229 := ram[
  t ← nk - one; t ← t - kk; s ← pzi2 + one; t ← s + t; jx ← *t;
  vPv ← pX; vPt ← pT; vPs ← ps; vPiv ← ix; vBeta ← beta; vFrontier ← frontier;
  ⟪ShellW.LevelValuesW.program.rename (natBank (by norm_num))⟫;
  pLV ← vRes; frontier ← vFrontier;
  vPv ← pX2; vPt ← pT2; vPs ← ps2; vPiv ← jx; vBeta ← beta; vFrontier ← frontier;
  ⟪ShellW.LevelValuesW.program.rename (natBank (by norm_num))⟫;
  pLV2 ← vRes; frontier ← vFrontier;
  ⟪levelTest⟫ ]

/-- The instruction bound of `pairFront`. -/
def frontTime (n n' A A' β : ℕ) : ℕ :=
  ShellW.LevelValuesW.time n A β (cL n n' β) + ShellW.LevelValuesW.time n' A' β (cL n n' β) +
    (A + A') * (testTime n n' A A' β + 2) + 40

/-- The cells used by `pairFront`. -/
def frontAlloc (n n' A A' β : ℕ) : ℕ :=
  ShellW.LevelValuesW.alloc A β (cL n n' β) + ShellW.LevelValuesW.alloc A' β (cL n n' β) +
    (A + A') * levelsAlloc A A' β (cL n n' β)

set_option maxHeartbeats 3200000 in
/-- **The front of one pair on the word RAM**: `jx` holds the index `J0` of `z'` in `X'`, `pLV` and
`pLV2` the level values of `z` and `z'`, and `ok` the level test of `(z, z')`. -/
theorem pairFront_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F i0 Kk k J0 β : ℕ}
    {LV LV' : List ℚ}
    (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hi : i0 < fr.X.length) (hix : y.regs ix = i0)
    (hK : y.regs kk = Kk) (hKlt : Kk < (tgtF G' fr).length)
    (hkdef : (tgtF G' fr).length - 1 - Kk = k) (hJe : y.mem (y.regs pzi2 + 1 + k) = J0)
    (hJ0 : J0 < fr.X'.length)
    (hLVe : LV = levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
    (hLV'e : LV' = levelValuesF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') fr.X'[J0])
    (hfit : Fits w (F + frontAlloc n n' fr.X.length fr.X'.length β)) :
    ∃ z, ExecWithin w pairFront y z (frontTime n n' fr.X.length fr.X'.length β) ∧
      z.regs jx = J0 ∧ z.regs pLV = F ∧ VecAt w z.mem F LV.get (z.regs frontier) ∧
      z.regs ok = (if (LV ++ LV').all
        (lvEq G G' fr.X fr.X' fr.rho2 fr.rho2' fr.X[i0] fr.X'[J0]) then 1 else 0) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + frontAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      Keeps [t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2] y z := by
  obtain ⟨PZI2, hPZI2⟩ : ∃ p, y.regs pzi2 = p := ⟨_, rfl⟩
  rw [hPZI2] at hJe
  have hzi2f : PZI2 + (tgtF G' fr).length < F0 := by have := hc.hzi2.1; rw [hPZI2] at this; omega
  have hkK : k < (tgtF G' fr).length := by omega
  have hzX : fr.X[i0] ∈ fr.X := List.getElem_mem hi
  have hz'X : fr.X'[J0] ∈ fr.X' := List.getElem_mem hJ0
  have hLVl : LV.length ≤ fr.X.length := by rw [hLVe]; exact length_levelValuesF_le _ _ _ _
  have hLV'l : LV'.length ≤ fr.X'.length := by rw [hLV'e]; exact length_levelValuesF_le _ _ _ _
  have hLVd : ∀ a ∈ LV, ratDigits w a ≤ cL n n' β := by rw [hLVe]; exact hsz.lvd hw hzX
  have hLV'd : ∀ a ∈ LV', ratDigits w a ≤ cL n n' β := by rw [hLV'e]; exact hsz.lv'd hw hz'X
  have hFA : frontAlloc n n' fr.X.length fr.X'.length β =
      ShellW.LevelValuesW.alloc fr.X.length β (cL n n' β) +
        ShellW.LevelValuesW.alloc fr.X'.length β (cL n n' β) +
          (fr.X.length + fr.X'.length) * levelsAlloc fr.X.length fr.X'.length β (cL n n' β) := rfl
  have hFT : frontTime n n' fr.X.length fr.X'.length β =
      ShellW.LevelValuesW.time n fr.X.length β (cL n n' β) +
        ShellW.LevelValuesW.time n' fr.X'.length β (cL n n' β) +
          (fr.X.length + fr.X'.length) * (testTime n n' fr.X.length fr.X'.length β + 2) + 40 := rfl
  have hva : 2 * fr.X.length + 1 ≤ ShellW.LevelValuesW.alloc fr.X.length β (cL n n' β) := by
    unfold ShellW.LevelValuesW.alloc; omega
  have hva' : 2 * fr.X'.length + 1 ≤ ShellW.LevelValuesW.alloc fr.X'.length β (cL n n' β) := by
    unfold ShellW.LevelValuesW.alloc; omega
  have hmA := Nat.mul_le_mul_right (levelsAlloc fr.X.length fr.X'.length β (cL n n' β))
    (Nat.add_le_add hLVl hLV'l)
  have hmT := Nat.mul_le_mul_right (testTime n n' fr.X.length fr.X'.length β + 2)
    (Nat.add_le_add hLVl hLV'l)
  have fK : Fits w (tgtF G' fr).length := hfit.of_le (by omega)
  have f1 : Fits w (PZI2 + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PZI2 + 1 + k) := hfit.of_le (by omega)
  unfold pairFront
  wram_exec [hc.hnk, hc.hone, hK, hkdef, hPZI2, hJe]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁pv, x₁pt, x₁ps, x₁piv, x₁beta, x₁fr, x₁jx, k₁⟩ : x₁.mem = y.mem ∧
      x₁.regs vPv = y.regs pX ∧ x₁.regs vPt = y.regs pT ∧ x₁.regs vPs = y.regs ps ∧
      x₁.regs vPiv = y.regs ix ∧ x₁.regs vBeta = y.regs beta ∧ x₁.regs vFrontier = y.regs frontier ∧
      x₁.regs jx = J0 ∧
      ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ s → q ≠ jx → x₁.regs q = y.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, fun q hq h₁ h₂ h₃ => ?_⟩
    have n₁ : q ≠ vPv := ne_bank hq (by decide)
    have n₂ : q ≠ vPt := ne_bank hq (by decide)
    have n₃ : q ≠ vPs := ne_bank hq (by decide)
    have n₄ : q ≠ vPiv := ne_bank hq (by decide)
    have n₅ : q ≠ vBeta := ne_bank hq (by decide)
    have n₆ : q ≠ vFrontier := ne_bank hq (by decide)
    wram_simp
  -- 1. the level values of `z`
  wram_call (ShellW.LevelValuesW.exec hw
    (x₁.comap (natBank (k := 106) (n := 229) (by norm_num)))
    (G := G) (X := fr.X) (rho2 := fr.rho2) (s' := thresholdF G fr.X fr.rho2) (i := i0) (f := F)
    (ℓ := β) (L := cL n n' β) hi
    (by show x₁.regs vBeta = radix w; rw [x₁beta]; exact hc.hbeta)
    (by show x₁.regs vFrontier = F; rw [x₁fr, hF])
    (by show x₁.regs vPiv = i0; rw [x₁piv, hix])
    (by show VecListAt w x₁.mem (x₁.regs vPv) fr.X.get F; rw [em₁, x₁pv]
        exact Proj.vecListAt_mono hc.hX hF0)
    (by show RatTableAt w x₁.mem (x₁.regs vPt) _ F; rw [em₁, x₁pt]; exact hc.hT.mono hF0)
    (by show RatAt w x₁.mem (x₁.regs vPs) _ F; rw [em₁, x₁ps]; exact hc.hs.mono hF0)
    (hsz.Xd hw) (hsz.sd hw) (hsz.Td hw _ hzX) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hLV₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs vRes = F := hres₁
  have hfr₁' : y₁.regs vFrontier = F + 2 * fr.X.length + 1 := hfr₁
  replace hLV₁ : VecAt w y₁.mem F LV.get (F + 2 * fr.X.length + 1) := by
    rw [← hfr₁', hLVe]; exact hLV₁
  have k₂ : ∀ q : Fin 229, 187 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have kk₁ : ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ s → q ≠ jx → y₁.regs q = y.regs q :=
    fun q hq a₁ a₂ a₃ => by rw [k₂ q hq, k₁ q hq a₁ a₂ a₃]
  have y₁pX2 : y₁.regs pX2 = y.regs pX2 := kk₁ pX2 (by decide) (by decide) (by decide) (by decide)
  have y₁pT2 : y₁.regs pT2 = y.regs pT2 := kk₁ pT2 (by decide) (by decide) (by decide) (by decide)
  have y₁ps2 : y₁.regs ps2 = y.regs ps2 := kk₁ ps2 (by decide) (by decide) (by decide) (by decide)
  have y₁jx : y₁.regs jx = J0 := by rw [k₂ jx (by decide), x₁jx]
  have y₁beta : y₁.regs beta = radix w := by
    rw [kk₁ beta (by decide) (by decide) (by decide) (by decide), hc.hbeta]
  wram_exec [hres₁', hfr₁', y₁pX2, y₁pT2, y₁ps2, y₁jx, y₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂pv, x₂pt, x₂ps, x₂piv, x₂beta, x₂fr, x₂LV, k₃⟩ : x₂.mem = y₁.mem ∧
      x₂.regs vPv = y.regs pX2 ∧ x₂.regs vPt = y.regs pT2 ∧ x₂.regs vPs = y.regs ps2 ∧
      x₂.regs vPiv = J0 ∧ x₂.regs vBeta = radix w ∧
      x₂.regs vFrontier = F + 2 * fr.X.length + 1 ∧ x₂.regs pLV = F ∧
      ∀ q : Fin 229, 187 ≤ q.val → q ≠ pLV → q ≠ frontier → x₂.regs q = y₁.regs q := by
    subst hx₂
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, fun q hq h₁ h₂ => ?_⟩
    have n₁ : q ≠ vPv := ne_bank hq (by decide)
    have n₂ : q ≠ vPt := ne_bank hq (by decide)
    have n₃ : q ≠ vPs := ne_bank hq (by decide)
    have n₄ : q ≠ vPiv := ne_bank hq (by decide)
    have n₅ : q ≠ vBeta := ne_bank hq (by decide)
    have n₆ : q ≠ vFrontier := ne_bank hq (by decide)
    wram_simp
  -- 2. the level values of `z'`
  wram_call (ShellW.LevelValuesW.exec hw
    (x₂.comap (natBank (k := 106) (n := 229) (by norm_num)))
    (G := G') (X := fr.X') (rho2 := fr.rho2') (s' := thresholdF G' fr.X' fr.rho2') (i := J0)
    (f := F + 2 * fr.X.length + 1) (ℓ := β) (L := cL n n' β) hJ0
    (by show x₂.regs vBeta = radix w; exact x₂beta)
    (by show x₂.regs vFrontier = _; exact x₂fr)
    (by show x₂.regs vPiv = J0; exact x₂piv)
    (by show VecListAt w x₂.mem (x₂.regs vPv) fr.X'.get _; rw [em₂, x₂pv]
        exact Proj.vecListAt_mono (hc.hX2.mono_mem fun c hc => hm₁ c (lt_of_lt_of_le hc hF0))
          (by clear * - hF0; omega))
    (by show RatTableAt w x₂.mem (x₂.regs vPt) _ _; rw [em₂, x₂pt]
        exact (hc.hT2.mono_mem fun c hc => hm₁ c (lt_of_lt_of_le hc hF0)).mono
          (by clear * - hF0; omega))
    (by show RatAt w x₂.mem (x₂.regs vPs) _ _; rw [em₂, x₂ps]
        exact (hc.hs2.mono_mem fun c hc => hm₁ c (lt_of_lt_of_le hc hF0)).mono
          (by clear * - hF0; omega))
    (hsz.X'd hw) (hsz.s'd hw) (hsz.T'd hw _ hz'X) (hfit.of_le (by clear * - hFA hva; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hLV₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs vRes = F + 2 * fr.X.length + 1 := hres₂
  have hfr₂' : y₂.regs vFrontier = F + 2 * fr.X.length + 1 + 2 * fr.X'.length + 1 := hfr₂
  replace hLV₂ : VecAt w y₂.mem (F + 2 * fr.X.length + 1) LV'.get
      (F + 2 * fr.X.length + 1 + 2 * fr.X'.length + 1) := by rw [← hfr₂', hLV'e]; exact hLV₂
  have k₄ : ∀ q : Fin 229, 187 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by clear * - hq; omega))
  have hm₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by
    rw [hmem₂ c (by clear * - hc; omega), em₂, hm₁ c hc]
  have kk₂ : ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ s → q ≠ jx → q ≠ pLV → q ≠ frontier →
      y₂.regs q = y.regs q := fun q hq a₁ a₂ a₃ a₄ a₅ => by
    rw [k₄ q hq, k₃ q hq a₄ a₅, kk₁ q hq a₁ a₂ a₃]
  have y₂LV : y₂.regs pLV = F := by rw [k₄ pLV (by decide), x₂LV]
  have y₂jx : y₂.regs jx = J0 := by
    rw [k₄ jx (by decide), k₃ jx (by decide) (by decide) (by decide), y₁jx]
  wram_exec [hres₂', hfr₂']
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨em₃, x₃LV, x₃LV2, x₃fr, k₅⟩ : x₃.mem = y₂.mem ∧ x₃.regs pLV = F ∧
      x₃.regs pLV2 = F + 2 * fr.X.length + 1 ∧
      x₃.regs frontier = F + 2 * fr.X.length + 1 + 2 * fr.X'.length + 1 ∧
      ∀ q : Fin 229, q ≠ pLV2 → q ≠ frontier → x₃.regs q = y₂.regs q := by
    subst hx₃
    exact ⟨rfl, by wram_simp [y₂LV], by wram_simp, by wram_simp, fun q h₁ h₂ => by wram_simp⟩
  have kk₃ : ∀ q : Fin 229, 187 ≤ q.val → q ≠ t → q ≠ s → q ≠ jx → q ≠ pLV → q ≠ pLV2 →
      q ≠ frontier → x₃.regs q = y.regs q := fun q hq a₁ a₂ a₃ a₄ a₅ a₆ => by
    rw [k₅ q a₅ a₆, kk₂ q hq a₁ a₂ a₃ a₄ a₆]
  have hc₃ : Ctx G G' w fr F0 x₃ := hc.of_eq (fun q h₁ h₂ => kk₃ q h₁
    (fun h => by subst h; simp at h₂) (fun h => by subst h; simp at h₂)
    (fun h => by subst h; simp at h₂) (fun h => by subst h; simp at h₂)
    (fun h => by subst h; simp at h₂) (fun h => by subst h; simp at h₂))
    (fun c hc => by rw [em₃, hm₂ c (lt_of_lt_of_le hc hF0)])
  have x₃jx : x₃.regs jx = J0 := by rw [k₅ jx (by decide) (by decide), y₂jx]
  have x₃ix : x₃.regs ix = i0 := by
    rw [kk₃ ix (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hix]
  -- 3. the level test
  wram_call (levelTest_exec hw x₃ (G := G) (G' := G') (fr := fr) (F0 := F0)
    (F := F + 2 * fr.X.length + 1 + 2 * fr.X'.length + 1) (i := i0) (j := J0) (β := β)
    (V := LV) (V' := LV') hc₃ hsz (by clear * - hF0; omega) x₃fr hi hJ0 x₃ix x₃jx
    (by rw [em₃, x₃LV]
        exact VecAt.mono (hLV₁.mono_mem fun c hc => by rw [hmem₂ c hc, em₂])
          (by clear * - hF0; omega))
    (by rw [em₃, x₃LV2]; exact hLV₂) hLVd hLV'd
    (hfit.of_le (by clear * - hFA hva hva' hmA; omega)))
    with y₃ ⟨hok₃, hF0₃, hF1₃, hm₃, k₆⟩
  refine ⟨by clear * - hFT hmT; omega, ?_, ?_, ?_, ?_, by clear * - hF0₃; omega,
    by clear * - hF1₃ hFA hva hva' hmA; omega, fun c hc => ?_, fun q hq hS => ?_⟩
  · rw [k₆ jx (by decide) (by decide), x₃jx]
  · rw [k₆ pLV (by decide) (by decide), x₃LV]
  · exact VecAt.mono (hLV₁.mono_mem fun c hc => by
      rw [hm₃ c (by clear * - hc; omega), em₃, hmem₂ c hc, em₂]) (by clear * - hF0₃; omega)
  · exact hok₃
  · rw [hm₃ c (by clear * - hc; omega), em₃, hm₂ c hc]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃⟩ := hS
    rw [k₆ q hq (by simp [a₁, a₂, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃]),
      kk₃ q hq a₁ a₂ a₃ a₄ a₅ a₆]

/-- The instruction bound of one pair `(zᵢ, z')`. -/
def pairTime (n n' A A' β : ℕ) : ℕ :=
  frontTime n n' A A' β + A * (tripleTime n n' A A' β + 2) + 20

/-- The cells used for one pair. -/
def pairAlloc (n n' A A' β : ℕ) : ℕ := frontAlloc n n' A A' β + A * tripleAlloc n n' A A' β

/-- **One pair** of the pivot `z = X[ix]` and the `kk`-th target pivot from the end: the front
(`pairFront`) and, if the level test passes, the level values of `z` (`tripleLoop`). -/
def pairBody : Code .standard 229 := ram[
  ⟪pairFront⟫;
  if ok = one then [ ⟪tripleLoop⟫ ] else [ t ← t ];
  kk ← kk + one ]

set_option maxHeartbeats 3200000 in
/-- **One pair on the word RAM**: the chain gains the requests of `pairTripsF … i z'` in front. -/
theorem pairBody_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F i0 i Kk β : ℕ}
    {R : List (ℕ × Vec n' × ℚ)}
    (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hi : i0 < fr.X.length) (hix : y.regs ix = i0)
    (hz : fr.zs.getD i 0 = fr.X[i0]) (hK : y.regs kk = Kk) (hKlt : Kk < (tgtF G' fr).length)
    (hch : Step5CoW.TripChainAt G G' fr w y.mem (y.regs ptr)
      (((tgtF G' fr).drop ((tgtF G' fr).length - Kk)).flatMap
        (pairTripsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i) ++ R) F)
    (hfit : Fits w (F + pairAlloc n n' fr.X.length fr.X'.length β)) :
    ∃ z, ExecWithin w pairBody y z (pairTime n n' fr.X.length fr.X'.length β) ∧
      z.regs kk = Kk + 1 ∧
      Step5CoW.TripChainAt G G' fr w z.mem (z.regs ptr)
        (((tgtF G' fr).drop ((tgtF G' fr).length - (Kk + 1))).flatMap
          (pairTripsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i) ++ R) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + pairAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      Keeps [t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2, pY, pY2, prY, prY2, pn,
        ptr, kk] y z := by
  obtain ⟨k, hkdef⟩ : ∃ k, (tgtF G' fr).length - 1 - Kk = k := ⟨_, rfl⟩
  have hkK : k < (tgtF G' fr).length := by omega
  have hd1 : (tgtF G' fr).length - Kk = k + 1 := by omega
  have hd2 : (tgtF G' fr).length - (Kk + 1) = k := by omega
  obtain ⟨hJ0, hXJ⟩ := hc.hzi2.2.2 k hkK
  generalize hJe : y.mem (y.regs pzi2 + 1 + k) = J0 at hJ0 hXJ
  have hLVl := length_levelValuesF_le (G := G) fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0]
  have hPA : pairAlloc n n' fr.X.length fr.X'.length β =
      frontAlloc n n' fr.X.length fr.X'.length β +
        fr.X.length * tripleAlloc n n' fr.X.length fr.X'.length β := rfl
  have hPT : pairTime n n' fr.X.length fr.X'.length β =
      frontTime n n' fr.X.length fr.X'.length β +
        fr.X.length * (tripleTime n n' fr.X.length fr.X'.length β + 2) + 20 := rfl
  have hmA' := Nat.mul_le_mul_right (tripleAlloc n n' fr.X.length fr.X'.length β) hLVl
  have hmT' := Nat.mul_le_mul_right (tripleTime n n' fr.X.length fr.X'.length β + 2) hLVl
  have f3 : Fits w (Kk + 1) := hfit.of_le (by have := hc.hzi2.1; omega)
  unfold pairBody
  wram_exec []
  wram_call (pairFront_exec hw y (G := G) (G' := G') (fr := fr) (F0 := F0) (F := F) (i0 := i0)
    (Kk := Kk) (k := k) (J0 := J0) (β := β)
    (LV := levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
    (LV' := levelValuesF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') fr.X'[J0])
    hc hsz hF0 hF hi hix hK hKlt hkdef hJe hJ0 rfl rfl (hfit.of_le (by omega)))
    with y₃ ⟨hjx₃, hLV₃, hLVa₃, hok₃, hF0₃, hF1₃, hm₃, k₆⟩
  rw [← levelTestF_eq] at hok₃
  obtain ⟨okv, hokv⟩ : ∃ v, y₃.regs ok = v := ⟨_, rfl⟩
  have hok₃' : okv = if levelTestF G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
      (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[J0] then 1 else 0 := hokv ▸ hok₃
  clear hok₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at hLVa₃ hF0₃ hF1₃
  have y₃one : y₃.regs one = 1 := by rw [k₆ one (by decide) (by decide), hc.hone]
  have y₃kk : y₃.regs kk = Kk := by rw [k₆ kk (by decide) (by decide), hK]
  have y₃ptr : y₃.regs ptr = y.regs ptr := k₆ ptr (by decide) (by decide)
  have hch₃ : Step5CoW.TripChainAt G G' fr w y₃.mem (y₃.regs ptr)
      (((tgtF G' fr).drop (k + 1)).flatMap
        (pairTripsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i) ++ R) F := by
    rw [y₃ptr, ← hd1]
    exact Step5CoW.TripChainAt.mono_mem hm₃ hch
  have hpe := pairTripsF_eq (G := G) (G' := G') (X := fr.X) (X' := fr.X') (rho2 := fr.rho2)
    (rho2' := fr.rho2') fr.X'[J0] hz
  rw [hd2, flatMap_drop_eq _ _ hkK, ← hXJ, hpe, List.append_assoc]
  by_cases htest : levelTestF G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
      (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[J0] = true
  · -- the level test passes: the level values of `z`
    have hok : y₃.regs ok = 1 := by rw [hokv, hok₃']; simp [htest]
    clear hok₃' hokv
    wram_exec [hok, y₃one]
    have hc₄ : Ctx G G' w fr F0 y₃ := hc.of_keeps k₆ (by simp) fun c hc => hm₃ c (by omega)
    wram_call (tripleLoop_exec hw y₃ (G := G) (G' := G') (fr := fr) (F0 := F0) (F := F₃)
      (i0 := i0) (j0 := J0) (i := i) (β := β)
      (LV := levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
      (R := ((tgtF G' fr).drop (k + 1)).flatMap
        (pairTripsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i) ++ R)
      hc₄ hsz (by omega) hF₃ hi hJ0 (by rw [k₆ ix (by decide) (by decide), hix]) hjx₃
      hz htest rfl (by rw [hLV₃]; exact hLVa₃)
      (Step5CoW.TripChainAt.mono (by omega) hch₃) (hfit.of_le (by omega)))
      with y₄ ⟨hch₄, hF0₄, hF1₄, hm₄, k₇⟩
    have y₄kk : y₄.regs kk = Kk := by rw [k₇ kk (by decide) (by decide), y₃kk]
    have y₄one : y₄.regs one = 1 := by rw [k₇ one (by decide) (by decide), y₃one]
    wram_exec [y₄kk, y₄one]
    refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [hm₄ c (by omega), hm₃ c hc], fun q hq hS => ?_⟩
    · wram_simp
      rw [ite_eq_left htest]
      exact hch₄
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈,
        a₁₉, a₂₀⟩ := hS
      wram_simp
      rw [k₇ q hq (by simp [a₁, a₂, a₆, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, a₁₉]),
        k₆ q hq (by simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃])]
  · -- the level test fails: nothing is added
    have hok : y₃.regs ok = 0 := by rw [hokv, hok₃']; simp [htest]
    clear hok₃' hokv
    wram_exec [hok, y₃one, y₃kk]
    refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hm₃ c hc, fun q hq hS => ?_⟩
    · wram_simp
      rw [ite_eq_right htest, List.nil_append]
      exact Step5CoW.TripChainAt.mono (by omega) hch₃
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈,
        a₁₉, a₂₀⟩ := hS
      wram_simp
      exact k₆ q hq (by simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃])

/-! ### The loops over the target pivots and over the pivots -/

/-- **The target pivots** of the pivot `z = X[ix]`, from the last to the first. -/
def pairLoop : Code .standard 229 := ram[
  kk ← #0; while kk < nk do [ ⟪pairBody⟫ ] ]

set_option maxHeartbeats 1600000 in
/-- **The target pivots on the word RAM**: the chain gains the requests of
`Z'.flatMap (pairTripsF … i)` in front. -/
theorem pairLoop_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F i0 i β : ℕ}
    {R : List (ℕ × Vec n' × ℚ)}
    (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hi : i0 < fr.X.length) (hix : y.regs ix = i0)
    (hz : fr.zs.getD i 0 = fr.X[i0])
    (hch : Step5CoW.TripChainAt G G' fr w y.mem (y.regs ptr) R F)
    (hfit : Fits w (F + (tgtF G' fr).length * pairAlloc n n' fr.X.length fr.X'.length β)) :
    ∃ z, ExecWithin w pairLoop y z
        ((tgtF G' fr).length * (pairTime n n' fr.X.length fr.X'.length β + 2) + 3) ∧
      Step5CoW.TripChainAt G G' fr w z.mem (z.regs ptr)
        ((tgtF G' fr).flatMap (pairTripsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i) ++ R)
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + (tgtF G' fr).length * pairAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      Keeps [kk, t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2, pY, pY2, prY, prY2,
        pn, ptr] y z := by
  unfold pairLoop
  wram_exec []
  refine WP.name fun y₀ hy₀ => ?_
  obtain ⟨em₀, y₀kk, k₀⟩ : y₀.mem = y.mem ∧ y₀.regs kk = 0 ∧
      ∀ q : Fin 229, q ≠ kk → y₀.regs q = y.regs q := by
    subst hy₀
    exact ⟨rfl, by wram_simp, fun q h₁ => by wram_simp⟩
  let P : ℕ → Data 229 → Prop := fun K z =>
    Keeps [kk, t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2, pY, pY2, prY, prY2,
        pn, ptr] y z ∧
      Step5CoW.TripChainAt G G' fr w z.mem (z.regs ptr)
        (((tgtF G' fr).drop ((tgtF G' fr).length - K)).flatMap
          (pairTripsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i) ++ R) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + K * pairAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ c < F, z.mem c = y.mem c)
  have hP₀ : P (y₀.regs kk) y₀ := by
    rw [y₀kk]
    refine ⟨fun q hq hS => ?_, ?_, ?_, ?_, fun c hc => by rw [em₀]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      exact k₀ q hS.1
    · rw [Nat.sub_zero, List.drop_length, List.flatMap_nil, List.nil_append,
        k₀ ptr (by decide), k₀ frontier (by decide), hF, em₀]
      exact hch
    · rw [k₀ frontier (by decide), hF]
    · rw [k₀ frontier (by decide), hF]; omega
  obtain ⟨y₁, hrun, ⟨k₁, hch₁, hF0₁, hF1₁, hm₁⟩, -⟩ := ExecWithin.loop_count (index := kk)
    (limit := nk) (N := (tgtF G' fr).length) (body := pairBody) P
    (fun z hz => by rw [hz.1 nk (by decide) (by decide), hc.hnk])
    (fun z hz hzK => by
      obtain ⟨kz, hchz, hF0z, hF1z, hmz⟩ := hz
      have hK1 : (z.regs kk + 1) * pairAlloc n n' fr.X.length fr.X'.length β ≤
          (tgtF G' fr).length * pairAlloc n n' fr.X.length fr.X'.length β :=
        Nat.mul_le_mul_right _ hzK
      obtain ⟨z', hz', hkk', hch', hF0', hF1', hm', kz'⟩ := pairBody_exec hw z (G := G)
        (G' := G') (fr := fr) (F0 := F0) (F := z.regs frontier) (i0 := i0) (i := i)
        (Kk := z.regs kk) (β := β) (R := R)
        (hc.of_keeps kz (by simp) fun c hc => hmz c (by omega)) hsz (by omega) rfl hi
        (by rw [kz ix (by decide) (by decide), hix]) hz rfl hzK hchz
        (hfit.of_le (by rw [Nat.add_mul, Nat.one_mul] at hK1; omega))
      refine ⟨z', hz', ⟨kz.trans (kz'.mono (by simp)), hch', by omega,
        by rw [Nat.add_mul, Nat.one_mul]; omega, fun c hc => by rw [hm' c (by omega), hmz c hc]⟩,
        hkk'⟩)
    (by rw [y₀kk]; exact Nat.zero_le _) hP₀
  rw [y₀kk, Nat.sub_zero] at hrun
  rw [Nat.sub_self, List.drop_zero] at hch₁
  exact WP.of_execWithin hrun ⟨by omega, hch₁, hF0₁, hF1₁, hm₁, k₁⟩

/-- The level comparisons of the pivot `zᵢ`, over all target pivots. -/
abbrev pivTripsF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') (i : ℕ) : List (ℕ × Vec n' × ℚ) :=
  (tgtF G' fr).flatMap (pairTripsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs i)

/-- **One pivot** (the `ii`-th from the end): its index in `X`, then all target pivots
(`pairLoop`). -/
def outerBody : Code .standard 229 := ram[
  t ← nz - one; t ← t - ii; s ← pzi + one; t ← s + t; ix ← *t;
  ⟪pairLoop⟫;
  ii ← ii + one ]

set_option maxHeartbeats 1600000 in
/-- **One pivot on the word RAM**: the chain gains the requests of `pivTripsF … i` in front. -/
theorem outerBody_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 229) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {F0 F Ii β : ℕ}
    (hc : Ctx G G' w fr F0 y) (hsz : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hF0 : F0 ≤ F) (hF : y.regs frontier = F) (hI : y.regs ii = Ii) (hIlt : Ii < fr.zs.length)
    (hch : Step5CoW.TripChainAt G G' fr w y.mem (y.regs ptr)
      (((List.range fr.zs.length).drop (fr.zs.length - Ii)).flatMap (pivTripsF G G' fr)) F)
    (hfit : Fits w (F + (tgtF G' fr).length * pairAlloc n n' fr.X.length fr.X'.length β)) :
    ∃ z, ExecWithin w outerBody y z
        ((tgtF G' fr).length * (pairTime n n' fr.X.length fr.X'.length β + 2) + 12) ∧
      z.regs ii = Ii + 1 ∧
      Step5CoW.TripChainAt G G' fr w z.mem (z.regs ptr)
        (((List.range fr.zs.length).drop (fr.zs.length - (Ii + 1))).flatMap (pivTripsF G G' fr))
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + (tgtF G' fr).length * pairAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      Keeps [ii, ix, kk, t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2, pY, pY2, prY,
        prY2, pn, ptr] y z := by
  obtain ⟨PZI, hPZI⟩ : ∃ p, y.regs pzi = p := ⟨_, rfl⟩
  have hzi := hc.hzi
  rw [hPZI] at hzi
  obtain ⟨hzif, -, hzie⟩ := hzi
  obtain ⟨i, hidef⟩ : ∃ i, fr.zs.length - 1 - Ii = i := ⟨_, rfl⟩
  have hiN : i < fr.zs.length := by omega
  have hd1 : fr.zs.length - Ii = i + 1 := by omega
  have hd2 : fr.zs.length - (Ii + 1) = i := by omega
  obtain ⟨hI0, hXI⟩ := hzie i hiN
  generalize hIe : y.mem (PZI + 1 + i) = I0 at hI0 hXI
  have hz : fr.zs.getD i 0 = fr.X[I0] := by rw [List.getD_eq_getElem _ _ hiN, hXI]
  have fN : Fits w fr.zs.length := hfit.of_le (by omega)
  have f1 : Fits w (PZI + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PZI + 1 + i) := hfit.of_le (by omega)
  have f3 : Fits w (Ii + 1) := hfit.of_le (by omega)
  unfold outerBody
  wram_exec [hc.hnz, hc.hone, hI, hidef, hPZI, hIe]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁ix, k₁⟩ : x₁.mem = y.mem ∧ x₁.regs ix = I0 ∧
      ∀ q : Fin 229, q ≠ t → q ≠ s → q ≠ ix → x₁.regs q = y.regs q := by
    subst hx₁
    exact ⟨rfl, by wram_simp, fun q h₁ h₂ h₃ => by wram_simp⟩
  have hc₁ : Ctx G G' w fr F0 x₁ := hc.of_eq (fun q h₁ h₂ => k₁ q
    (fun h => by subst h; simp at h₂) (fun h => by subst h; simp at h₂)
    (fun h => by subst h; simp at h₂)) fun c _ => by rw [em₁]
  have hch' : Step5CoW.TripChainAt G G' fr w x₁.mem (x₁.regs ptr)
      (((List.range fr.zs.length).drop (i + 1)).flatMap (pivTripsF G G' fr)) F := by
    rw [em₁, k₁ ptr (by decide) (by decide) (by decide), ← hd1]
    exact hch
  wram_call (pairLoop_exec hw x₁ (G := G) (G' := G') (fr := fr) (F0 := F0) (F := F) (i0 := I0)
    (i := i) (β := β) (R := ((List.range fr.zs.length).drop (i + 1)).flatMap (pivTripsF G G' fr))
    hc₁ hsz hF0 (by rw [k₁ frontier (by decide) (by decide) (by decide), hF]) hI0 x₁ix hz hch'
    hfit)
    with y₁ ⟨hch₁, hF0₁, hF1₁, hm₁, k₂⟩
  have y₁ii : y₁.regs ii = Ii := by
    rw [k₂ ii (by decide) (by decide), k₁ ii (by decide) (by decide) (by decide), hI]
  have y₁one : y₁.regs one = 1 := by
    rw [k₂ one (by decide) (by decide), k₁ one (by decide) (by decide) (by decide), hc.hone]
  wram_exec [y₁ii, y₁one]
  refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hm₁ c hc, em₁], fun q hq hS => ?_⟩
  · wram_simp
    rw [hd2, flatMap_drop_eq (List.range fr.zs.length) _ (by rw [List.length_range]; exact hiN),
      List.getElem_range]
    exact hch₁
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, a₁₉,
      a₂₀, a₂₁, a₂₂⟩ := hS
    wram_simp
    rw [k₂ q hq (by simp [a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈,
      a₁₉, a₂₀, a₂₁, a₂₂]), k₁ q a₄ a₅ a₂]

/-! ### The program and the contract -/

/-- The bit bound `2 · dataHt` (`Step5CoW.fβ`) of the data of a frame. -/
abbrev frβ (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') : ℕ :=
  Step5CoW.fβ G G' (fr.D, fr.X, fr.X', fr.rho2, fr.rho2')

/-- The entries of the data of a frame have at most `frβ G G' fr` bits. -/
theorem sizes_frβ (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') : Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' (frβ G G' fr) := by
  have hH : ∀ q : ℚ, ht q ≤ Step5CoW.dataHt G G' (fr.D, fr.X, fr.X', fr.rho2, fr.rho2') →
      ratBits q ≤ frβ G G' fr := fun q hq => by
    have := GramRealizeW.ratBits_le_two_mul_ht q
    show ratBits q ≤ 2 * Step5CoW.dataHt G G' (fr.D, fr.X, fr.X', fr.rho2, fr.rho2')
    omega
  exact ⟨fun i j =>
      hH _ ((htMat_le_iff.1 le_rfl i j).trans ((le_max_left _ _).trans (le_max_left _ _))),
    fun i j =>
      hH _ ((htMat_le_iff.1 le_rfl i j).trans ((le_max_right _ _).trans (le_max_left _ _))),
    fun v hv i => hH _ ((htPts_le_iff.1 le_rfl v hv i).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))),
    fun v hv i => hH _ ((htPts_le_iff.1 le_rfl v hv i).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))),
    hH _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hH _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- **The program**: the constants, the fields of the frame and the environment, then the pivots
from the last to the first (`outerBody`), so that the chain is built by prepending in the order
of `step5LevelTriplesF`. -/
def program : Code .standard 229 := ram[
  one ← #1; two ← #2; zero ← #0; ptr ← #0;
  dd ← *pfr; t ← #1; t ← pfr + t; pX ← *t; t ← #2; t ← pfr + t; pX2 ← *t;
  t ← #6; t ← pfr + t; pT ← *t; t ← #7; t ← pfr + t; pT2 ← *t;
  t ← #8; t ← pfr + t; ps ← *t; t ← #9; t ← pfr + t; ps2 ← *t;
  t ← #11; t ← pfr + t; pzi ← *t; t ← #12; t ← pfr + t; pzi2 ← *t;
  pG ← *env; t ← env + one; pG2 ← *t;
  nz ← *pzi; nk ← *pzi2;
  ii ← #0;
  while ii < nz do [ ⟪outerBody⟫ ] ]

/-- **The instruction bound of the level comparisons** of a frame `fr` (`TriplesCode.time`):
`|zs|` pivots times `|X'|` target pivots (at least `|Z'|`), each pair within `pairTime` instructions
and `pairAlloc` cells, all evaluated at `n`, `n'`, `|X|`, `|X'|` and the bit bound
`frβ G G' fr = 2 · dataHt` of the data. It does not depend on the word size. -/
def time (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (_w : ℕ)
    (fr : Step5CoFrame n n') : ℕ :=
  fr.zs.length * (fr.X'.length * (pairTime n n' fr.X.length fr.X'.length (frβ G G' fr) + 2) + 20) +
    fr.zs.length * (fr.X'.length * pairAlloc n n' fr.X.length fr.X'.length (frβ G G' fr)) + 60

set_option maxHeartbeats 3200000 in
/-- **The level comparisons of Step 5 on the word RAM** (the contract `TriplesCode.exec`): from the
frame `fr` at `pfr` (`FrameAt`) and the environment `G`, `G'` at `env`, below the frontier `f`, the
program writes the chain of the level comparisons `step5CoTriples G G' fr` with their shell
requests (`TripChainAt`) at the address in `ptr`, within `time G G' w fr` instructions and cells;
`env`, `beta`, `half` are preserved and memory below `f` is unchanged. -/
theorem exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data 229) {f : ℕ} {fr : Step5CoFrame n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f) (hfit : Fits w (f + time G G' w fr)) :
    CitedRun w program x frontier [env, beta, half] f (time G G' w fr) fun y =>
      Step5CoW.TripChainAt G G' fr w y.mem (y.regs ptr) (step5CoTriples G G' fr)
        (y.regs frontier) := by
  have hsz := sizes_frβ G G' fr
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPF] at hfr
  rw [hE] at henv
  obtain ⟨hPFf, -, hD, hX, hX2, -, -, -, hT, hT2, hs, hs2, -, hzi, hzi2, -⟩ := hfr
  obtain ⟨hEf, hG, hG2, -, -⟩ := henv
  have hnz : x.mem (x.mem (PF + 11)) = fr.zs.length := hzi.2.1
  have hnk : x.mem (x.mem (PF + 12)) = (tgtF G' fr).length := hzi2.2.1
  have hTm : time G G' w fr = fr.zs.length * (fr.X'.length *
      (pairTime n n' fr.X.length fr.X'.length (frβ G G' fr) + 2) + 20) +
      fr.zs.length * (fr.X'.length * pairAlloc n n' fr.X.length fr.X'.length (frβ G G' fr)) + 60 :=
    rfl
  have hKA : (tgtF G' fr).length ≤ fr.X'.length := List.length_filter_le _ _
  have hKT := Nat.mul_le_mul_right (pairTime n n' fr.X.length fr.X'.length (frβ G G' fr) + 2) hKA
  have hKA' := Nat.mul_le_mul_right (pairAlloc n n' fr.X.length fr.X'.length (frβ G G' fr)) hKA
  have hNT := Nat.mul_le_mul_left fr.zs.length (Nat.add_le_add_right hKT 20)
  have hNA := Nat.mul_le_mul_left fr.zs.length hKA'
  have hNT0 : fr.zs.length * ((tgtF G' fr).length *
      (pairTime n n' fr.X.length fr.X'.length (frβ G G' fr) + 2) + 12 + 2) ≤
      fr.zs.length * ((tgtF G' fr).length *
        (pairTime n n' fr.X.length fr.X'.length (frβ G G' fr) + 2) + 20) :=
    Nat.mul_le_mul_left _ (by omega)
  have f1 : Fits w (PF + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PF + 2) := hfit.of_le (by omega)
  have f6 : Fits w (PF + 6) := hfit.of_le (by omega)
  have f7 : Fits w (PF + 7) := hfit.of_le (by omega)
  have f8 : Fits w (PF + 8) := hfit.of_le (by omega)
  have f9 : Fits w (PF + 9) := hfit.of_le (by omega)
  have f11 : Fits w (PF + 11) := hfit.of_le (by omega)
  have f12 : Fits w (PF + 12) := hfit.of_le (by omega)
  have fE : Fits w (E + 1) := hfit.of_le (by omega)
  show ∃ y, _
  unfold program
  wram_exec [hPF, hE, hnz, hnk, hD]
  refine WP.name fun y₀ hy₀ => ?_
  obtain ⟨em₀, y₀beta, y₀half, y₀one, y₀two, y₀zero, y₀dd, y₀nz, y₀nk, y₀X, y₀X2, y₀T, y₀T2, y₀s,
      y₀s2, y₀zi, y₀zi2, y₀G, y₀G2, y₀fr, y₀ptr, y₀ii, y₀env⟩ : y₀.mem = x.mem ∧
      y₀.regs beta = radix w ∧ y₀.regs half = w / 2 ∧ y₀.regs one = 1 ∧ y₀.regs two = 2 ∧
      y₀.regs zero = 0 ∧ y₀.regs dd = fr.D ∧ y₀.regs nz = fr.zs.length ∧
      y₀.regs nk = (tgtF G' fr).length ∧ y₀.regs pX = x.mem (PF + 1) ∧
      y₀.regs pX2 = x.mem (PF + 2) ∧ y₀.regs pT = x.mem (PF + 6) ∧
      y₀.regs pT2 = x.mem (PF + 7) ∧ y₀.regs ps = x.mem (PF + 8) ∧
      y₀.regs ps2 = x.mem (PF + 9) ∧ y₀.regs pzi = x.mem (PF + 11) ∧
      y₀.regs pzi2 = x.mem (PF + 12) ∧ y₀.regs pG = x.mem E ∧ y₀.regs pG2 = x.mem (E + 1) ∧
      y₀.regs frontier = f ∧ y₀.regs ptr = 0 ∧ y₀.regs ii = 0 ∧ y₀.regs env = E := by
    subst hy₀
    exact ⟨rfl, by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hf], by wram_simp, by wram_simp,
      by wram_simp [hE]⟩
  have hc : Ctx G G' w fr f y₀ :=
    { hbeta := y₀beta, hhalf := y₀half, hone := y₀one, htwo := y₀two, hzero := y₀zero
      hdd := y₀dd, hnz := y₀nz, hnk := y₀nk
      hX := by rw [y₀X, em₀]; exact hX
      hX2 := by rw [y₀X2, em₀]; exact hX2
      hT := by rw [y₀T, em₀]; exact hT
      hT2 := by rw [y₀T2, em₀]; exact hT2
      hs := by rw [y₀s, em₀]; exact hs
      hs2 := by rw [y₀s2, em₀]; exact hs2
      hzi := by rw [y₀zi, em₀]; exact hzi
      hzi2 := by rw [y₀zi2, em₀]; exact hzi2
      hG := by rw [y₀G, em₀]; exact hG
      hG2 := by rw [y₀G2, em₀]; exact hG2 }
  let P : ℕ → Data 229 → Prop := fun I z =>
    Keeps [ii, ix, kk, t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2, pY, pY2, prY,
        prY2, pn, ptr] y₀ z ∧
      Step5CoW.TripChainAt G G' fr w z.mem (z.regs ptr)
        (((List.range fr.zs.length).drop (fr.zs.length - I)).flatMap (pivTripsF G G' fr))
        (z.regs frontier) ∧
      f ≤ z.regs frontier ∧
      z.regs frontier ≤ f + I * ((tgtF G' fr).length *
        pairAlloc n n' fr.X.length fr.X'.length (frβ G G' fr)) ∧
      (∀ c < f, z.mem c = x.mem c)
  have hP₀ : P (y₀.regs ii) y₀ := by
    rw [y₀ii]
    refine ⟨Keeps.refl _ _, ?_, by rw [y₀fr], by rw [y₀fr]; omega, fun c _ => by rw [em₀]⟩
    rw [Nat.sub_zero, List.drop_eq_nil_of_le (by rw [List.length_range]), List.flatMap_nil, y₀ptr]
    rfl
  obtain ⟨y₁, hrun, ⟨k₁, hch₁, hF0₁, hF1₁, hm₁⟩, -⟩ := ExecWithin.loop_count (index := ii)
    (limit := nz) (N := fr.zs.length) (body := outerBody) P
    (fun z hz => by rw [hz.1 nz (by decide) (by decide), y₀nz])
    (fun z hz hzI => by
      obtain ⟨kz, hchz, hF0z, hF1z, hmz⟩ := hz
      have hI1 : (z.regs ii + 1) * ((tgtF G' fr).length *
          pairAlloc n n' fr.X.length fr.X'.length (frβ G G' fr)) ≤
          fr.zs.length * ((tgtF G' fr).length *
            pairAlloc n n' fr.X.length fr.X'.length (frβ G G' fr)) :=
        Nat.mul_le_mul_right _ hzI
      obtain ⟨z', hz', hii', hch', hF0', hF1', hm', kz'⟩ := outerBody_exec hw z (G := G)
        (G' := G') (fr := fr) (F0 := f) (F := z.regs frontier) (Ii := z.regs ii)
        (β := frβ G G' fr)
        (hc.of_keeps kz (by simp) fun c hc => by rw [hmz c hc, em₀]) hsz hF0z rfl rfl hzI hchz
        (hfit.of_le (by rw [Nat.add_mul, Nat.one_mul] at hI1; omega))
      refine ⟨z', hz', ⟨kz.trans kz', hch', by omega, by rw [Nat.add_mul, Nat.one_mul]; omega,
        fun c hc => by rw [hm' c (by omega), hmz c hc]⟩, hii'⟩)
    (by rw [y₀ii]; exact Nat.zero_le _) hP₀
  rw [y₀ii, Nat.sub_zero] at hrun
  rw [Nat.sub_self, List.drop_zero, ← step5LevelTriplesF_eq] at hch₁
  refine WP.of_execWithin hrun ⟨by omega, hch₁, hF0₁, by omega, hm₁, fun q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [k₁ env (by decide) (by decide), y₀env, hE]
  · rw [k₁ beta (by decide) (by decide), y₀beta, hbeta]
  · rw [k₁ half (by decide) (by decide), y₀half, hhalf]

/-- **Word-RAM code for the level comparisons of Step 5** (`Step5CoW.TriplesCode`): the program
`program` on `229` registers with the roles `pfr`, `env`, `beta`, `half`, `frontier`, `ptr`, the
instruction bound `time G G'`, and the contract `exec`. -/
def triplesCode (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    Step5CoW.TriplesCode G G' where
  r := 229
  code := program
  pfr := pfr
  env := env
  beta := beta
  half := half
  frontier := frontier
  ptr := ptr
  roles_nodup := by decide
  time := time G G'
  exec := exec

/-- The time bound of `triplesCode`. -/
theorem triplesCode_time (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (w : ℕ) (fr : Step5CoFrame n n') : (triplesCode G G').time w fr = time G G' w fr := rfl

/-! ### The transition code of Step 5 with the level comparisons at Level W -/

section Final

variable {R : CoRep n n'} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The transition code of Step 5** (`step5Co PF MO HO G G'`) with the frame and the level
comparisons at Level W (`Step5CoW.transitionCode` with `triplesCode G G'`), for shared
representations `R` meeting `Step5CoW.Compat` and a code `T` for the tuple phase. -/
def transitionCode (hR : Step5CoW.Compat R G G') (T : Step5CoW.TupleCode R PF MO HO G G') :
    TransitionCode R (step5Co PF MO HO G G') :=
  Step5CoW.transitionCode hR (triplesCode G G') T

/-- The start bound of `transitionCode`, with the level comparisons bounded by `time G G'`. -/
theorem transitionCode_startTime (hR : Step5CoW.Compat R G G')
    (T : Step5CoW.TupleCode R PF MO HO G G') (w : ℕ) (a : Machine.Step5Args n n') :
    (transitionCode hR T).startTime w a =
      Step5CoW.FrameW.time G G' a + time G G' w (step5CoFrameOf G a) + 20 +
        Step5CoW.startTail T w (step5CoFrameOf G a) (step5CoTriples G G' (step5CoFrameOf G a)) +
          30 :=
  rfl

/-- Step 5 for the shared representations `LatticeCoW.coRep G G'`, with the level comparisons at
Level W. -/
def coRepTransitionCode (T : Step5CoW.TupleCode (LatticeCoW.coRep G G') PF MO HO G G') :
    TransitionCode (LatticeCoW.coRep G G') (step5Co PF MO HO G G') :=
  Step5CoW.coRepTransitionCode (triplesCode G G') T

end Final

end Step5TriplesW

end SingleExponentialLIP.WordRAM
