import SingleExponentialLIP.WordRAM.Machine.Step5Tuples8
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples9

/-!
# Step 5 of `Shell_D`: the table of the cosets `M_{z,z'}` on the word RAM

On entering the tuple phase of Step 5 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* (§3.3, "Spanning stars", Eq. (16), Lemma 5), the coroutine `step5Co`
assembles the table of the cosets `M_{zᵢ,z'}` of all pivots `zᵢ` and eligible target pivots `z'`
from the stored answers of the level comparisons (`step5CoMTable`, `Algorithm/Step5Co.lean`):

  `M_{z,z'} = starCosetF PF MO HO (step5CoSolver ans) G G' X X' ρ ρ' s s' z z'`,

`none` if the level test of `(z, z')` fails, and otherwise the gluing (Lemma 5, `glueF`) of the
pieces `starPiecesF`: the pivot line `z ↦ z'` (`pairCosetF`) and, for every level value `a` of
`z`, the comparison `R_D(F_{z,a}, F'_{z',a})` whose recursive call is answered by first match in
the stored answers. This file implements the contract `MTabSpec` of
`WordRAM/Machine/Step5Tuples4.lean` exactly: **`MTabW.program K`** (a function of the cited codes
`K : GlueW.GlueCodes PF MO O` only), **`MTabW.exec`**, the code part **`mtabData K`** and the
contract **`mtabSpec K G G'`**; then the contracts of the whole tuple phase **`tupSpecFull K G G'`**,
the Step 5 code with no parameter left **`step5CodeFull K G G'`** (`= step5Code K G G' (mtabSpec K
G G')`), and its instance independence **`codeData_step5CodeFull`** (`codeData_step5Code` at
`DM := mtabData K`), so that the code part of Step 5 is a function of `K` only.

## Register files

* The inner file of `293` registers (`Data 293`): the registers `0, …, 228` are the register file
  of the level comparisons (`Step5TriplesW`, through `lo = Fin.castLE`), whose fixed data `Ctx`
  (`187, …, 206`) is set up as in `Step5TriplesW.program` (`setup`), so that its programs
  `pairFront` (level values and level test) and `levels` (the levels `F_{z,a}`, `F'_{z',a}`) run
  unchanged; the bank `0, …, 186` also hosts `PairCosetW`, `BaseCosetsW.RDPreW`, `LookupW`,
  `BaseCosetsW.RDPostW` and `DichotomyW.ChainToArray`; the registers `229, …, 261` are the table
  routine's own.
* The register file of the table, `229 + zoneM K` registers: the inner file (`loB`) and, from
  `293` on, the bank of `GlueW.GlueFoldW` (`bG`), whose size depends on `K`.

## Programs (inner file)

* `pcos1`, `rdpre1`, `look1`, `rdpost1`, `cta`: the banked routines with their arguments.
* `singles`, `piece0`: the lists `[z]`, `[z']` and the first piece (the pivot line).
* `levelPiece`: `rD (step5CoSolver ans)` of two levels by `BaseCosetsW.rD_eq_ite` (lookup of the
  centered levels, extension by the centers, or `none`); `levelBody`, `levelLoop`: the pieces of
  all level values.
* `push3`, `PiecesAt`: the pieces are pushed onto three chains (append-only); `arr`, `arrays`: the
  chains as arrays with headers (`ChainToArray`), the inputs `VecListListAt`, `OptCosetListAt` of
  `GlueFoldW`; `pieces` composes them.
* `front` (the pair `(zs[ci], Z'[cj])`: `kk = |Z'| - 1 - cj`, then `pairFront`), `tpush` (a node of
  the table), `rowStart`, `rowEnd`, `finish` (the chain of the table as an array).

## Programs (table file)

* `glue1` (`GlueFoldW` on the arrays), `pairMid` (`pieces` and `glue1` if the level test passes,
  `noneRec` otherwise: `starCosetF`), `pairBody`, `rowLoop`, `rowBody`, `outerLoop`, `program`.

The table is a chain of the pairs' cosets in row-major order (`TabAt`), converted once to the
array of `MTabAt` (`mtabAt_of_cells`): cell `i · |Z'| + j` points to `M_{zs[i], Z'[j]}`.

## Costs

The bounds are evaluated at the actual values (`levT`, `piecesT`, `piecesA`, `glueT`, `glueA`,
`midT`, `midA`, `pairT`); loops are bounded uniformly by the largest per-iteration bound
(`levMax`, `pairMax`, via `foldr max`), and `MTabW.time K G G' w fr ans` is
`|zs| (|Z'| (pairMax + 2) + 9) + ChainToArray.time (|zs| |Z'|) + |zs| |Z'| pairMax + |zs| |Z'| + 80`,
which also bounds the cells allocated.

## Notes

* Every write is at or above the current frontier (each routine leaves memory below its initial
  frontier unchanged), so no cell below the frontier of a cited call (`GlueFoldW` calls the point
  filter, the membership test and the normal form) is ever written afterwards, and the hazard of
  shared cited outputs (`docs/BIGNUM_BRIEF.md`) does not arise; memory below the initial frontier
  is never written.
* No numbered statement of the paper is proved here; the definitions of Level F are unchanged.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

namespace MTabW

/-! ### The inner register file (`293` registers) -/

/-- The register file of the level comparisons (`Step5TriplesW`) in the low bank. -/
abbrev lo : Fin 229 → Fin 293 := Fin.castLE (by norm_num)

theorem lo_injective : lo.Injective := Fin.castLE_injective _

/-- Input: the frame (`Step5TriplesW.pfr`). -/
abbrev pfr : Fin 293 := 187
/-- The environment (`Step5TriplesW.env`). -/
abbrev env : Fin 293 := 188
/-- The radix (`Step5TriplesW.beta`). -/
abbrev beta : Fin 293 := 189
/-- `w / 2` (`Step5TriplesW.half`). -/
abbrev half : Fin 293 := 190
/-- `Step5TriplesW.one`. -/
abbrev one : Fin 293 := 191
/-- `Step5TriplesW.two`. -/
abbrev two : Fin 293 := 192
/-- `Step5TriplesW.zero`. -/
abbrev zero : Fin 293 := 193
/-- `Step5TriplesW.dd`. -/
abbrev dd : Fin 293 := 194
/-- `Step5TriplesW.pX`. -/
abbrev pX : Fin 293 := 195
/-- `Step5TriplesW.pX2`. -/
abbrev pX2 : Fin 293 := 196
/-- `Step5TriplesW.pT`. -/
abbrev pT : Fin 293 := 197
/-- `Step5TriplesW.pT2`. -/
abbrev pT2 : Fin 293 := 198
/-- `Step5TriplesW.ps`. -/
abbrev ps : Fin 293 := 199
/-- `Step5TriplesW.ps2`. -/
abbrev ps2 : Fin 293 := 200
/-- `Step5TriplesW.pzi`. -/
abbrev pzi : Fin 293 := 201
/-- `Step5TriplesW.pzi2`. -/
abbrev pzi2 : Fin 293 := 202
/-- `Step5TriplesW.pG`. -/
abbrev pG : Fin 293 := 203
/-- `Step5TriplesW.pG2`. -/
abbrev pG2 : Fin 293 := 204
/-- `Step5TriplesW.nz`. -/
abbrev nz : Fin 293 := 205
/-- `Step5TriplesW.nk`. -/
abbrev nk : Fin 293 := 206
/-- The frontier (`Step5TriplesW.frontier`). -/
abbrev frontier : Fin 293 := 207
/-- `Step5TriplesW.kk`. -/
abbrev kk : Fin 293 := 210
/-- `Step5TriplesW.jj`. -/
abbrev jj : Fin 293 := 211
/-- `Step5TriplesW.ix`. -/
abbrev ix : Fin 293 := 212
/-- `Step5TriplesW.jx`. -/
abbrev jx : Fin 293 := 213
/-- `Step5TriplesW.pLV`. -/
abbrev pLV : Fin 293 := 214
/-- `Step5TriplesW.pLV2`. -/
abbrev pLV2 : Fin 293 := 215
/-- `Step5TriplesW.pl`. -/
abbrev pl : Fin 293 := 216
/-- `Step5TriplesW.nl`. -/
abbrev nl : Fin 293 := 217
/-- `Step5TriplesW.ok`. -/
abbrev ok : Fin 293 := 218
/-- `Step5TriplesW.pa`. -/
abbrev pa : Fin 293 := 219
/-- `Step5TriplesW.pF`. -/
abbrev pF : Fin 293 := 220
/-- `Step5TriplesW.pF2`. -/
abbrev pF2 : Fin 293 := 221
/-- `Step5TriplesW.t`. -/
abbrev t : Fin 293 := 227
/-- `Step5TriplesW.s`. -/
abbrev s : Fin 293 := 228
/-- Input: the stored answers (`AnsChainAt`). -/
abbrev pans : Fin 293 := 229
/-- Output: the table. -/
abbrev res : Fin 293 := 230
/-- Constant one. -/
abbrev c1 : Fin 293 := 231
/-- Constant zero. -/
abbrev c0 : Fin 293 := 232
/-- Constant two. -/
abbrev c2 : Fin 293 := 233
/-- The index `i` of the pivot. -/
abbrev ci : Fin 293 := 234
/-- The index `j` of the target pivot. -/
abbrev cj : Fin 293 := 235
/-- The index `l` of the level value. -/
abbrev cl : Fin 293 := 236
/-- The number of level values. -/
abbrev nlv : Fin 293 := 237
/-- The newest node of the chain of the table. -/
abbrev hT : Fin 293 := 238
/-- The number of nodes of the chain of the table. -/
abbrev nT : Fin 293 := 239
/-- The newest node of the chain of the source points of the pieces. -/
abbrev hP : Fin 293 := 240
/-- The newest node of the chain of the target points of the pieces. -/
abbrev hP2 : Fin 293 := 241
/-- The newest node of the chain of the cosets of the pieces. -/
abbrev hC : Fin 293 := 242
/-- The number of pieces. -/
abbrev nP : Fin 293 := 243
/-- Scratch. -/
abbrev u : Fin 293 := 244
/-- Scratch. -/
abbrev v : Fin 293 := 245
/-- The pivot `z` (`VecAt`). -/
abbrev pz : Fin 293 := 246
/-- The target pivot `z'` (`VecAt`). -/
abbrev pz2 : Fin 293 := 247
/-- The list `[z]`. -/
abbrev sP : Fin 293 := 248
/-- The list `[z']`. -/
abbrev sP2 : Fin 293 := 249
/-- The optional coset of a piece, then of a pair. -/
abbrev pr : Fin 293 := 250
/-- The tests of `R_D`. -/
abbrev flag : Fin 293 := 251
/-- The center `o_F`. -/
abbrev ro : Fin 293 := 252
/-- The center `o_{F'}`. -/
abbrev ro2 : Fin 293 := 253
/-- The centered level `F − o_F`. -/
abbrev rc : Fin 293 := 254
/-- The centered level `F' − o_{F'}`. -/
abbrev rc2 : Fin 293 := 255
/-- The stored answer looked up. -/
abbrev lk : Fin 293 := 256
/-- The array of the source points of the pieces. -/
abbrev aP : Fin 293 := 257
/-- The array of the target points of the pieces. -/
abbrev aP2 : Fin 293 := 258
/-- The array of the cosets of the pieces. -/
abbrev aC : Fin 293 := 259
/-- The dimension `n`. -/
abbrev nn : Fin 293 := 260
/-- The dimension `n'`. -/
abbrev nn2 : Fin 293 := 261

/-! ### Registers kept -/

/-- **Registers kept**: every register from `187` on outside `S` has the same value in `y` as in
`x`. -/
def KeepsA (S : List (Fin 293)) (x y : Data 293) : Prop :=
  ∀ q : Fin 293, 187 ≤ q.val → q ∉ S → y.regs q = x.regs q

theorem KeepsA.trans {S : List (Fin 293)} {x y z : Data 293} (h₁ : KeepsA S x y)
    (h₂ : KeepsA S y z) : KeepsA S x z :=
  fun q hq hS => (h₂ q hq hS).trans (h₁ q hq hS)

theorem KeepsA.mono {S S' : List (Fin 293)} {x y : Data 293} (h : KeepsA S x y)
    (hS : ∀ q ∈ S, q ∈ S') : KeepsA S' x y :=
  fun q hq hS' => h q hq fun hm => hS' (hS q hm)

theorem KeepsA.refl (S : List (Fin 293)) (x : Data 293) : KeepsA S x x := fun _ _ _ => rfl

/-- Kept registers compose, for sublists of a common list. -/
theorem KeepsA.trans_sub {S₁ S₂ S : List (Fin 293)} {x y z : Data 293} (h₁ : KeepsA S₁ x y)
    (h₂ : KeepsA S₂ y z) (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S) : KeepsA S x z :=
  (h₁.mono fun _ hq => hS₁ hq).trans (h₂.mono fun _ hq => hS₂ hq)

/-- A register below all registers of a list is not in the list. -/
theorem not_mem_of_lt {q : Fin 293} {S : List (Fin 293)} {b : ℕ} (hS : ∀ r ∈ S, b ≤ r.val)
    (hq : q.val < b) : q ∉ S := fun h => by have := hS q h; omega

/-- Kept registers from the kept registers of a program of the level comparisons run in the low
bank. -/
theorem keepsA_of_lo {x y : Data 293} {S : List (Fin 229)} {S' : List (Fin 293)}
    (hS : ∀ q ∈ S, lo q ∈ S') (hk : Step5TriplesW.Keeps S (x.comap lo) (y.comap lo))
    (hout : ∀ j, (∀ k, lo k ≠ j) → y.regs j = x.regs j) : KeepsA S' x y := by
  intro q hq hq'
  by_cases h : q.val < 229
  · have e : lo ⟨q.val, h⟩ = q := Fin.ext rfl
    have h₀ : (⟨q.val, h⟩ : Fin 229) ∉ S := fun hm => hq' (e ▸ hS _ hm)
    have := hk ⟨q.val, h⟩ hq h₀
    simp only [Data.comap, Function.comp_apply] at this
    rw [e] at this
    exact this
  · exact hout q fun k hk => h (by rw [← hk]; exact k.isLt)

/-- Kept registers of a routine of `k ≤ 187` registers run in the low bank. -/
theorem keepsA_of_bank {k : ℕ} (hk : k ≤ 187) {x y : Data 293} (S : List (Fin 293))
    (hout : ∀ j, (∀ i, natBank (show k ≤ 293 by omega) i ≠ j) → y.regs j = x.regs j) :
    KeepsA S x y :=
  fun q hq _ => hout q fun i => natBank_ne _ (by omega) i

/-- **The fixed data of the level comparisons persist** through code that keeps the registers
`187, …, 206` and the memory below `F0`. -/
theorem ctx_of_keepsA {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    {fr : Step5CoFrame n n'} {F0 : ℕ} {x y : Data 293} {S : List (Fin 293)}
    (hc : Step5TriplesW.Ctx G G' w fr F0 (x.comap lo)) (hk : KeepsA S x y)
    (hS : ∀ q ∈ S, 207 ≤ q.val) (hm : ∀ c < F0, y.mem c = x.mem c) :
    Step5TriplesW.Ctx G G' w fr F0 (y.comap lo) :=
  hc.of_eq (fun q h₁ h₂ => hk (lo q) h₁ fun hq => by have := hS _ hq; simp at this; omega) hm

/-- **The fixed data in the registers of the inner register file** (`Step5TriplesW.Ctx` of the
low bank). -/
theorem ctx_mk {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    {fr : Step5CoFrame n n'} {F0 : ℕ} {y : Data 293}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hzero : y.regs zero = 0) (hdd : y.regs dd = fr.D)
    (hnz : y.regs nz = fr.zs.length) (hnk : y.regs nk = (Step5TriplesW.tgtF G' fr).length)
    (hX : VecListAt w y.mem (y.regs pX) fr.X.get F0)
    (hX2 : VecListAt w y.mem (y.regs pX2) fr.X'.get F0)
    (hT : RatTableAt w y.mem (y.regs pT) (ShellW.corrTable G fr.X fr.rho2) F0)
    (hT2 : RatTableAt w y.mem (y.regs pT2) (ShellW.corrTable G' fr.X' fr.rho2') F0)
    (hs : RatAt w y.mem (y.regs ps) (thresholdF G fr.X fr.rho2) F0)
    (hs2 : RatAt w y.mem (y.regs ps2) (thresholdF G' fr.X' fr.rho2') F0)
    (hzi : Step5CoW.IdxArrAt y.mem (y.regs pzi) fr.X fr.zs F0)
    (hzi2 : Step5CoW.IdxArrAt y.mem (y.regs pzi2) fr.X' (Step5TriplesW.tgtF G' fr) F0)
    (hG : MatAt w y.mem (y.regs pG) G F0) (hG2 : MatAt w y.mem (y.regs pG2) G' F0) :
    Step5TriplesW.Ctx G G' w fr F0 (y.comap lo) :=
  ⟨hbeta, hhalf, hone, htwo, hzero, hdd, hnz, hnk, hX, hX2, hT, hT2, hs, hs2, hzi, hzi2, hG, hG2⟩

/-! ### The fixed data -/

/-- **The fixed data**: the constants and the fields of the frame and of the environment of the
level comparisons (as in `Step5TriplesW.program`), the constants, the dimensions `n`, `n'`, and
the empty chain of the table. -/
def setup : Code .standard 293 := ram[
  one ← #1; two ← #2; zero ← #0;
  dd ← *pfr; t ← #1; t ← pfr + t; pX ← *t; t ← #2; t ← pfr + t; pX2 ← *t;
  t ← #6; t ← pfr + t; pT ← *t; t ← #7; t ← pfr + t; pT2 ← *t;
  t ← #8; t ← pfr + t; ps ← *t; t ← #9; t ← pfr + t; ps2 ← *t;
  t ← #11; t ← pfr + t; pzi ← *t; t ← #12; t ← pfr + t; pzi2 ← *t;
  pG ← *env; t ← env + one; pG2 ← *t;
  nz ← *pzi; nk ← *pzi2;
  c1 ← #1; c0 ← #0; c2 ← #2; hT ← #0; nT ← #0; ci ← #0;
  t ← pX + one; nn ← *t; t ← pX2 + one; nn2 ← *t ]

set_option maxHeartbeats 3200000 in
/-- **The fixed data on the word RAM.** -/
theorem setup_exec {w : ℕ} (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {f : ℕ} {fr : Step5CoFrame n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f) (hfit : Fits w f) :
    ∃ y, ExecWithin w setup x y 60 ∧ Step5TriplesW.Ctx G G' w fr f (y.comap lo) ∧
      y.mem = x.mem ∧ y.regs frontier = f ∧ y.regs c1 = 1 ∧ y.regs c0 = 0 ∧ y.regs c2 = 2 ∧
      y.regs hT = 0 ∧ y.regs nT = 0 ∧ y.regs ci = 0 ∧ y.regs nn = n ∧ y.regs nn2 = n' ∧
      y.regs pans = x.regs pans ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPF] at hfr
  rw [hE] at henv
  obtain ⟨hPFf, -, hD, hX, hX2, -, -, -, hT, hT2, hs, hs2, -, hzi, hzi2, -⟩ := hfr
  obtain ⟨hEf, hG, hG2, -, -⟩ := henv
  have hnz : x.mem (x.mem (PF + 11)) = fr.zs.length := hzi.2.1
  have hnk : x.mem (x.mem (PF + 12)) = (Step5TriplesW.tgtF G' fr).length := hzi2.2.1
  have hn : x.mem (x.mem (PF + 1) + 1) = n := hX.2.2.1
  have hn' : x.mem (x.mem (PF + 2) + 1) = n' := hX2.2.2.1
  have f1 : Fits w (PF + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PF + 2) := hfit.of_le (by omega)
  have f6 : Fits w (PF + 6) := hfit.of_le (by omega)
  have f7 : Fits w (PF + 7) := hfit.of_le (by omega)
  have f8 : Fits w (PF + 8) := hfit.of_le (by omega)
  have f9 : Fits w (PF + 9) := hfit.of_le (by omega)
  have f11 : Fits w (PF + 11) := hfit.of_le (by omega)
  have f12 : Fits w (PF + 12) := hfit.of_le (by omega)
  have fE : Fits w (E + 1) := hfit.of_le (by omega)
  have fX : Fits w (x.mem (PF + 1) + 1) := hfit.of_le (by have := hX.1; omega)
  have fX2 : Fits w (x.mem (PF + 2) + 1) := hfit.of_le (by have := hX2.1; omega)
  unfold setup
  wram_exec [hPF, hE, hnz, hnk, hD, hn, hn']
  refine ⟨ctx_mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, ?_⟩
  all_goals try (wram_simp; done)
  all_goals try (wram_simp [hbeta]; done)
  all_goals try (wram_simp [hhalf]; done)
  all_goals try (wram_simp [hf]; done)
  all_goals wram_simp
  exacts [hX, hX2, hT, hT2, hs, hs2, hzi, hzi2, hG, hG2]

/-! ### The called routines in the low bank -/

/-- Bank register `PairCosetW.pz`. -/
abbrev qPz : Fin 293 := 113
/-- Bank register `PairCosetW.pz2`. -/
abbrev qPz2 : Fin 293 := 114
/-- Bank register `PairCosetW.pg`. -/
abbrev qPg : Fin 293 := 115
/-- Bank register `PairCosetW.pg2`. -/
abbrev qPg2 : Fin 293 := 116
/-- Bank register `PairCosetW.beta`. -/
abbrev qBeta : Fin 293 := 117
/-- Bank register `PairCosetW.half`. -/
abbrev qHalf : Fin 293 := 118
/-- Bank register `PairCosetW.frontier`. -/
abbrev qFrontier : Fin 293 := 119
/-- Bank register `PairCosetW.res`. -/
abbrev qRes : Fin 293 := 120

/-- **The coset of the pivot line** (`PairCosetW`) of the vectors at `pz`, `pz2`; result in
`pr`. -/
def pcos1 : Code .standard 293 := ram[
  qPz ← pz; qPz2 ← pz2; qPg ← pG; qPg2 ← pG2; qBeta ← beta; qHalf ← half; qFrontier ← frontier;
  ⟪PairCosetW.program.rename (natBank (by norm_num))⟫;
  pr ← qRes; frontier ← qFrontier ]

set_option maxHeartbeats 3200000 in
/-- **The coset of the pivot line on the word RAM** (`pcos1`). -/
theorem pcos1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {z : Vec n} {z' : Vec n'} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pG) G f) (hpg2 : MatAt w x.mem (x.regs pG2) G' f)
    (hz : VecAt w x.mem (x.regs pz) z f) (hz2 : VecAt w x.mem (x.regs pz2) z' f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hG'b : ∀ i j, ratBits (G' i j) ≤ β) (hG'd : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hzb : ∀ i, ratBits (z i) ≤ β) (hzd : ∀ i, ratDigits w (z i) ≤ ℓ)
    (hz'b : ∀ i, ratBits (z' i) ≤ β) (hz'd : ∀ i, ratDigits w (z' i) ≤ ℓ)
    (hfit : Fits w (f + PairCosetW.time w β ℓ G G' z z')) :
    ∃ y, ExecWithin w pcos1 x y (PairCosetW.time w β ℓ G G' z z' + 9) ∧
      OptCosetAt w y.mem (y.regs pr) (pairCosetF G G' z z') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + PairCosetW.time w β ℓ G G' z z' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ KeepsA [pr, frontier] x y := by
  unfold pcos1
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, e₁, e₂, e₃, e₄, e₅, e₆, e₇, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs qPz = x.regs pz ∧
      x₁.regs qPz2 = x.regs pz2 ∧ x₁.regs qPg = x.regs pG ∧ x₁.regs qPg2 = x.regs pG2 ∧
      x₁.regs qBeta = radix w ∧ x₁.regs qHalf = w / 2 ∧ x₁.regs qFrontier = f ∧
      ∀ q : Fin 293, 187 ≤ q.val → x₁.regs q = x.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp [hf], fun q hq => ?_⟩
    have n₁ : q ≠ qPz := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ qPz2 := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ qPg := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ qPg2 := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : q ≠ qBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : q ≠ qHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : q ≠ qFrontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  clear hx₁
  wram_call (PairCosetW.exec hw (x₁.comap (natBank (k := 187) (n := 293) (by norm_num)))
    (G := G) (G' := G') (z := z) (z' := z') (f := f) (β := β) (ℓ := ℓ)
    (by show x₁.regs qBeta = radix w; exact e₅) (by show x₁.regs qHalf = w / 2; exact e₆)
    (by show x₁.regs qFrontier = f; exact e₇)
    (by show MatAt w x₁.mem (x₁.regs qPg) G f; rw [em₁, e₃]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs qPg2) G' f; rw [em₁, e₄]; exact hpg2)
    (by show VecAt w x₁.mem (x₁.regs qPz) z f; rw [em₁, e₁]; exact hz)
    (by show VecAt w x₁.mem (x₁.regs qPz2) z' f; rw [em₁, e₂]; exact hz2)
    hGb hGd hG'b hG'd hzb hzd hz'b hz'd hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hC₁, hlo₁, hhi₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ v, y₁.regs qRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs qFrontier = v := ⟨_, rfl⟩
  have hC₁' : OptCosetAt w y₁.mem R (pairCosetF G G' z z') F₁ := by
    rw [← hR, ← hF₁]; exact hC₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + PairCosetW.time w β ℓ G G' z z' := by rw [← hF₁]; exact hhi₁
  have o₁ : ∀ q : Fin 293, 187 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ (by omega)), k₁ q hq]
  wram_exec [hR, hF₁]
  refine ⟨by wram_simp; exact hC₁', by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂⟩ := hS
  wram_simp
  exact o₁ q hq

/-- Bank register `RDPreW.pg`. -/
abbrev rPg : Fin 293 := 169
/-- Bank register `RDPreW.pg2`. -/
abbrev rPg2 : Fin 293 := 170
/-- Bank register `RDPreW.pf`. -/
abbrev rPf : Fin 293 := 171
/-- Bank register `RDPreW.pf2`. -/
abbrev rPf2 : Fin 293 := 172
/-- Bank register `RDPreW.beta`. -/
abbrev rBeta : Fin 293 := 173
/-- Bank register `RDPreW.half`. -/
abbrev rHalf : Fin 293 := 174
/-- Bank register `RDPreW.frontier`. -/
abbrev rFrontier : Fin 293 := 175
/-- Bank register `RDPreW.flag`. -/
abbrev rFlag : Fin 293 := 176
/-- Bank register `RDPreW.ro`. -/
abbrev rRo : Fin 293 := 177
/-- Bank register `RDPreW.ro2`. -/
abbrev rRo2 : Fin 293 := 178
/-- Bank register `RDPreW.rc`. -/
abbrev rRc : Fin 293 := 179
/-- Bank register `RDPreW.rc2`. -/
abbrev rRc2 : Fin 293 := 180

/-- **The tests of `R_D` and the centered levels** (`RDPreW`) of the levels at `pF`, `pF2`. -/
def rdpre1 : Code .standard 293 := ram[
  rPg ← pG; rPg2 ← pG2; rPf ← pF; rPf2 ← pF2; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪BaseCosetsW.RDPreW.program.rename (natBank (by norm_num))⟫;
  frontier ← rFrontier; flag ← rFlag; ro ← rRo; ro2 ← rRo2; rc ← rRc; rc2 ← rRc2 ]

set_option maxHeartbeats 3200000 in
/-- **The tests of `R_D` and the centered levels on the word RAM** (`rdpre1`). -/
theorem rdpre1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {F : List (Vec n)} {F' : List (Vec n')} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pG) G f) (hpg2 : MatAt w x.mem (x.regs pG2) G' f)
    (hpf : VecListAt w x.mem (x.regs pF) F.get f)
    (hpf2 : VecListAt w x.mem (x.regs pF2) F'.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hG'b : ∀ i j, ratBits (G' i j) ≤ β) (hG'd : ∀ i j, ratDigits w (G' i j) ≤ ℓ)
    (hFb : ∀ v ∈ F, ∀ i, ratBits (v i) ≤ β) (hFd : ∀ v ∈ F, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hF'b : ∀ v ∈ F', ∀ i, ratBits (v i) ≤ β) (hF'd : ∀ v ∈ F', ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + BaseCosetsW.RDPreW.alloc n n' F.length β ℓ)) :
    ∃ y, ExecWithin w rdpre1 x y (BaseCosetsW.RDPreW.time n n' F.length β ℓ + 13) ∧
      y.regs flag = (if BaseCosetsW.rDTest G G' F F' then 1 else 0) ∧
      (BaseCosetsW.rDTest G G' F F' = true →
        VecAt w y.mem (y.regs ro) (centerF G F) (y.regs frontier) ∧
        VecAt w y.mem (y.regs ro2) (centerF G' F') (y.regs frontier) ∧
        VecListAt w y.mem (y.regs rc) (centeredF G F).get (y.regs frontier) ∧
        VecListAt w y.mem (y.regs rc2) (centeredF G' F').get (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + BaseCosetsW.RDPreW.alloc n n' F.length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ KeepsA [frontier, flag, ro, ro2, rc, rc2] x y := by
  unfold rdpre1
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, e₁, e₂, e₃, e₄, e₅, e₆, e₇, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs rPg = x.regs pG ∧
      x₁.regs rPg2 = x.regs pG2 ∧ x₁.regs rPf = x.regs pF ∧ x₁.regs rPf2 = x.regs pF2 ∧
      x₁.regs rBeta = radix w ∧ x₁.regs rHalf = w / 2 ∧ x₁.regs rFrontier = f ∧
      ∀ q : Fin 293, 187 ≤ q.val → x₁.regs q = x.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp [hf], fun q hq => ?_⟩
    have n₁ : q ≠ rPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ rPg2 := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ rPf := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ rPf2 := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : q ≠ rBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : q ≠ rHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : q ≠ rFrontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  clear hx₁
  wram_call (BaseCosetsW.RDPreW.exec hw (x₁.comap (natBank (k := 187) (n := 293) (by norm_num)))
    (G := G) (G' := G') (F := F) (F' := F') (f := f) (β := β) (ℓ := ℓ)
    (by show x₁.regs rBeta = radix w; exact e₅) (by show x₁.regs rHalf = w / 2; exact e₆)
    (by show x₁.regs rFrontier = f; exact e₇)
    (by show MatAt w x₁.mem (x₁.regs rPg) G f; rw [em₁, e₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs rPg2) G' f; rw [em₁, e₂]; exact hpg2)
    (by show VecListAt w x₁.mem (x₁.regs rPf) F.get f; rw [em₁, e₃]; exact hpf)
    (by show VecListAt w x₁.mem (x₁.regs rPf2) F'.get f; rw [em₁, e₄]; exact hpf2)
    hGb hGd hG'b hG'd hFb hFd hF'b hF'd hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hfl₁, hres₁, hlo₁, hhi₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs rFrontier = v := ⟨_, rfl⟩
  obtain ⟨FL, hFL⟩ : ∃ v, y₁.regs rFlag = v := ⟨_, rfl⟩
  obtain ⟨O1, hO1⟩ : ∃ v, y₁.regs rRo = v := ⟨_, rfl⟩
  obtain ⟨O2, hO2⟩ : ∃ v, y₁.regs rRo2 = v := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ v, y₁.regs rRc = v := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ v, y₁.regs rRc2 = v := ⟨_, rfl⟩
  have hfl₁' : FL = (if BaseCosetsW.rDTest G G' F F' then 1 else 0) := by rw [← hFL]; exact hfl₁
  have hres₁' : BaseCosetsW.rDTest G G' F F' = true →
      VecAt w y₁.mem O1 (centerF G F) F₁ ∧ VecAt w y₁.mem O2 (centerF G' F') F₁ ∧
      VecListAt w y₁.mem C1 (centeredF G F).get F₁ ∧
      VecListAt w y₁.mem C2 (centeredF G' F').get F₁ := by
    rw [← hF₁, ← hO1, ← hO2, ← hC1, ← hC2]; exact hres₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + BaseCosetsW.RDPreW.alloc n n' F.length β ℓ := by rw [← hF₁]; exact hhi₁
  have o₁ : ∀ q : Fin 293, 187 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ (by omega)), k₁ q hq]
  wram_exec [hF₁, hFL, hO1, hO2, hC1, hC2]
  refine ⟨by wram_simp; exact hfl₁', by wram_simp; exact hres₁', by wram_simp; exact hlo₁',
    by wram_simp; exact hhi₁', fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := hS
  wram_simp
  exact o₁ q hq

/-- Bank register `LookupW.pans`. -/
abbrev lPans : Fin 293 := 100
/-- Bank register `LookupW.pY`. -/
abbrev lPY : Fin 293 := 101
/-- Bank register `LookupW.pY2`. -/
abbrev lPY2 : Fin 293 := 102
/-- Bank register `LookupW.beta`. -/
abbrev lBeta : Fin 293 := 103
/-- Bank register `LookupW.frontier`. -/
abbrev lFrontier : Fin 293 := 104
/-- Bank register `LookupW.res`. -/
abbrev lRes : Fin 293 := 105

/-- **The lookup of the centered levels** at `rc`, `rc2` in the stored answers at `pans`
(`LookupW`); result in `lk`. -/
def look1 : Code .standard 293 := ram[
  lPans ← pans; lPY ← rc; lPY2 ← rc2; lBeta ← beta; lFrontier ← frontier;
  ⟪LookupW.program.rename (natBank (by norm_num))⟫;
  lk ← lRes; frontier ← lFrontier ]

set_option maxHeartbeats 3200000 in
/-- **The lookup on the word RAM** (`look1`). -/
theorem look1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {Y : List (Vec n)} {Y' : List (Vec n')}
    {ans : Step5CoAnswers n n'} {f : ℕ} (hbeta : x.regs beta = radix w)
    (hf : x.regs frontier = f) (hY : VecListAt w x.mem (x.regs rc) Y.get f)
    (hY' : VecListAt w x.mem (x.regs rc2) Y'.get f)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs pans) ans f)
    (hfit : Fits w (f + LookupW.time w Y Y' ans)) :
    ∃ y, ExecWithin w look1 x y (LookupW.time w Y Y' ans + 7) ∧
      OptCosetAt w y.mem (y.regs lk) (step5CoSolver ans Y Y') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      KeepsA [lk, frontier] x y := by
  unfold look1
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, e₁, e₂, e₃, e₄, e₅, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs lPans = x.regs pans ∧
      x₁.regs lPY = x.regs rc ∧ x₁.regs lPY2 = x.regs rc2 ∧ x₁.regs lBeta = radix w ∧
      x₁.regs lFrontier = f ∧ ∀ q : Fin 293, 187 ≤ q.val → x₁.regs q = x.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hf],
      fun q hq => ?_⟩
    have n₁ : q ≠ lPans := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ lPY := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ lPY2 := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ lBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : q ≠ lFrontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  clear hx₁
  wram_call (LookupW.exec hw (x₁.comap (natBank (k := 140) (n := 293) (by norm_num)))
    (Y := Y) (Y' := Y') (ans := ans) (f := f)
    (by show x₁.regs lBeta = radix w; exact e₄) (by show x₁.regs lFrontier = f; exact e₅)
    (by show VecListAt w x₁.mem (x₁.regs lPY) Y.get f; rw [em₁, e₂]; exact hY)
    (by show VecListAt w x₁.mem (x₁.regs lPY2) Y'.get f; rw [em₁, e₃]; exact hY')
    (by show Step5CoW.AnsChainAt w x₁.mem (x₁.regs lPans) ans f; rw [em₁, e₁]; exact hans)
    hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hC₁, hlo₁, hhi₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ v, y₁.regs lRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs lFrontier = v := ⟨_, rfl⟩
  have hC₁' : OptCosetAt w y₁.mem R (step5CoSolver ans Y Y') F₁ := by
    rw [← hR, ← hF₁]; exact hC₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + 2 := by rw [← hF₁]; exact hhi₁
  have o₁ : ∀ q : Fin 293, 187 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ (by omega)), k₁ q hq]
  wram_exec [hR, hF₁]
  refine ⟨by wram_simp; exact hC₁', by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂⟩ := hS
  wram_simp
  exact o₁ q hq

/-- Bank register `RDPostW.pa`. -/
abbrev oPa : Fin 293 := 38
/-- Bank register `RDPostW.po`. -/
abbrev oPo : Fin 293 := 39
/-- Bank register `RDPostW.po2`. -/
abbrev oPo2 : Fin 293 := 40
/-- Bank register `RDPostW.frontier`. -/
abbrev oFrontier : Fin 293 := 41
/-- Bank register `RDPostW.res`. -/
abbrev oRes : Fin 293 := 42

/-- **The extension of the answer looked up by the centers** (`RDPostW`); result in `pr`. -/
def rdpost1 : Code .standard 293 := ram[
  oPa ← lk; oPo ← ro; oPo2 ← ro2; oFrontier ← frontier;
  ⟪BaseCosetsW.RDPostW.program.rename (natBank (by norm_num))⟫;
  pr ← oRes; frontier ← oFrontier ]

set_option maxHeartbeats 3200000 in
/-- **The extension by the centers on the word RAM** (`rdpost1`). -/
theorem rdpost1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {a : Option (CosetF n n')}
    {o : Vec n} {o' : Vec n'} {f : ℕ} (hf : x.regs frontier = f)
    (ha : OptCosetAt w x.mem (x.regs lk) a f) (ho : VecAt w x.mem (x.regs ro) o f)
    (ho' : VecAt w x.mem (x.regs ro2) o' f) (hfit : Fits w (f + BaseCosetsW.RDPostW.alloc a)) :
    ∃ y, ExecWithin w rdpost1 x y (BaseCosetsW.RDPostW.time n a + 6) ∧
      OptCosetAt w y.mem (y.regs pr) (a.map fun C => centerExtend C o o') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + BaseCosetsW.RDPostW.alloc a ∧
      (∀ c < f, y.mem c = x.mem c) ∧ KeepsA [pr, frontier] x y := by
  unfold rdpost1
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, e₁, e₂, e₃, e₄, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs oPa = x.regs lk ∧
      x₁.regs oPo = x.regs ro ∧ x₁.regs oPo2 = x.regs ro2 ∧ x₁.regs oFrontier = f ∧
      ∀ q : Fin 293, 187 ≤ q.val → x₁.regs q = x.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf], fun q hq => ?_⟩
    have n₁ : q ≠ oPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ oPo := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ oPo2 := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ oFrontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  clear hx₁
  wram_call (BaseCosetsW.RDPostW.exec hw (x₁.comap (natBank (k := 47) (n := 293) (by norm_num)))
    (a := a) (o := o) (o' := o') (f := f) (by show x₁.regs oFrontier = f; exact e₄)
    (by show OptCosetAt w x₁.mem (x₁.regs oPa) a f; rw [em₁, e₁]; exact ha)
    (by show VecAt w x₁.mem (x₁.regs oPo) o f; rw [em₁, e₂]; exact ho)
    (by show VecAt w x₁.mem (x₁.regs oPo2) o' f; rw [em₁, e₃]; exact ho') hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hC₁, hlo₁, hhi₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ v, y₁.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs oFrontier = v := ⟨_, rfl⟩
  have hC₁' : OptCosetAt w y₁.mem R (a.map fun C => centerExtend C o o') F₁ := by
    rw [← hR, ← hF₁]; exact hC₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + BaseCosetsW.RDPostW.alloc a := by rw [← hF₁]; exact hhi₁
  have o₁ : ∀ q : Fin 293, 187 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ (by omega)), k₁ q hq]
  wram_exec [hR, hF₁]
  refine ⟨by wram_simp; exact hC₁', by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun c hc => by wram_simp; rw [hmem₁ c hc, em₁], fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂⟩ := hS
  wram_simp
  exact o₁ q hq

/-- Bank register `ChainToArray.hd`. -/
abbrev xHd : Fin 293 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev xCnt : Fin 293 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev xFrontier : Fin 293 := 2

/-- **A chain as an array** (`ChainToArray`) at the frontier, for the chain with newest node in
`rh` and `rn` nodes. -/
def cta (rh rn : Fin 293) : Code .standard 293 := ram[
  xHd ← rh; xCnt ← rn; xFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename (natBank (by norm_num))⟫;
  frontier ← xFrontier ]

set_option maxHeartbeats 3200000 in
/-- **A chain as an array on the word RAM** (`cta`). -/
theorem cta_exec {w : ℕ} (rh rn : Fin 293) (h₁ : 187 ≤ rh.val) (h₂ : 187 ≤ rn.val)
    (x : Data 293) {vv : ℕ → ℕ} {h N f : ℕ} (hhd : x.regs rh = h) (hcnt : x.regs rn = N)
    (hf : x.regs frontier = f) (hch : DichotomyW.ChainAt x.mem N h vv f)
    (hfit : Fits w (f + N + 1)) :
    ∃ y, ExecWithin w (cta rh rn) x y (DichotomyW.ChainToArray.time N + 4) ∧
      y.regs frontier = f + N ∧ (∀ e < N, y.mem (f + e) = vv e) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ KeepsA [frontier] x y := by
  unfold cta
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, e₁, e₂, e₃, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs xHd = h ∧ x₁.regs xCnt = N ∧
      x₁.regs xFrontier = f ∧ ∀ q : Fin 293, 187 ≤ q.val → x₁.regs q = x.regs q := by
    subst hx₁
    refine ⟨rfl, ?_, ?_, by wram_simp [hf], fun q hq => ?_⟩
    · have n₁ : rh ≠ xHd := Fin.ne_of_val_ne (by simp; omega)
      wram_simp [hhd]
    · have n₁ : rn ≠ xHd := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : rn ≠ xCnt := Fin.ne_of_val_ne (by simp; omega)
      wram_simp [hcnt]
    · have n₁ : q ≠ xHd := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : q ≠ xCnt := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : q ≠ xFrontier := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
  clear hx₁
  wram_call (DichotomyW.ChainToArray.exec (w := w)
    (x₁.comap (natBank (k := 10) (n := 293) (by norm_num))) (v := vv) (h := h) (N := N) (f := f)
    (by show x₁.regs xHd = h; exact e₁) (by show x₁.regs xCnt = N; exact e₂)
    (by show x₁.regs xFrontier = f; exact e₃)
    (by show DichotomyW.ChainAt x₁.mem N h vv f; rw [em₁]; exact hch) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨-, hF₁, hcells₁, hmem₁⟩, hout₁⟩
  have hF₁' : y₁.regs xFrontier = f + N := hF₁
  have o₁ : ∀ q : Fin 293, 187 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ (by omega)), k₁ q hq]
  wram_exec [hF₁']
  refine ⟨by wram_simp, fun e he => by wram_simp; exact hcells₁ e he,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  wram_simp
  exact o₁ q hq

/-! ### Level F: the pieces of `M_{z,z'}` -/

/-- The source points of the piece `e` of `M_{z,z'}` (`starPiecesF`) for the level values `LV`:
`[z]`, then the levels `F_{z,a}`. -/
def pcP (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) (LV : List ℚ) (z : Vec n) :
    ℕ → List (Vec n)
  | 0 => [z]
  | e + 1 => levelF G X rho2 (LV.getD e 0) z

/-- The target points of the piece `e` of `M_{z,z'}`: `[z']`, then the levels `F'_{z',a}`. -/
def pcP2 (G' : Matrix (Fin n') (Fin n') ℚ) (X' : List (Vec n')) (rho2' : ℚ) (LV : List ℚ)
    (z' : Vec n') : ℕ → List (Vec n')
  | 0 => [z']
  | e + 1 => levelF G' X' rho2' (LV.getD e 0) z'

/-- The optional coset of the piece `e` of `M_{z,z'}`: the coset of the pivot line, then the
comparisons `R_D(F_{z,a}, F'_{z',a})`. -/
def pcC (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) (LV : List ℚ) (z : Vec n) (z' : Vec n') :
    ℕ → Option (CosetF n n')
  | 0 => pairCosetF G G' z z'
  | e + 1 => rD S G G' (levelF G X rho2 (LV.getD e 0) z) (levelF G' X' rho2' (LV.getD e 0) z')

section PiecesF

variable (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
  (X' : List (Vec n')) (rho2 rho2' s : ℚ) (z : Vec n) (z' : Vec n')

/-- The number of pieces of `M_{z,z'}`. -/
theorem length_starPiecesF :
    (starPiecesF S G G' X X' rho2 rho2' s z z').length = (levelValuesF G X rho2 s z).length + 1 := by
  simp [starPiecesF]

/-- **The pieces of `M_{z,z'}`** are `pcP`, `pcP2`, `pcC`. -/
theorem starPiecesF_getElem {e : ℕ} (he : e < (starPiecesF S G G' X X' rho2 rho2' s z z').length) :
    (starPiecesF S G G' X X' rho2 rho2' s z z')[e] =
      (pcP G X rho2 (levelValuesF G X rho2 s z) z e,
        pcP2 G' X' rho2' (levelValuesF G X rho2 s z) z' e,
        pcC S G G' X X' rho2 rho2' (levelValuesF G X rho2 s z) z z' e) := by
  cases e with
  | zero => rfl
  | succ e =>
    have he' : e < (levelValuesF G X rho2 s z).length := by
      rw [length_starPiecesF] at he; omega
    simp only [starPiecesF, List.getElem_cons_succ, List.getElem_map, pcP, pcP2, pcC,
      List.getD_eq_getElem _ _ he']

/-- `glueF` depends only on the values of its pieces. -/
theorem glueF_congr_len (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    {k k' : ℕ} (hk : k = k') {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')}
    {C : Fin k → Option (CosetF n n')} {Q : Fin k' → List (Vec n)} {Q' : Fin k' → List (Vec n')}
    {D : Fin k' → Option (CosetF n n')}
    (hP : ∀ i (h₁ : i < k) (h₂ : i < k'), P ⟨i, h₁⟩ = Q ⟨i, h₂⟩)
    (hP' : ∀ i (h₁ : i < k) (h₂ : i < k'), P' ⟨i, h₁⟩ = Q' ⟨i, h₂⟩)
    (hC : ∀ i (h₁ : i < k) (h₂ : i < k'), C ⟨i, h₁⟩ = D ⟨i, h₂⟩) :
    glueF F O H G G' k P P' C = glueF F O H G G' k' Q Q' D := by
  subst hk
  have e₁ : P = Q := funext fun i => hP i.val i.isLt i.isLt
  have e₂ : P' = Q' := funext fun i => hP' i.val i.isLt i.isLt
  have e₃ : C = D := funext fun i => hC i.val i.isLt i.isLt
  rw [e₁, e₂, e₃]

/-- **The gluing of the pieces of `M_{z,z'}`** as `glueF` of `pcP`, `pcP2`, `pcC`. -/
theorem gluePiecesF_starPiecesF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle) :
    gluePiecesF F O H G G' (starPiecesF S G G' X X' rho2 rho2' s z z') =
      glueF F O H G G' ((levelValuesF G X rho2 s z).length + 1)
        (fun i => pcP G X rho2 (levelValuesF G X rho2 s z) z i)
        (fun i => pcP2 G' X' rho2' (levelValuesF G X rho2 s z) z' i)
        (fun i => pcC S G G' X X' rho2 rho2' (levelValuesF G X rho2 s z) z z' i) := by
  unfold gluePiecesF
  refine glueF_congr_len G G' F O H (length_starPiecesF S G G' X X' rho2 rho2' s z z')
    (fun i h₁ _ => ?_) (fun i h₁ _ => ?_) (fun i h₁ _ => ?_)
  · simp only [List.get_eq_getElem]; rw [starPiecesF_getElem S G G' X X' rho2 rho2' s z z' h₁]
  · simp only [List.get_eq_getElem]; rw [starPiecesF_getElem S G G' X X' rho2 rho2' s z z' h₁]
  · simp only [List.get_eq_getElem]; rw [starPiecesF_getElem S G G' X X' rho2 rho2' s z z' h₁]

end PiecesF

/-! ### The chains of the pieces -/

/-- Values of a chain may be changed beyond its length. -/
theorem chainAt_congr_val {m : ℕ → ℕ} {F : ℕ} {vv vv' : ℕ → ℕ} :
    ∀ {k h : ℕ}, DichotomyW.ChainAt m k h vv F → (∀ e < k, vv' e = vv e) →
      DichotomyW.ChainAt m k h vv' F
  | 0, _, _, _ => trivial
  | k + 1, _, hc, hv => by
    obtain ⟨h₁, h₂, h₃⟩ := hc
    exact ⟨h₁, by rw [h₂, hv k (by omega)], chainAt_congr_val h₃ fun e he => hv e (by omega)⟩

/-- **A new node in front of a chain.** -/
theorem chainAt_push {m m' : ℕ → ℕ} {k h H F F' a : ℕ} {vv : ℕ → ℕ}
    (hc : DichotomyW.ChainAt m k h vv F) (hm : ∀ b < F, m' b = m b) (hF : F ≤ F')
    (hH : H + 1 < F') (hHa : m' H = a) (hHl : m' (H + 1) = h) :
    DichotomyW.ChainAt m' (k + 1) H (fun e => if e = k then a else vv e) F' := by
  refine ⟨hH, by simp [hHa], ?_⟩
  rw [hHl]
  exact chainAt_congr_val ((hc.mono_mem hm).mono hF) fun e he => by simp [Nat.ne_of_lt he]

/-- **The pieces so far** of `M_{z,z'}`: three chains of `k` nodes (`DichotomyW.ChainAt`) at
`hp`, `hp2`, `hc` whose values point to the source points (`VecListAt`), the target points and
the optional cosets (`OptCosetAt`) of the pieces `0, …, k - 1`, all below `f`. -/
def PiecesAt (w : ℕ) (m : ℕ → ℕ) (hp hp2 hc : ℕ) (P : ℕ → List (Vec n))
    (P' : ℕ → List (Vec n')) (C : ℕ → Option (CosetF n n')) (k f : ℕ) : Prop :=
  ∃ vP vP2 vC : ℕ → ℕ, DichotomyW.ChainAt m k hp vP f ∧ DichotomyW.ChainAt m k hp2 vP2 f ∧
    DichotomyW.ChainAt m k hc vC f ∧ ∀ e < k, VecListAt w m (vP e) (P e).get f ∧
      VecListAt w m (vP2 e) (P' e).get f ∧ OptCosetAt w m (vC e) (C e) f

/-- No piece. -/
theorem piecesAt_zero (w : ℕ) (m : ℕ → ℕ) (hp hp2 hc : ℕ) (P : ℕ → List (Vec n))
    (P' : ℕ → List (Vec n')) (C : ℕ → Option (CosetF n n')) (f : ℕ) :
    PiecesAt w m hp hp2 hc P P' C 0 f :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, trivial, trivial, trivial,
    fun e he => absurd he (Nat.not_lt_zero e)⟩

/-- **One more piece**, by three new nodes in front of the chains. -/
theorem PiecesAt.push {w : ℕ} {m m' : ℕ → ℕ} {hp hp2 hc k F F' H₁ H₂ H₃ a₁ a₂ a₃ : ℕ}
    {P : ℕ → List (Vec n)} {P' : ℕ → List (Vec n')} {C : ℕ → Option (CosetF n n')}
    (h : PiecesAt w m hp hp2 hc P P' C k F) (hm : ∀ b < F, m' b = m b) (hF : F ≤ F')
    (hH₁ : H₁ + 1 < F') (hH₂ : H₂ + 1 < F') (hH₃ : H₃ + 1 < F')
    (e₁ : m' H₁ = a₁) (l₁ : m' (H₁ + 1) = hp) (e₂ : m' H₂ = a₂) (l₂ : m' (H₂ + 1) = hp2)
    (e₃ : m' H₃ = a₃) (l₃ : m' (H₃ + 1) = hc)
    (ha₁ : VecListAt w m' a₁ (P k).get F') (ha₂ : VecListAt w m' a₂ (P' k).get F')
    (ha₃ : OptCosetAt w m' a₃ (C k) F') :
    PiecesAt w m' H₁ H₂ H₃ P P' C (k + 1) F' := by
  obtain ⟨vP, vP2, vC, c₁, c₂, c₃, hv⟩ := h
  refine ⟨_, _, _, chainAt_push c₁ hm hF hH₁ e₁ l₁, chainAt_push c₂ hm hF hH₂ e₂ l₂,
    chainAt_push c₃ hm hF hH₃ e₃ l₃, fun e he => ?_⟩
  by_cases hek : e = k
  · subst hek
    simp only [↓reduceIte]
    exact ⟨ha₁, ha₂, ha₃⟩
  · have hek' : e < k := by omega
    obtain ⟨d₁, d₂, d₃⟩ := hv e hek'
    simp only [hek, ite_false]
    exact ⟨Proj.vecListAt_mono (d₁.mono_mem hm) hF, Proj.vecListAt_mono (d₂.mono_mem hm) hF,
      (d₃.mono_mem hm).mono hF⟩

/-- **Three new nodes** at the frontier in front of the chains `hP`, `hP2`, `hC`, with the values
of the registers `ra`, `rb`, `rc'`. -/
def push3 (ra rb rc' : Fin 293) : Code .standard 293 := ram[
  u ← frontier; *u ← ra; v ← u + c1; *v ← hP; hP ← u;
  u ← v + c1; *u ← rb; v ← u + c1; *v ← hP2; hP2 ← u;
  u ← v + c1; *u ← rc'; v ← u + c1; *v ← hC; hC ← u; frontier ← v + c1 ]

set_option maxHeartbeats 3200000 in
/-- **Three new nodes on the word RAM** (`push3`). -/
theorem push3_exec {w : ℕ} (ra rb rc' : Fin 293) (n₁ : ra ≠ u) (n₂ : rb ≠ u) (n₃ : rb ≠ v)
    (n₄ : rb ≠ hP) (n₅ : rc' ≠ u) (n₆ : rc' ≠ v) (n₇ : rc' ≠ hP) (n₈ : rc' ≠ hP2)
    (x : Data 293) {F : ℕ} (hF : x.regs frontier = F) (hc1 : x.regs c1 = 1)
    (hfit : Fits w (F + 6)) :
    ∃ y, ExecWithin w (push3 ra rb rc') x y 20 ∧ y.regs frontier = F + 6 ∧ y.regs hP = F ∧
      y.regs hP2 = F + 2 ∧ y.regs hC = F + 4 ∧ y.mem F = x.regs ra ∧
      y.mem (F + 1) = x.regs hP ∧ y.mem (F + 2) = x.regs rb ∧ y.mem (F + 3) = x.regs hP2 ∧
      y.mem (F + 4) = x.regs rc' ∧ y.mem (F + 5) = x.regs hC ∧ (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [u, v, hP, hP2, hC, frontier] x y := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have f4 : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f5 : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f6 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold push3
  wram_exec [hF, hc1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a ha => ?_, fun q hq hS => ?_⟩
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := hS
    wram_simp

/-- **The record of the empty coset** at the frontier, address in `pr`. -/
def noneRec : Code .standard 293 := ram[
  pr ← frontier; *pr ← c0; u ← pr + c1; *u ← c0; frontier ← u + c1 ]

set_option maxHeartbeats 1600000 in
/-- **The record of the empty coset on the word RAM.** -/
theorem noneRec_exec {w : ℕ} (x : Data 293) {F : ℕ} (hF : x.regs frontier = F)
    (hc1 : x.regs c1 = 1) (hc0 : x.regs c0 = 0) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w noneRec x y 6 ∧
      OptCosetAt w y.mem (y.regs pr) (none : Option (CosetF n n')) (y.regs frontier) ∧
      y.regs frontier = F + 2 ∧ (∀ a < F, y.mem a = x.mem a) ∧ KeepsA [pr, u, frontier] x y := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold noneRec
  wram_exec [hF, hc1, hc0]
  refine ⟨⟨by wram_simp; omega, by wram_simp⟩, by wram_simp, fun a ha => by wram_simp,
    fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂, a₃⟩ := hS
  wram_simp

/-! ### The first piece: the pivot line -/

/-- A list of one vector from its cells: the length `1`, the dimension and a pointer. -/
theorem vecListAt_singleton {w : ℕ} {m : ℕ → ℕ} {p f k : ℕ} {z : Fin k → ℚ} (hp : p + 2 < f)
    (h0 : m p = 1) (h1 : m (p + 1) = k) (hz : VecAt w m (m (p + 2)) z f) :
    VecListAt w m p [z].get f := by
  refine ⟨by simp; omega, h0, h1, fun j => ?_⟩
  obtain ⟨j, hj⟩ := j
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  simpa using hz

/-- **The lists `[z]`, `[z']`** at the frontier, for `z = X[ix]`, `z' = X'[jx]`; pointers to `z`,
`z'` in `pz`, `pz2`. -/
def singles : Code .standard 293 := ram[
  u ← pX + c2; u ← u + ix; pz ← *u;
  u ← pX2 + c2; u ← u + jx; pz2 ← *u;
  sP ← frontier; *sP ← c1; u ← sP + c1; *u ← nn; u ← u + c1; *u ← pz;
  sP2 ← u + c1; *sP2 ← c1; u ← sP2 + c1; *u ← nn2; u ← u + c1; *u ← pz2; frontier ← u + c1 ]

set_option maxHeartbeats 3200000 in
/-- **The lists `[z]`, `[z']` on the word RAM** (`singles`), in cell form. -/
theorem singles_exec {w : ℕ} (x : Data 293) {PX PX2 F i0 J0 : ℕ}
    (hPX : x.regs pX = PX) (hPX2 : x.regs pX2 = PX2) (hF : x.regs frontier = F)
    (hix : x.regs ix = i0) (hjx : x.regs jx = J0) (hc1 : x.regs c1 = 1) (hc2 : x.regs c2 = 2)
    (hnn : x.regs nn = n) (hnn2 : x.regs nn2 = n') (hfit : Fits w (F + 6))
    (fz : Fits w (PX + 2 + i0)) (fz2 : Fits w (PX2 + 2 + J0)) :
    ∃ y, ExecWithin w singles x y 30 ∧ y.regs frontier = F + 6 ∧ y.regs sP = F ∧
      y.regs sP2 = F + 3 ∧ y.regs pz = x.mem (PX + 2 + i0) ∧
      y.regs pz2 = x.mem (PX2 + 2 + J0) ∧ y.mem F = 1 ∧ y.mem (F + 1) = n ∧
      y.mem (F + 2) = x.mem (PX + 2 + i0) ∧ y.mem (F + 3) = 1 ∧ y.mem (F + 4) = n' ∧
      y.mem (F + 5) = x.mem (PX2 + 2 + J0) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [u, pz, pz2, sP, sP2, frontier] x y := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have f4 : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f5 : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f6 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g1 : Fits w (PX + 2) := fz.of_le (by omega)
  have g2 : Fits w (PX2 + 2) := fz2.of_le (by omega)
  have hn1 : Fits w 1 := f1.of_le (by omega)
  unfold singles
  wram_exec [hPX, hPX2, hF, hix, hjx, hc1, hc2, hnn, hnn2]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_, ?_, ?_, ?_,
    ?_, ?_, fun a ha => ?_, fun q hq hS => ?_⟩
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := hS
    wram_simp

/-- **The first piece** of `M_{z,z'}`: the lists `[z]`, `[z']` (`singles`), the coset of the
pivot line (`pcos1`), and the first nodes of the three chains (`push3`). -/
def piece0 : Code .standard 293 := ram[ ⟪singles⟫; ⟪pcos1⟫; ⟪push3 sP sP2 pr⟫ ]

set_option maxHeartbeats 3200000 in
/-- **The first piece on the word RAM** (`piece0`). -/
theorem piece0_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {f F i0 J0 β : ℕ}
    {LV : List ℚ} {S : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hc : Step5TriplesW.Ctx G G' w fr f (x.comap lo))
    (hsz : Step5TriplesW.Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hfF : f ≤ F) (hF : x.regs frontier = F) (hi0 : i0 < fr.X.length) (hix : x.regs ix = i0)
    (hj0 : J0 < fr.X'.length) (hjx : x.regs jx = J0) (hc1 : x.regs c1 = 1)
    (hc2 : x.regs c2 = 2) (hnn : x.regs nn = n) (hnn2 : x.regs nn2 = n')
    (hfit : Fits w (F + (PairCosetW.time w β β G G' fr.X[i0] fr.X'[J0] + 12))) :
    ∃ y, ExecWithin w piece0 x y (PairCosetW.time w β β G G' fr.X[i0] fr.X'[J0] + 60) ∧
      PiecesAt w y.mem (y.regs hP) (y.regs hP2) (y.regs hC) (pcP G fr.X fr.rho2 LV fr.X[i0])
        (pcP2 G' fr.X' fr.rho2' LV fr.X'[J0])
        (pcC S G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0]) 1 (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + (PairCosetW.time w β β G G' fr.X[i0] fr.X'[J0] + 12) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [u, v, pz, pz2, sP, sP2, pr, frontier, hP, hP2, hC] x y := by
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs pX = p := ⟨_, rfl⟩
  obtain ⟨PX2, hPX2⟩ : ∃ p, x.regs pX2 = p := ⟨_, rfl⟩
  have hX : VecListAt w x.mem PX fr.X.get f := by rw [← hPX]; exact hc.hX
  have hX2 : VecListAt w x.mem PX2 fr.X'.get f := by rw [← hPX2]; exact hc.hX2
  have hz : VecAt w x.mem (x.mem (PX + 2 + i0)) fr.X[i0] f := by
    simpa using hX.2.2.2 ⟨i0, hi0⟩
  have hz2 : VecAt w x.mem (x.mem (PX2 + 2 + J0)) fr.X'[J0] f := by
    simpa using hX2.2.2.2 ⟨J0, hj0⟩
  have hXf := hX.1
  have hX2f := hX2.1
  have hzX : fr.X[i0] ∈ fr.X := List.getElem_mem hi0
  have hz'X : fr.X'[J0] ∈ fr.X' := List.getElem_mem hj0
  obtain ⟨T, hT⟩ : ∃ T, PairCosetW.time w β β G G' fr.X[i0] fr.X'[J0] = T := ⟨_, rfl⟩
  rw [hT] at hfit ⊢
  unfold piece0
  wram_exec []
  wram_call (singles_exec (w := w) (n := n) (n' := n') x hPX hPX2 hF hix hjx hc1 hc2 hnn hnn2
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega)))
    with y₁ ⟨hF₁, hsP₁, hsP2₁, hpz₁, hpz2₁, m0, m1, m2, m3, m4, m5, hm₁, k₁⟩
  have hmf₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => hm₁ a (by omega)
  have hs₁ : VecListAt w y₁.mem F [fr.X[i0]].get (F + 6) :=
    vecListAt_singleton (by omega) m0 m1 (by rw [m2]; exact (hz.mono_mem hmf₁).mono (by omega))
  have hs2₁ : VecListAt w y₁.mem (F + 3) [fr.X'[J0]].get (F + 6) :=
    vecListAt_singleton (by omega) m3 m4 (by rw [m5]; exact (hz2.mono_mem hmf₁).mono (by omega))
  have ky : ∀ q : Fin 293, 187 ≤ q.val → q.val ≤ 206 → y₁.regs q = x.regs q := fun q h₁ h₂ =>
    k₁ q h₁ (not_mem_of_lt (b := 207) (by simp) (by omega))
  wram_exec []
  wram_call (pcos1_exec hw y₁ (G := G) (G' := G') (z := fr.X[i0]) (z' := fr.X'[J0])
    (f := F + 6) (β := β) (ℓ := β)
    (by rw [ky beta (by decide) (by decide)]; exact hc.hbeta)
    (by rw [ky half (by decide) (by decide)]; exact hc.hhalf) hF₁
    (by rw [ky pG (by decide) (by decide)]
        exact RatVec.matAt_mono (hc.hG.mono_mem hmf₁) (by omega))
    (by rw [ky pG2 (by decide) (by decide)]
        exact RatVec.matAt_mono (hc.hG2.mono_mem hmf₁) (by omega))
    (by rw [hpz₁]; exact (hz.mono_mem hmf₁).mono (by omega))
    (by rw [hpz2₁]; exact (hz2.mono_mem hmf₁).mono (by omega))
    hsz.Gb (hsz.Gd hw) hsz.G'b (hsz.G'd hw) (hsz.Xb _ hzX) (hsz.Xd hw _ hzX)
    (hsz.X'b _ hz'X) (hsz.X'd hw _ hz'X) (hfit.of_le (by rw [hT]; omega)))
    with y₂ ⟨hC₂, hlo₂, hhi₂, hm₂, k₂⟩
  rw [hT] at hhi₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at hC₂ hlo₂ hhi₂
  have y₂sP : y₂.regs sP = F := by rw [k₂ sP (by decide) (by decide), hsP₁]
  have y₂sP2 : y₂.regs sP2 = F + 3 := by rw [k₂ sP2 (by decide) (by decide), hsP2₁]
  have y₂c1 : y₂.regs c1 = 1 := by
    rw [k₂ c1 (by decide) (by decide), k₁ c1 (by decide) (by decide), hc1]
  wram_call (push3_exec (w := w) sP sP2 pr (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) y₂ hF₂ y₂c1 (hfit.of_le (by omega)))
    with y₃ ⟨hF₃, hP₃, hP2₃, hC₃, e₁, l₁, e₂, l₂, e₃, l₃, hm₃, k₃⟩
  have hm₃₂ : ∀ a < F₂, y₃.mem a = y₂.mem a := hm₃
  refine ⟨by omega, ?_, by omega, by omega, fun a ha => by
    rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha], fun q hq hS => ?_⟩
  · rw [hF₃, hP₃, hP2₃, hC₃]
    refine (piecesAt_zero w y₂.mem (y₂.regs hP) (y₂.regs hP2) (y₂.regs hC) _ _ _ F₂).push
      hm₃₂ (by omega) (by omega) (by omega) (by omega) e₁ l₁ e₂ l₂ e₃ l₃ ?_ ?_ ?_
    · rw [y₂sP]
      exact Proj.vecListAt_mono (hs₁.mono_mem fun a ha => by
        rw [hm₃ a (by omega), hm₂ a (by omega)]) (by omega)
    · rw [y₂sP2]
      exact Proj.vecListAt_mono (hs2₁.mono_mem fun a ha => by
        rw [hm₃ a (by omega), hm₂ a (by omega)]) (by omega)
    · exact (hC₂.mono_mem hm₃₂).mono (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁⟩ := hS
    rw [k₃ q hq (by simp [a₁, a₂, a₈, a₉, a₁₀, a₁₁]), k₂ q hq (by simp [a₇, a₈]),
      k₁ q hq (by simp [a₁, a₃, a₄, a₅, a₆, a₈])]

/-! ### The pieces of the level values -/

/-- The instruction bound (and cells) of one level piece after the tests of `R_D`: the lookup of
the centered levels and the extension by the centers. -/
def pieceCost (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (Fl : List (Vec n)) (Fl' : List (Vec n')) (ans : Step5CoAnswers n n') : ℕ :=
  LookupW.time w (centeredF G Fl) (centeredF G' Fl') ans +
    BaseCosetsW.RDPostW.time n (step5CoSolver ans (centeredF G Fl) (centeredF G' Fl')) +
    BaseCosetsW.RDPostW.alloc (step5CoSolver ans (centeredF G Fl) (centeredF G' Fl')) + 20

/-- **The coset of a level piece** after the tests of `R_D`: the stored answer of the centered
levels extended by the centers if the tests pass, the empty coset otherwise. -/
def levelPiece : Code .standard 293 := ram[
  if flag = c1 then [ ⟪look1⟫; ⟪rdpost1⟫ ] else [ ⟪noneRec⟫ ] ]

set_option maxHeartbeats 3200000 in
/-- **The coset of a level piece on the word RAM**: `rD (step5CoSolver ans)` of the two levels
(`rD_eq_ite`). -/
theorem levelPiece_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {Fl : List (Vec n)} {Fl' : List (Vec n')}
    {ans : Step5CoAnswers n n'} {F : ℕ} (hbeta : x.regs beta = radix w)
    (hF : x.regs frontier = F) (hc1 : x.regs c1 = 1) (hc0 : x.regs c0 = 0)
    (hfl : x.regs flag = if BaseCosetsW.rDTest G G' Fl Fl' then 1 else 0)
    (hres : BaseCosetsW.rDTest G G' Fl Fl' = true →
      VecAt w x.mem (x.regs ro) (centerF G Fl) F ∧
      VecAt w x.mem (x.regs ro2) (centerF G' Fl') F ∧
      VecListAt w x.mem (x.regs rc) (centeredF G Fl).get F ∧
      VecListAt w x.mem (x.regs rc2) (centeredF G' Fl').get F)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs pans) ans F)
    (hfit : Fits w (F + pieceCost w G G' Fl Fl' ans)) :
    ∃ y, ExecWithin w levelPiece x y (pieceCost w G G' Fl Fl' ans) ∧
      OptCosetAt w y.mem (y.regs pr) (rD (step5CoSolver ans) G G' Fl Fl') (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + pieceCost w G G' Fl Fl' ans ∧
      (∀ a < F, y.mem a = x.mem a) ∧ KeepsA [lk, pr, u, frontier] x y := by
  have hpc : pieceCost w G G' Fl Fl' ans =
      LookupW.time w (centeredF G Fl) (centeredF G' Fl') ans +
        BaseCosetsW.RDPostW.time n (step5CoSolver ans (centeredF G Fl) (centeredF G' Fl')) +
        BaseCosetsW.RDPostW.alloc (step5CoSolver ans (centeredF G Fl) (centeredF G' Fl')) + 20 :=
    rfl
  rw [hpc] at hfit ⊢
  unfold levelPiece
  by_cases ht : BaseCosetsW.rDTest G G' Fl Fl' = true
  · obtain ⟨ho, ho2, hY, hY2⟩ := hres ht
    have hfl1 : x.regs flag = 1 := by rw [hfl, ite_eq_left ht]
    wram_exec [hfl1, hc1]
    wram_call (look1_exec hw x (Y := centeredF G Fl) (Y' := centeredF G' Fl') (ans := ans)
      (f := F) hbeta hF hY hY2 hans (hfit.of_le (by omega)))
      with y₁ ⟨hlk₁, hlo₁, hhi₁, hm₁, k₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
    rw [hF₁] at hlk₁ hlo₁ hhi₁
    wram_call (rdpost1_exec hw y₁ (a := step5CoSolver ans (centeredF G Fl) (centeredF G' Fl'))
      (o := centerF G Fl) (o' := centerF G' Fl') (f := F₁) hF₁ hlk₁
      (by rw [k₁ ro (by decide) (by decide)]; exact (ho.mono_mem hm₁).mono hlo₁)
      (by rw [k₁ ro2 (by decide) (by decide)]; exact (ho2.mono_mem hm₁).mono hlo₁)
      (hfit.of_le (by omega)))
      with y₂ ⟨hpr₂, hlo₂, hhi₂, hm₂, k₂⟩
    have hrd : rD (step5CoSolver ans) G G' Fl Fl' =
        (step5CoSolver ans (centeredF G Fl) (centeredF G' Fl')).map
          (fun C => centerExtend C (centerF G Fl) (centerF G' Fl')) := by
      rw [BaseCosetsW.rD_eq_ite, ite_eq_left ht]
    refine ⟨by omega, by rw [hrd]; exact hpr₂, by omega, by omega,
      fun a ha => by rw [hm₂ a (by omega), hm₁ a ha], fun q hq hS => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hS
    rw [k₂ q hq (by simp [a₂, a₄]), k₁ q hq (by simp [a₁, a₄])]
  · have hfl0 : x.regs flag = 0 := by rw [hfl, ite_eq_right ht]
    have h01 : (0 : ℕ) ≠ 1 := by omega
    wram_exec [hfl0, hc1, h01]
    wram_call (noneRec_exec (n := n) (n' := n') x hF hc1 hc0 (hfit.of_le (by omega)))
      with y₁ ⟨hpr₁, hF₁, hm₁, k₁⟩
    have hrd : rD (step5CoSolver ans) G G' Fl Fl' = none := by
      rw [BaseCosetsW.rD_eq_ite, ite_eq_right ht]
    refine ⟨by omega, by rw [hrd]; exact hpr₁, by omega, by omega, hm₁, fun q hq hS => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hS
    exact k₁ q hq (by simp [a₂, a₃, a₄])

/-- **The instruction bound (and cells) of the piece of the level value `a`** of the pair
`(z, z')`: the levels (`Step5TriplesW.levels`), the tests of `R_D` and the centered levels
(`RDPreW`), the coset (`pieceCost`) and the three nodes, at the actual values. -/
def levT (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ) (ans : Step5CoAnswers n n')
    (β : ℕ) (z : Vec n) (z' : Vec n') (a : ℚ) : ℕ :=
  Step5TriplesW.levelsTime n n' X.length X'.length β (Step5TriplesW.cL n n' β) +
    Step5TriplesW.levelsAlloc X.length X'.length β (Step5TriplesW.cL n n' β) +
    BaseCosetsW.RDPreW.time n n' (levelF G X rho2 a z).length β β +
    BaseCosetsW.RDPreW.alloc n n' (levelF G X rho2 a z).length β β +
    pieceCost w G G' (levelF G X rho2 a z) (levelF G' X' rho2' a z') ans + 60

/-- **The piece of the level value `LV[cl]`**: the level value, the levels (`levels` in the low
bank), the tests of `R_D` and the centered levels (`rdpre1`), the coset (`levelPiece`), the three
nodes (`push3`), and the next index. -/
def levelBody : Code .standard 293 := ram[
  u ← pLV + c1; u ← u + cl; pa ← *u;
  ⟪Step5TriplesW.levels.rename lo⟫;
  ⟪rdpre1⟫;
  ⟪levelPiece⟫;
  ⟪push3 pF pF2 pr⟫;
  cl ← cl + c1 ]

set_option maxHeartbeats 8000000 in
/-- **The piece of a level value on the word RAM** (`levelBody`): the chains gain the piece
`L + 1` of `M_{z,z'}`. -/
theorem levelBody_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {f F i0 J0 L β : ℕ}
    {LV : List ℚ} {ans : Step5CoAnswers n n'}
    (hc : Step5TriplesW.Ctx G G' w fr f (x.comap lo))
    (hsz : Step5TriplesW.Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hfF : f ≤ F) (hF : x.regs frontier = F) (hi0 : i0 < fr.X.length) (hix : x.regs ix = i0)
    (hj0 : J0 < fr.X'.length) (hjx : x.regs jx = J0) (hc1 : x.regs c1 = 1)
    (hc0 : x.regs c0 = 0)
    (hLVe : LV = levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
    (hLV : VecAt w x.mem (x.regs pLV) LV.get F) (hl : x.regs cl = L) (hL : L < LV.length)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs pans) ans F)
    (hpc : PiecesAt w x.mem (x.regs hP) (x.regs hP2) (x.regs hC) (pcP G fr.X fr.rho2 LV fr.X[i0])
      (pcP2 G' fr.X' fr.rho2' LV fr.X'[J0])
      (pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0]) (L + 1) F)
    (hfit : Fits w (F + levT w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV[L])) :
    ∃ y, ExecWithin w levelBody x y
        (levT w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV[L]) ∧
      y.regs cl = L + 1 ∧
      PiecesAt w y.mem (y.regs hP) (y.regs hP2) (y.regs hC) (pcP G fr.X fr.rho2 LV fr.X[i0])
        (pcP2 G' fr.X' fr.rho2' LV fr.X'[J0])
        (pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0]) (L + 1 + 1)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + levT w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV[L] ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [u, v, pa, pF, pF2, frontier, flag, ro, ro2, rc, rc2, lk, pr, hP, hP2, hC, cl] x y := by
  obtain ⟨PLV, hPLV⟩ : ∃ p, x.regs pLV = p := ⟨_, rfl⟩
  rw [hPLV] at hLV
  obtain ⟨hLVf, -, hLVent⟩ := hLV
  have ha : RatAt w x.mem (x.mem (PLV + 1 + L)) LV[L] F := by simpa using hLVent ⟨L, hL⟩
  have haLV : LV[L] ∈ levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0] := by
    rw [← hLVe]; exact List.getElem_mem hL
  have hzX : fr.X[i0] ∈ fr.X := List.getElem_mem hi0
  have hz'X : fr.X'[J0] ∈ fr.X' := List.getElem_mem hj0
  have had : ratDigits w LV[L] ≤ Step5TriplesW.cL n n' β := hsz.lvd hw hzX _ haLV
  obtain ⟨Fl, hFl⟩ : ∃ l, levelF G fr.X fr.rho2 LV[L] fr.X[i0] = l := ⟨_, rfl⟩
  obtain ⟨Fl', hFl'⟩ : ∃ l, levelF G' fr.X' fr.rho2' LV[L] fr.X'[J0] = l := ⟨_, rfl⟩
  have hFlX : ∀ v ∈ Fl, v ∈ fr.X := fun v hv => Step5TriplesW.mem_of_mem_levelF (hFl ▸ hv)
  have hFl'X : ∀ v ∈ Fl', v ∈ fr.X' := fun v hv => Step5TriplesW.mem_of_mem_levelF (hFl' ▸ hv)
  obtain ⟨T, hT⟩ : ∃ T, levT w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV[L] = T :=
    ⟨_, rfl⟩
  have hTe : T = Step5TriplesW.levelsTime n n' fr.X.length fr.X'.length β (Step5TriplesW.cL n n' β) +
      Step5TriplesW.levelsAlloc fr.X.length fr.X'.length β (Step5TriplesW.cL n n' β) +
      BaseCosetsW.RDPreW.time n n' Fl.length β β + BaseCosetsW.RDPreW.alloc n n' Fl.length β β +
      pieceCost w G G' Fl Fl' ans + 60 := by rw [← hT, ← hFl, ← hFl']; rfl
  rw [hT] at hfit ⊢
  have hla : fr.X.length + 2 + (fr.X'.length + 2) ≤
      Step5TriplesW.levelsAlloc fr.X.length fr.X'.length β (Step5TriplesW.cL n n' β) := by
    unfold Step5TriplesW.levelsAlloc ShellW.FilterW.alloc; omega
  have f1 : Fits w (PLV + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PLV + 1 + L) := hfit.of_le (by omega)
  unfold levelBody
  wram_exec [hc1, hl, hPLV]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁pa, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs pa = x.mem (PLV + 1 + L) ∧
      KeepsA [u, pa] x x₁ := by
    subst hx₁
    refine ⟨rfl, by wram_simp, fun q hq hS => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂⟩ := hS
    wram_simp
  clear hx₁
  have hc₁ : Step5TriplesW.Ctx G G' w fr f (x₁.comap lo) :=
    ctx_of_keepsA hc k₁ (by simp) fun c _ => by rw [em₁]
  -- 1. the levels
  wram_call (Step5TriplesW.levels_exec hw (x₁.comap lo) (G := G) (G' := G') (X := fr.X)
    (X' := fr.X') (rho2 := fr.rho2) (rho2' := fr.rho2') (a := LV[L]) (F := F) (i := i0) (j := J0)
    (β := β) (L := Step5TriplesW.cL n n' β) hi0 hj0 hc₁.hbeta
    (by show x₁.regs frontier = F; rw [k₁ frontier (by decide) (by decide)]; exact hF)
    (by show x₁.regs ix = i0; rw [k₁ ix (by decide) (by decide)]; exact hix)
    (by show x₁.regs jx = J0; rw [k₁ jx (by decide) (by decide)]; exact hjx)
    (Proj.vecListAt_mono hc₁.hX hfF) (Proj.vecListAt_mono hc₁.hX2 hfF) (hc₁.hT.mono hfF)
    (hc₁.hT2.mono hfF) (by show RatAt w x₁.mem (x₁.regs pa) LV[L] F; rw [em₁, x₁pa]; exact ha)
    (hsz.Xd hw) (hsz.X'd hw) had (hsz.Td hw _ hzX) (hsz.T'd hw _ hz'X)
    (hfit.of_le (by omega)))
    renamed lo_injective with y₁ ⟨⟨hpF₁, hpF2₁, hV₁, hV2₁, hfr₁, hmem₁, hk₁⟩, hout₁⟩
  have hpF₁' : y₁.regs pF = F := hpF₁
  have hpF2₁' : y₁.regs pF2 = F + fr.X.length + 2 := hpF2₁
  have hfr₁' : y₁.regs frontier = F + fr.X.length + 2 + (fr.X'.length + 2) := hfr₁
  have hV₁' : VecListAt w y₁.mem F Fl.get (F + fr.X.length + 2 + (fr.X'.length + 2)) := by
    rw [← hFl, ← hfr₁']; exact hV₁
  have hV2₁' : VecListAt w y₁.mem (F + fr.X.length + 2) Fl'.get
      (F + fr.X.length + 2 + (fr.X'.length + 2)) := by rw [← hFl', ← hfr₁']; exact hV2₁
  have k₂ : KeepsA [pF, pF2, frontier] x₁ y₁ :=
    keepsA_of_lo (S := [Step5TriplesW.pF, Step5TriplesW.pF2, Step5TriplesW.frontier])
      (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide) hk₁ hout₁
  have hm₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hmf₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => hm₁ c (by omega)
  have hc₂ : Step5TriplesW.Ctx G G' w fr f (y₁.comap lo) :=
    ctx_of_keepsA hc₁ k₂ (by simp) fun c hc => hmem₁ c (by omega)
  -- 2. the tests of `R_D` and the centered levels
  wram_exec []
  wram_call (rdpre1_exec hw y₁ (G := G) (G' := G') (F := Fl) (F' := Fl')
    (f := F + fr.X.length + 2 + (fr.X'.length + 2)) (β := β) (ℓ := β) hc₂.hbeta hc₂.hhalf hfr₁'
    (RatVec.matAt_mono hc₂.hG (by omega)) (RatVec.matAt_mono hc₂.hG2 (by omega))
    (by rw [hpF₁']; exact hV₁') (by rw [hpF2₁']; exact hV2₁')
    hsz.Gb (hsz.Gd hw) hsz.G'b (hsz.G'd hw)
    (fun v hv => hsz.Xb v (hFlX v hv)) (fun v hv => hsz.Xd hw v (hFlX v hv))
    (fun v hv => hsz.X'b v (hFl'X v hv)) (fun v hv => hsz.X'd hw v (hFl'X v hv))
    (hfit.of_le (by rw [hTe]; omega)))
    with y₂ ⟨hfl₂, hres₂, hlo₂, hhi₂, hm₂, k₃⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at hres₂ hlo₂ hhi₂
  have hm₂₀ : ∀ c < F, y₂.mem c = x.mem c := fun c hc => by rw [hm₂ c (by omega), hm₁ c hc]
  have kk₂ : KeepsA [u, pa, pF, pF2, frontier, flag, ro, ro2, rc, rc2] x y₂ := fun q hq hS => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ := hS
    rw [k₃ q hq (by simp [a₅, a₆, a₇, a₈, a₉, a₁₀]), k₂ q hq (by simp [a₃, a₄, a₅]),
      k₁ q hq (by simp [a₁, a₂])]
  -- 3. the coset of the piece
  wram_exec []
  wram_call (levelPiece_exec hw y₂ (G := G) (G' := G') (Fl := Fl) (Fl' := Fl') (ans := ans)
    (F := F₂) (by rw [kk₂ beta (by decide) (by decide)]; exact hc.hbeta) hF₂
    (by rw [kk₂ c1 (by decide) (by decide), hc1]) (by rw [kk₂ c0 (by decide) (by decide), hc0])
    hfl₂ hres₂
    (by rw [kk₂ pans (by decide) (by decide)]
        exact (Step5CoW.AnsChainAt.mono_mem hm₂₀ hans).mono (by omega))
    (hfit.of_le (by rw [hTe]; omega)))
    with y₃ ⟨hpr₃, hlo₃, hhi₃, hm₃, k₄⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at hpr₃ hlo₃ hhi₃
  have kk₃ : KeepsA [u, pa, pF, pF2, frontier, flag, ro, ro2, rc, rc2, lk, pr] x y₃ :=
    fun q hq hS => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂⟩ := hS
      rw [k₄ q hq (by simp [a₁, a₅, a₁₁, a₁₂]),
        kk₂ q hq (by simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀])]
  have y₃c1 : y₃.regs c1 = 1 := by rw [kk₃ c1 (by decide) (by decide), hc1]
  have y₃pF : y₃.regs pF = F := by
    rw [k₄ pF (by decide) (by decide), k₃ pF (by decide) (by decide), hpF₁']
  have y₃pF2 : y₃.regs pF2 = F + fr.X.length + 2 := by
    rw [k₄ pF2 (by decide) (by decide), k₃ pF2 (by decide) (by decide), hpF2₁']
  -- 4. the three nodes
  wram_exec []
  wram_call (push3_exec (w := w) pF pF2 pr (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) y₃ hF₃ y₃c1
    (hfit.of_le (by rw [hTe]; omega)))
    with y₄ ⟨hF₄, hP₄, hP2₄, hC₄, e₁, l₁, e₂, l₂, e₃, l₃, hm₄, k₅⟩
  have y₄cl : y₄.regs cl = L := by
    rw [k₅ cl (by decide) (by decide), kk₃ cl (by decide) (by decide), hl]
  have y₄c1 : y₄.regs c1 = 1 := by rw [k₅ c1 (by decide) (by decide), y₃c1]
  have fL : Fits w (L + 1) := hfit.of_le (by omega)
  have hgL : LV.getD L 0 = LV[L] := List.getD_eq_getElem _ _ hL
  have hP1 : pcP G fr.X fr.rho2 LV fr.X[i0] (L + 1) = Fl := by
    show levelF G fr.X fr.rho2 (LV.getD L 0) fr.X[i0] = Fl
    rw [hgL, hFl]
  have hP21 : pcP2 G' fr.X' fr.rho2' LV fr.X'[J0] (L + 1) = Fl' := by
    show levelF G' fr.X' fr.rho2' (LV.getD L 0) fr.X'[J0] = Fl'
    rw [hgL, hFl']
  have hC1 : pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0]
      (L + 1) = rD (step5CoSolver ans) G G' Fl Fl' := by
    show rD (step5CoSolver ans) G G' (levelF G fr.X fr.rho2 (LV.getD L 0) fr.X[i0])
      (levelF G' fr.X' fr.rho2' (LV.getD L 0) fr.X'[J0]) = _
    rw [hgL, hFl, hFl']
  have hm₄₃ : ∀ c < F₃, y₄.mem c = y₃.mem c := hm₄
  have hm₄₁ : ∀ c < F + fr.X.length + 2 + (fr.X'.length + 2), y₄.mem c = y₁.mem c :=
    fun c hc => by rw [hm₄₃ c (by omega), hm₃ c (by omega), hm₂ c hc]
  have hm₄₀ : ∀ c < F, y₄.mem c = x.mem c := fun c hc => by
    rw [hm₄₁ c (by omega), hm₁ c hc]
  have hpcy : PiecesAt w y₄.mem F₃ (F₃ + 2) (F₃ + 4) (pcP G fr.X fr.rho2 LV fr.X[i0])
      (pcP2 G' fr.X' fr.rho2' LV fr.X'[J0])
      (pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0]) (L + 1 + 1)
      (F₃ + 6) :=
    hpc.push hm₄₀ (by omega) (by omega) (by omega) (by omega) e₁
      (by rw [l₁, kk₃ hP (by decide) (by decide)]) e₂
      (by rw [l₂, kk₃ hP2 (by decide) (by decide)]) e₃
      (by rw [l₃, kk₃ hC (by decide) (by decide)])
      (by rw [hP1, y₃pF]; exact Proj.vecListAt_mono (hV₁'.mono_mem hm₄₁) (by omega))
      (by rw [hP21, y₃pF2]; exact Proj.vecListAt_mono (hV2₁'.mono_mem hm₄₁) (by omega))
      (by rw [hC1]; exact (hpr₃.mono_mem hm₄₃).mono (by omega))
  wram_exec [y₄cl, y₄c1]
  refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; exact hm₄₀ c hc, fun q hq hS => ?_⟩
  · wram_simp
    rw [hP₄, hP2₄, hC₄, hF₄]
    exact hpcy
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇⟩ := hS
    wram_simp
    rw [k₅ q hq (by simp [a₁, a₂, a₆, a₁₄, a₁₅, a₁₆]),
      kk₃ q hq (by simp [a₁, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃])]

/-- The uniform bound of the pieces of the level values `LV` of the pair `(z, z')`: the largest
`levT`. -/
def levMax (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ) (ans : Step5CoAnswers n n')
    (β : ℕ) (z : Vec n) (z' : Vec n') (LV : List ℚ) : ℕ :=
  (LV.map (levT w G G' X X' rho2 rho2' ans β z z')).foldr max 0

/-- Every `levT` of a level value is at most `levMax`. -/
theorem levT_le_levMax {w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ} {ans : Step5CoAnswers n n'}
    {β : ℕ} {z : Vec n} {z' : Vec n'} {LV : List ℚ} {L : ℕ} (hL : L < LV.length) :
    levT w G G' X X' rho2 rho2' ans β z z' LV[L] ≤ levMax w G G' X X' rho2 rho2' ans β z z' LV :=
  LookupW.le_foldr_max (List.mem_map.2 ⟨LV[L], List.getElem_mem hL, rfl⟩)

/-- **The pieces of all level values**: from `cl = 0`, the level bodies up to `nlv = |LV|`. -/
def levelLoop : Code .standard 293 := ram[
  nlv ← *pLV; cl ← #0; while cl < nlv do [ ⟪levelBody⟫ ] ]

set_option maxHeartbeats 8000000 in
/-- **The pieces of all level values on the word RAM** (`levelLoop`): the chains hold all the
pieces of `M_{z,z'}`. -/
theorem levelLoop_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {f F i0 J0 β : ℕ}
    {LV : List ℚ} {ans : Step5CoAnswers n n'}
    (hc : Step5TriplesW.Ctx G G' w fr f (x.comap lo))
    (hsz : Step5TriplesW.Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hfF : f ≤ F) (hF : x.regs frontier = F) (hi0 : i0 < fr.X.length) (hix : x.regs ix = i0)
    (hj0 : J0 < fr.X'.length) (hjx : x.regs jx = J0) (hc1 : x.regs c1 = 1)
    (hc0 : x.regs c0 = 0)
    (hLVe : LV = levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
    (hLV : VecAt w x.mem (x.regs pLV) LV.get F)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs pans) ans F)
    (hpc : PiecesAt w x.mem (x.regs hP) (x.regs hP2) (x.regs hC) (pcP G fr.X fr.rho2 LV fr.X[i0])
      (pcP2 G' fr.X' fr.rho2' LV fr.X'[J0])
      (pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0]) 1 F)
    (hfit : Fits w (F + LV.length *
      levMax w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV)) :
    ∃ y, ExecWithin w levelLoop x y (LV.length *
        (levMax w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV + 2) + 4) ∧
      PiecesAt w y.mem (y.regs hP) (y.regs hP2) (y.regs hC) (pcP G fr.X fr.rho2 LV fr.X[i0])
        (pcP2 G' fr.X' fr.rho2' LV fr.X'[J0])
        (pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0])
        (LV.length + 1) (y.regs frontier) ∧
      y.regs nlv = LV.length ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + LV.length *
        levMax w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [u, v, pa, pF, pF2, frontier, flag, ro, ro2, rc, rc2, lk, pr, hP, hP2, hC, cl, nlv]
        x y := by
  obtain ⟨M, hM⟩ : ∃ M, levMax w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV = M :=
    ⟨_, rfl⟩
  rw [hM] at hfit ⊢
  obtain ⟨PLV, hPLV⟩ : ∃ p, x.regs pLV = p := ⟨_, rfl⟩
  have hLV' := hLV
  rw [hPLV] at hLV'
  have hnl : x.mem PLV = LV.length := hLV'.2.1
  have hLVf : PLV + LV.length < F := hLV'.1
  unfold levelLoop
  wram_exec [hPLV, hnl]
  refine WP.name fun x₀ hx₀ => ?_
  obtain ⟨em₀, x₀nlv, x₀cl, k₀⟩ : x₀.mem = x.mem ∧ x₀.regs nlv = LV.length ∧ x₀.regs cl = 0 ∧
      KeepsA [cl, nlv] x x₀ := by
    subst hx₀
    refine ⟨rfl, by wram_simp, by wram_simp, fun q hq hS => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂⟩ := hS
    wram_simp
  clear hx₀
  have hc₀ : Step5TriplesW.Ctx G G' w fr f (x₀.comap lo) :=
    ctx_of_keepsA hc k₀ (by simp) fun c _ => by rw [em₀]
  let P : ℕ → Data 293 → Prop := fun L y =>
    KeepsA [u, v, pa, pF, pF2, frontier, flag, ro, ro2, rc, rc2, lk, pr, hP, hP2, hC, cl] x₀ y ∧
      PiecesAt w y.mem (y.regs hP) (y.regs hP2) (y.regs hC) (pcP G fr.X fr.rho2 LV fr.X[i0])
        (pcP2 G' fr.X' fr.rho2' LV fr.X'[J0])
        (pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0]) (L + 1)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + L * M ∧ (∀ a < F, y.mem a = x.mem a)
  have hP₀ : P (x₀.regs cl) x₀ := by
    rw [x₀cl]
    refine ⟨KeepsA.refl _ _, ?_, ?_, ?_, fun a _ => by rw [em₀]⟩
    · rw [em₀, k₀ hP (by decide) (by decide), k₀ hP2 (by decide) (by decide),
        k₀ hC (by decide) (by decide), k₀ frontier (by decide) (by decide), hF]
      exact hpc
    · rw [k₀ frontier (by decide) (by decide), hF]
    · rw [k₀ frontier (by decide) (by decide), hF]; omega
  obtain ⟨y₁, hrun, ⟨k₁, hpc₁, hlo₁, hhi₁, hm₁⟩, -⟩ := ExecWithin.loop_count (index := cl)
    (limit := nlv) (N := LV.length) (T := M) (body := levelBody) P
    (fun z hz => by rw [hz.1 nlv (by decide) (by decide), x₀nlv])
    (fun z hz hzL => by
      obtain ⟨kz, hpcz, hloz, hhiz, hmz⟩ := hz
      have hT := levT_le_levMax (w := w) (G := G) (G' := G') (X := fr.X) (X' := fr.X')
        (rho2 := fr.rho2) (rho2' := fr.rho2') (ans := ans) (β := β) (z := fr.X[i0])
        (z' := fr.X'[J0]) hzL
      rw [hM] at hT
      have hL1 : (z.regs cl + 1) * M ≤ LV.length * M := Nat.mul_le_mul_right _ hzL
      have hkz : ∀ q : Fin 293, 187 ≤ q.val →
          q ∉ [u, v, pa, pF, pF2, frontier, flag, ro, ro2, rc, rc2, lk, pr, hP, hP2, hC, cl] →
          q ∉ [cl, nlv] → z.regs q = x.regs q :=
        fun q hq h₁ h₂ => by rw [kz q hq h₁, k₀ q hq h₂]
      obtain ⟨z', hz', hcl', hpc', hlo', hhi', hm', kz'⟩ := levelBody_exec hw z (G := G) (G' := G')
        (fr := fr) (f := f) (F := z.regs frontier) (i0 := i0) (J0 := J0) (L := z.regs cl) (β := β)
        (LV := LV) (ans := ans)
        (ctx_of_keepsA hc₀ kz (by simp) fun c hc => by rw [hmz c (by omega), em₀])
        hsz (by omega) rfl hi0 (by rw [hkz ix (by decide) (by decide) (by decide), hix]) hj0
        (by rw [hkz jx (by decide) (by decide) (by decide), hjx])
        (by rw [hkz c1 (by decide) (by decide) (by decide), hc1])
        (by rw [hkz c0 (by decide) (by decide) (by decide), hc0]) hLVe
        (by rw [hkz pLV (by decide) (by decide) (by decide)]
            exact VecAt.mono (hLV.mono_mem fun a ha => hmz a ha) hloz)
        rfl hzL
        (by rw [hkz pans (by decide) (by decide) (by decide)]
            exact Step5CoW.AnsChainAt.mono hloz (Step5CoW.AnsChainAt.mono_mem hmz hans))
        hpcz (hfit.of_le (by rw [Nat.add_mul, Nat.one_mul] at hL1; omega))
      refine ⟨z', hz'.mono (by omega), ⟨kz.trans (kz'.mono fun q hq => hq), hpc',
        by omega, by rw [Nat.add_mul, Nat.one_mul]; omega,
        fun a ha => by rw [hm' a (by omega), hmz a ha]⟩, hcl'⟩)
    (by rw [x₀cl]; exact Nat.zero_le _) hP₀
  rw [x₀cl, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨by omega, hpc₁, ?_, hlo₁, hhi₁, hm₁, fun q hq hS => ?_⟩
  · rw [k₁ nlv (by decide) (by decide), x₀nlv]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈⟩ := hS
    rw [k₁ q hq (by simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆,
      a₁₇]), k₀ q hq (by simp [a₁₇, a₁₈])]

/-! ### The arrays of the pieces -/

/-- A list of lists of vectors from the cells of an array written by `ChainToArray`. -/
theorem vecListListAt_ofFn {w : ℕ} {m : ℕ → ℕ} {p N f : ℕ} {P : ℕ → List (Vec n)}
    {vv : ℕ → ℕ} (hp : p + N < f) (h0 : m p = N) (hc : ∀ e < N, m (p + 1 + e) = vv e)
    (hv : ∀ e < N, VecListAt w m (vv e) (P e).get f) :
    DichotomyW.VecListListAt w m p (List.ofFn fun i : Fin N => P i) f := by
  refine ⟨by simpa using hp, by simpa using h0, fun i hi => ?_⟩
  have hi' : i < N := by simpa using hi
  rw [hc i hi']
  exact GlueW.vecListAt_congr (L₁ := P i) (by simp) (hv i hi')

/-- A list of optional cosets from the cells of an array written by `ChainToArray`. -/
theorem optCosetListAt_ofFn {w : ℕ} {m : ℕ → ℕ} {p N f : ℕ} {C : ℕ → Option (CosetF n n')}
    {vv : ℕ → ℕ} (hp : p + N < f) (h0 : m p = N) (hc : ∀ e < N, m (p + 1 + e) = vv e)
    (hv : ∀ e < N, OptCosetAt w m (vv e) (C e) f) :
    GlueW.OptCosetListAt w m p (List.ofFn fun i : Fin N => C i) f := by
  refine ⟨by simp; omega, by simpa using h0, fun i hi => ?_⟩
  have hi' : i < N := by simpa using hi
  rw [hc i hi']
  simpa using hv i hi'

/-- A header cell at the frontier, address in `ra`. -/
def header (ra : Fin 293) : Code .standard 293 := ram[
  ra ← frontier; *ra ← nP; frontier ← ra + c1 ]

set_option maxHeartbeats 1600000 in
/-- **A header cell on the word RAM.** -/
theorem header_exec {w : ℕ} (ra : Fin 293) (h₁ : ra ≠ frontier) (h₂ : ra ≠ nP) (h₃ : ra ≠ c1)
    (x : Data 293) {F N : ℕ} (hF : x.regs frontier = F) (hN : x.regs nP = N)
    (hc1 : x.regs c1 = 1) (hfit : Fits w (F + 1)) :
    ∃ y, ExecWithin w (header ra) x y 3 ∧ y.regs ra = F ∧ y.regs frontier = F + 1 ∧
      y.mem F = N ∧ (∀ a < F, y.mem a = x.mem a) ∧ KeepsA [ra, frontier] x y := by
  have hF0 : Fits w F := hfit.of_le (by omega)
  unfold header
  wram_exec [hF, hN, hc1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, fun a ha => by wram_simp, fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂⟩ := hS
  wram_simp

/-- **An array with a header**: the header cell `nP` at the frontier (address in `ra`), then the
chain at `rh` as an array (`cta`). -/
def arr (ra rh : Fin 293) : Code .standard 293 := ram[ ⟪header ra⟫; ⟪cta rh nP⟫ ]

set_option maxHeartbeats 3200000 in
/-- **An array with a header on the word RAM** (`arr`). -/
theorem arr_exec {w : ℕ} (ra rh : Fin 293) (h₁ : ra ≠ frontier) (h₂ : ra ≠ nP) (h₃ : ra ≠ c1)
    (h₄ : rh ≠ ra) (h₅ : 187 ≤ rh.val) (h₆ : rh ≠ frontier) (h₇ : 187 ≤ ra.val) (x : Data 293) {vv : ℕ → ℕ} {h N F : ℕ}
    (hF : x.regs frontier = F) (hN : x.regs nP = N) (hc1 : x.regs c1 = 1) (hh : x.regs rh = h)
    (hch : DichotomyW.ChainAt x.mem N h vv F) (hfit : Fits w (F + N + 2)) :
    ∃ y, ExecWithin w (arr ra rh) x y (DichotomyW.ChainToArray.time N + 7) ∧ y.regs ra = F ∧
      y.mem F = N ∧ (∀ e < N, y.mem (F + 1 + e) = vv e) ∧ y.regs frontier = F + 1 + N ∧
      (∀ a < F, y.mem a = x.mem a) ∧ KeepsA [ra, frontier] x y := by
  unfold arr
  wram_exec []
  wram_call (header_exec ra h₁ h₂ h₃ x hF hN hc1 (hfit.of_le (by omega)))
    with y₁ ⟨hra₁, hF₁, m₁, hm₁, k₁⟩
  have hrh : rh ∉ [ra, frontier] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h₄, h₆⟩
  have y₁h : y₁.regs rh = h := by rw [k₁ rh h₅ hrh, hh]
  have hnP : nP ∉ [ra, frontier] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm h₂, by decide⟩
  have y₁N : y₁.regs nP = N := by rw [k₁ nP (by decide) hnP, hN]
  wram_call (cta_exec (w := w) rh nP h₅ (by decide) y₁ (vv := vv) (h := h) (N := N) (f := F + 1)
    y₁h y₁N hF₁ ((hch.mono_mem hm₁).mono (by omega)) (hfit.of_le (by omega)))
    with y₂ ⟨hF₂, hcells₂, hm₂, k₂⟩
  refine ⟨by omega, by rw [k₂ ra h₇ (by simp [h₁]), hra₁],
    by rw [hm₂ F (by omega), m₁], hcells₂, hF₂,
    fun a ha => by rw [hm₂ a (by omega), hm₁ a ha], fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  rw [k₂ q hq (by simp [hS.2]), k₁ q hq (by simp [hS.1, hS.2])]

/-- **The arrays of the pieces**: their number `nP = nlv + 1`, then the three chains as arrays
with headers (`arr`), addresses in `aP`, `aP2`, `aC`. -/
def arrays : Code .standard 293 := ram[
  nP ← nlv + c1; ⟪arr aP hP⟫; ⟪arr aP2 hP2⟫; ⟪arr aC hC⟫ ]

set_option maxHeartbeats 8000000 in
/-- **The arrays of the pieces on the word RAM** (`arrays`): the source points and the target
points of the pieces (`VecListListAt`) and their optional cosets (`OptCosetListAt`), the inputs of
`GlueFoldW`. -/
theorem arrays_exec {w : ℕ} (x : Data 293) {F N : ℕ} {P : ℕ → List (Vec n)}
    {P' : ℕ → List (Vec n')} {C : ℕ → Option (CosetF n n')}
    (hF : x.regs frontier = F) (hN : x.regs nlv + 1 = N) (hc1 : x.regs c1 = 1)
    (hpc : PiecesAt w x.mem (x.regs hP) (x.regs hP2) (x.regs hC) P P' C N F)
    (hfit : Fits w (F + 3 * (N + 2))) :
    ∃ y, ExecWithin w arrays x y (3 * (DichotomyW.ChainToArray.time N + 7) + 1) ∧
      DichotomyW.VecListListAt w y.mem (y.regs aP) (List.ofFn fun i : Fin N => P i)
        (y.regs frontier) ∧
      DichotomyW.VecListListAt w y.mem (y.regs aP2) (List.ofFn fun i : Fin N => P' i)
        (y.regs frontier) ∧
      GlueW.OptCosetListAt w y.mem (y.regs aC) (List.ofFn fun i : Fin N => C i)
        (y.regs frontier) ∧
      y.regs frontier = F + 3 * (N + 1) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [nP, aP, aP2, aC, frontier] x y := by
  obtain ⟨vP, vP2, vC, ch₁, ch₂, ch₃, hv⟩ := hpc
  have fN : Fits w N := hfit.of_le (by omega)
  have hN' : x.regs nlv + 1 = N := hN
  unfold arrays
  wram_exec [hc1, hN']
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁nP, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs nP = N ∧ KeepsA [nP] x x₁ := by
    subst hx₁
    refine ⟨rfl, by wram_simp, fun q hq hS => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    wram_simp
  clear hx₁
  have r₁ : ∀ q : Fin 293, 187 ≤ q.val → q ≠ nP → x₁.regs q = x.regs q :=
    fun q hq h => k₁ q hq (by simp [h])
  wram_call (arr_exec (w := w) aP hP (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) x₁
    (vv := vP) (h := x.regs hP) (N := N) (F := F)
    (by rw [r₁ frontier (by decide) (by decide), hF]) x₁nP
    (by rw [r₁ c1 (by decide) (by decide), hc1]) (r₁ hP (by decide) (by decide))
    (by rw [em₁]; exact ch₁) (hfit.of_le (by omega)))
    with y₁ ⟨ha₁, m₁, cells₁, hF₁, hm₁, k₂⟩
  have r₂ : ∀ q : Fin 293, 187 ≤ q.val → q ≠ nP → q ≠ aP → q ≠ frontier →
      y₁.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by rw [k₂ q hq (by simp [h₂, h₃]), r₁ q hq h₁]
  have mm₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  wram_exec []
  wram_call (arr_exec (w := w) aP2 hP2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) y₁ (vv := vP2) (h := x.regs hP2) (N := N) (F := F + 1 + N) hF₁
    (by rw [k₂ nP (by decide) (by decide), x₁nP])
    (by rw [r₂ c1 (by decide) (by decide) (by decide) (by decide), hc1])
    (r₂ hP2 (by decide) (by decide) (by decide) (by decide))
    ((ch₂.mono_mem mm₁).mono (by omega)) (hfit.of_le (by omega)))
    with y₂ ⟨ha₂, m₂, cells₂, hF₂, hm₂, k₃⟩
  have r₃ : ∀ q : Fin 293, 187 ≤ q.val → q ≠ nP → q ≠ aP → q ≠ aP2 → q ≠ frontier →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [k₃ q hq (by simp [h₃, h₄]), r₂ q hq h₁ h₂ h₄]
  have mm₂ : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), mm₁ a ha]
  wram_call (arr_exec (w := w) aC hC (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) y₂ (vv := vC) (h := x.regs hC) (N := N) (F := F + 1 + N + 1 + N) hF₂
    (by rw [k₃ nP (by decide) (by decide), k₂ nP (by decide) (by decide), x₁nP])
    (by rw [r₃ c1 (by decide) (by decide) (by decide) (by decide) (by decide), hc1])
    (r₃ hC (by decide) (by decide) (by decide) (by decide) (by decide))
    ((ch₃.mono_mem mm₂).mono (by omega)) (hfit.of_le (by omega)))
    with y₃ ⟨ha₃, m₃, cells₃, hF₃, hm₃, k₄⟩
  have mm₃ : ∀ a < F, y₃.mem a = x.mem a := fun a ha => by rw [hm₃ a (by omega), mm₂ a ha]
  have e₃ : y₃.regs frontier = F + 3 * (N + 1) := by rw [hF₃]; omega
  have hy₃aP : y₃.regs aP = F := by
    rw [k₄ aP (by decide) (by decide), k₃ aP (by decide) (by decide), ha₁]
  have hy₃aP2 : y₃.regs aP2 = F + 1 + N := by rw [k₄ aP2 (by decide) (by decide), ha₂]
  refine ⟨by omega, ?_, ?_, ?_, e₃, mm₃, fun q hq hS => ?_⟩
  · rw [hy₃aP, e₃]
    refine vecListListAt_ofFn (by omega) (by rw [hm₃ F (by omega), hm₂ F (by omega), m₁])
      (fun e he => by rw [hm₃ _ (by omega), hm₂ _ (by omega), cells₁ e he]) fun e he => ?_
    exact Proj.vecListAt_mono (((hv e he).1.mono_mem mm₃)) (by omega)
  · rw [hy₃aP2, e₃]
    refine vecListListAt_ofFn (by omega) (by rw [hm₃ _ (by omega), m₂])
      (fun e he => by rw [hm₃ _ (by omega), cells₂ e he]) fun e he => ?_
    exact Proj.vecListAt_mono (((hv e he).2.1.mono_mem mm₃)) (by omega)
  · rw [ha₃, e₃]
    refine optCosetListAt_ofFn (by omega) m₃ (fun e he => cells₃ e he) fun e he => ?_
    exact ((hv e he).2.2.mono_mem mm₃).mono (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hS
    rw [k₄ q hq (by simp [a₄, a₅]), r₃ q hq a₁ a₂ a₃ a₅]

/-! ### All pieces of a pair -/

/-- The instruction bound of the pieces of `M_{z,z'}` for the level values `LV` (`pieces`). -/
def piecesT (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ) (ans : Step5CoAnswers n n')
    (β : ℕ) (z : Vec n) (z' : Vec n') (LV : List ℚ) : ℕ :=
  PairCosetW.time w β β G G' z z' + 60 +
    (LV.length * (levMax w G G' X X' rho2 rho2' ans β z z' LV + 2) + 4) +
    (3 * (DichotomyW.ChainToArray.time (LV.length + 1) + 7) + 1)

/-- The cells of the pieces of `M_{z,z'}` (`pieces`). -/
def piecesA (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ) (ans : Step5CoAnswers n n')
    (β : ℕ) (z : Vec n) (z' : Vec n') (LV : List ℚ) : ℕ :=
  PairCosetW.time w β β G G' z z' + 12 + LV.length * levMax w G G' X X' rho2 rho2' ans β z z' LV +
    3 * (LV.length + 3)

/-- **The pieces of `M_{z,z'}`**: the first piece (`piece0`), the pieces of the level values
(`levelLoop`), and the three arrays (`arrays`). -/
def pieces : Code .standard 293 := ram[ ⟪piece0⟫; ⟪levelLoop⟫; ⟪arrays⟫ ]

set_option maxHeartbeats 8000000 in
/-- **The pieces of `M_{z,z'}` on the word RAM** (`pieces`): the arrays of the source points, of
the target points and of the optional cosets of the pieces `pcP`, `pcP2`, `pcC`, the inputs of
the gluing (Lemma 5). -/
theorem pieces_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {f F i0 J0 β : ℕ}
    {LV : List ℚ} {ans : Step5CoAnswers n n'}
    (hc : Step5TriplesW.Ctx G G' w fr f (x.comap lo))
    (hsz : Step5TriplesW.Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hfF : f ≤ F) (hF : x.regs frontier = F) (hi0 : i0 < fr.X.length) (hix : x.regs ix = i0)
    (hj0 : J0 < fr.X'.length) (hjx : x.regs jx = J0) (hc1 : x.regs c1 = 1)
    (hc0 : x.regs c0 = 0) (hc2 : x.regs c2 = 2) (hnn : x.regs nn = n) (hnn2 : x.regs nn2 = n')
    (hLVe : LV = levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
    (hLV : VecAt w x.mem (x.regs pLV) LV.get F)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs pans) ans F)
    (hfit : Fits w (F + piecesA w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV)) :
    ∃ y, ExecWithin w pieces x y
        (piecesT w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV) ∧
      DichotomyW.VecListListAt w y.mem (y.regs aP)
        (List.ofFn fun i : Fin (LV.length + 1) => pcP G fr.X fr.rho2 LV fr.X[i0] i)
        (y.regs frontier) ∧
      DichotomyW.VecListListAt w y.mem (y.regs aP2)
        (List.ofFn fun i : Fin (LV.length + 1) => pcP2 G' fr.X' fr.rho2' LV fr.X'[J0] i)
        (y.regs frontier) ∧
      GlueW.OptCosetListAt w y.mem (y.regs aC)
        (List.ofFn fun i : Fin (LV.length + 1) =>
          pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' LV fr.X[i0] fr.X'[J0] i)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + piecesA w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [u, v, pz, pz2, sP, sP2, pr, frontier, hP, hP2, hC, pa, pF, pF2, flag, ro, ro2, rc,
        rc2, lk, cl, nlv, nP, aP, aP2, aC] x y := by
  obtain ⟨M, hM⟩ : ∃ M, levMax w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV = M :=
    ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T, PairCosetW.time w β β G G' fr.X[i0] fr.X'[J0] = T := ⟨_, rfl⟩
  have hA : piecesA w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV =
      T0 + 12 + LV.length * M + 3 * (LV.length + 3) := by rw [← hM, ← hT0]; rfl
  have hTT : piecesT w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] LV =
      T0 + 60 + (LV.length * (M + 2) + 4) +
        (3 * (DichotomyW.ChainToArray.time (LV.length + 1) + 7) + 1) := by rw [← hM, ← hT0]; rfl
  rw [hA] at hfit ⊢
  rw [hTT]
  unfold pieces
  wram_exec []
  wram_call (piece0_exec hw x (S := step5CoSolver ans) (LV := LV) hc hsz hfF hF hi0 hix hj0 hjx
    hc1 hc2 hnn hnn2 (hfit.of_le (by rw [hT0]; omega)))
    with y₁ ⟨hpc₁, hlo₁, hhi₁, hm₁, k₁⟩
  rw [hT0] at hhi₁
  have r₁ : ∀ q : Fin 293, 187 ≤ q.val → q.val ≤ 206 → y₁.regs q = x.regs q := fun q h₁ h₂ =>
    k₁ q h₁ (not_mem_of_lt (b := 207) (by simp) (by omega))
  have hc₁ : Step5TriplesW.Ctx G G' w fr f (y₁.comap lo) :=
    hc.of_eq (fun q h₁ h₂ => r₁ (lo q) h₁ h₂) fun c hc => hm₁ c (by omega)
  wram_exec []
  wram_call (levelLoop_exec hw y₁ (fr := fr) (f := f) (F := y₁.regs frontier) (i0 := i0)
    (J0 := J0) (β := β) (LV := LV) (ans := ans) hc₁ hsz (by omega) rfl hi0
    (by rw [k₁ ix (by decide) (by decide), hix]) hj0
    (by rw [k₁ jx (by decide) (by decide), hjx]) (by rw [k₁ c1 (by decide) (by decide), hc1])
    (by rw [k₁ c0 (by decide) (by decide), hc0]) hLVe
    (by rw [k₁ pLV (by decide) (by decide)]; exact VecAt.mono (hLV.mono_mem hm₁) hlo₁)
    (by rw [k₁ pans (by decide) (by decide)]
        exact Step5CoW.AnsChainAt.mono hlo₁ (Step5CoW.AnsChainAt.mono_mem hm₁ hans))
    hpc₁ (by rw [hM]; exact hfit.of_le (by omega)))
    with y₂ ⟨hpc₂, hnlv₂, hlo₂, hhi₂, hm₂, k₂⟩
  rw [hM] at hhi₂
  wram_call (arrays_exec (w := w) y₂ (F := y₂.regs frontier) (N := LV.length + 1) rfl
    (by rw [hnlv₂]) (by rw [k₂ c1 (by decide) (by decide), k₁ c1 (by decide) (by decide), hc1])
    hpc₂ (hfit.of_le (by omega)))
    with y₃ ⟨hA₃, hA2₃, hAC₃, hF₃, hm₃, k₃⟩
  refine ⟨by rw [hM]; omega, hA₃, hA2₃, hAC₃, by omega, by omega,
    fun a ha => by rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha], fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, a₁₉, a₂₀,
    a₂₁, a₂₂, a₂₃, a₂₄, a₂₅, a₂₆⟩ := hS
  rw [k₃ q hq (by simp [a₈, a₂₃, a₂₄, a₂₅, a₂₆]),
    k₂ q hq (by simp [a₁, a₂, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅, a₁₆, a₁₇, a₁₈, a₁₉, a₂₀,
      a₂₁, a₂₂]),
    k₁ q hq (by simp [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁])]

/-! ### The front of a pair and the table -/

/-- **The front of the pair** `(zᵢ, Z'[cj])`: `kk = |Z'| - 1 - cj`, then the level values of both
pivots and the level test (`Step5TriplesW.pairFront` in the low bank). -/
def front : Code .standard 293 := ram[
  kk ← nk - c1; kk ← kk - cj;
  ⟪Step5TriplesW.pairFront.rename lo⟫ ]

set_option maxHeartbeats 8000000 in
/-- **The front of a pair on the word RAM** (`front`): `jx` holds the index `J0` of `Z'[j]` in
`X'`, `pLV` the level values of `z = X[ix]` (`VecAt`), and `ok` the level test of `(z, X'[J0])`. -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 293) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {f F i0 j J0 β : ℕ}
    (hc : Step5TriplesW.Ctx G G' w fr f (x.comap lo))
    (hsz : Step5TriplesW.Sizes G G' fr.X fr.X' fr.rho2 fr.rho2' β)
    (hfF : f ≤ F) (hF : x.regs frontier = F) (hi0 : i0 < fr.X.length) (hix : x.regs ix = i0)
    (hj : j < (Step5TriplesW.tgtF G' fr).length) (hcj : x.regs cj = j) (hc1 : x.regs c1 = 1)
    (hJe : x.mem (x.regs pzi2 + 1 + j) = J0) (hJ0 : J0 < fr.X'.length)
    (hfit : Fits w (F + Step5TriplesW.frontAlloc n n' fr.X.length fr.X'.length β)) :
    ∃ y, ExecWithin w front x y (Step5TriplesW.frontTime n n' fr.X.length fr.X'.length β + 2) ∧
      y.regs jx = J0 ∧ y.regs pLV = F ∧
      VecAt w y.mem F (levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0]).get
        (y.regs frontier) ∧
      y.regs ok = (if levelTestF G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
        (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[J0] then 1 else 0) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + Step5TriplesW.frontAlloc n n' fr.X.length fr.X'.length β ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [kk, t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2] x y := by
  have hnk : x.regs nk = (Step5TriplesW.tgtF G' fr).length := hc.hnk
  have fK : Fits w (Step5TriplesW.tgtF G' fr).length := by
    have := hc.hzi2.1
    exact hfit.of_le (by omega)
  have fK1 : Fits w ((Step5TriplesW.tgtF G' fr).length - 1) := fK.of_le (by omega)
  unfold front
  wram_exec [hnk, hc1, hcj]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁kk, k₁⟩ : x₁.mem = x.mem ∧
      x₁.regs kk = (Step5TriplesW.tgtF G' fr).length - 1 - j ∧ KeepsA [kk] x x₁ := by
    subst hx₁
    refine ⟨rfl, by wram_simp, fun q hq hS => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    wram_simp
  clear hx₁
  have hc₁ : Step5TriplesW.Ctx G G' w fr f (x₁.comap lo) :=
    ctx_of_keepsA hc k₁ (by simp) fun c _ => by rw [em₁]
  wram_call (Step5TriplesW.pairFront_exec hw (x₁.comap lo) (G := G) (G' := G') (fr := fr)
    (F0 := f) (F := F) (i0 := i0) (Kk := (Step5TriplesW.tgtF G' fr).length - 1 - j) (k := j)
    (J0 := J0) (β := β)
    (LV := levelValuesF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.X[i0])
    (LV' := levelValuesF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') fr.X'[J0])
    hc₁ hsz hfF (by show x₁.regs frontier = F; rw [k₁ frontier (by decide) (by decide), hF]) hi0
    (by show x₁.regs ix = i0; rw [k₁ ix (by decide) (by decide), hix]) x₁kk (by omega)
    (by omega)
    (by show x₁.mem (x₁.regs pzi2 + 1 + j) = J0
        rw [em₁, k₁ pzi2 (by decide) (by decide), hJe]) hJ0 rfl rfl hfit)
    renamed lo_injective with y₁ ⟨⟨hjx₁, hLV₁, hV₁, hok₁, hlo₁, hhi₁, hm₁, hk₁⟩, hout₁⟩
  refine ⟨by omega, hjx₁, hLV₁, hV₁, ?_, hlo₁, hhi₁, fun a ha => by rw [hm₁ a ha, em₁], ?_⟩
  · rw [Step5TriplesW.levelTestF_eq]; exact hok₁
  · have k₂ : KeepsA [t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2] x₁ y₁ :=
      keepsA_of_lo (S := [Step5TriplesW.t, Step5TriplesW.s, Step5TriplesW.jx, Step5TriplesW.pLV,
        Step5TriplesW.pLV2, Step5TriplesW.frontier, Step5TriplesW.ok, Step5TriplesW.pl,
        Step5TriplesW.nl, Step5TriplesW.jj, Step5TriplesW.pa, Step5TriplesW.pF, Step5TriplesW.pF2])
        (by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl <;> decide) hk₁ hout₁
    intro q hq hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄⟩ := hS
    rw [k₂ q hq (by simp [a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄]),
      k₁ q hq (by simp [a₁])]

/-- **A node of the table**: the optional coset at `pr` in front of the chain `hT`; the counters
`nT` and `cj` advance. -/
def tpush : Code .standard 293 := ram[
  u ← frontier; *u ← pr; v ← u + c1; *v ← hT; hT ← u; frontier ← v + c1; nT ← nT + c1;
  cj ← cj + c1 ]

set_option maxHeartbeats 3200000 in
/-- **A node of the table on the word RAM** (`tpush`). -/
theorem tpush_exec {w : ℕ} (x : Data 293) {F N j : ℕ} (hF : x.regs frontier = F)
    (hc1 : x.regs c1 = 1) (hN : x.regs nT = N) (hj : x.regs cj = j) (hfit : Fits w (F + 2))
    (hNf : Fits w (N + 1)) (hjf : Fits w (j + 1)) :
    ∃ y, ExecWithin w tpush x y 8 ∧ y.regs frontier = F + 2 ∧ y.regs hT = F ∧
      y.regs nT = N + 1 ∧ y.regs cj = j + 1 ∧ y.mem F = x.regs pr ∧ y.mem (F + 1) = x.regs hT ∧
      (∀ a < F, y.mem a = x.mem a) ∧ KeepsA [u, v, hT, frontier, nT, cj] x y := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  unfold tpush
  wram_exec [hF, hc1, hN, hj]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun a ha => by wram_simp, fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := hS
  wram_simp

/-- **The start of a row**: the index `ix` of the pivot `zs[ci]` in `X`, and `cj = 0`. -/
def rowStart : Code .standard 293 := ram[
  u ← pzi + c1; u ← u + ci; ix ← *u; cj ← #0 ]

set_option maxHeartbeats 1600000 in
/-- **The start of a row on the word RAM** (`rowStart`). -/
theorem rowStart_exec {w : ℕ} (x : Data 293) {PZI i : ℕ} (hpzi : x.regs pzi = PZI)
    (hc1 : x.regs c1 = 1) (hci : x.regs ci = i) (hfit : Fits w (PZI + 1 + i)) :
    ∃ y, ExecWithin w rowStart x y 4 ∧ y.regs ix = x.mem (PZI + 1 + i) ∧ y.regs cj = 0 ∧
      y.mem = x.mem ∧ KeepsA [u, ix, cj] x y := by
  have f1 : Fits w (PZI + 1) := hfit.of_le (by omega)
  have f0 : Fits w 0 := hfit.of_le (by omega)
  unfold rowStart
  wram_exec [hpzi, hc1, hci]
  refine ⟨by wram_simp, by wram_simp, rfl, fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
  obtain ⟨a₁, a₂, a₃⟩ := hS
  wram_simp

/-- **The end of a row**: the next pivot. -/
def rowEnd : Code .standard 293 := ram[ ci ← ci + c1 ]

set_option maxHeartbeats 1600000 in
/-- **The end of a row on the word RAM** (`rowEnd`). -/
theorem rowEnd_exec {w : ℕ} (x : Data 293) {i : ℕ} (hc1 : x.regs c1 = 1) (hci : x.regs ci = i)
    (hfit : Fits w (i + 1)) :
    ∃ y, ExecWithin w rowEnd x y 1 ∧ y.regs ci = i + 1 ∧ y.mem = x.mem ∧ KeepsA [ci] x y := by
  unfold rowEnd
  wram_exec [hc1, hci]
  refine ⟨by wram_simp, rfl, fun q hq hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  wram_simp

/-! ### The register file of the table: the inner file and the bank of the gluing -/

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- The registers above the level comparisons: the `64` registers of the table and the bank of
`GlueFoldW`. -/
abbrev zoneM (K : GlueW.GlueCodes PF MO O) : ℕ := 64 + (GlueW.Glue2W.zone K + 70)

/-- The inner register file (`293` registers) in the low bank. -/
def loB (K : GlueW.GlueCodes PF MO O) : Fin 293 → Fin (229 + zoneM K) :=
  Fin.castLE (by unfold zoneM; omega)

theorem loB_injective (K : GlueW.GlueCodes PF MO O) : (loB K).Injective := Fin.castLE_injective _

/-- The bank of `GlueFoldW` (registers `293, …`). -/
def bG (K : GlueW.GlueCodes PF MO O) : Fin (GlueW.Glue2W.zone K + 70) → Fin (229 + zoneM K) :=
  fun q => ⟨293 + q.val, by have := q.isLt; unfold zoneM; omega⟩

theorem bG_injective (K : GlueW.GlueCodes PF MO O) : (bG K).Injective := fun a b e => by
  have := congrArg Fin.val e
  simp only [bG] at this
  exact Fin.ext (by omega)

theorem loB_ne_bG (K : GlueW.GlueCodes PF MO O) (q : Fin 293) (r : Fin (GlueW.Glue2W.zone K + 70)) :
    loB K q ≠ bG K r := fun e => by
  have := congrArg Fin.val e
  simp only [loB, bG, Fin.val_castLE] at this
  omega

theorem bG_ne_loB (K : GlueW.GlueCodes PF MO O) (r : Fin (GlueW.Glue2W.zone K + 70)) (q : Fin 293) :
    bG K r ≠ loB K q := fun e => loB_ne_bG K q r e.symm

/-- **The gluing of the pieces** (`GlueFoldW`, Lemma 5) on the arrays at `aP`, `aP2`, `aC` of the
inner file; result in `pr`. -/
def glue1 (K : GlueW.GlueCodes PF MO O) : Code .standard (229 + zoneM K) :=
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pg) (loB K pG))) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pg') (loB K pG2))) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pP) (loB K aP))) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pP') (loB K aP2))) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pC) (loB K aC))) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.beta) (loB K beta))) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.half) (loB K half))) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.frontier) (loB K frontier))) <|
  .seq ((GlueW.GlueFoldW.program K).rename (bG K)) <|
  .seq (.op (.copy (loB K pr) (bG K GlueW.GlueFoldW.res))) <|
  .op (.copy (loB K frontier) (bG K GlueW.GlueFoldW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The gluing of the pieces on the word RAM** (`glue1`), in the view of the inner file. -/
theorem glue1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (229 + zoneM K)) {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {N : ℕ} {P : Fin N → List (Vec n)} {P' : Fin N → List (Vec n')}
    {C : Fin N → Option (CosetF n n')} {f : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : x.regs (loB K beta) = radix w) (hhalf : x.regs (loB K half) = w / 2)
    (hf : x.regs (loB K frontier) = f) (hG : MatAt w x.mem (x.regs (loB K pG)) G f)
    (hG' : MatAt w x.mem (x.regs (loB K pG2)) G' f)
    (hPs : DichotomyW.VecListListAt w x.mem (x.regs (loB K aP)) (List.ofFn P) f)
    (hPs' : DichotomyW.VecListListAt w x.mem (x.regs (loB K aP2)) (List.ofFn P') f)
    (hCs : GlueW.OptCosetListAt w x.mem (x.regs (loB K aC)) (List.ofFn C) f)
    (hfit : Fits w (f + GlueW.GlueFoldW.alloc K w G G' P P' C)) :
    ∃ y, ExecWithin w (glue1 K) x y (GlueW.GlueFoldW.time K w G G' P P' C + 10) ∧
      OptCosetAt w y.mem (y.regs (loB K pr))
        (glueF PF MO (LatticeCoW.hermiteOf O) G G' N P P' C) (y.regs (loB K frontier)) ∧
      f ≤ y.regs (loB K frontier) ∧
      y.regs (loB K frontier) ≤ f + GlueW.GlueFoldW.alloc K w G G' P P' C ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 293, q ≠ pr → q ≠ frontier → y.regs (loB K q) = x.regs (loB K q) := by
  have hinj := bG_injective K
  have hlb := loB_ne_bG K
  have hbl := bG_ne_loB K
  unfold glue1
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, k₁⟩ : x₁.mem = x.mem ∧
      x₁.regs (bG K GlueW.GlueFoldW.pg) = x.regs (loB K pG) ∧
      x₁.regs (bG K GlueW.GlueFoldW.pg') = x.regs (loB K pG2) ∧
      x₁.regs (bG K GlueW.GlueFoldW.pP) = x.regs (loB K aP) ∧
      x₁.regs (bG K GlueW.GlueFoldW.pP') = x.regs (loB K aP2) ∧
      x₁.regs (bG K GlueW.GlueFoldW.pC) = x.regs (loB K aC) ∧
      x₁.regs (bG K GlueW.GlueFoldW.beta) = radix w ∧
      x₁.regs (bG K GlueW.GlueFoldW.half) = w / 2 ∧
      x₁.regs (bG K GlueW.GlueFoldW.frontier) = f ∧
      ∀ q : Fin 293, x₁.regs (loB K q) = x.regs (loB K q) := by
    subst hx₁
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hf], fun q => by wram_simp⟩
  clear hx₁
  wram_call (GlueW.GlueFoldW.exec K hw (x₁.comap (bG K)) (G := G) (G' := G') (P := P) (P' := P')
    (C := C) (f := f) hGp hGp' e₆ e₇ e₈
    (by show MatAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pg)) G f; rw [em₁, e₁]; exact hG)
    (by show MatAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pg')) G' f; rw [em₁, e₂]; exact hG')
    (by show DichotomyW.VecListListAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pP)) _ f
        rw [em₁, e₃]; exact hPs)
    (by show DichotomyW.VecListListAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pP')) _ f
        rw [em₁, e₄]; exact hPs')
    (by show GlueW.OptCosetListAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pC)) _ f
        rw [em₁, e₅]; exact hCs) hfit)
    renamed (bG_injective K) with y₁ ⟨⟨hres₁, hlo₁, hhi₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ v, y₁.regs (bG K GlueW.GlueFoldW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (bG K GlueW.GlueFoldW.frontier) = v := ⟨_, rfl⟩
  have hres₁' : OptCosetAt w y₁.mem R (glueF PF MO (LatticeCoW.hermiteOf O) G G' N P P' C) F₁ := by
    rw [← hR, ← hF₁]; exact hres₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + GlueW.GlueFoldW.alloc K w G G' P P' C := by rw [← hF₁]; exact hhi₁
  have o₁ : ∀ q : Fin 293, y₁.regs (loB K q) = x.regs (loB K q) := fun q => by
    rw [hout₁ (loB K q) fun r => bG_ne_loB K r q, k₁ q]
  wram_exec [hR, hF₁]
  refine ⟨by wram_simp; exact hres₁', by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q h₁ h₂ => ?_⟩
  have n₁ : loB K q ≠ loB K pr := fun e => h₁ (loB_injective K e)
  have n₂ : loB K q ≠ loB K frontier := fun e => h₂ (loB_injective K e)
  wram_simp
  exact o₁ q

/-! ### One pair of the table -/

/-- The level values of a pivot at the threshold (`levelValuesF`). -/
abbrev lvF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) (z : Vec n) : List ℚ :=
  levelValuesF G X rho2 (thresholdF G X rho2) z

/-- The instruction bound of the gluing of the pieces of `M_{z,z'}` (`GlueFoldW`), at the actual
pieces. -/
def glueT (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ)
    (ans : Step5CoAnswers n n') (z : Vec n) (z' : Vec n') : ℕ :=
  GlueW.GlueFoldW.time K w G G'
    (fun i : Fin ((lvF G X rho2 z).length + 1) => pcP G X rho2 (lvF G X rho2 z) z i)
    (fun i : Fin ((lvF G X rho2 z).length + 1) => pcP2 G' X' rho2' (lvF G X rho2 z) z' i)
    (fun i : Fin ((lvF G X rho2 z).length + 1) =>
      pcC (step5CoSolver ans) G G' X X' rho2 rho2' (lvF G X rho2 z) z z' i)

/-- The cells of the gluing of the pieces of `M_{z,z'}` (`GlueFoldW`), at the actual pieces. -/
def glueA (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ)
    (ans : Step5CoAnswers n n') (z : Vec n) (z' : Vec n') : ℕ :=
  GlueW.GlueFoldW.alloc K w G G'
    (fun i : Fin ((lvF G X rho2 z).length + 1) => pcP G X rho2 (lvF G X rho2 z) z i)
    (fun i : Fin ((lvF G X rho2 z).length + 1) => pcP2 G' X' rho2' (lvF G X rho2 z) z' i)
    (fun i : Fin ((lvF G X rho2 z).length + 1) =>
      pcC (step5CoSolver ans) G G' X X' rho2 rho2' (lvF G X rho2 z) z z' i)

/-- The instruction bound of the coset `M_{z,z'}` after the level test (`pairMid`). -/
def midT (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ)
    (ans : Step5CoAnswers n n') (β : ℕ) (z : Vec n) (z' : Vec n') : ℕ :=
  piecesT w G G' X X' rho2 rho2' ans β z z' (lvF G X rho2 z) +
    glueT K w G G' X X' rho2 rho2' ans z z' + 20

/-- The cells of the coset `M_{z,z'}` after the level test (`pairMid`). -/
def midA (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ)
    (ans : Step5CoAnswers n n') (β : ℕ) (z : Vec n) (z' : Vec n') : ℕ :=
  piecesA w G G' X X' rho2 rho2' ans β z z' (lvF G X rho2 z) +
    glueA K w G G' X X' rho2 rho2' ans z z' + 2

/-- **The coset `M_{z,z'}` after the level test**: if the test passes, the pieces (`pieces`) and
their gluing (`glue1`, Lemma 5); otherwise the empty coset (`noneRec`). Result in `pr`. -/
def pairMid (K : GlueW.GlueCodes PF MO O) : Code .standard (229 + zoneM K) :=
  .branch (.eq (loB K ok) (loB K c1)) (.seq (pieces.rename (loB K)) (glue1 K))
    (noneRec.rename (loB K))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The coset `M_{z,z'}` on the word RAM** (`pairMid`): `starCosetF` with the finite solver
`step5CoSolver ans` of the stored answers, in the view of the inner file. -/
theorem pairMid_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (229 + zoneM K)) {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} {f F i0 J0 : ℕ}
    (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hc : Step5TriplesW.Ctx G G' w fr f ((x.comap (loB K)).comap lo))
    (hfF : f ≤ F) (hF : x.regs (loB K frontier) = F) (hi0 : i0 < fr.X.length)
    (hix : x.regs (loB K ix) = i0) (hj0 : J0 < fr.X'.length) (hjx : x.regs (loB K jx) = J0)
    (hc1 : x.regs (loB K c1) = 1) (hc0 : x.regs (loB K c0) = 0) (hc2 : x.regs (loB K c2) = 2)
    (hnn : x.regs (loB K nn) = n) (hnn2 : x.regs (loB K nn2) = n')
    (hLV : VecAt w x.mem (x.regs (loB K pLV)) (lvF G fr.X fr.rho2 fr.X[i0]).get F)
    (hok : x.regs (loB K ok) = if levelTestF G G' fr.X fr.X' fr.rho2 fr.rho2'
      (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[J0] then 1 else 0)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs (loB K pans)) ans F)
    (hfit : Fits w (F + midA K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans (Step5TriplesW.frβ G G' fr)
      fr.X[i0] fr.X'[J0])) :
    ∃ y, ExecWithin w (pairMid K) x y
        (midT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans (Step5TriplesW.frβ G G' fr) fr.X[i0]
          fr.X'[J0]) ∧
      OptCosetAt w y.mem (y.regs (loB K pr))
        (starCosetF PF MO (LatticeCoW.hermiteOf O) (step5CoSolver ans) G G' fr.X fr.X' fr.rho2
          fr.rho2' (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[J0])
        (y.regs (loB K frontier)) ∧
      F ≤ y.regs (loB K frontier) ∧
      y.regs (loB K frontier) ≤ F + midA K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans
        (Step5TriplesW.frβ G G' fr) fr.X[i0] fr.X'[J0] ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [u, v, pz, pz2, sP, sP2, pr, frontier, hP, hP2, hC, pa, pF, pF2, flag, ro, ro2, rc,
        rc2, lk, cl, nlv, nP, aP, aP2, aC] (x.comap (loB K)) (y.comap (loB K)) := by
  have hsz := Step5TriplesW.sizes_frβ G G' fr
  obtain ⟨β, hβ⟩ : ∃ β, Step5TriplesW.frβ G G' fr = β := ⟨_, rfl⟩
  rw [hβ] at hsz hfit ⊢
  obtain ⟨PA, hPA⟩ : ∃ T, piecesA w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0]
      (lvF G fr.X fr.rho2 fr.X[i0]) = T := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ T, piecesT w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0]
      (lvF G fr.X fr.rho2 fr.X[i0]) = T := ⟨_, rfl⟩
  obtain ⟨GA, hGA⟩ : ∃ T, glueA K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans fr.X[i0] fr.X'[J0] = T :=
    ⟨_, rfl⟩
  obtain ⟨GT, hGT⟩ : ∃ T, glueT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans fr.X[i0] fr.X'[J0] = T :=
    ⟨_, rfl⟩
  have hMA : midA K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] = PA + GA + 2 := by
    rw [← hPA, ← hGA]; rfl
  have hMT : midT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] = PT + GT + 20 := by
    rw [← hPT, ← hGT]; rfl
  rw [hMA] at hfit ⊢
  rw [hMT]
  have hc1' : (x.comap (loB K)).regs c1 = 1 := hc1
  unfold pairMid
  by_cases ht : levelTestF G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
      (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[J0] = true
  · have hok1 : x.regs (loB K ok) = 1 := by rw [hok, ite_eq_left ht]
    wram_exec [hok1, hc1]
    wram_call (pieces_exec hw (x.comap (loB K)) (fr := fr) (f := f) (F := F) (i0 := i0) (J0 := J0)
      (β := β) (LV := lvF G fr.X fr.rho2 fr.X[i0]) (ans := ans) hc hsz hfF hF hi0 hix hj0 hjx hc1
      hc0 hc2 hnn hnn2 rfl hLV hans (by rw [hPA]; exact hfit.of_le (by omega)))
      renamed (loB_injective K) with y₁ ⟨⟨hA₁, hA2₁, hAC₁, hlo₁, hhi₁, hm₁, k₁⟩, hout₁⟩
    rw [hPA] at hhi₁
    rw [hPT]
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (loB K frontier) = v := ⟨_, rfl⟩
    rw [hF₁] at hA₁ hA2₁ hAC₁ hlo₁ hhi₁
    have r₁ : ∀ q : Fin 293, 187 ≤ q.val → q.val ≤ 206 →
        y₁.regs (loB K q) = x.regs (loB K q) := fun q h₁ h₂ =>
      k₁ q h₁ (not_mem_of_lt (b := 207) (by simp) (by omega))
    have hmf : ∀ c < f, y₁.mem c = x.mem c := fun c hc => hm₁ c (by omega)
    have hG₁ : MatAt w y₁.mem (y₁.regs (loB K pG)) G F₁ := by
      rw [r₁ pG (by decide) (by decide)]
      exact RatVec.matAt_mono (hc.hG.mono_mem hmf) (by omega)
    have hG2₁ : MatAt w y₁.mem (y₁.regs (loB K pG2)) G' F₁ := by
      rw [r₁ pG2 (by decide) (by decide)]
      exact RatVec.matAt_mono (hc.hG2.mono_mem hmf) (by omega)
    wram_call (glue1_exec K hw y₁ (G := G) (G' := G') (N := (lvF G fr.X fr.rho2 fr.X[i0]).length + 1)
      (P := fun i => pcP G fr.X fr.rho2 (lvF G fr.X fr.rho2 fr.X[i0]) fr.X[i0] i)
      (P' := fun i => pcP2 G' fr.X' fr.rho2' (lvF G fr.X fr.rho2 fr.X[i0]) fr.X'[J0] i)
      (C := fun i => pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2'
        (lvF G fr.X fr.rho2 fr.X[i0]) fr.X[i0] fr.X'[J0] i) (f := F₁) hGp hGp'
      (by rw [r₁ beta (by decide) (by decide)]; exact hc.hbeta)
      (by rw [r₁ half (by decide) (by decide)]; exact hc.hhalf) hF₁ hG₁ hG2₁ hA₁ hA2₁ hAC₁
      (by rw [show GlueW.GlueFoldW.alloc K w G G' _ _ _ = GA from hGA]
          exact hfit.of_le (by omega)))
      with y₂ ⟨hpr₂, hlo₂, hhi₂, hm₂, k₂⟩
    have hGA' : GlueW.GlueFoldW.alloc K w G G'
        (fun i : Fin ((lvF G fr.X fr.rho2 fr.X[i0]).length + 1) =>
          pcP G fr.X fr.rho2 (lvF G fr.X fr.rho2 fr.X[i0]) fr.X[i0] i)
        (fun i : Fin ((lvF G fr.X fr.rho2 fr.X[i0]).length + 1) =>
          pcP2 G' fr.X' fr.rho2' (lvF G fr.X fr.rho2 fr.X[i0]) fr.X'[J0] i)
        (fun i : Fin ((lvF G fr.X fr.rho2 fr.X[i0]).length + 1) =>
          pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' (lvF G fr.X fr.rho2 fr.X[i0])
            fr.X[i0] fr.X'[J0] i) = GA := hGA
    have hGT' : GlueW.GlueFoldW.time K w G G'
        (fun i : Fin ((lvF G fr.X fr.rho2 fr.X[i0]).length + 1) =>
          pcP G fr.X fr.rho2 (lvF G fr.X fr.rho2 fr.X[i0]) fr.X[i0] i)
        (fun i : Fin ((lvF G fr.X fr.rho2 fr.X[i0]).length + 1) =>
          pcP2 G' fr.X' fr.rho2' (lvF G fr.X fr.rho2 fr.X[i0]) fr.X'[J0] i)
        (fun i : Fin ((lvF G fr.X fr.rho2 fr.X[i0]).length + 1) =>
          pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2' (lvF G fr.X fr.rho2 fr.X[i0])
            fr.X[i0] fr.X'[J0] i) = GT := hGT
    rw [hGA'] at hhi₂
    have hstar : starCosetF PF MO (LatticeCoW.hermiteOf O) (step5CoSolver ans) G G' fr.X fr.X'
        fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') fr.X[i0]
        fr.X'[J0] = glueF PF MO (LatticeCoW.hermiteOf O) G G'
          ((lvF G fr.X fr.rho2 fr.X[i0]).length + 1)
          (fun i => pcP G fr.X fr.rho2 (lvF G fr.X fr.rho2 fr.X[i0]) fr.X[i0] i)
          (fun i => pcP2 G' fr.X' fr.rho2' (lvF G fr.X fr.rho2 fr.X[i0]) fr.X'[J0] i)
          (fun i => pcC (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2'
            (lvF G fr.X fr.rho2 fr.X[i0]) fr.X[i0] fr.X'[J0] i) := by
      unfold starCosetF
      rw [ite_eq_left ht, gluePiecesF_starPiecesF]
    refine ⟨by rw [hGT']; omega, by rw [hstar]; exact hpr₂, by omega, by omega,
      fun a ha => by rw [hm₂ a (by omega), hm₁ a ha], fun q hq hS => ?_⟩
    have hq₁ : q ≠ pr := fun e => hS (by rw [e]; decide)
    have hq₂ : q ≠ frontier := fun e => hS (by rw [e]; decide)
    show y₂.regs (loB K q) = x.regs (loB K q)
    rw [k₂ q hq₁ hq₂]
    exact k₁ q hq hS
  · have hok0 : x.regs (loB K ok) = 0 := by rw [hok, ite_eq_right ht]
    have h01 : (0 : ℕ) ≠ 1 := by omega
    wram_exec [hok0, hc1, h01]
    wram_call (noneRec_exec (n := n) (n' := n') (x.comap (loB K)) hF hc1 hc0
      (hfit.of_le (by omega)))
      renamed (loB_injective K) with y₁ ⟨⟨hpr₁, hF₁, hm₁, k₁⟩, hout₁⟩
    have hstar : starCosetF PF MO (LatticeCoW.hermiteOf O) (step5CoSolver ans) G G' fr.X fr.X'
        fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') fr.X[i0]
        fr.X'[J0] = none := by
      unfold starCosetF
      rw [ite_eq_right ht]
    refine ⟨by omega, by rw [hstar]; exact hpr₁, by omega, by omega, hm₁, fun q hq hS => ?_⟩
    exact k₁ q hq fun hm => hS (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> decide)

/-- The registers changed by one pair of the table. -/
abbrev pairS : List (Fin 293) :=
  [kk, t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2, u, v, pz, pz2, sP, sP2, pr, hP,
    hP2, hC, flag, ro, ro2, rc, rc2, lk, cl, nlv, nP, aP, aP2, aC, hT, nT, cj]

/-- **The instruction bound (and cells) of a pair `(z, z')` of the table**: the front (level values
and level test), the coset `M_{z,z'}` (`midT`, `midA`) and the node of the table, at the actual
values. -/
def pairT (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ)
    (ans : Step5CoAnswers n n') (β : ℕ) (z : Vec n) (z' : Vec n') : ℕ :=
  Step5TriplesW.frontTime n n' X.length X'.length β +
    Step5TriplesW.frontAlloc n n' X.length X'.length β +
    midT K w G G' X X' rho2 rho2' ans β z z' + midA K w G G' X X' rho2 rho2' ans β z z' + 20

/-- **One pair of the table**: the front (`front`), the coset `M_{z,z'}` (`pairMid`), and its
node in front of the chain of the table (`tpush`). -/
def pairBody (K : GlueW.GlueCodes PF MO O) : Code .standard (229 + zoneM K) :=
  .seq (front.rename (loB K)) (.seq (pairMid K) (tpush.rename (loB K)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **One pair of the table on the word RAM** (`pairBody`): a new node of the table holding
`M_{z,z'} = starCosetF … z z'` for `z = X[ix]` and `z' = Z'[cj]`. -/
theorem pairBody_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (229 + zoneM K)) {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} {f F i0 j J0 N : ℕ}
    (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hc : Step5TriplesW.Ctx G G' w fr f ((x.comap (loB K)).comap lo))
    (hfF : f ≤ F) (hF : x.regs (loB K frontier) = F) (hi0 : i0 < fr.X.length)
    (hix : x.regs (loB K ix) = i0) (hj : j < (Step5TriplesW.tgtF G' fr).length)
    (hcj : x.regs (loB K cj) = j) (hJe : x.mem (x.regs (loB K pzi2) + 1 + j) = J0)
    (hJ0 : J0 < fr.X'.length)
    (hc1 : x.regs (loB K c1) = 1) (hc0 : x.regs (loB K c0) = 0) (hc2 : x.regs (loB K c2) = 2)
    (hnn : x.regs (loB K nn) = n) (hnn2 : x.regs (loB K nn2) = n')
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs (loB K pans)) ans F)
    (hN : x.regs (loB K nT) = N) (hNf : Fits w (N + 1))
    (hfit : Fits w (F + pairT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans (Step5TriplesW.frβ G G' fr)
      fr.X[i0] fr.X'[J0])) :
    ∃ y, ExecWithin w (pairBody K) x y
        (pairT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans (Step5TriplesW.frβ G G' fr) fr.X[i0]
          fr.X'[J0]) ∧
      y.mem (y.regs (loB K hT) + 1) = x.regs (loB K hT) ∧ F ≤ y.regs (loB K hT) ∧
      y.regs (loB K hT) + 1 < y.regs (loB K frontier) ∧
      OptCosetAt w y.mem (y.mem (y.regs (loB K hT)))
        (starCosetF PF MO (LatticeCoW.hermiteOf O) (step5CoSolver ans) G G' fr.X fr.X' fr.rho2
          fr.rho2' (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[J0])
        (y.regs (loB K frontier)) ∧
      y.regs (loB K nT) = N + 1 ∧ y.regs (loB K cj) = j + 1 ∧
      F ≤ y.regs (loB K frontier) ∧
      y.regs (loB K frontier) ≤ F + pairT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans
        (Step5TriplesW.frβ G G' fr) fr.X[i0] fr.X'[J0] ∧
      (∀ a < F, y.mem a = x.mem a) ∧ KeepsA pairS (x.comap (loB K)) (y.comap (loB K)) := by
  have hsz := Step5TriplesW.sizes_frβ G G' fr
  obtain ⟨β, hβ⟩ : ∃ β, Step5TriplesW.frβ G G' fr = β := ⟨_, rfl⟩
  rw [hβ] at hsz hfit ⊢
  obtain ⟨TF, hTF⟩ : ∃ T, Step5TriplesW.frontTime n n' fr.X.length fr.X'.length β = T := ⟨_, rfl⟩
  obtain ⟨AF, hAF⟩ : ∃ T, Step5TriplesW.frontAlloc n n' fr.X.length fr.X'.length β = T :=
    ⟨_, rfl⟩
  obtain ⟨TM, hTM⟩ : ∃ T, midT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] = T :=
    ⟨_, rfl⟩
  obtain ⟨AM, hAM⟩ : ∃ T, midA K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] = T :=
    ⟨_, rfl⟩
  have hPT : pairT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans β fr.X[i0] fr.X'[J0] =
      TF + AF + TM + AM + 20 := by rw [← hTF, ← hAF, ← hTM, ← hAM]; rfl
  rw [hPT] at hfit ⊢
  have hjK : j + 1 ≤ (Step5TriplesW.tgtF G' fr).length := hj
  have fK : Fits w (j + 1) := by
    have := hc.hzi2.1
    exact hfit.of_le (by omega)
  unfold pairBody
  wram_exec []
  -- 1. the front
  wram_call (front_exec hw (x.comap (loB K)) (fr := fr) (f := f) (F := F) (i0 := i0) (j := j)
    (J0 := J0) (β := β) hc hsz hfF hF hi0 hix hj hcj hc1 hJe hJ0
    (by rw [hAF]; exact hfit.of_le (by omega)))
    renamed (loB_injective K) with y₁ ⟨⟨hjx₁, hLV₁, hV₁, hok₁, hlo₁, hhi₁, hm₁, k₁⟩, hout₁⟩
  rw [hAF] at hhi₁
  rw [hTF]
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (loB K frontier) = v := ⟨_, rfl⟩
  rw [hF₁] at hV₁ hlo₁ hhi₁
  have r₁ : ∀ q : Fin 293, 187 ≤ q.val → q.val ≤ 206 →
      y₁.regs (loB K q) = x.regs (loB K q) := fun q h₁ h₂ =>
    k₁ q h₁ (not_mem_of_lt (b := 207) (by simp) (by omega))
  have hc₁ : Step5TriplesW.Ctx G G' w fr f ((y₁.comap (loB K)).comap lo) :=
    hc.of_eq (fun q h₁ h₂ => r₁ (lo q) h₁ h₂) fun c hc => hm₁ c (by omega)
  have g₁ : ∀ q : Fin 293, q ∈ [ix, c1, c0, c2, nn, nn2, pans, nT, hT] →
      y₁.regs (loB K q) = x.regs (loB K q) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact k₁ _ (by decide) (by decide)
  -- 2. the coset `M_{z,z'}`
  wram_exec []
  wram_call (pairMid_exec K hw y₁ (fr := fr) (ans := ans) (f := f) (F := F₁) (i0 := i0) (J0 := J0)
    hGp hGp' hc₁ (by omega) hF₁ hi0 (by rw [g₁ ix (by simp), hix]) hJ0 hjx₁
    (by rw [g₁ c1 (by simp), hc1]) (by rw [g₁ c0 (by simp), hc0]) (by rw [g₁ c2 (by simp), hc2])
    (by rw [g₁ nn (by simp), hnn]) (by rw [g₁ nn2 (by simp), hnn2])
    (by rw [hLV₁]; exact hV₁) hok₁
    (by rw [g₁ pans (by simp)]
        exact Step5CoW.AnsChainAt.mono (by omega) (Step5CoW.AnsChainAt.mono_mem hm₁ hans))
    (by rw [hβ, hAM]; exact hfit.of_le (by omega)))
    with y₂ ⟨hpr₂, hlo₂, hhi₂, hm₂, k₂⟩
  rw [hβ, hAM] at hhi₂
  rw [hβ, hTM]
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (loB K frontier) = v := ⟨_, rfl⟩
  rw [hF₂] at hpr₂ hlo₂ hhi₂
  have g₂ : ∀ q : Fin 293, q ∈ [c1, nT, hT, cj] →
      y₂.regs (loB K q) = x.regs (loB K q) := by
    intro q hq
    have e₂ : y₂.regs (loB K q) = y₁.regs (loB K q) := k₂ q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide)
    rw [e₂]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact g₁ _ (by simp)
    · exact g₁ _ (by simp)
    · exact g₁ _ (by simp)
    · exact k₁ _ (by decide) (by decide)
  have hpr₂' : OptCosetAt w y₂.mem ((y₂.comap (loB K)).regs pr)
      (starCosetF PF MO (LatticeCoW.hermiteOf O) (step5CoSolver ans) G G' fr.X fr.X' fr.rho2
        fr.rho2' (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') fr.X[i0] fr.X'[J0])
      F₂ := hpr₂
  -- 3. the node of the table
  wram_call (tpush_exec (w := w) (y₂.comap (loB K)) (F := F₂) (N := N) (j := j) hF₂
    (by show y₂.regs (loB K c1) = 1; rw [g₂ c1 (by simp), hc1])
    (by show y₂.regs (loB K nT) = N; rw [g₂ nT (by simp), hN])
    (by show y₂.regs (loB K cj) = j; rw [g₂ cj (by simp), hcj]) (hfit.of_le (by omega)) hNf fK)
    renamed (loB_injective K) with y₃ ⟨⟨hF₃, hT₃, hN₃, hj₃, c₀, c₁, hm₃, k₃⟩, hout₃⟩
  refine ⟨by omega, by rw [hT₃, c₁]; exact g₂ hT (by simp), by rw [hT₃]; omega,
    by rw [hT₃, hF₃]; omega, ?_, hN₃, hj₃, by rw [hF₃]; omega, by rw [hF₃]; omega,
    fun a ha => by rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha], ?_⟩
  · rw [hT₃, c₀, hF₃]
    exact (hpr₂'.mono_mem hm₃).mono (by omega)
  · exact KeepsA.trans_sub (S := pairS) (KeepsA.trans_sub (S := pairS) k₁ k₂ (by decide)
      (by decide)) k₃ (by decide) (by decide)

/-! ### The table -/

/-- `(i · k + j) / k = i` and `(i · k + j) % k = j` for `j < k`. -/
theorem div_mod_row {i j k : ℕ} (hj : j < k) : (i * k + j) / k = i ∧ (i * k + j) % k = j :=
  (Nat.div_mod_unique (by omega)).2 ⟨by ring, hj⟩

/-- **The table so far**: a chain of `N` nodes (`DichotomyW.ChainAt`) at `h` whose values point to
the optional cosets `M zs[e / |Z'|] Z'[e % |Z'|]` of the first `N` pairs in row-major order, all
below `f`. -/
def TabAt (w : ℕ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (M : Vec n → Vec n' → Option (CosetF n n')) (m : ℕ → ℕ) (h N f : ℕ) : Prop :=
  ∃ vT : ℕ → ℕ, DichotomyW.ChainAt m N h vT f ∧ ∀ e < N, OptCosetAt w m (vT e)
    (M (fr.zs.getD (e / (Step5TriplesW.tgtF G' fr).length) 0)
      ((Step5TriplesW.tgtF G' fr).getD (e % (Step5TriplesW.tgtF G' fr).length) 0)) f

/-- The empty table. -/
theorem tabAt_zero (w : ℕ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (M : Vec n → Vec n' → Option (CosetF n n')) (m : ℕ → ℕ) (h f : ℕ) :
    TabAt w G' fr M m h 0 f :=
  ⟨fun _ => 0, trivial, fun e he => absurd he (Nat.not_lt_zero e)⟩

/-- **One more pair** `(i, j)` of the table, by a new node in front of its chain. -/
theorem TabAt.push {w : ℕ} {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'}
    {M : Vec n → Vec n' → Option (CosetF n n')} {m m' : ℕ → ℕ} {h N F F' H P i j : ℕ}
    (hT : TabAt w G' fr M m h N F) (hm : ∀ b < F, m' b = m b) (hF : F ≤ F') (hH : H + 1 < F')
    (e₁ : m' H = P) (l₁ : m' (H + 1) = h) (hj : j < (Step5TriplesW.tgtF G' fr).length)
    (hN : N = i * (Step5TriplesW.tgtF G' fr).length + j)
    (hP : OptCosetAt w m' P (M (fr.zs.getD i 0) ((Step5TriplesW.tgtF G' fr).getD j 0)) F') :
    TabAt w G' fr M m' H (N + 1) F' := by
  obtain ⟨vT, hc, hv⟩ := hT
  refine ⟨_, chainAt_push hc hm hF hH e₁ l₁, fun e he => ?_⟩
  by_cases heN : e = N
  · subst heN
    obtain ⟨d₁, d₂⟩ := div_mod_row (i := i) hj
    simp only [↓reduceIte]
    rw [hN, d₁, d₂]
    exact hP
  · simp only [heN, ite_false]
    exact ((hv e (by omega)).mono_mem hm).mono hF

/-- **The table of the cosets `M_{z,z'}`** from the cells of the array of its chain
(`ChainToArray`). -/
theorem mtabAt_of_cells {w : ℕ} {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'}
    {M : Vec n → Vec n' → Option (CosetF n n')} {m : ℕ → ℕ} {q f : ℕ} {vT : ℕ → ℕ}
    (hq : q + fr.zs.length * (Step5TriplesW.tgtF G' fr).length ≤ f)
    (hcells : ∀ e < fr.zs.length * (Step5TriplesW.tgtF G' fr).length, m (q + e) = vT e)
    (hv : ∀ e < fr.zs.length * (Step5TriplesW.tgtF G' fr).length, OptCosetAt w m (vT e)
      (M (fr.zs.getD (e / (Step5TriplesW.tgtF G' fr).length) 0)
        ((Step5TriplesW.tgtF G' fr).getD (e % (Step5TriplesW.tgtF G' fr).length) 0)) f) :
    MTabAt G' w m q fr ((mtKeys fr.zs (tgtF G' fr)).map fun p => (p, M p.1 p.2)) f := by
  refine ⟨M, rfl, hq, fun i hi j hj => ?_⟩
  have hj' : j < (Step5TriplesW.tgtF G' fr).length := hj
  have he : i * (Step5TriplesW.tgtF G' fr).length + j <
      fr.zs.length * (Step5TriplesW.tgtF G' fr).length := by
    have := Nat.mul_le_mul_right (Step5TriplesW.tgtF G' fr).length (show i + 1 ≤ fr.zs.length by
      omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rw [hcells _ he]
  have := hv _ he
  rw [(div_mod_row (i := i) hj').1, (div_mod_row (i := i) hj').2] at this
  exact this

/-! ### The rows of the table -/

/-- A pair of a pivot and a target pivot is a key of the table. -/
theorem getD_mem_mtKeys {zs : List (Vec n)} {Z' : List (Vec n')} {i j : ℕ} (hi : i < zs.length)
    (hj : j < Z'.length) : (zs.getD i 0, Z'.getD j 0) ∈ mtKeys zs Z' := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact List.mem_flatMap.2 ⟨zs[i], List.getElem_mem hi, List.mem_map.2 ⟨Z'[j], List.getElem_mem hj,
    rfl⟩⟩

/-- **The uniform bound of the pairs of the table**: the largest `pairT` over the keys. -/
def pairMax (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (ans : Step5CoAnswers n n') : ℕ :=
  ((mtKeys fr.zs (tgtF G' fr)).map fun p => pairT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans
    (Step5TriplesW.frβ G G' fr) p.1 p.2).foldr max 0

/-- Every pair is within `pairMax`. -/
theorem pairT_le_pairMax (K : GlueW.GlueCodes PF MO O) {w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'}
    {i j : ℕ} (hi : i < fr.zs.length) (hj : j < (Step5TriplesW.tgtF G' fr).length) :
    pairT K w G G' fr.X fr.X' fr.rho2 fr.rho2' ans (Step5TriplesW.frβ G G' fr) (fr.zs.getD i 0)
      ((Step5TriplesW.tgtF G' fr).getD j 0) ≤ pairMax K w G G' fr ans :=
  LookupW.le_foldr_max (List.mem_map.2 ⟨_, getD_mem_mtKeys hi hj, rfl⟩)

/-- The coset `M_{z,z'}` with the finite solver of the stored answers. -/
abbrev mF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') (ans : Step5CoAnswers n n') (z : Vec n) (z' : Vec n') :
    Option (CosetF n n') :=
  starCosetF PF MO (LatticeCoW.hermiteOf O) (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2'
    (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') z z'

/-- **The pairs of a row**: from `cj = 0`, the pair bodies up to `cj = |Z'|`. -/
def rowLoop (K : GlueW.GlueCodes PF MO O) : Code .standard (229 + zoneM K) :=
  .loop (.lt (loB K cj) (loB K nk)) (pairBody K)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The pairs of a row on the word RAM** (`rowLoop`): the table gains the cosets
`M_{zᵢ,z'}` of all target pivots `z'`. -/
theorem rowLoop_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (229 + zoneM K)) {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} {f F i i0 : ℕ}
    (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hc : Step5TriplesW.Ctx G G' w fr f ((x.comap (loB K)).comap lo))
    (hfF : f ≤ F) (hF : x.regs (loB K frontier) = F) (hi : i < fr.zs.length)
    (hi0 : i0 < fr.X.length) (hix : x.regs (loB K ix) = i0) (hz : fr.zs.getD i 0 = fr.X[i0])
    (hcj : x.regs (loB K cj) = 0)
    (hc1 : x.regs (loB K c1) = 1) (hc0 : x.regs (loB K c0) = 0) (hc2 : x.regs (loB K c2) = 2)
    (hnn : x.regs (loB K nn) = n) (hnn2 : x.regs (loB K nn2) = n')
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs (loB K pans)) ans F)
    (hN : x.regs (loB K nT) = i * (Step5TriplesW.tgtF G' fr).length)
    (hTab : TabAt w G' fr (mF (PF := PF) (MO := MO) (O := O) G G' fr ans) x.mem
      (x.regs (loB K hT)) (i * (Step5TriplesW.tgtF G' fr).length) F)
    (hNk : Fits w (i * (Step5TriplesW.tgtF G' fr).length + (Step5TriplesW.tgtF G' fr).length))
    (hfit : Fits w (F + (Step5TriplesW.tgtF G' fr).length * pairMax K w G G' fr ans)) :
    ∃ y, ExecWithin w (rowLoop K) x y
        ((Step5TriplesW.tgtF G' fr).length * (pairMax K w G G' fr ans + 2) + 2) ∧
      y.regs (loB K nT) =
        i * (Step5TriplesW.tgtF G' fr).length + (Step5TriplesW.tgtF G' fr).length ∧
      TabAt w G' fr (mF (PF := PF) (MO := MO) (O := O) G G' fr ans) y.mem (y.regs (loB K hT))
        (i * (Step5TriplesW.tgtF G' fr).length + (Step5TriplesW.tgtF G' fr).length)
        (y.regs (loB K frontier)) ∧
      F ≤ y.regs (loB K frontier) ∧
      y.regs (loB K frontier) ≤ F + (Step5TriplesW.tgtF G' fr).length * pairMax K w G G' fr ans ∧
      (∀ a < F, y.mem a = x.mem a) ∧ KeepsA pairS (x.comap (loB K)) (y.comap (loB K)) := by
  obtain ⟨T, hTm⟩ : ∃ T, pairMax K w G G' fr ans = T := ⟨_, rfl⟩
  rw [hTm] at hfit ⊢
  have hnk : x.regs (loB K nk) = (Step5TriplesW.tgtF G' fr).length := hc.hnk
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs (loB K pzi2) = p := ⟨_, rfl⟩
  have hzi2 : Step5CoW.IdxArrAt x.mem PZ fr.X' (Step5TriplesW.tgtF G' fr) f := by
    rw [← hPZ]; exact hc.hzi2
  let P : ℕ → Data (229 + zoneM K) → Prop := fun j y =>
    KeepsA pairS (x.comap (loB K)) (y.comap (loB K)) ∧
      y.regs (loB K nT) = i * (Step5TriplesW.tgtF G' fr).length + j ∧
      TabAt w G' fr (mF (PF := PF) (MO := MO) (O := O) G G' fr ans) y.mem (y.regs (loB K hT))
        (i * (Step5TriplesW.tgtF G' fr).length + j) (y.regs (loB K frontier)) ∧
      F ≤ y.regs (loB K frontier) ∧ y.regs (loB K frontier) ≤ F + j * T ∧
      (∀ a < F, y.mem a = x.mem a)
  have hP₀ : P (x.regs (loB K cj)) x := by
    rw [hcj]
    refine ⟨KeepsA.refl _ _, by rw [hN]; rfl, by rw [hF]; exact hTab, by rw [hF],
      by rw [hF]; omega, fun _ _ => rfl⟩
  obtain ⟨y, hrun, ⟨k₁, hN₁, hT₁, hlo₁, hhi₁, hm₁⟩, -⟩ := ExecWithin.loop_count
    (index := loB K cj) (limit := loB K nk) (N := (Step5TriplesW.tgtF G' fr).length) (T := T)
    (body := pairBody K) P
    (fun z hz => by
      have e : (z.comap (loB K)).regs nk = (x.comap (loB K)).regs nk := hz.1 nk (by decide)
        (by decide)
      exact e.trans hnk)
    (fun z hz hzj => by
      obtain ⟨kz, hNz, hTz, hloz, hhiz, hmz⟩ := hz
      obtain ⟨J, hJ⟩ : ∃ J, z.regs (loB K cj) = J := ⟨_, rfl⟩
      rw [hJ] at hNz hTz hhiz hzj ⊢
      have hzj' : J < (Step5TriplesW.tgtF G' fr).length := hzj
      obtain ⟨hJ0, hXJ⟩ := hzi2.2.2 J hzj'
      have hmzf : ∀ a < f, z.mem a = x.mem a := fun a ha => hmz a (by omega)
      have kr : ∀ q : Fin 293, 187 ≤ q.val → q ∉ pairS → z.regs (loB K q) = x.regs (loB K q) :=
        fun q h₁ h₂ => kz q h₁ h₂
      have hcz : Step5TriplesW.Ctx G G' w fr f ((z.comap (loB K)).comap lo) :=
        ctx_of_keepsA hc kz (by simp) fun c hc => hmzf c hc
      have hz' : (Step5TriplesW.tgtF G' fr).getD J 0 = fr.X'[x.mem (PZ + 1 + J)] := by
        rw [List.getD_eq_getElem _ _ hzj', hXJ]
      have hTle := pairT_le_pairMax K (w := w) (G := G) (G' := G') (fr := fr) (ans := ans) hi hzj'
      rw [hz, hz', hTm] at hTle
      have hL1 : (J + 1) * T ≤ (Step5TriplesW.tgtF G' fr).length * T := Nat.mul_le_mul_right _ hzj
      obtain ⟨z', hrz, hl₁, hH₁, hH₂, hpr, hN', hj', hlo', hhi', hm', kz'⟩ := pairBody_exec K hw z
        (fr := fr) (ans := ans) (f := f) (F := z.regs (loB K frontier)) (i0 := i0) (j := J)
        (J0 := x.mem (PZ + 1 + J)) (N := i * (Step5TriplesW.tgtF G' fr).length + J) hGp hGp' hcz
        (by omega) rfl hi0
        (by rw [kr ix (by decide) (by decide), hix]) hzj' hJ
        (by rw [kr pzi2 (by decide) (by decide), hPZ, hmzf _ (by have := hzi2.1; omega)]) hJ0
        (by rw [kr c1 (by decide) (by decide), hc1]) (by rw [kr c0 (by decide) (by decide), hc0])
        (by rw [kr c2 (by decide) (by decide), hc2]) (by rw [kr nn (by decide) (by decide), hnn])
        (by rw [kr nn2 (by decide) (by decide), hnn2])
        (by rw [kr pans (by decide) (by decide)]
            exact Step5CoW.AnsChainAt.mono hloz (Step5CoW.AnsChainAt.mono_mem hmz hans))
        hNz (hNk.of_le (by omega))
        (hfit.of_le (by rw [Nat.add_mul, Nat.one_mul] at hL1; omega))
      refine ⟨z', hrz.mono (by omega), ⟨kz.trans (kz'.mono fun q hq => hq),
        by rw [hN']; omega, ?_, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega,
        fun a ha => by rw [hm' a (by omega), hmz a ha]⟩, hj'⟩
      have hpr' := hpr
      rw [← hz, ← hz'] at hpr'
      exact hTz.push hm' (by omega) hH₂ rfl hl₁ (i := i) (j := J) hzj' rfl hpr')
    (by rw [hcj]; exact Nat.zero_le _) hP₀
  rw [hcj, Nat.sub_zero] at hrun
  exact ⟨y, hrun, hN₁, hT₁, hlo₁, hhi₁, hm₁, k₁⟩

/-- The registers changed by one row of the table. -/
abbrev rowS : List (Fin 293) :=
  [kk, t, s, jx, pLV, pLV2, frontier, ok, pl, nl, jj, pa, pF, pF2, u, v, pz, pz2, sP, sP2, pr, hP,
    hP2, hC, flag, ro, ro2, rc, rc2, lk, cl, nlv, nP, aP, aP2, aC, hT, nT, cj, ix, ci]

/-- **One row of the table**: the index of the pivot `zs[ci]` (`rowStart`), its pairs
(`rowLoop`), and the next pivot (`rowEnd`). -/
def rowBody (K : GlueW.GlueCodes PF MO O) : Code .standard (229 + zoneM K) :=
  .seq (rowStart.rename (loB K)) (.seq (rowLoop K) (rowEnd.rename (loB K)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **One row of the table on the word RAM** (`rowBody`). -/
theorem rowBody_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (229 + zoneM K)) {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} {f F i : ℕ}
    (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hc : Step5TriplesW.Ctx G G' w fr f ((x.comap (loB K)).comap lo))
    (hfF : f ≤ F) (hF : x.regs (loB K frontier) = F) (hi : i < fr.zs.length)
    (hci : x.regs (loB K ci) = i)
    (hc1 : x.regs (loB K c1) = 1) (hc0 : x.regs (loB K c0) = 0) (hc2 : x.regs (loB K c2) = 2)
    (hnn : x.regs (loB K nn) = n) (hnn2 : x.regs (loB K nn2) = n')
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs (loB K pans)) ans F)
    (hN : x.regs (loB K nT) = i * (Step5TriplesW.tgtF G' fr).length)
    (hTab : TabAt w G' fr (mF (PF := PF) (MO := MO) (O := O) G G' fr ans) x.mem
      (x.regs (loB K hT)) (i * (Step5TriplesW.tgtF G' fr).length) F)
    (hNk : Fits w (i * (Step5TriplesW.tgtF G' fr).length + (Step5TriplesW.tgtF G' fr).length))
    (hfit : Fits w (F + (Step5TriplesW.tgtF G' fr).length * pairMax K w G G' fr ans)) :
    ∃ y, ExecWithin w (rowBody K) x y
        ((Step5TriplesW.tgtF G' fr).length * (pairMax K w G G' fr ans + 2) + 7) ∧
      y.regs (loB K ci) = i + 1 ∧
      y.regs (loB K nT) = (i + 1) * (Step5TriplesW.tgtF G' fr).length ∧
      TabAt w G' fr (mF (PF := PF) (MO := MO) (O := O) G G' fr ans) y.mem (y.regs (loB K hT))
        ((i + 1) * (Step5TriplesW.tgtF G' fr).length) (y.regs (loB K frontier)) ∧
      F ≤ y.regs (loB K frontier) ∧
      y.regs (loB K frontier) ≤ F + (Step5TriplesW.tgtF G' fr).length * pairMax K w G G' fr ans ∧
      (∀ a < F, y.mem a = x.mem a) ∧ KeepsA rowS (x.comap (loB K)) (y.comap (loB K)) := by
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs (loB K pzi) = p := ⟨_, rfl⟩
  have hzi : Step5CoW.IdxArrAt x.mem PZ fr.X fr.zs f := by rw [← hPZ]; exact hc.hzi
  obtain ⟨hi0, hXi⟩ := hzi.2.2 i hi
  have hz : fr.zs.getD i 0 = fr.X[x.mem (PZ + 1 + i)] := by
    rw [List.getD_eq_getElem _ _ hi, hXi]
  have fN : Fits w (PZ + 1 + i) := by
    have := hzi.1
    exact hfit.of_le (by omega)
  unfold rowBody
  wram_exec []
  wram_call (rowStart_exec (w := w) (x.comap (loB K)) (PZI := PZ) (i := i) hPZ hc1 hci fN)
    renamed (loB_injective K) with y₁ ⟨⟨hix₁, hcj₁, hm₁, k₁⟩, hout₁⟩
  have g₁ : ∀ q : Fin 293, 187 ≤ q.val → q ∉ [u, ix, cj] → y₁.regs (loB K q) = x.regs (loB K q) :=
    fun q h₁ h₂ => k₁ q h₁ h₂
  have hm₁' : y₁.mem = x.mem := hm₁
  have hc₁ : Step5TriplesW.Ctx G G' w fr f ((y₁.comap (loB K)).comap lo) :=
    ctx_of_keepsA hc k₁ (by simp) fun c _ => by show y₁.mem c = x.mem c; rw [hm₁']
  wram_exec []
  wram_call (rowLoop_exec K hw y₁ (fr := fr) (ans := ans) (f := f) (F := F) (i := i)
    (i0 := x.mem (PZ + 1 + i)) hGp hGp' hc₁ hfF (by rw [g₁ frontier (by decide) (by decide), hF])
    hi hi0 hix₁ hz hcj₁ (by rw [g₁ c1 (by decide) (by decide), hc1])
    (by rw [g₁ c0 (by decide) (by decide), hc0]) (by rw [g₁ c2 (by decide) (by decide), hc2])
    (by rw [g₁ nn (by decide) (by decide), hnn]) (by rw [g₁ nn2 (by decide) (by decide), hnn2])
    (by rw [g₁ pans (by decide) (by decide), hm₁']; exact hans)
    (by rw [g₁ nT (by decide) (by decide), hN])
    (by rw [g₁ hT (by decide) (by decide), hm₁']; exact hTab) hNk hfit)
    with y₂ ⟨hN₂, hT₂, hlo₂, hhi₂, hm₂, k₂⟩
  have g₂ : ∀ q : Fin 293, 187 ≤ q.val → q ∉ pairS → y₂.regs (loB K q) = y₁.regs (loB K q) :=
    fun q h₁ h₂ => k₂ q h₁ h₂
  have hci₂ : y₂.regs (loB K ci) = i := by
    rw [g₂ ci (by decide) (by decide), g₁ ci (by decide) (by decide), hci]
  have hc1₂ : y₂.regs (loB K c1) = 1 := by
    rw [g₂ c1 (by decide) (by decide), g₁ c1 (by decide) (by decide), hc1]
  have fi : Fits w (i + 1) := by
    have := hzi.1
    exact hfit.of_le (by omega)
  wram_call (rowEnd_exec (w := w) (y₂.comap (loB K)) (i := i) hc1₂ hci₂ fi)
    renamed (loB_injective K) with y₃ ⟨⟨hci₃, hm₃, k₃⟩, hout₃⟩
  have hm₃' : y₃.mem = y₂.mem := hm₃
  have g₃ : ∀ q : Fin 293, 187 ≤ q.val → q ∉ [ci] → y₃.regs (loB K q) = y₂.regs (loB K q) :=
    fun q h₁ h₂ => k₃ q h₁ h₂
  refine ⟨by omega, hci₃, ?_, ?_, ?_, ?_, fun a ha => by rw [hm₃', hm₂ a ha, hm₁'], ?_⟩
  · rw [g₃ nT (by decide) (by decide), hN₂, Nat.add_mul, Nat.one_mul]
  · rw [g₃ hT (by decide) (by decide), g₃ frontier (by decide) (by decide), hm₃',
      Nat.add_mul, Nat.one_mul]
    exact hT₂
  · rw [g₃ frontier (by decide) (by decide)]; exact hlo₂
  · rw [g₃ frontier (by decide) (by decide)]; exact hhi₂
  · exact KeepsA.trans_sub (S := rowS) (KeepsA.trans_sub (S := rowS) k₁ k₂ (by decide)
      (by decide)) k₃ (by decide) (by decide)

/-- **The rows of the table**: from `ci = 0`, the row bodies up to `ci = |zs|`. -/
def outerLoop (K : GlueW.GlueCodes PF MO O) : Code .standard (229 + zoneM K) :=
  .loop (.lt (loB K ci) (loB K nz)) (rowBody K)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The rows of the table on the word RAM** (`outerLoop`): the chain of the table holds the
cosets `M_{z,z'}` of all pairs in row-major order. -/
theorem outerLoop_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (229 + zoneM K)) {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} {f : ℕ}
    (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hc : Step5TriplesW.Ctx G G' w fr f ((x.comap (loB K)).comap lo))
    (hF : x.regs (loB K frontier) = f) (hci : x.regs (loB K ci) = 0)
    (hc1 : x.regs (loB K c1) = 1) (hc0 : x.regs (loB K c0) = 0) (hc2 : x.regs (loB K c2) = 2)
    (hnn : x.regs (loB K nn) = n) (hnn2 : x.regs (loB K nn2) = n')
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs (loB K pans)) ans f)
    (hN : x.regs (loB K nT) = 0)
    (hNk : Fits w (fr.zs.length * (Step5TriplesW.tgtF G' fr).length))
    (hfit : Fits w (f + fr.zs.length *
      ((Step5TriplesW.tgtF G' fr).length * pairMax K w G G' fr ans))) :
    ∃ y, ExecWithin w (outerLoop K) x y (fr.zs.length *
        ((Step5TriplesW.tgtF G' fr).length * (pairMax K w G G' fr ans + 2) + 9) + 2) ∧
      y.regs (loB K nT) = fr.zs.length * (Step5TriplesW.tgtF G' fr).length ∧
      TabAt w G' fr (mF (PF := PF) (MO := MO) (O := O) G G' fr ans) y.mem (y.regs (loB K hT))
        (fr.zs.length * (Step5TriplesW.tgtF G' fr).length) (y.regs (loB K frontier)) ∧
      f ≤ y.regs (loB K frontier) ∧
      y.regs (loB K frontier) ≤ f + fr.zs.length *
        ((Step5TriplesW.tgtF G' fr).length * pairMax K w G G' fr ans) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ KeepsA rowS (x.comap (loB K)) (y.comap (loB K)) := by
  obtain ⟨T, hTm⟩ : ∃ T, (Step5TriplesW.tgtF G' fr).length * pairMax K w G G' fr ans = T :=
    ⟨_, rfl⟩
  rw [hTm] at hfit ⊢
  have hnz : x.regs (loB K nz) = fr.zs.length := hc.hnz
  let P : ℕ → Data (229 + zoneM K) → Prop := fun i y =>
    KeepsA rowS (x.comap (loB K)) (y.comap (loB K)) ∧
      y.regs (loB K nT) = i * (Step5TriplesW.tgtF G' fr).length ∧
      TabAt w G' fr (mF (PF := PF) (MO := MO) (O := O) G G' fr ans) y.mem (y.regs (loB K hT))
        (i * (Step5TriplesW.tgtF G' fr).length) (y.regs (loB K frontier)) ∧
      f ≤ y.regs (loB K frontier) ∧ y.regs (loB K frontier) ≤ f + i * T ∧
      (∀ a < f, y.mem a = x.mem a)
  have hP₀ : P (x.regs (loB K ci)) x := by
    rw [hci]
    refine ⟨KeepsA.refl _ _, by rw [hN, Nat.zero_mul], ?_, by rw [hF], by rw [hF]; omega,
      fun _ _ => rfl⟩
    rw [Nat.zero_mul]
    exact tabAt_zero w G' fr _ x.mem _ _
  obtain ⟨y, hrun, ⟨k₁, hN₁, hT₁, hlo₁, hhi₁, hm₁⟩, -⟩ := ExecWithin.loop_count
    (index := loB K ci) (limit := loB K nz) (N := fr.zs.length)
    (T := (Step5TriplesW.tgtF G' fr).length * (pairMax K w G G' fr ans + 2) + 7)
    (body := rowBody K) P
    (fun z hz => by
      have e : (z.comap (loB K)).regs nz = (x.comap (loB K)).regs nz := hz.1 nz (by decide)
        (by decide)
      exact e.trans hnz)
    (fun z hz hzi => by
      obtain ⟨kz, hNz, hTz, hloz, hhiz, hmz⟩ := hz
      obtain ⟨I, hI⟩ : ∃ I, z.regs (loB K ci) = I := ⟨_, rfl⟩
      rw [hI] at hNz hTz hhiz hzi ⊢
      have kr : ∀ q : Fin 293, 187 ≤ q.val → q ∉ rowS → z.regs (loB K q) = x.regs (loB K q) :=
        fun q h₁ h₂ => kz q h₁ h₂
      have hcz : Step5TriplesW.Ctx G G' w fr f ((z.comap (loB K)).comap lo) :=
        ctx_of_keepsA hc kz (by simp) fun c hc => hmz c hc
      have hL1 : (I + 1) * T ≤ fr.zs.length * T := Nat.mul_le_mul_right _ hzi
      have hL2 : (I + 1) * (Step5TriplesW.tgtF G' fr).length ≤
          fr.zs.length * (Step5TriplesW.tgtF G' fr).length := Nat.mul_le_mul_right _ hzi
      obtain ⟨z', hrz, hci', hN', hT', hlo', hhi', hm', kz'⟩ := rowBody_exec K hw z (fr := fr)
        (ans := ans) (f := f) (F := z.regs (loB K frontier)) (i := I) hGp hGp' hcz hloz rfl hzi hI
        (by rw [kr c1 (by decide) (by decide), hc1]) (by rw [kr c0 (by decide) (by decide), hc0])
        (by rw [kr c2 (by decide) (by decide), hc2]) (by rw [kr nn (by decide) (by decide), hnn])
        (by rw [kr nn2 (by decide) (by decide), hnn2])
        (by rw [kr pans (by decide) (by decide)]
            exact Step5CoW.AnsChainAt.mono hloz (Step5CoW.AnsChainAt.mono_mem hmz hans))
        hNz hTz (hNk.of_le (by rw [Nat.add_mul, Nat.one_mul] at hL2; omega))
        (hfit.of_le (by rw [hTm]; rw [Nat.add_mul, Nat.one_mul] at hL1; omega))
      rw [hTm] at hhi'
      refine ⟨z', hrz, ⟨kz.trans (kz'.mono fun q hq => hq), hN', hT', by omega,
        by rw [Nat.add_mul, Nat.one_mul]; omega, fun a ha => by rw [hm' a (by omega), hmz a ha]⟩,
        hci'⟩)
    (by rw [hci]; exact Nat.zero_le _) hP₀
  rw [hci, Nat.sub_zero] at hrun
  exact ⟨y, hrun, hN₁, hT₁, hlo₁, hhi₁, hm₁, k₁⟩

/-- **The table as an array**: its address (the frontier) in `res`, then the chain of the table
as an array (`cta`). -/
def finish : Code .standard 293 := ram[ res ← frontier; ⟪cta hT nT⟫ ]

set_option maxHeartbeats 3200000 in
/-- **The table as an array on the word RAM** (`finish`). -/
theorem finish_exec {w : ℕ} (x : Data 293) {vv : ℕ → ℕ} {h N F : ℕ}
    (hF : x.regs frontier = F) (hh : x.regs hT = h) (hN : x.regs nT = N)
    (hch : DichotomyW.ChainAt x.mem N h vv F) (hfit : Fits w (F + N + 1)) :
    ∃ y, ExecWithin w finish x y (DichotomyW.ChainToArray.time N + 5) ∧ y.regs res = F ∧
      y.regs frontier = F + N ∧ (∀ e < N, y.mem (F + e) = vv e) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      KeepsA [res, frontier] x y := by
  unfold finish
  wram_exec [hF]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁res, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs res = F ∧ KeepsA [res] x x₁ := by
    subst hx₁
    refine ⟨rfl, by wram_simp, fun q hq hS => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    wram_simp
  clear hx₁
  wram_call (cta_exec (w := w) hT nT (by decide) (by decide) x₁ (vv := vv) (h := h) (N := N)
    (f := F) (by rw [k₁ hT (by decide) (by decide), hh])
    (by rw [k₁ nT (by decide) (by decide), hN])
    (by rw [k₁ frontier (by decide) (by decide), hF]) (by rw [em₁]; exact hch) hfit)
    with y₁ ⟨hF₁, hcells₁, hm₁, k₂⟩
  refine ⟨by omega, by rw [k₂ res (by decide) (by decide), x₁res], hF₁, hcells₁,
    fun a ha => by rw [hm₁ a ha, em₁], ?_⟩
  exact KeepsA.trans_sub (S := [res, frontier]) k₁ k₂ (by decide) (by decide)

/-! ### The program and the contract -/

/-- **The table of the cosets `M_{z,z'}`** (`MTabSpec`): the fixed data (`setup`), the rows
(`outerLoop`), and the table as an array (`finish`). A function of the cited codes `K` only. -/
def program (K : GlueW.GlueCodes PF MO O) : Code .standard (229 + zoneM K) :=
  .seq (setup.rename (loB K)) (.seq (outerLoop K) (finish.rename (loB K)))

/-- **The instruction bound of the table** (also a bound on the cells allocated), at the actual
values: `|zs|` rows of `|Z'|` pairs, each within `pairMax` instructions and cells, the conversion
of the chain of `|zs| · |Z'|` nodes to an array, and constants. -/
def time (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (fr : Step5CoFrame n n')
    (ans : Step5CoAnswers n n') : ℕ :=
  fr.zs.length * ((Step5TriplesW.tgtF G' fr).length * (pairMax K w G G' fr ans + 2) + 9) +
    DichotomyW.ChainToArray.time (fr.zs.length * (Step5TriplesW.tgtF G' fr).length) +
    fr.zs.length * ((Step5TriplesW.tgtF G' fr).length * pairMax K w G G' fr ans) +
    fr.zs.length * (Step5TriplesW.tgtF G' fr).length + 80

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The table of the cosets `M_{z,z'}` on the word RAM** (the contract `MTabSpec.exec`): from a
frame `fr` (`FrameAt`), the stored answers `ans` (`AnsChainAt`) and the environment below the
frontier `f`, the program writes `step5CoMTable PF MO (hermiteOf O) G G' fr ans` (`MTabAt`, address
in `res`) within `time K G G' w fr ans` instructions and cells; `env`, `beta`, `half` are
preserved and memory below `f` is unchanged. -/
theorem exec (K : GlueW.GlueCodes PF MO O) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} (x : Data (229 + zoneM K)) {f : ℕ}
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} (hw : 2 ≤ w)
    (hbeta : x.regs (loB K beta) = radix w) (hhalf : x.regs (loB K half) = w / 2)
    (hf : x.regs (loB K frontier) = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs (loB K env)) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs (loB K pfr)) fr f)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs (loB K pans)) ans f)
    (hfit : Fits w (f + time K G G' w fr ans)) :
    CitedRun w (program K) x (loB K frontier) [loB K env, loB K beta, loB K half] f
      (time K G G' w fr ans) fun y =>
        MTabAt G' w y.mem (y.regs (loB K res)) fr
          (step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' fr ans) (y.regs (loB K frontier)) := by
  have hGp : G.PosDef := henv.2.2.2.1
  have hGp' : G'.PosDef := henv.2.2.2.2
  obtain ⟨T, hTm⟩ : ∃ T, pairMax K w G G' fr ans = T := ⟨_, rfl⟩
  have htime : time K G G' w fr ans =
      fr.zs.length * ((Step5TriplesW.tgtF G' fr).length * (T + 2) + 9) +
        DichotomyW.ChainToArray.time (fr.zs.length * (Step5TriplesW.tgtF G' fr).length) +
        fr.zs.length * ((Step5TriplesW.tgtF G' fr).length * T) +
        fr.zs.length * (Step5TriplesW.tgtF G' fr).length + 80 := by rw [← hTm]; rfl
  rw [htime] at hfit
  have hCT : fr.zs.length * (Step5TriplesW.tgtF G' fr).length ≤
      DichotomyW.ChainToArray.time (fr.zs.length * (Step5TriplesW.tgtF G' fr).length) := by
    unfold DichotomyW.ChainToArray.time; omega
  show ∃ y, _
  rw [htime]
  unfold program
  wram_exec []
  -- 1. the fixed data
  wram_call (setup_exec (w := w) (x.comap (loB K)) (G := G) (G' := G') (f := f) (fr := fr) hbeta
    hhalf hf henv hfr (hfit.of_le (by omega)))
    renamed (loB_injective K)
    with y₀ ⟨⟨hc₀, hm₀, hF₀, hc1, hc0, hc2, hT0, hN0, hci0, hnn, hnn2, hpans, henv₀, hbeta₀, hhalf₀⟩,
      hout₀⟩
  have hm₀' : y₀.mem = x.mem := hm₀
  -- 2. the rows
  wram_exec []
  wram_call (outerLoop_exec K hw y₀ (fr := fr) (ans := ans) (f := f) hGp hGp' hc₀ hF₀ hci0 hc1 hc0
    hc2 hnn hnn2 (by rw [hpans, hm₀']; exact hans) hN0 (hfit.of_le (by omega))
    (by rw [hTm]; exact hfit.of_le (by omega)))
    with y₁ ⟨hN₁, hT₁, hlo₁, hhi₁, hm₁, k₁⟩
  rw [hTm] at hhi₁
  obtain ⟨vT, hch, hv⟩ := hT₁
  -- 3. the table as an array
  wram_call (finish_exec (w := w) (y₁.comap (loB K)) (vv := vT) (h := y₁.regs (loB K hT))
    (N := fr.zs.length * (Step5TriplesW.tgtF G' fr).length) (F := y₁.regs (loB K frontier)) rfl rfl
    hN₁ hch (hfit.of_le (by omega)))
    renamed (loB_injective K) with y₂ ⟨⟨hres₂, hF₂, hcells₂, hm₂, k₂⟩, hout₂⟩
  have g₂ : ∀ q : Fin 293, 187 ≤ q.val → q ∉ [res, frontier] →
      y₂.regs (loB K q) = y₁.regs (loB K q) := fun q h₁ h₂ => k₂ q h₁ h₂
  have g₁ : ∀ q : Fin 293, 187 ≤ q.val → q ∉ rowS → y₁.regs (loB K q) = y₀.regs (loB K q) :=
    fun q h₁ h₂ => k₁ q h₁ h₂
  have hFe : y₂.regs (loB K frontier) =
      y₁.regs (loB K frontier) + fr.zs.length * (Step5TriplesW.tgtF G' fr).length := hF₂
  refine ⟨by simp only [hTm]; omega, ?_, by omega, by omega, fun a ha => by
    rw [hm₂ a (by omega), hm₁ a ha, hm₀'], fun q hq => ?_⟩
  · rw [hres₂, hFe, step5CoMTable_eq_mtKeys]
    exact mtabAt_of_cells (M := mF (PF := PF) (MO := MO) (O := O) G G' fr ans) (vT := vT)
      (by omega) (fun e he => hcells₂ e he) fun e he => ((hv e he).mono_mem hm₂).mono (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [g₂ env (by decide) (by decide), g₁ env (by decide) (by decide)]; exact henv₀
    · rw [g₂ beta (by decide) (by decide), g₁ beta (by decide) (by decide)]; exact hbeta₀
    · rw [g₂ half (by decide) (by decide), g₁ half (by decide) (by decide)]; exact hhalf₀

/-- The roles of the table routine are distinct. -/
theorem roles_nodup (K : GlueW.GlueCodes PF MO O) :
    [loB K pfr, loB K pans, loB K env, loB K beta, loB K half, loB K frontier, loB K res].Nodup := by
  simp [List.nodup_cons, Fin.ext_iff, loB]

end MTabW

/-- **The code part of the table routine** (`MTabData`): `MTabW.program K` on
`229 + MTabW.zoneM K` registers and its roles; a function of the cited codes `K` only. -/
def mtabData {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) : MTabData :=
  ⟨229 + MTabW.zoneM K, MTabW.program K, MTabW.loB K MTabW.pfr, MTabW.loB K MTabW.pans,
    MTabW.loB K MTabW.env, MTabW.loB K MTabW.beta, MTabW.loB K MTabW.half,
    MTabW.loB K MTabW.frontier, MTabW.loB K MTabW.res, MTabW.roles_nodup K⟩

/-- **The contract of the table routine** (`MTabSpec`) for the instance `G`, `G'`. -/
def mtabSpec {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) :
    MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' (mtabData K) where
  time w fr ans := MTabW.time K G G' w fr ans
  exec := by
    intro w x f fr ans hw hbeta hhalf hf henv hfr hans hfit
    exact MTabW.exec K x hw hbeta hhalf hf henv hfr hans hfit

/-- **The contracts of the tuple phase with all three routines implemented** for the instance
`G`, `G'` (`ctxSpec`, `mtabSpec`, `cosetSpec`), with the code part `tupDataOf K (mtabData K)`. -/
def tupSpecFull {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : TupSpec PF MO O G G' (tupDataOf K (mtabData K)) :=
  tupSpecOf K G G' (mtabSpec K G G')

/-- **Step 5 of `Shell_D` on the word RAM, with no parameter left** (`step5Code` with the table
routine `mtabSpec K G G'`): the `TransitionCode` of `step5Co PF MO (hermiteOf O) G G'` for the
shared representations `LatticeCoW.coRep G G'`. -/
def step5CodeFull {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) :
    TransitionCode (LatticeCoW.coRep G G') (step5Co PF MO (LatticeCoW.hermiteOf O) G G') :=
  step5Code K G G' (mtabSpec K G G')

/-- `step5CodeFull` is `step5Code` with the table routine `mtabSpec K G G'`. -/
theorem step5CodeFull_eq {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) :
    step5CodeFull K G G' = step5Code K G G' (mtabSpec K G G') :=
  rfl

/-- **The Step 5 code does not depend on the instance**: its code part is that of the reference
code with `tupleDataOf (tupDataOf K (mtabData K))`, a term depending on the cited codes `K` only
(`codeData_step5Code` at `DM := mtabData K`). -/
theorem codeData_step5CodeFull {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) :
    TopLevelW.codeData (step5CodeFull K G G') =
      TopLevelW.codeData (Step5TriplesW.transitionCode TopLevelW.refRep_compat5
        (TopLevelW.refTuple PF MO (LatticeCoW.hermiteOf O)
          (tupleDataOf (tupDataOf K (mtabData K))))) :=
  codeData_step5Code K G G' (mtabSpec K G G')

end Step5TuplesW

end SingleExponentialLIP.WordRAM
