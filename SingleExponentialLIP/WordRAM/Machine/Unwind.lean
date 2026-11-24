import SingleExponentialLIP.WordRAM.Machine.ShellCo

/-!
# The backward pass of Algorithm 1.1 on the word RAM (Theorem 2 and Lemma 3)

The lattice step of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* ends with the backward pass (lines 15–19): starting from the
zero-rank coset `T_t = {id₀}`, it lifts the answer through the finished levels
`(Cᵢ, Kᵢ,₀, Kᵢ,₁)` with **Lemma 3** (Lifting through a shortest span), each lift being
**Theorem 2** (Filtering by a lattice) applied to the orthogonal product of the shell coset `Cᵢ`
and the answer of the deeper levels, with the relevant vectors of **Lemma 2** ([MV13]). At Level F
these are `relevantOf`, `latticeFilterF`, `liftF` (`Algorithm/LatticeFilter.lean`) and
`latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n'))` (`Algorithm/Machine.lean`). This
file implements them on the word RAM (Level W), refining them exactly (the same outputs, for all
inputs meeting the representation predicates), and packages the result as the parameter
`LatticeCoW.UnwindCode R PF VO G G'` of the lattice-step transitions of
`WordRAM/Machine/LatticeCo.lean`, which thereby stops being a parameter (`latticeTransitionCode`,
`coRepLatticeTransitionCode`).

The called programs are `RelevantW` with a cited program `CV : VoronoiCode VO` of [MV13],
`ShellCoW.SingletonsW`, `ProdW` and `WithRepW` (`Groups/CosetOps.lean`), and the point filter
`P : ShellCoW.PointFilterCode PF` (Corollary 1, a parameter with its own contract), bundled as
`Codes PF VO`. No Hermite oracle is involved: the backward pass needs no `SquareHNFCode` (it
enters only through the rest of the lattice step, in `latticeTransitionCode`).

## Programs

All run on the registers `Fin (zone K + 40)`; the called programs share the bank below `zone K`
(`bRel`, `bSing`, `bProd`, `bPF`, `bWith`, all `Fin.castLE`).

* `rel1`/`relAt`: the relevant vectors `relevantOf VO M L` (`RelevantW` at the height
  `sideH M L`); `sing1`/`singAt`: the singleton records `singletonRecords X`; `prod1`: the
  orthogonal product `C₁.prod C₂`; `pf1`: the point filter `PF.run G G' C X Y`; `with1`:
  `C.withRep r gs`.
* `noneRec`, `someRec`, `zeroRec`: the answers `none`, `some C` and `some (zeroRankCosetF n n')`
  (`OptCosetAt`; the zero-rank coset from the dimensions `n`, `n'` read from `G`, `G'`).
* `filt` (**Theorem 2**, `latticeFilterF`): the relevant vectors of both lattices, their singleton
  records, the point filter, and on success the coset with the filtered data.
* `lift` (**Lemma 3**, `liftF` on two nonempty factors): the product, then `filt`.
* `body` (one level: `liftF PF VO G G' (some e.1) r e.2.1 e.2.2`): nothing on `r = none`, otherwise
  the loads from the level and the answer and `lift`; `loop`: `body` along the linked list of
  levels (`LatticeCoW.AccAt`); `program`: the setup, `zeroRec` and `loop`.

## Main results

* `rel1_exec`, `filt_exec`, `lift_exec`, `body_exec`, `loop_exec`: the refinements of `relevantOf`,
  `latticeFilterF`, `liftF` (on two nonempty factors, then on any answer of the deeper levels) and
  `latticeCoUnwind` (from any answer).
* **`program_exec`**: the contract `LatticeCoW.UnwindCode.exec` (`CitedRun` form) for shared
  representations `R` meeting `ShellCoW.Compat`.
* **`unwindCode hR CV P : LatticeCoW.UnwindCode R PF VO G G'`** and `coRepUnwindCode` for
  `LatticeCoW.coRep G G'`; `latticeTransitionCode`, `coRepLatticeTransitionCode`: the lattice-step
  transitions `LatticeCoW.transitionCode` with this backward pass.
* The bounds, each bounding both the instructions and the cells allocated, at the actual
  arguments: `time K G G' w acc = loopTime K G G' w acc (some (zeroRankCosetF n n')) + 50`, where
  `loopTime` charges each level `e = (C₁, B, B')` its `levelCost` at the answer `r` reached before
  it: `10` on `none`, and on `some C` the product `ShellCoW.prodCost C₁ C` plus
  `filtCost (C₁.prod C) B B'` plus `20`, with `filtCost C B B' = relCost G B + relCost G' B' +
  singCost |relevantOf VO G B| + singCost |relevantOf VO G' B'| + P.time w G G' C X Y + 100`
  (`X`, `Y` the singleton records). `time_eq_sum` writes `time` as a sum over the levels, at the
  intermediate answers `answers` (`getElem_answers`: the backward pass on the prefixes).
  Closed forms: `relCost_le` (twice the [MV13] contract bound at the actual call argument plus the
  polynomial parts of `RelevantW`), `length_relevantOf_le` and `singCost_relevantOf_le` (at most
  `2 (2^r - 1)` relevant vectors), `prodCost_le`, `filtCost_le`.

## Notes

* Hazard of shared cited outputs (`docs/BIGNUM_BRIEF.md`): every record (the zero-rank answer, the
  singleton records, the coset with the filtered data, the answers) is written at the frontier
  after the called programs of its stage and never modified afterwards; no cell is reserved across
  a call.
* `LatticeCoW.AccAt` carries the linear independence of the level bases and `LatticeCoW.EnvAt` the
  positive definiteness of `G`, `G'`, which is what `RelevantW` and the point filter need; no
  other invariant (in particular no validity of the cosets) is used.
* Uniform bounds are not derived here. They need (i) a bound on the number of levels (at most the
  block rank `D`, which the lattice step's state records but `AccAt` does not); (ii) uniform
  heights of the level bases (Lemma 20) with the [MV13] call sizes of `Cost/CallSizes.lean` and the
  monotonicity of `RelevantW.time`, `RelevantW.alloc` in the height (`CostMono.lean`); (iii) bounds
  on the intermediate cosets (rank, number of generators, heights) and on the point filter's time
  at them, which the contract `ShellCoW.PointFilterCode` (arbitrary time function, no bound on the
  size of its output) does not provide.
* No Level-F definition was changed.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace UnwindW

open Algorithm

variable {n n' : ℕ}

/-! ### The called programs and the register file -/

/-- **The programs called by the backward pass**: the cited program `CV` of [MV13] (the relevant
vectors, Lemma 2) and the point filter `P` (Corollary 1). -/
structure Codes (PF : PointFilter) (VO : VoronoiOracle) where
  /-- The cited program of [MV13]. -/
  CV : VoronoiCode VO
  /-- The point filter. -/
  P : ShellCoW.PointFilterCode PF

variable {PF : PointFilter} {VO : VoronoiOracle}

/-- The bank of the called programs: registers `0, …, zone K - 1` (each called program runs in a
prefix of it, through `Fin.castLE`). -/
def zone (K : Codes PF VO) : ℕ := K.CV.r + K.P.r + 200

/-! The registers `z, …, z + 11` are kept by every phase (`pa` … `dn2`), the register `z + 12`
(`pp`) by everything inside one level, the registers `z + 16, …, z + 20` by the lattice filter;
the registers from `z + 24` on are scratch. -/

/-- Input: the address of the finished levels (`AccAt`; preserved). -/
abbrev pa {z : ℕ} : Fin (z + 40) := ⟨z, by omega⟩
/-- The address of the environment (preserved). -/
abbrev env {z : ℕ} : Fin (z + 40) := ⟨z + 1, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 40) := ⟨z + 2, by omega⟩
/-- The half width `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 40) := ⟨z + 3, by omega⟩
/-- The address of `G`. -/
abbrev pg1 {z : ℕ} : Fin (z + 40) := ⟨z + 4, by omega⟩
/-- The address of `G'`. -/
abbrev pg2 {z : ℕ} : Fin (z + 40) := ⟨z + 5, by omega⟩
/-- Constant zero. -/
abbrev cZero {z : ℕ} : Fin (z + 40) := ⟨z + 6, by omega⟩
/-- Constant one. -/
abbrev cOne {z : ℕ} : Fin (z + 40) := ⟨z + 7, by omega⟩
/-- Constant two. -/
abbrev cTwo {z : ℕ} : Fin (z + 40) := ⟨z + 8, by omega⟩
/-- Constant three. -/
abbrev cThree {z : ℕ} : Fin (z + 40) := ⟨z + 9, by omega⟩
/-- The dimension `n` (the number of rows of `G`). -/
abbrev dn1 {z : ℕ} : Fin (z + 40) := ⟨z + 10, by omega⟩
/-- The dimension `n'` (the number of rows of `G'`). -/
abbrev dn2 {z : ℕ} : Fin (z + 40) := ⟨z + 11, by omega⟩
/-- The address of the current level (the rest of the linked list). -/
abbrev pp {z : ℕ} : Fin (z + 40) := ⟨z + 12, by omega⟩
/-- The address of the coset `C₁` of a level. -/
abbrev pc1 {z : ℕ} : Fin (z + 40) := ⟨z + 16, by omega⟩
/-- The address of the coset `C₂` of the answer so far. -/
abbrev pc2 {z : ℕ} : Fin (z + 40) := ⟨z + 17, by omega⟩
/-- The address of the source basis `B` of a level. -/
abbrev pb1 {z : ℕ} : Fin (z + 40) := ⟨z + 18, by omega⟩
/-- The address of the target basis `B'` of a level. -/
abbrev pb2 {z : ℕ} : Fin (z + 40) := ⟨z + 19, by omega⟩
/-- The address of the product `C₁.prod C₂`. -/
abbrev pcP {z : ℕ} : Fin (z + 40) := ⟨z + 20, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (z + 40) := ⟨z + 24, by omega⟩
/-- Output: the address of the answer. -/
abbrev res {z : ℕ} : Fin (z + 40) := ⟨z + 25, by omega⟩
/-- The address of the answer so far (`OptCosetAt`). -/
abbrev cur {z : ℕ} : Fin (z + 40) := ⟨z + 26, by omega⟩
/-- The address of the relevant vectors of the source lattice. -/
abbrev pv1 {z : ℕ} : Fin (z + 40) := ⟨z + 27, by omega⟩
/-- The address of the relevant vectors of the target lattice. -/
abbrev pv2 {z : ℕ} : Fin (z + 40) := ⟨z + 28, by omega⟩
/-- The address of the source singleton records. -/
abbrev prX {z : ℕ} : Fin (z + 40) := ⟨z + 29, by omega⟩
/-- The address of the target singleton records. -/
abbrev prY {z : ℕ} : Fin (z + 40) := ⟨z + 30, by omega⟩
/-- The address of the output of the point filter. -/
abbrev pfo {z : ℕ} : Fin (z + 40) := ⟨z + 31, by omega⟩
/-- The address of the filtered coset. -/
abbrev pcW {z : ℕ} : Fin (z + 40) := ⟨z + 32, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 40) := ⟨z + 33, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 40) := ⟨z + 34, by omega⟩
/-- Scratch. -/
abbrev l1 {z : ℕ} : Fin (z + 40) := ⟨z + 35, by omega⟩
/-- Argument of `rel1`: the address of a Gram matrix. -/
abbrev sg {z : ℕ} : Fin (z + 40) := ⟨z + 36, by omega⟩
/-- Argument of `rel1` and `sing1`: the address of a list of vectors. -/
abbrev sb {z : ℕ} : Fin (z + 40) := ⟨z + 37, by omega⟩
/-- Output of `rel1` and `sing1`. -/
abbrev so {z : ℕ} : Fin (z + 40) := ⟨z + 38, by omega⟩

/-! ### Banks -/

section Banks

/-- A bank register below `zone` is not a register of this file. -/
theorem castLE_ne_of_le {k N : ℕ} {h : k ≤ N + 40} (hk : k ≤ N) (i : Fin k) {q : Fin (N + 40)}
    (hq : N ≤ (q : ℕ)) : Fin.castLE h i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The bank of `RelevantW`. -/
def bRel (K : Codes PF VO) : Fin (K.CV.r + 160) → Fin (zone K + 40) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `SingletonsW`. -/
def bSing (K : Codes PF VO) : Fin 16 → Fin (zone K + 40) := Fin.castLE (by unfold zone; omega)
/-- The bank of `ProdW`. -/
def bProd (K : Codes PF VO) : Fin 56 → Fin (zone K + 40) := Fin.castLE (by unfold zone; omega)
/-- The bank of the point filter. -/
def bPF (K : Codes PF VO) : Fin K.P.r → Fin (zone K + 40) := Fin.castLE (by unfold zone; omega)
/-- The bank of `WithRepW`. -/
def bWith (K : Codes PF VO) : Fin 8 → Fin (zone K + 40) := Fin.castLE (by unfold zone; omega)

/-- The bank `bRel` is injective. -/
theorem bRel_injective (K : Codes PF VO) : (bRel K).Injective := Fin.castLE_injective _
/-- The bank `bSing` is injective. -/
theorem bSing_injective (K : Codes PF VO) : (bSing K).Injective := Fin.castLE_injective _
/-- The bank `bProd` is injective. -/
theorem bProd_injective (K : Codes PF VO) : (bProd K).Injective := Fin.castLE_injective _
/-- The bank `bPF` is injective. -/
theorem bPF_injective (K : Codes PF VO) : (bPF K).Injective := Fin.castLE_injective _
/-- The bank `bWith` is injective. -/
theorem bWith_injective (K : Codes PF VO) : (bWith K).Injective := Fin.castLE_injective _

/-- The registers from `zone` on lie outside the bank of `RelevantW`. -/
theorem bRel_ne (K : Codes PF VO) (i : Fin (K.CV.r + 160)) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bRel K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `SingletonsW`. -/
theorem bSing_ne (K : Codes PF VO) (i : Fin 16) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bSing K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `ProdW`. -/
theorem bProd_ne (K : Codes PF VO) (i : Fin 56) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bProd K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of the point filter. -/
theorem bPF_ne (K : Codes PF VO) (i : Fin K.P.r) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bPF K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `WithRepW`. -/
theorem bWith_ne (K : Codes PF VO) (i : Fin 8) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bWith K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq

/-- A register below `z + k` is not the register `z + k`. -/
theorem ne_reg_of_lt {z k : ℕ} {hk : z + k < z + 40} {j : Fin (z + 40)} (hj : (j : ℕ) < z + k) :
    j ≠ ⟨z + k, hk⟩ := fun h => by
  rw [h] at hj
  exact lt_irrefl _ hj

end Banks

/-! ### Costs of the called programs -/

section Costs

/-- The instruction bound (and allocation) of `rel1` on `(M, L)`: `RelevantW` at the height
`sideH M L` (the largest height of an entry of `M` or `L`). -/
def relCost (CV : VoronoiCode VO) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (L : List (Vec m)) : ℕ :=
  RelevantW.time CV M L (LatticeCoW.sideH M L) + RelevantW.alloc CV M L (LatticeCoW.sideH M L) + 20

/-- The instruction bound (and allocation) of `filt` (Theorem 2) on the coset `C` and the bases
`B`, `B'`: the relevant vectors of both lattices (`relCost`), their singleton records
(`ShellCoW.singCost`), the point filter's bound at the actual inputs, and `100` for the glue, the
coset with the filtered data and the answer record. -/
def filtCost (K : Codes PF VO) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (w : ℕ) (C : CosetF n n') (B : List (Vec n)) (B' : List (Vec n')) : ℕ :=
  relCost K.CV G B + relCost K.CV G' B' + ShellCoW.singCost (relevantOf VO G B).length +
    ShellCoW.singCost (relevantOf VO G' B').length +
    K.P.time w G G' C (singletonRecords (relevantOf VO G B))
      (singletonRecords (relevantOf VO G' B')) + 100

/-- The instruction bound (and allocation) of `lift` (Lemma 3 for two nonempty factors): the
orthogonal product (`ShellCoW.prodCost`) and `filt` on it. -/
def liftCost (K : Codes PF VO) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (w : ℕ) (C₁ C₂ : CosetF n n') (B : List (Vec n)) (B' : List (Vec n')) : ℕ :=
  ShellCoW.prodCost C₁ C₂ + filtCost K G G' w (C₁.prod C₂) B B'

/-- The instruction bound (and allocation) of one level `e = (C₁, B, B')` of the backward pass,
for the answer `r` of the deeper levels: `10` if `r = none`, otherwise `lift` plus `20`. -/
def levelCost (K : Codes PF VO) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (w : ℕ) (e : CosetF n n' × List (Vec n) × List (Vec n')) : Option (CosetF n n') → ℕ
  | none => 10
  | some C => liftCost K G G' w e.1 C e.2.1 e.2.2 + 20

/-- The instruction bound (and allocation) of the loop over the finished levels, from the answer
`r`: each level at the answer reached before it, plus `2` per test of the loop condition. -/
def loopTime (K : Codes PF VO) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (w : ℕ) : List (CosetF n n' × List (Vec n) × List (Vec n')) → Option (CosetF n n') → ℕ
  | [], _ => 2
  | e :: acc, r => levelCost K G G' w e r +
      loopTime K G G' w acc (liftF PF VO G G' (some e.1) r e.2.1 e.2.2) + 2

/-- **The instruction bound** (and allocation) of the backward pass over the finished levels
`acc`: the loop from the zero-rank answer, plus `50` for the setup and the zero-rank coset. -/
def time (K : Codes PF VO) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (w : ℕ) (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) : ℕ :=
  loopTime K G G' w acc (some (zeroRankCosetF n n')) + 50

end Costs

/-! ### The called programs in their banks -/

section Called

/-- **The relevant vectors** (`RelevantW`) of the lattice with the basis at `sb`, for the Gram
matrix at `sg`; result in `so`. -/
def rel1 (K : Codes PF VO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bRel K (RelevantW.pg K.CV)) sg)) <|
  .seq (.op (.copy (bRel K (RelevantW.pb K.CV)) sb)) <|
  .seq (.op (.copy (bRel K (RelevantW.beta K.CV)) beta)) <|
  .seq (.op (.copy (bRel K (RelevantW.half K.CV)) half)) <|
  .seq (.op (.copy (bRel K (RelevantW.frontier K.CV)) frontier)) <|
  .seq ((RelevantW.program K.CV).rename (bRel K)) <|
  .seq (.op (.copy so (bRel K (RelevantW.res K.CV)))) <|
  .op (.copy frontier (bRel K (RelevantW.frontier K.CV)))

/-- **The relevant vectors on the word RAM** (`relevantOf`, Lemma 2): for a positive definite Gram
matrix `M` at `sg` (`MatAt`) and a linearly independent list `L` at `sb` (`VecListAt`) below the
frontier `f`, `rel1` leaves `relevantOf VO M L` at `so` (`VecListAt`), within `relCost K.CV M L`
instructions and cells; memory below `f` and the registers from `zone` on other than `so` and the
frontier are unchanged. -/
theorem rel1_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)} {f : ℕ} (hM : M.PosDef)
    (hL : LinearIndependent ℚ L.get) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs sg) M f) (hpb : VecListAt w x.mem (x.regs sb) L.get f)
    (hfit : Fits w (f + relCost K.CV M L)) :
    ∃ y, ExecWithin w (rel1 K) x y (relCost K.CV M L) ∧
      VecListAt w y.mem (y.regs so) (relevantOf VO M L).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + relCost K.CV M L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ so → j ≠ frontier → y.regs j = x.regs j := by
  have hT : relCost K.CV M L = RelevantW.time K.CV M L (LatticeCoW.sideH M L) +
      RelevantW.alloc K.CV M L (LatticeCoW.sideH M L) + 20 := rfl
  have hGH : ∀ i j, ht (M i j) ≤ LatticeCoW.sideH M L := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hLH : ∀ v ∈ L, ∀ j, ht (v j) ≤ LatticeCoW.sideH M L := htPts_le_iff.1 (le_max_right _ _)
  have o₁ : ∀ i, bRel K i ≠ beta := fun i => bRel_ne K i (by simp)
  have o₂ : ∀ i, bRel K i ≠ half := fun i => bRel_ne K i (by simp)
  have o₃ : ∀ i, bRel K i ≠ frontier := fun i => bRel_ne K i (by simp)
  have o₄ : ∀ i, bRel K i ≠ so := fun i => bRel_ne K i (by simp)
  have o₅ : ∀ i, bRel K i ≠ sb := fun i => bRel_ne K i (by simp)
  have o₆ : ∀ i, bRel K i ≠ sg := fun i => bRel_ne K i (by simp)
  have hinj := bRel_injective K
  have u₁ : ((RelevantW.pg K.CV : Fin (K.CV.r + 160)) : ℕ) = K.CV.r + 144 := rfl
  have u₂ : ((RelevantW.pb K.CV : Fin (K.CV.r + 160)) : ℕ) = K.CV.r + 145 := rfl
  have u₃ : ((RelevantW.beta K.CV : Fin (K.CV.r + 160)) : ℕ) = K.CV.r + 146 := rfl
  have u₄ : ((RelevantW.half K.CV : Fin (K.CV.r + 160)) : ℕ) = K.CV.r + 147 := rfl
  have u₅ : ((RelevantW.frontier K.CV : Fin (K.CV.r + 160)) : ℕ) = K.CV.r + 148 := rfl
  have u₆ : ((RelevantW.res K.CV : Fin (K.CV.r + 160)) : ℕ) = K.CV.r + 149 := rfl
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs sg = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs sb = p := ⟨_, rfl⟩
  rw [hPG] at hpg
  rw [hPB] at hpb
  unfold rel1
  wram_exec [hPG, hPB, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bRel K (RelevantW.pg K.CV)) = PG := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bRel K (RelevantW.pb K.CV)) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bRel K (RelevantW.beta K.CV)) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bRel K (RelevantW.half K.CV)) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bRel K (RelevantW.frontier K.CV)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bRel_ne K (RelevantW.pg K.CV) hq
    have n₂ := bRel_ne K (RelevantW.pb K.CV) hq
    have n₃ := bRel_ne K (RelevantW.beta K.CV) hq
    have n₄ := bRel_ne K (RelevantW.half K.CV) hq
    have n₅ := bRel_ne K (RelevantW.frontier K.CV) hq
    subst hx₁; wram_simp
  wram_call (RelevantW.exec K.CV hw (x₁.comap (bRel K)) hM hL hGH hLH a₃ a₄ a₅
    (by show MatAt w x₁.mem (x₁.regs (bRel K (RelevantW.pg K.CV))) M f
        rw [a₁, em₁]; exact hpg)
    (by show VecListAt w x₁.mem (x₁.regs (bRel K (RelevantW.pb K.CV))) L.get f
        rw [a₂, em₁]; exact hpb)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bRel_injective K) with y₁ ⟨⟨hV₁, hF0₁, hF₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₁.regs (bRel K (RelevantW.res K.CV)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bRel K (RelevantW.frontier K.CV)) = F := ⟨_, rfl⟩
  rw [hPS, hF₁r] at hV₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bRel_ne K j hq).trans (g₁ q hq)
  wram_exec [hPS, hF₁r]
  refine ⟨by wram_simp; exact hV₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The singleton records** (`SingletonsW`) of the list at `sb`; result in `so`. -/
def sing1 (K : Codes PF VO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bSing K ShellCoW.SingletonsW.px) sb)) <|
  .seq (.op (.copy (bSing K ShellCoW.SingletonsW.frontier) frontier)) <|
  .seq (ShellCoW.SingletonsW.program.rename (bSing K)) <|
  .seq (.op (.copy so (bSing K ShellCoW.SingletonsW.res))) <|
  .op (.copy frontier (bSing K ShellCoW.SingletonsW.frontier))

/-- **The singleton records on the word RAM**: `sing1` leaves `singletonRecords X`
(`RecordListAt`) at `so`, within `singCost |X|` instructions and cells. -/
theorem sing1_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {m f : ℕ}
    {X : List (Vec m)} (hf : x.regs frontier = f) (hX : VecListAt w x.mem (x.regs sb) X.get f)
    (hfit : Fits w (f + ShellCoW.singCost X.length)) :
    ∃ y, ExecWithin w (sing1 K) x y (ShellCoW.singCost X.length) ∧
      ShellCoW.RecordListAt w y.mem (y.regs so) (singletonRecords X) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.singCost X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ so → j ≠ frontier → y.regs j = x.regs j := by
  have hT : ShellCoW.singCost X.length = ShellCoW.SingletonsW.time X.length +
      ShellCoW.SingletonsW.alloc X.length + 10 := rfl
  have o₁ : ∀ i, bSing K i ≠ frontier := fun i => bSing_ne K i (by simp)
  have o₂ : ∀ i, bSing K i ≠ so := fun i => bSing_ne K i (by simp)
  have o₃ : ∀ i, bSing K i ≠ sb := fun i => bSing_ne K i (by simp)
  have hinj := bSing_injective K
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs sb = p := ⟨_, rfl⟩
  rw [hPL] at hX
  unfold sing1
  wram_exec [hPL, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSing K ShellCoW.SingletonsW.px) = PL := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSing K ShellCoW.SingletonsW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSing_ne K ShellCoW.SingletonsW.px hq
    have n₂ := bSing_ne K ShellCoW.SingletonsW.frontier hq
    subst hx₁; wram_simp
  wram_call (ShellCoW.SingletonsW.exec hw (x₁.comap (bSing K)) a₂
    (by show VecListAt w x₁.mem (x₁.regs (bSing K ShellCoW.SingletonsW.px)) _ f
        rw [a₁, em₁]; exact hX)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bSing_injective K) with y₁ ⟨⟨hres₁, hrec₁, hfr₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSing K ShellCoW.SingletonsW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁r] at hrec₁ hfr₁
  have hfr : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSing_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁, hF₁r]
  refine ⟨by wram_simp; exact hrec₁, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun j hj e₁ e₂ => by wram_simp; exact hfr j hj⟩

/-- **The orthogonal product** (`ProdW`) of the cosets at `pc1`, `pc2`; result in `pcP`. -/
def prod1 (K : Codes PF VO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bProd K ProdW.pc1) pc1)) <|
  .seq (.op (.copy (bProd K ProdW.pc2) pc2)) <|
  .seq (.op (.copy (bProd K ProdW.frontier) frontier)) <|
  .seq (ProdW.program.rename (bProd K)) <|
  .seq (.op (.copy pcP (bProd K ProdW.res))) <|
  .op (.copy frontier (bProd K ProdW.frontier))

/-- **The orthogonal product on the word RAM**: `prod1` leaves `C₁.prod C₂` (`CosetAt`) at
`pcP`, within `prodCost C₁ C₂` instructions and cells. -/
theorem prod1_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {f : ℕ}
    {C₁ C₂ : CosetF n n'} (hf : x.regs frontier = f) (hC₁ : CosetAt w x.mem (x.regs pc1) C₁ f)
    (hC₂ : CosetAt w x.mem (x.regs pc2) C₂ f) (hfit : Fits w (f + ShellCoW.prodCost C₁ C₂)) :
    ∃ y, ExecWithin w (prod1 K) x y (ShellCoW.prodCost C₁ C₂) ∧
      CosetAt w y.mem (y.regs pcP) (C₁.prod C₂) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.prodCost C₁ C₂ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ pcP → j ≠ frontier →
        y.regs j = x.regs j := by
  have hT : ShellCoW.prodCost C₁ C₂ = ProdW.time C₁.d C₂.d C₁.gens.length C₂.gens.length +
      ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) + 10 := rfl
  have o₁ : ∀ i, bProd K i ≠ pc1 := fun i => bProd_ne K i (by simp)
  have o₂ : ∀ i, bProd K i ≠ pc2 := fun i => bProd_ne K i (by simp)
  have o₃ : ∀ i, bProd K i ≠ frontier := fun i => bProd_ne K i (by simp)
  have o₄ : ∀ i, bProd K i ≠ pcP := fun i => bProd_ne K i (by simp)
  have hinj := bProd_injective K
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pc1 = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pc2 = p := ⟨_, rfl⟩
  rw [hPA] at hC₁
  rw [hPB] at hC₂
  unfold prod1
  wram_exec [hPA, hPB, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bProd K ProdW.pc1) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bProd K ProdW.pc2) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bProd K ProdW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bProd_ne K ProdW.pc1 hq
    have n₂ := bProd_ne K ProdW.pc2 hq
    have n₃ := bProd_ne K ProdW.frontier hq
    subst hx₁; wram_simp
  wram_call (ProdW.exec hw (x₁.comap (bProd K)) (C₁ := C₁) (C₂ := C₂) a₃
    (by show CosetAt w x₁.mem (x₁.regs (bProd K ProdW.pc1)) C₁ f
        rw [a₁, em₁]; exact hC₁)
    (by show CosetAt w x₁.mem (x₁.regs (bProd K ProdW.pc2)) C₂ f
        rw [a₂, em₁]; exact hC₂)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bProd_injective K) with y₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y₁.regs (bProd K ProdW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bProd K ProdW.frontier) = F := ⟨_, rfl⟩
  rw [hPP, hF₁r] at hP₁
  rw [hF₁r] at hfr₁
  have hfr₁' : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bProd_ne K j hq).trans (g₁ q hq)
  wram_exec [hPP, hF₁r]
  refine ⟨by wram_simp; exact hP₁, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁' j hj⟩

/-- **The point filter** (the code `K.P`) on `G`, `G'` at `pg1`, `pg2`, the coset at `pcP` and
the record lists at `prX`, `prY`; result in `pfo`. -/
def pf1 (K : Codes PF VO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bPF K K.P.pg) pg1)) <|
  .seq (.op (.copy (bPF K K.P.pg') pg2)) <|
  .seq (.op (.copy (bPF K K.P.pc) pcP)) <|
  .seq (.op (.copy (bPF K K.P.px) prX)) <|
  .seq (.op (.copy (bPF K K.P.py) prY)) <|
  .seq (.op (.copy (bPF K K.P.beta) beta)) <|
  .seq (.op (.copy (bPF K K.P.half) half)) <|
  .seq (.op (.copy (bPF K K.P.frontier) frontier)) <|
  .seq (K.P.code.rename (bPF K)) <|
  .seq (.op (.copy pfo (bPF K K.P.res))) <|
  .op (.copy frontier (bPF K K.P.frontier))

/-- **The point filter on the word RAM**: `pf1` leaves `PF.run G G' C X Y` (`OptRepGensAt`) at
`pfo`, within `K.P.time w G G' C X Y + 20` instructions and cells. -/
theorem pf1_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hC : CosetAt w x.mem (x.regs pcP) C f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs prX) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs prY) Y f)
    (hfit : Fits w (f + K.P.time w G G' C X Y + 20)) :
    ∃ y, ExecWithin w (pf1 K) x y (K.P.time w G G' C X Y + 20) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs pfo) (PF.run G G' C X Y) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.P.time w G G' C X Y + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ pfo → j ≠ frontier →
        y.regs j = x.regs j := by
  have hnd := K.P.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩, ⟨e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅⟩,
    ⟨e₁₆, e₁₇, e₁₈, e₁₉, e₂₀, e₂₁⟩, ⟨e₂₂, e₂₃, e₂₄, e₂₅, e₂₆⟩, ⟨e₂₇, e₂₈, e₂₉, e₃₀⟩,
    ⟨e₃₁, e₃₂, e₃₃⟩, ⟨e₃₄, e₃₅⟩, e₃₆⟩ := hnd
  have o₁ : ∀ i, bPF K i ≠ pg1 := fun i => bPF_ne K i (by simp)
  have o₂ : ∀ i, bPF K i ≠ pg2 := fun i => bPF_ne K i (by simp)
  have o₃ : ∀ i, bPF K i ≠ pcP := fun i => bPF_ne K i (by simp)
  have o₄ : ∀ i, bPF K i ≠ prX := fun i => bPF_ne K i (by simp)
  have o₅ : ∀ i, bPF K i ≠ prY := fun i => bPF_ne K i (by simp)
  have o₆ : ∀ i, bPF K i ≠ beta := fun i => bPF_ne K i (by simp)
  have o₇ : ∀ i, bPF K i ≠ half := fun i => bPF_ne K i (by simp)
  have o₈ : ∀ i, bPF K i ≠ frontier := fun i => bPF_ne K i (by simp)
  have o₉ : ∀ i, bPF K i ≠ pfo := fun i => bPF_ne K i (by simp)
  have hinj := bPF_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pcP = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs prX = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs prY = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpg'
  rw [hP3] at hC
  rw [hP4] at hX
  rw [hP5] at hY
  unfold pf1
  wram_exec [hP1, hP2, hP3, hP4, hP5, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bPF K K.P.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bPF K K.P.pg') = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bPF K K.P.pc) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bPF K K.P.px) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bPF K K.P.py) = P5 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bPF K K.P.beta) = radix w := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bPF K K.P.half) = w / 2 := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bPF K K.P.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bPF_ne K K.P.pg hq
    have m₂ := bPF_ne K K.P.pg' hq
    have m₃ := bPF_ne K K.P.pc hq
    have m₄ := bPF_ne K K.P.px hq
    have m₅ := bPF_ne K K.P.py hq
    have m₆ := bPF_ne K K.P.beta hq
    have m₇ := bPF_ne K K.P.half hq
    have m₈ := bPF_ne K K.P.frontier hq
    subst hx₁; wram_simp
  wram_call ((K.P.exec (x₁.comap (bPF K)) (G := G) (G' := G') (C := C) (X := X) (Y := Y) hw
    a₆ a₇ a₈ hG hG'
    (by show MatAt w x₁.mem (x₁.regs (bPF K K.P.pg)) G f
        rw [a₁, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bPF K K.P.pg')) G' f
        rw [a₂, em₁]; exact hpg')
    (by show CosetAt w x₁.mem (x₁.regs (bPF K K.P.pc)) C f
        rw [a₃, em₁]; exact hC)
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bPF K K.P.px)) X f
        rw [a₄, em₁]; exact hX)
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bPF K K.P.py)) Y f
        rw [a₅, em₁]; exact hY)
    (hfit.of_le (by omega))).rename (bPF_injective K))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bPF K K.P.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bPF K K.P.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bPF_ne K j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The coset with the filtered data** (`WithRepW`): `C.withRep r gs` for the coset at `pcP`
and the output `some (r, gs)` of the point filter at `pfo`; result in `pcW`. -/
def with1 (K : Codes PF VO) : Code .standard (zone K + 40) :=
  .seq (.op (.bin .add ta pfo cOne)) <| .seq (.op (.load ta ta)) <|
  .seq (.op (.bin .add tb pfo cTwo)) <| .seq (.op (.load tb tb)) <|
  .seq (.op (.copy (bWith K WithRepW.pc) pcP)) <|
  .seq (.op (.copy (bWith K WithRepW.pr) ta)) <|
  .seq (.op (.copy (bWith K WithRepW.pg) tb)) <|
  .seq (.op (.copy (bWith K WithRepW.frontier) frontier)) <|
  .seq (WithRepW.program.rename (bWith K)) <|
  .seq (.op (.copy pcW (bWith K WithRepW.res))) <|
  .op (.copy frontier (bWith K WithRepW.frontier))

/-- **The coset with the filtered data on the word RAM**: `with1` leaves `C.withRep r gs`
(`CosetAt`) at `pcW`, within `30` instructions and `4` cells. -/
theorem with1_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {f : ℕ}
    {C : CosetF n n'} {r : Fin C.d → Vec n'} {gs : List (GL (Fin C.d) ℤ)}
    (hf : x.regs frontier = f) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hC : CosetAt w x.mem (x.regs pcP) C f)
    (ho : ShellCoW.OptRepGensAt w x.mem (x.regs pfo) (some (r, gs)) f) (hfit : Fits w (f + 4)) :
    ∃ y, ExecWithin w (with1 K) x y 30 ∧
      CosetAt w y.mem (y.regs pcW) (C.withRep r gs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 4 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ ta → j ≠ tb → j ≠ pcW → j ≠ frontier →
        y.regs j = x.regs j := by
  have _ := hw
  have hwa : WithRepW.alloc = 4 := rfl
  have o₁ : ∀ i, bWith K i ≠ pcP := fun i => bWith_ne K i (by simp)
  have o₂ : ∀ i, bWith K i ≠ ta := fun i => bWith_ne K i (by simp)
  have o₃ : ∀ i, bWith K i ≠ tb := fun i => bWith_ne K i (by simp)
  have o₄ : ∀ i, bWith K i ≠ frontier := fun i => bWith_ne K i (by simp)
  have o₅ : ∀ i, bWith K i ≠ pcW := fun i => bWith_ne K i (by simp)
  have hinj := bWith_injective K
  obtain ⟨PO, hPO⟩ : ∃ p, x.regs pfo = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pcP = p := ⟨_, rfl⟩
  rw [hPO] at ho
  rw [hPC] at hC
  obtain ⟨hp3, -, hr, hg⟩ := ho
  have fP1 : Fits w (PO + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (PO + 2) := hfit.of_le (by omega)
  unfold with1
  wram_exec [hPO, hPC, h1, h2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bWith K WithRepW.pc) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bWith K WithRepW.pr) = x.mem (PO + 1) := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bWith K WithRepW.pg) = x.mem (PO + 2) := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bWith K WithRepW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → q ≠ ta → q ≠ tb →
      x₁.regs q = x.regs q := by
    intro q hq e₁ e₂
    have n₁ := bWith_ne K WithRepW.pc hq
    have n₂ := bWith_ne K WithRepW.pr hq
    have n₃ := bWith_ne K WithRepW.pg hq
    have n₄ := bWith_ne K WithRepW.frontier hq
    subst hx₁; wram_simp
  wram_call (WithRepW.exec (x₁.comap (bWith K)) (C := C) (r := r) (gs := gs) a₄
    (by show CosetAt w x₁.mem (x₁.regs (bWith K WithRepW.pc)) C f
        rw [a₁, em₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bWith K WithRepW.pr)) r f
        rw [a₂, em₁]; exact hr)
    (by show GLListAt w x₁.mem (x₁.regs (bWith K WithRepW.pg)) gs f
        rw [a₃, em₁]; exact hg)
    (by rw [hwa]; exact hfit))
    renamed (bWith_injective K) with y₁ ⟨⟨hres₁, hC₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  rw [hwa] at hfr₁
  rw [hfr₁] at hC₁
  have hfr₁' : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → q ≠ ta → q ≠ tb →
      y₁.regs q = x.regs q :=
    fun q hq e₁ e₂ => (hout₁ q fun j => bWith_ne K j hq).trans (g₁ q hq e₁ e₂)
  wram_exec [hres₁, hfr₁]
  refine ⟨by wram_simp; exact hC₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ e₄ => by wram_simp; exact hfr₁' j hj e₁ e₂⟩

/-- `rel1` on the Gram matrix at `rg` and the basis at `rb`, the result copied to `ro`. -/
def relAt (K : Codes PF VO) (rg rb ro : Fin (zone K + 40)) : Code .standard (zone K + 40) :=
  ram[ sg ← rg; sb ← rb; ⟪rel1 K⟫; ro ← so ]

/-- `relAt` leaves `relevantOf VO M L` at `ro`. -/
theorem relAt_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)} {f : ℕ} (rg rb ro : Fin (zone K + 40))
    (hrb : rb ≠ sg) (hro : ro ≠ frontier) (hM : M.PosDef) (hL : LinearIndependent ℚ L.get)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs rg) M f) (hpb : VecListAt w x.mem (x.regs rb) L.get f)
    (hfit : Fits w (f + relCost K.CV M L)) :
    ∃ y, ExecWithin w (relAt K rg rb ro) x y (relCost K.CV M L + 3) ∧
      VecListAt w y.mem (y.regs ro) (relevantOf VO M L).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + relCost K.CV M L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ sg → j ≠ sb → j ≠ so → j ≠ ro →
        j ≠ frontier → y.regs j = x.regs j := by
  unfold relAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 40), j ≠ sg → j ≠ sb → x₁.regs j = x.regs j := by
    intro j h₁ h₂; subst hx₁; wram_simp
  have esg : x₁.regs sg = x.regs rg := by subst hx₁; wram_simp
  have esb : x₁.regs sb = x.regs rb := by subst hx₁; wram_simp
  wram_call (rel1_exec K hw x₁ hM hL ((e₁ beta (by simp) (by simp)).trans hbeta)
    ((e₁ half (by simp) (by simp)).trans hhalf) ((e₁ frontier (by simp) (by simp)).trans hf)
    (by rw [esg, em₁]; exact hpg) (by rw [esb, em₁]; exact hpb) hfit)
    with y₁ ⟨hS, hF0, hF1, hm, hfr⟩
  wram_exec
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun j hj a₁ a₂ a₃ a₄ a₅ => ?_⟩
  · wram_simp [hro]; exact hS
  · wram_simp [hro]; exact hF0
  · wram_simp [hro]; exact hF1
  · wram_simp; rw [hm a ha, em₁]
  · wram_simp [a₄]; rw [hfr j hj a₃ a₅, e₁ j a₁ a₂]

/-- `sing1` on the list at `rb`, the result copied to `ro`. -/
def singAt (K : Codes PF VO) (rb ro : Fin (zone K + 40)) : Code .standard (zone K + 40) :=
  ram[ sb ← rb; ⟪sing1 K⟫; ro ← so ]

/-- `singAt` leaves `singletonRecords X` at `ro`. -/
theorem singAt_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {m f : ℕ}
    {X : List (Vec m)} (rb ro : Fin (zone K + 40)) (hro : ro ≠ frontier)
    (hf : x.regs frontier = f) (hX : VecListAt w x.mem (x.regs rb) X.get f)
    (hfit : Fits w (f + ShellCoW.singCost X.length)) :
    ∃ y, ExecWithin w (singAt K rb ro) x y (ShellCoW.singCost X.length + 2) ∧
      ShellCoW.RecordListAt w y.mem (y.regs ro) (singletonRecords X) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.singCost X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ sb → j ≠ so → j ≠ ro → j ≠ frontier →
        y.regs j = x.regs j := by
  unfold singAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 40), j ≠ sb → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  have esb : x₁.regs sb = x.regs rb := by subst hx₁; wram_simp
  wram_call (sing1_exec K hw x₁ ((e₁ frontier (by simp)).trans hf) (by rw [esb, em₁]; exact hX)
    hfit) with y₁ ⟨hS, hF0, hF1, hm, hfr⟩
  wram_exec
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun j hj a₁ a₂ a₃ a₄ => ?_⟩
  · wram_simp [hro]; exact hS
  · wram_simp [hro]; exact hF0
  · wram_simp [hro]; exact hF1
  · wram_simp; rw [hm a ha, em₁]
  · wram_simp [a₃]; rw [hfr j hj a₂ a₄, e₁ j a₁]

end Called

/-! ### Writing answers -/

section Records

/-- **The empty answer** `[0]` at the frontier `F`, its address in `cur`; the frontier moves to
`F + 2`. -/
def noneRec {z : ℕ} : Code .standard (z + 40) := ram[
  *frontier ← cZero; cur ← frontier; frontier ← frontier + cTwo ]

/-- `noneRec` writes the empty answer at the frontier `F`, within `3` instructions. -/
theorem noneRec_exec {w z : ℕ} (x : Data (z + 40)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs cZero = 0) (h2 : x.regs cTwo = 2) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w noneRec x y 3 ∧
      OptCosetAt w y.mem (y.regs cur) (none : Option (CosetF n n')) (y.regs frontier) ∧
      y.regs frontier = F + 2 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 40), j ≠ cur → j ≠ frontier → y.regs j = x.regs j := by
  unfold noneRec
  wram_exec [hF, h0, h2]
  refine ⟨⟨by wram_simp; omega, by wram_simp⟩, by wram_simp, fun a ha => by wram_simp,
    fun j a₁ a₂ => by wram_simp⟩

/-- **A nonempty answer** `[1, →C]` at the frontier `F` for the coset at `pcW`, its address in
`cur`; the frontier moves to `F + 2`. -/
def someRec {z : ℕ} : Code .standard (z + 40) := ram[
  *frontier ← cOne; ta ← frontier + cOne; *ta ← pcW; cur ← frontier; frontier ← frontier + cTwo ]

/-- `someRec` writes the answer `some C` at the frontier `F`, within `5` instructions. -/
theorem someRec_exec {w z : ℕ} (x : Data (z + 40)) {F : ℕ} {C : CosetF n n'}
    (hF : x.regs frontier = F) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hC : CosetAt w x.mem (x.regs pcW) C F) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w someRec x y 5 ∧
      OptCosetAt w y.mem (y.regs cur) (some C) (y.regs frontier) ∧
      y.regs frontier = F + 2 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 40), j ≠ ta → j ≠ cur → j ≠ frontier → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pcW = p := ⟨_, rfl⟩
  rw [hPC] at hC
  unfold someRec
  wram_exec [hF, h1, h2, hPC]
  have hm : ∀ a < F, (Function.update (Function.update x.mem F 1) (F + 1) PC) a = x.mem a :=
    fun a ha => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp, fun a ha => by wram_simp,
    fun j a₁ a₂ a₃ => by wram_simp⟩
  wram_simp
  exact (hC.mono_mem hm).mono (by omega)

/-- **The zero-rank coset** `zeroRankCosetF n n'` (rank `0`, no generators) as the answer
`some (zeroRankCosetF n n')`, from the dimensions in `dn1`, `dn2`: at the frontier `F`, the coset
`[0, F + 4, F + 6, F + 8]`, its two empty vector lists `[0, n]`, `[0, n']`, its empty generator
list `[0]`, and the answer `[1, F]` at `F + 9`, whose address goes to `cur`; the frontier moves to
`F + 11`. -/
def zeroRec {z : ℕ} : Code .standard (z + 40) := ram[
  ta ← frontier; *ta ← cZero; tb ← ta + cTwo; tb ← tb + cTwo; ta ← ta + cOne; *ta ← tb;
  *tb ← cZero; tb ← tb + cOne; *tb ← dn1; tb ← tb + cOne; ta ← ta + cOne; *ta ← tb;
  *tb ← cZero; tb ← tb + cOne; *tb ← dn2; tb ← tb + cOne; ta ← ta + cOne; *ta ← tb;
  *tb ← cZero; tb ← tb + cOne; *tb ← cOne; cur ← tb; tb ← tb + cOne; *tb ← frontier;
  frontier ← tb + cOne ]

/-- The eleven cells written by `zeroRec` at `F`. -/
def ZeroCells (m : ℕ → ℕ) (F n n' : ℕ) : Prop :=
  m F = 0 ∧ m (F + 1) = F + 4 ∧ m (F + 2) = F + 6 ∧ m (F + 3) = F + 8 ∧ m (F + 4) = 0 ∧
    m (F + 5) = n ∧ m (F + 6) = 0 ∧ m (F + 7) = n' ∧ m (F + 8) = 0 ∧ m (F + 9) = 1 ∧
    m (F + 10) = F

/-- The cells written by `zeroRec` hold the answer `some (zeroRankCosetF n n')` at `F + 9`. -/
theorem optCosetAt_zeroCells {w : ℕ} {m : ℕ → ℕ} {F : ℕ} (h : ZeroCells m F n n') :
    OptCosetAt w m (F + 9) (some (zeroRankCosetF n n')) (F + 11) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := h
  refine ⟨by omega, c9, ?_⟩
  rw [c10]
  refine ⟨by omega, c0, ?_, ?_, ?_⟩
  · rw [c1]
    exact ⟨show F + 4 + 1 + 0 < F + 11 by omega, c4,
      by rw [show F + 4 + 1 = F + 5 by omega]; exact c5, fun j => j.elim0⟩
  · rw [c2]
    exact ⟨show F + 6 + 1 + 0 < F + 11 by omega, c6,
      by rw [show F + 6 + 1 = F + 7 by omega]; exact c7, fun j => j.elim0⟩
  · rw [c3]
    exact ⟨show F + 8 + 1 + 0 ≤ F + 11 by omega, c8, fun k hk => absurd hk (Nat.not_lt_zero _)⟩

/-- `zeroRec` writes the cells `ZeroCells` at the frontier `F`, within `25` instructions. -/
theorem zeroRec_exec {w z : ℕ} (x : Data (z + 40)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hfit : Fits w (F + 11)) :
    ∃ y, ExecWithin w zeroRec x y 25 ∧ y.regs cur = F + 9 ∧ y.regs frontier = F + 11 ∧
      ZeroCells y.mem F (x.regs dn1) (x.regs dn2) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 40), j ≠ ta → j ≠ tb → j ≠ cur → j ≠ frontier → y.regs j = x.regs j := by
  have hfs : ∀ i, i ≤ 11 → Fits w (F + i) := fun i hi => hfit.of_le (by omega)
  have f1 := hfs 1 (by omega)
  have f2 := hfs 2 (by omega)
  have f3 := hfs 3 (by omega)
  have f4 := hfs 4 (by omega)
  have f5 := hfs 5 (by omega)
  have f6 := hfs 6 (by omega)
  have f7 := hfs 7 (by omega)
  have f8 := hfs 8 (by omega)
  have f9 := hfs 9 (by omega)
  have f10 := hfs 10 (by omega)
  unfold zeroRec
  wram_exec [hF, h0, h1, h2]
  refine ⟨by wram_simp, by wram_simp,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => by wram_simp,
    fun j a₁ a₂ a₃ a₄ => by wram_simp⟩
  all_goals wram_simp

end Records

/-! ### Theorem 2: filtering by a lattice -/

section Filter

/-- **Theorem 2** (`latticeFilterF`) on the coset at `pcP` and the bases at `pb1`, `pb2`, for `G`,
`G'` at `pg1`, `pg2`: the relevant vectors of both lattices (`relAt`), their singleton records
(`singAt`), the point filter (`pf1`); on `none` the empty answer, otherwise the coset with the
filtered data (`with1`) and the answer `[1, →C']`; the address of the answer in `cur`. -/
def filt (K : Codes PF VO) : Code .standard (zone K + 40) := ram[
  ⟪relAt K pg1 pb1 pv1⟫; ⟪relAt K pg2 pb2 pv2⟫; ⟪singAt K pv1 prX⟫; ⟪singAt K pv2 prY⟫;
  ⟪pf1 K⟫; l1 ← *pfo;
  if l1 = cZero then [ ⟪noneRec⟫ ] else [ ⟪with1 K⟫; ⟪someRec⟫ ] ]

/-- **Theorem 2 on the word RAM** (filtering by a lattice). For positive definite `G`, `G'` at
`pg1`, `pg2` (`MatAt`), linearly independent bases `B`, `B'` at `pb1`, `pb2` (`VecListAt`) and a
coset `C` at `pcP` (`CosetAt`), all below the frontier `f`, `filt` leaves the answer
`latticeFilterF PF VO G G' C B B'` (`OptCosetAt`) at `cur`, within `filtCost` instructions and
cells. Memory below `f` and the registers `zone, …, zone + 23` are unchanged. -/
theorem filt_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {B : List (Vec n)} {B' : List (Vec n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hpg1 : MatAt w x.mem (x.regs pg1) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hpb1 : VecListAt w x.mem (x.regs pb1) B.get f)
    (hpb2 : VecListAt w x.mem (x.regs pb2) B'.get f) (hC : CosetAt w x.mem (x.regs pcP) C f)
    (hfit : Fits w (f + filtCost K G G' w C B B')) :
    ∃ y, ExecWithin w (filt K) x y (filtCost K G G' w C B B') ∧
      OptCosetAt w y.mem (y.regs cur) (latticeFilterF PF VO G G' C B B') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + filtCost K G G' w C B B' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 24 →
        y.regs j = x.regs j := by
  obtain ⟨V, hV⟩ : ∃ V, relevantOf VO G B = V := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V, relevantOf VO G' B' = V := ⟨_, rfl⟩
  have hT : filtCost K G G' w C B B' = relCost K.CV G B + relCost K.CV G' B' +
      ShellCoW.singCost V.length + ShellCoW.singCost V'.length +
      K.P.time w G G' C (singletonRecords V) (singletonRecords V') + 100 := by
    rw [← hV, ← hV']; rfl
  have hfits : ∀ v, v ≤ f + filtCost K G G' w C B B' → Fits w v := fun v hv => hfit.of_le hv
  unfold filt
  -- 1. the relevant vectors of the source lattice
  wram_exec
  wram_call (relAt_exec K hw x pg1 pb1 pv1 (by simp) (by simp) hG hB hbeta hhalf hf hpg1 hpb1
    (hfits _ (by rw [hT]; omega))) with y₁ ⟨hV₁, hF0₁, hF1₁, hm₁, hfr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hV₁ hF0₁ hF1₁
  rw [hV] at hV₁
  have k₁ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 24 →
      y₁.regs j = x.regs j := fun j h₀ h₁ =>
    hfr₁ j h₀ (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega))
      (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega))
  have hm1 : ∀ a < f, y₁.mem a = x.mem a := hm₁
  -- 2. the relevant vectors of the target lattice
  wram_exec
  wram_call (relAt_exec K hw y₁ pg2 pb2 pv2 (by simp) (by simp) hG' hB'
    (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
    (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
    (by rw [k₁ pg2 (by simp) (by simp)]; exact RatVec.matAt_mono (hpg2.mono_mem hm1) hF0₁)
    (by rw [k₁ pb2 (by simp) (by simp)]; exact Proj.vecListAt_mono (hpb2.mono_mem hm1) hF0₁)
    (hfits _ (by rw [hT]; omega))) with y₂ ⟨hV₂, hF0₂, hF1₂, hm₂, hfr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hV₂ hF0₂ hF1₂
  rw [hV'] at hV₂
  have k₂ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 24 →
      y₂.regs j = x.regs j := fun j h₀ h₁ => by
    rw [hfr₂ j h₀ (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega))
      (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)), k₁ j h₀ h₁]
  have hm2 : ∀ a < F₁, y₂.mem a = y₁.mem a := hm₂
  have k₂v : y₂.regs pv1 = y₁.regs pv1 :=
    hfr₂ pv1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 3. the singleton records of the source relevant vectors
  wram_exec
  wram_call (singAt_exec K hw y₂ pv1 prX (by simp) hF₂
    (by rw [k₂v]; exact Proj.vecListAt_mono (hV₁.mono_mem hm2) hF0₂)
    (hfits _ (by rw [hT]; omega))) with y₃ ⟨hX₃, hF0₃, hF1₃, hm₃, hfr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hX₃ hF0₃ hF1₃
  have k₃ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 24 →
      y₃.regs j = x.regs j := fun j h₀ h₁ => by
    rw [hfr₃ j h₀ (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega))
      (ne_reg_of_lt (by omega)), k₂ j h₀ h₁]
  have hm3 : ∀ a < F₂, y₃.mem a = y₂.mem a := hm₃
  have k₃v : y₃.regs pv2 = y₂.regs pv2 :=
    hfr₃ pv2 (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 4. the singleton records of the target relevant vectors
  wram_exec
  wram_call (singAt_exec K hw y₃ pv2 prY (by simp) hF₃
    (by rw [k₃v]; exact Proj.vecListAt_mono (hV₂.mono_mem hm3) hF0₃)
    (hfits _ (by rw [hT]; omega))) with y₄ ⟨hY₄, hF0₄, hF1₄, hm₄, hfr₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄] at hY₄ hF0₄ hF1₄
  have k₄ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 24 →
      y₄.regs j = x.regs j := fun j h₀ h₁ => by
    rw [hfr₄ j h₀ (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega))
      (ne_reg_of_lt (by omega)), k₃ j h₀ h₁]
  have hm4 : ∀ a < F₃, y₄.mem a = y₃.mem a := hm₄
  have k₄X : y₄.regs prX = y₃.regs prX :=
    hfr₄ prX (by simp) (by simp) (by simp) (by simp) (by simp)
  have m₄x : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hm4 a (by omega), hm3 a (by omega), hm2 a (by omega), hm1 a ha]
  -- 5. the point filter
  have hG₄ : MatAt w y₄.mem (y₄.regs pg1) G F₄ := by
    rw [k₄ pg1 (by simp) (by simp)]
    exact RatVec.matAt_mono (hpg1.mono_mem m₄x) (by omega)
  have hG₄' : MatAt w y₄.mem (y₄.regs pg2) G' F₄ := by
    rw [k₄ pg2 (by simp) (by simp)]
    exact RatVec.matAt_mono (hpg2.mono_mem m₄x) (by omega)
  have hC₄ : CosetAt w y₄.mem (y₄.regs pcP) C F₄ := by
    rw [k₄ pcP (by simp) (by simp)]
    exact (hC.mono_mem m₄x).mono (by omega)
  have hX₄ : ShellCoW.RecordListAt w y₄.mem (y₄.regs prX) (singletonRecords V) F₄ := by
    rw [k₄X]; exact (hX₃.mono_mem hm4).mono hF0₄
  wram_exec
  wram_call (pf1_exec K hw y₄ hG hG' (by rw [k₄ beta (by simp) (by simp)]; exact hbeta)
    (by rw [k₄ half (by simp) (by simp)]; exact hhalf) hF₄ hG₄ hG₄' hC₄ hX₄ hY₄
    (hfits _ (by rw [hT]; omega))) with y₅ ⟨hO₅, hF0₅, hF1₅, hm₅, hfr₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs frontier = F := ⟨_, rfl⟩
  rw [hF₅] at hO₅ hF0₅ hF1₅
  have k₅ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 24 →
      y₅.regs j = x.regs j := fun j h₀ h₁ => by
    rw [hfr₅ j h₀ (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)), k₄ j h₀ h₁]
  have hm5 : ∀ a < F₄, y₅.mem a = y₄.mem a := hm₅
  have m₅x : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by rw [hm5 a (by omega), m₄x a ha]
  obtain ⟨PO, hPO⟩ : ∃ p, y₅.regs pfo = p := ⟨_, rfl⟩
  rw [hPO] at hO₅
  -- 6. the branch on the output of the point filter
  cases hrun : PF.run G G' C (singletonRecords V) (singletonRecords V') with
  | none =>
    rw [hrun] at hO₅
    obtain ⟨-, hpo0⟩ := hO₅
    have hres : latticeFilterF PF VO G G' C B B' = none := by
      rw [latticeFilterF, hV, hV', hrun]; rfl
    rw [hres]
    wram_exec [hPO, hpo0, k₅ cZero (by simp) (by simp), h0]
    refine WP.name fun x₆ hx₆ => ?_
    have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
    have e₆ : ∀ j : Fin (zone K + 40), j ≠ l1 → x₆.regs j = y₅.regs j := by
      intro j hj; subst hx₆; wram_simp
    wram_call (noneRec_exec (n := n) (n' := n') x₆ (F := F₅) ((e₆ frontier (by simp)).trans hF₅)
      (by rw [e₆ cZero (by simp), k₅ cZero (by simp) (by simp)]; exact h0)
      (by rw [e₆ cTwo (by simp), k₅ cTwo (by simp) (by simp)]; exact h2)
      (hfits _ (by rw [hT]; omega))) with y ⟨hres', hfr, hm, hregs⟩
    refine ⟨by rw [hT]; omega, hres', by omega, by rw [hT]; omega, fun a ha => ?_,
      fun j h₀ h₁ => ?_⟩
    · rw [hm a (by omega), em₆, m₅x a ha]
    · rw [hregs j (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)),
        e₆ j (ne_reg_of_lt (by omega)), k₅ j h₀ h₁]
  | some pr =>
    obtain ⟨r, gs⟩ := pr
    rw [hrun] at hO₅
    have hpo1 : y₅.mem PO ≠ 0 := by rw [hO₅.2.1]; omega
    have hres : latticeFilterF PF VO G G' C B B' = some (C.withRep r gs) := by
      rw [latticeFilterF, hV, hV', hrun]; rfl
    rw [hres]
    wram_exec [hPO, hpo1, k₅ cZero (by simp) (by simp), h0]
    refine WP.name fun x₆ hx₆ => ?_
    have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
    have e₆ : ∀ j : Fin (zone K + 40), j ≠ l1 → x₆.regs j = y₅.regs j := by
      intro j hj; subst hx₆; wram_simp
    -- 7. the coset with the filtered data
    wram_call (with1_exec K hw x₆ (C := C) (r := r) (gs := gs) (f := F₅)
      ((e₆ frontier (by simp)).trans hF₅)
      (by rw [e₆ cOne (by simp), k₅ cOne (by simp) (by simp)]; exact h1)
      (by rw [e₆ cTwo (by simp), k₅ cTwo (by simp) (by simp)]; exact h2)
      (by rw [e₆ pcP (by simp), em₆, k₅ pcP (by simp) (by simp)]
          exact (hC.mono_mem m₅x).mono (by omega))
      (by rw [e₆ pfo (by simp), em₆, hPO]; exact hO₅)
      (hfits _ (by rw [hT]; omega))) with y₇ ⟨hW₇, hF0₇, hF1₇, hm₇, hfr₇⟩
    obtain ⟨F₇, hF₇⟩ : ∃ F, y₇.regs frontier = F := ⟨_, rfl⟩
    rw [hF₇] at hW₇ hF0₇ hF1₇
    have k₇ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 24 →
        y₇.regs j = x.regs j := fun j h₀ h₁ => by
      rw [hfr₇ j h₀ (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega))
        (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)), e₆ j (ne_reg_of_lt (by omega)),
        k₅ j h₀ h₁]
    have m₇x : ∀ a < f, y₇.mem a = x.mem a := fun a ha => by
      rw [hm₇ a (by omega), em₆, m₅x a ha]
    -- 8. the answer record
    wram_call (someRec_exec y₇ hF₇ (by rw [k₇ cOne (by simp) (by simp)]; exact h1)
      (by rw [k₇ cTwo (by simp) (by simp)]; exact h2) hW₇
      (hfits _ (by rw [hT]; omega))) with y ⟨hres', hfr, hm, hregs⟩
    refine ⟨by rw [hT]; omega, hres', by omega, by rw [hT]; omega, fun a ha => ?_,
      fun j h₀ h₁ => ?_⟩
    · rw [hm a (by omega), m₇x a ha]
    · rw [hregs j (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)),
        k₇ j h₀ h₁]

end Filter

/-! ### Lemma 3: one level of the backward pass -/

section Level

/-- **Lemma 3** (`liftF` on two nonempty factors): the orthogonal product of the cosets at `pc1`,
`pc2` (`prod1`), then `filt` on it. -/
def lift (K : Codes PF VO) : Code .standard (zone K + 40) := ram[ ⟪prod1 K⟫; ⟪filt K⟫ ]

/-- **Lemma 3 on the word RAM** (lifting through a shortest span, two nonempty factors): for
cosets `C₁`, `C₂` at `pc1`, `pc2`, `lift` leaves the answer
`liftF PF VO G G' (some C₁) (some C₂) B B'` at `cur`, within `liftCost` instructions and cells.
Memory below `f` and the registers `zone, …, zone + 15` are unchanged. -/
theorem lift_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C₁ C₂ : CosetF n n'}
    {B : List (Vec n)} {B' : List (Vec n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hpg1 : MatAt w x.mem (x.regs pg1) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hpb1 : VecListAt w x.mem (x.regs pb1) B.get f)
    (hpb2 : VecListAt w x.mem (x.regs pb2) B'.get f)
    (hC₁ : CosetAt w x.mem (x.regs pc1) C₁ f) (hC₂ : CosetAt w x.mem (x.regs pc2) C₂ f)
    (hfit : Fits w (f + liftCost K G G' w C₁ C₂ B B')) :
    ∃ y, ExecWithin w (lift K) x y (liftCost K G G' w C₁ C₂ B B') ∧
      OptCosetAt w y.mem (y.regs cur) (liftF PF VO G G' (some C₁) (some C₂) B B')
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + liftCost K G G' w C₁ C₂ B B' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 16 →
        y.regs j = x.regs j := by
  have hT : liftCost K G G' w C₁ C₂ B B' =
      ShellCoW.prodCost C₁ C₂ + filtCost K G G' w (C₁.prod C₂) B B' := rfl
  have hfits : ∀ v, v ≤ f + liftCost K G G' w C₁ C₂ B B' → Fits w v := fun v hv => hfit.of_le hv
  unfold lift
  wram_exec
  wram_call (prod1_exec K hw x hf hC₁ hC₂ (hfits _ (by rw [hT]; omega)))
    with y₁ ⟨hP₁, hF0₁, hF1₁, hm₁, hfr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hP₁ hF0₁ hF1₁
  have k₁ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 20 →
      y₁.regs j = x.regs j := fun j h₀ h₁ =>
    hfr₁ j h₀ (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega))
  have hm1 : ∀ a < f, y₁.mem a = x.mem a := hm₁
  wram_call (filt_exec K hw y₁ hG hG' hB hB' (by rw [k₁ beta (by simp) (by simp)]; exact hbeta)
    (by rw [k₁ half (by simp) (by simp)]; exact hhalf) hF₁
    (by rw [k₁ cZero (by simp) (by simp)]; exact h0)
    (by rw [k₁ cOne (by simp) (by simp)]; exact h1)
    (by rw [k₁ cTwo (by simp) (by simp)]; exact h2)
    (by rw [k₁ pg1 (by simp) (by simp)]; exact RatVec.matAt_mono (hpg1.mono_mem hm1) hF0₁)
    (by rw [k₁ pg2 (by simp) (by simp)]; exact RatVec.matAt_mono (hpg2.mono_mem hm1) hF0₁)
    (by rw [k₁ pb1 (by simp) (by simp)]; exact Proj.vecListAt_mono (hpb1.mono_mem hm1) hF0₁)
    (by rw [k₁ pb2 (by simp) (by simp)]; exact Proj.vecListAt_mono (hpb2.mono_mem hm1) hF0₁)
    hP₁ (hfits _ (by rw [hT]; omega))) with y ⟨hres, hF0, hF1, hm, hfr⟩
  refine ⟨by rw [hT]; omega, hres, by omega, by rw [hT]; omega,
    fun a ha => by rw [hm a (by omega), hm1 a ha], fun j h₀ h₁ => ?_⟩
  rw [hfr j h₀ (by omega), k₁ j h₀ (by omega)]

/-- **One level of the backward pass** (`liftF PF VO G G' (some C₁) r B B'`) for the level at
`pp` (`[→C₁, →B, →B', →rest]`) and the answer `r` at `cur`: on `r = none` nothing (the answer
stays `none`), otherwise the loads of `C₂` (from the answer), `C₁`, `B`, `B'` (from the level)
and `lift`; then `pp` moves to the rest of the list. -/
def body (K : Codes PF VO) : Code .standard (zone K + 40) := ram[
  l1 ← *cur;
  if l1 = cZero then [ ta ← cZero ] else [
    ta ← cur + cOne; pc2 ← *ta; pc1 ← *pp; ta ← pp + cOne; pb1 ← *ta; ta ← pp + cTwo;
    pb2 ← *ta; ⟪lift K⟫ ];
  ta ← pp + cThree; pp ← *ta ]

/-- **One level on the word RAM**: for the finished levels `e :: acc` at `pp` (`AccAt`) and the
answer `r` at `cur` (`OptCosetAt`), `body` leaves the rest `acc` at `pp` and the answer
`liftF PF VO G G' (some e.1) r e.2.1 e.2.2` at `cur`, within `levelCost K G G' w e r`
instructions and cells. Memory below `f` and the registers `zone, …, zone + 11` are unchanged. -/
theorem body_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {e : CosetF n n' × List (Vec n) × List (Vec n')}
    {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))} {r : Option (CosetF n n')}
    (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (h3 : x.regs cThree = 3)
    (hpg1 : MatAt w x.mem (x.regs pg1) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hacc : LatticeCoW.AccAt w x.mem (x.regs pp) (e :: acc) f)
    (hcur : OptCosetAt w x.mem (x.regs cur) r f) (hfit : Fits w (f + levelCost K G G' w e r)) :
    ∃ y, ExecWithin w (body K) x y (levelCost K G G' w e r) ∧
      LatticeCoW.AccAt w y.mem (y.regs pp) acc (y.regs frontier) ∧
      OptCosetAt w y.mem (y.regs cur) (liftF PF VO G G' (some e.1) r e.2.1 e.2.2)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + levelCost K G G' w e r ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 12 →
        y.regs j = x.regs j := by
  obtain ⟨PP, hPP⟩ : ∃ p, x.regs pp = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs cur = p := ⟨_, rfl⟩
  rw [hPP] at hacc
  rw [hPR] at hcur
  obtain ⟨-, hp3, hC₁, hB₁, hB₂, hi₁, hi₂, hrest⟩ := hacc
  have fP1 : Fits w (PP + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (PP + 2) := hfit.of_le (by omega)
  have fP3 : Fits w (PP + 3) := hfit.of_le (by omega)
  cases r with
  | none =>
    obtain ⟨hpr, hc0⟩ := hcur
    have hT : levelCost K G G' w e none = 10 := rfl
    unfold body
    wram_exec [hPR, hc0, h0, hPP, h3]
    refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun j h₀ h₁ => by wram_simp⟩
    · wram_simp
      rw [hf]
      exact hrest
    · wram_simp
      rw [liftF_none_right, hPR, hf]
      exact ⟨by omega, hc0⟩
  | some C =>
    obtain ⟨hpr, hc1, hC₂⟩ := hcur
    have fR1 : Fits w (PR + 1) := hfit.of_le (by omega)
    have hT : levelCost K G G' w e (some C) = liftCost K G G' w e.1 C e.2.1 e.2.2 + 20 := rfl
    have hfits : ∀ v, v ≤ f + levelCost K G G' w e (some C) → Fits w v := fun v hv =>
      hfit.of_le hv
    have hne : x.mem PR ≠ 0 := by rw [hc1]; omega
    unfold body
    wram_exec [hPR, hne, h0, h1, h2, hPP]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 16 →
        x₁.regs j = x.regs j := by
      intro j h₀ h₁; subst hx₁; wram_simp
    have a₁ : x₁.regs pc1 = x.mem PP := by subst hx₁; wram_simp
    have a₂ : x₁.regs pc2 = x.mem (PR + 1) := by subst hx₁; wram_simp
    have a₃ : x₁.regs pb1 = x.mem (PP + 1) := by subst hx₁; wram_simp
    have a₄ : x₁.regs pb2 = x.mem (PP + 2) := by subst hx₁; wram_simp
    have a₅ : x₁.regs frontier = f := by subst hx₁; wram_simp [hf]
    wram_call (lift_exec K hw x₁ (C₁ := e.1) (C₂ := C) (B := e.2.1) (B' := e.2.2) hG hG' hi₁ hi₂
      (by rw [e₁ beta (by simp) (by simp)]; exact hbeta)
      (by rw [e₁ half (by simp) (by simp)]; exact hhalf) a₅
      (by rw [e₁ cZero (by simp) (by simp)]; exact h0)
      (by rw [e₁ cOne (by simp) (by simp)]; exact h1)
      (by rw [e₁ cTwo (by simp) (by simp)]; exact h2)
      (by rw [e₁ pg1 (by simp) (by simp), em₁]; exact hpg1)
      (by rw [e₁ pg2 (by simp) (by simp), em₁]; exact hpg2)
      (by rw [a₃, em₁]; exact hB₁) (by rw [a₄, em₁]; exact hB₂)
      (by rw [a₁, em₁]; exact hC₁) (by rw [a₂, em₁]; exact hC₂)
      (hfits _ (by rw [hT]; omega))) with y₁ ⟨hres₁, hF0₁, hF1₁, hm₁, hfr₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hres₁ hF0₁ hF1₁
    have k₁ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 16 →
        y₁.regs j = x.regs j := fun j h₀ h₁ => by rw [hfr₁ j h₀ h₁, e₁ j h₀ h₁]
    have hpp₁ : y₁.regs pp = PP := by rw [k₁ pp (by simp) (by simp), hPP]
    have hm1 : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
    have hrd : y₁.mem (PP + 3) = x.mem (PP + 3) := hm1 _ (by omega)
    wram_exec [hpp₁, k₁ cThree (by simp) (by simp), h3, hrd]
    refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; rw [hm1 a ha], fun j h₀ h₁ => ?_⟩
    · wram_simp
      exact (hrest.mono_mem fun a ha => hm1 a ha).mono (by omega)
    · wram_simp
      rw [hF₁]
      exact hres₁
    · wram_simp
      exact k₁ j h₀ (by omega)

end Level

/-! ### The backward pass -/

section Unwind

/-- **The loop over the finished levels**: `body` while `pp ≠ 0`. -/
def loop (K : Codes PF VO) : Code .standard (zone K + 40) := .loop (.lt cZero pp) (body K)

/-- **The loop on the word RAM** (`latticeCoUnwind`): for the finished levels `acc` at `pp`
(`AccAt`) and the answer `r` at `cur`, the loop leaves the answer
`latticeCoUnwind PF VO G G' acc r` at `cur`, within `loopTime K G G' w acc r` instructions and
cells. Memory below `f` and the registers `zone, …, zone + 11` are unchanged. -/
theorem loop_exec (K : Codes PF VO) {w : ℕ} (hw : 2 ≤ w) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef) (hG' : G'.PosDef)
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) :
    ∀ (x : Data (zone K + 40)) {f : ℕ} (r : Option (CosetF n n')),
      x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
      x.regs cZero = 0 → x.regs cOne = 1 → x.regs cTwo = 2 → x.regs cThree = 3 →
      MatAt w x.mem (x.regs pg1) G f → MatAt w x.mem (x.regs pg2) G' f →
      LatticeCoW.AccAt w x.mem (x.regs pp) acc f → OptCosetAt w x.mem (x.regs cur) r f →
      Fits w (f + loopTime K G G' w acc r) →
      ∃ y, ExecWithin w (loop K) x y (loopTime K G G' w acc r) ∧
        OptCosetAt w y.mem (y.regs cur) (latticeCoUnwind PF VO G G' acc r) (y.regs frontier) ∧
        f ≤ y.regs frontier ∧ y.regs frontier ≤ f + loopTime K G G' w acc r ∧
        (∀ a < f, y.mem a = x.mem a) ∧
        ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 12 →
          y.regs j = x.regs j := by
  induction acc with
  | nil =>
    intro x f r _ _ hf h0 _ _ _ _ _ hacc hcur _
    have hc : ¬(Cond.lt (cZero : Fin (zone K + 40)) pp).Holds x := by
      show ¬x.regs cZero < x.regs pp
      rw [h0, show x.regs pp = 0 from hacc]
      omega
    refine ⟨x, ExecWithin.loop_exit hc, ?_, by omega, by omega, fun a _ => rfl,
      fun j _ _ => rfl⟩
    rw [latticeCoUnwind_nil, hf]
    exact hcur
  | cons e acc ih =>
    intro x f r hbeta hhalf hf h0 h1 h2 h3 hpg1 hpg2 hacc hcur hfit
    have hT : loopTime K G G' w (e :: acc) r = levelCost K G G' w e r +
        loopTime K G G' w acc (liftF PF VO G G' (some e.1) r e.2.1 e.2.2) + 2 := rfl
    have hc : (Cond.lt (cZero : Fin (zone K + 40)) pp).Holds x := by
      show x.regs cZero < x.regs pp
      rw [h0]
      exact hacc.1
    obtain ⟨y₁, hy₁, hacc₁, hcur₁, hF0₁, hF1₁, hm₁, hk₁⟩ := body_exec K hw x hG hG' hbeta hhalf hf
      h0 h1 h2 h3 hpg1 hpg2 hacc hcur (hfit.of_le (by rw [hT]; omega))
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hacc₁ hcur₁ hF0₁ hF1₁
    obtain ⟨y, hy, hres, hF0, hF1, hm, hk⟩ := ih y₁ _ (by rw [hk₁ beta (by simp) (by simp)]; exact hbeta)
      (by rw [hk₁ half (by simp) (by simp)]; exact hhalf) hF₁
      (by rw [hk₁ cZero (by simp) (by simp)]; exact h0)
      (by rw [hk₁ cOne (by simp) (by simp)]; exact h1)
      (by rw [hk₁ cTwo (by simp) (by simp)]; exact h2)
      (by rw [hk₁ cThree (by simp) (by simp)]; exact h3)
      (by rw [hk₁ pg1 (by simp) (by simp)]
          exact RatVec.matAt_mono (hpg1.mono_mem fun a ha => hm₁ a ha) hF0₁)
      (by rw [hk₁ pg2 (by simp) (by simp)]
          exact RatVec.matAt_mono (hpg2.mono_mem fun a ha => hm₁ a ha) hF0₁)
      hacc₁ hcur₁ (hfit.of_le (by rw [hT]; omega))
    refine ⟨y, (ExecWithin.loop_iter hc hy₁ hy).mono hT.ge, ?_, by omega,
      by rw [hT]; omega, fun a ha => by rw [hm a (by omega), hm₁ a ha],
      fun j h₀ h₁ => by rw [hk j h₀ h₁, hk₁ j h₀ h₁]⟩
    rw [latticeCoUnwind_cons]
    exact hres

/-- **The backward pass** (`latticeCoUnwind … (some (zeroRankCosetF n n'))`): the constants, the
addresses of `G`, `G'` (from the environment) and the dimensions `n`, `n'`, the zero-rank answer
(`zeroRec`), the loop over the finished levels from `pa`, and the address of the answer in
`res`. -/
def program (K : Codes PF VO) : Code .standard (zone K + 40) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3;
  pg1 ← *env; ta ← env + cOne; pg2 ← *ta; dn1 ← *pg1; dn2 ← *pg2;
  ⟪zeroRec⟫; pp ← pa; ⟪loop K⟫; res ← cur ]

/-- **The backward pass on the word RAM** (Algorithm 1.1, lines 15–19), in the shape of the
contract `LatticeCoW.UnwindCode.exec`: for shared representations `R` meeting `ShellCoW.Compat`
(the environment holds positive definite `G`, `G'`; optional cosets are answers), the finished
levels `acc` at `pa` (`AccAt`) below the frontier `f`, the radix in `beta`, `w / 2` in `half`, and
`f + time K G G' w acc` fitting a word, `program K` leaves the answer
`latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n'))` at `res`, within
`time K G G' w acc` instructions; the frontier stays in `[f, f + time]`, memory below `f` is
unchanged, and `env`, `beta`, `half` are preserved. -/
theorem program_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : ShellCoW.Compat R G G') (K : Codes PF VO) {w : ℕ}
    (x : Data (zone K + 40)) {f : ℕ} {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hacc : LatticeCoW.AccAt w x.mem (x.regs pa) acc f) (hfit : Fits w (f + time K G G' w acc)) :
    CitedRun w (program K) x frontier [env, beta, half] f (time K G G' w acc)
      fun y => R.AnsAt.At w y.mem (y.regs res)
        (latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n'))) (y.regs frontier) := by
  obtain ⟨hpe, hMG, hMG', hG, hG'⟩ := hR.env henv
  have hT : time K G G' w acc = loopTime K G G' w acc (some (zeroRankCosetF n n')) + 50 := rfl
  have hfits : ∀ v, v ≤ f + time K G G' w acc → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPE] at hpe hMG hMG'
  have fE1 : Fits w (PE + 1) := hfits _ (by omega)
  have hn : x.mem (x.mem PE) = n := hMG.2.1
  have hn' : x.mem (x.mem (PE + 1)) = n' := hMG'.2.1
  have f3 : Fits w 3 := hfits _ (by rw [hT]; omega)
  unfold program
  wram_exec [hPE, hn, hn']
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 4 →
      x₁.regs j = x.regs j := by
    intro j h₀ h₁; subst hx₁; wram_simp
  have a₀ : x₁.regs cZero = 0 := by subst hx₁; wram_simp
  have a₁ : x₁.regs cOne = 1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs cTwo = 2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs cThree = 3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs pg1 = x.mem PE := by subst hx₁; wram_simp
  have a₅ : x₁.regs pg2 = x.mem (PE + 1) := by subst hx₁; wram_simp
  have a₆ : x₁.regs dn1 = n := by subst hx₁; wram_simp
  have a₇ : x₁.regs dn2 = n' := by subst hx₁; wram_simp
  have a₈ : x₁.regs frontier = f := by subst hx₁; wram_simp [hf]
  -- 1. the zero-rank answer
  wram_call (zeroRec_exec x₁ a₈ a₀ a₁ a₂ (hfits _ (by rw [hT]; omega)))
    with y₁ ⟨hcur₁, hF₁, hcells, hm₁, hfr₁⟩
  rw [a₆, a₇] at hcells
  have hz : OptCosetAt w y₁.mem (y₁.regs cur) (some (zeroRankCosetF n n')) (y₁.regs frontier) := by
    rw [hcur₁, hF₁]; exact optCosetAt_zeroCells hcells
  have k₁ : ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → (j : ℕ) < zone K + 24 →
      y₁.regs j = x₁.regs j := fun j h₀ h₁ =>
    hfr₁ j (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega)) (ne_reg_of_lt (by omega))
      (ne_reg_of_lt (by omega))
  have hm1 : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  -- 2. the loop
  wram_exec
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₂ : ∀ j : Fin (zone K + 40), j ≠ pp → x₂.regs j = y₁.regs j := by
    intro j hj; subst hx₂; wram_simp
  have b₁ : x₂.regs pp = x.regs pa := by
    subst hx₂; wram_simp; rw [k₁ pa (by simp) (by simp), e₁ pa (by simp) (by simp)]
  wram_call (loop_exec K hw hG hG' acc x₂ (f := f + 11) (some (zeroRankCosetF n n'))
    (by rw [e₂ beta (by simp), k₁ beta (by simp) (by simp), e₁ beta (by simp) (by simp)]
        exact hbeta)
    (by rw [e₂ half (by simp), k₁ half (by simp) (by simp), e₁ half (by simp) (by simp)]
        exact hhalf)
    (by rw [e₂ frontier (by simp), hF₁])
    (by rw [e₂ cZero (by simp), k₁ cZero (by simp) (by simp)]; exact a₀)
    (by rw [e₂ cOne (by simp), k₁ cOne (by simp) (by simp)]; exact a₁)
    (by rw [e₂ cTwo (by simp), k₁ cTwo (by simp) (by simp)]; exact a₂)
    (by rw [e₂ cThree (by simp), k₁ cThree (by simp) (by simp)]; exact a₃)
    (by rw [e₂ pg1 (by simp), k₁ pg1 (by simp) (by simp), a₄, em₂]
        exact RatVec.matAt_mono (hMG.mono_mem hm1) (by omega))
    (by rw [e₂ pg2 (by simp), k₁ pg2 (by simp) (by simp), a₅, em₂]
        exact RatVec.matAt_mono (hMG'.mono_mem hm1) (by omega))
    (by rw [b₁, em₂]; exact (hacc.mono_mem hm1).mono (by omega))
    (by rw [e₂ cur (by simp), em₂, ← hF₁]; exact hz)
    (hfits _ (by rw [hT]; omega))) with y₃ ⟨hres₃, hF0₃, hF1₃, hm₃, hk₃⟩
  wram_exec
  refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun a ha => by wram_simp; rw [hm₃ a (by omega), em₂, hm1 a ha], fun i hi => ?_⟩
  · wram_simp
    exact hR.ans_mk hres₃
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · wram_simp
      rw [hk₃ env (by simp) (by simp), e₂ env (by simp), k₁ env (by simp) (by simp),
        e₁ env (by simp) (by simp)]
    · wram_simp
      rw [hk₃ beta (by simp) (by simp), e₂ beta (by simp), k₁ beta (by simp) (by simp),
        e₁ beta (by simp) (by simp)]
    · wram_simp
      rw [hk₃ half (by simp) (by simp), e₂ half (by simp), k₁ half (by simp) (by simp),
        e₁ half (by simp) (by simp)]

end Unwind

/-! ### The backward pass as an `UnwindCode` -/

section Code

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Word-RAM code for the backward pass** `latticeCoUnwind` (Algorithm 1.1, lines 15–19;
Theorem 2 and Lemma 3), as the parameter `LatticeCoW.UnwindCode` of the lattice-step transitions,
for shared representations `R` meeting `ShellCoW.Compat` (in particular `coRep G G'`), from the
cited program `CV` of [MV13] and the point filter `P` (Corollary 1). -/
def unwindCode {R : CoRep n n'} (hR : ShellCoW.Compat R G G') (CV : VoronoiCode VO)
    (P : ShellCoW.PointFilterCode PF) : LatticeCoW.UnwindCode R PF VO G G' where
  r := zone (⟨CV, P⟩ : Codes PF VO) + 40
  code := program ⟨CV, P⟩
  pa := pa
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp
  time := time ⟨CV, P⟩ G G'
  exec := program_exec hR ⟨CV, P⟩

/-- The instruction bound of `unwindCode`. -/
theorem unwindCode_time {R : CoRep n n'} (hR : ShellCoW.Compat R G G') (CV : VoronoiCode VO)
    (P : ShellCoW.PointFilterCode PF) (w : ℕ)
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) :
    (unwindCode hR CV P).time w acc = time ⟨CV, P⟩ G G' w acc := rfl

/-- The backward pass for the shared representations `LatticeCoW.coRep G G'`. -/
def coRepUnwindCode (CV : VoronoiCode VO) (P : ShellCoW.PointFilterCode PF) :
    LatticeCoW.UnwindCode (LatticeCoW.coRep G G') PF VO G G' :=
  unwindCode (ShellCoW.compat_coRep G G') CV P

/-- **The lattice step on the word RAM with its backward pass**: the transition code
`LatticeCoW.transitionCode` of the lattice step (Algorithm 1.1) with `unwindCode` in place of its
backward-pass parameter; the cited programs `CV` ([MV13]) and `CH` ([KB79]) and the point filter
`P` (Corollary 1) remain arguments. -/
def latticeTransitionCode {R : CoRep n n'} {O : SquareHNFOracle}
    (hR : LatticeCoW.Compat R (LatticeCoW.hermiteOf O) VO G G') (hR' : ShellCoW.Compat R G G')
    (CV : VoronoiCode VO) (CH : SquareHNFCode O) (P : ShellCoW.PointFilterCode PF) :
    TransitionCode R (latticeCo PF (LatticeCoW.hermiteOf O) VO G G') :=
  LatticeCoW.transitionCode hR CV CH (unwindCode hR' CV P)

/-- The lattice step with its backward pass for the shared representations `coRep G G'`. -/
def coRepLatticeTransitionCode {O : SquareHNFOracle} (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (P : ShellCoW.PointFilterCode PF) :
    TransitionCode (LatticeCoW.coRep G G') (latticeCo PF (LatticeCoW.hermiteOf O) VO G G') :=
  LatticeCoW.coRepTransitionCode CV CH (coRepUnwindCode CV P)

end Code

/-! ### Explicit forms of the bounds -/

section Bounds

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- `levelCost` on the empty answer. -/
theorem levelCost_none (K : Codes PF VO) (w : ℕ) (e : CosetF n n' × List (Vec n) × List (Vec n')) :
    levelCost K G G' w e none = 10 := rfl

/-- `levelCost` on a nonempty answer. -/
theorem levelCost_some (K : Codes PF VO) (w : ℕ) (e : CosetF n n' × List (Vec n) × List (Vec n'))
    (C : CosetF n n') :
    levelCost K G G' w e (some C) = ShellCoW.prodCost e.1 C +
      filtCost K G G' w (e.1.prod C) e.2.1 e.2.2 + 20 := rfl

/-- `loopTime` on no level. -/
theorem loopTime_nil (K : Codes PF VO) (w : ℕ) (r : Option (CosetF n n')) :
    loopTime K G G' w [] r = 2 := rfl

/-- `loopTime` on one more level. -/
theorem loopTime_cons (K : Codes PF VO) (w : ℕ) (e : CosetF n n' × List (Vec n) × List (Vec n'))
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (r : Option (CosetF n n')) :
    loopTime K G G' w (e :: acc) r = levelCost K G G' w e r +
      loopTime K G G' w acc (liftF PF VO G G' (some e.1) r e.2.1 e.2.2) + 2 := rfl

/-- The answers reached before the levels of the backward pass, from the answer `r` before the
first level: the `i`-th entry is `latticeCoUnwind PF VO G G' (acc.take i) r`. -/
def answers (PF : PointFilter) (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) :
    List (CosetF n n' × List (Vec n) × List (Vec n')) → Option (CosetF n n') →
      List (Option (CosetF n n'))
  | [], _ => []
  | e :: acc, r => r :: answers PF VO G G' acc (liftF PF VO G G' (some e.1) r e.2.1 e.2.2)

/-- There is one answer per level. -/
theorem length_answers (acc : List (CosetF n n' × List (Vec n) × List (Vec n')))
    (r : Option (CosetF n n')) : (answers PF VO G G' acc r).length = acc.length := by
  induction acc generalizing r with
  | nil => rfl
  | cons e acc ih => simp only [answers, List.length_cons, ih]

/-- The answers are the backward pass on the prefixes of the list of levels. -/
theorem getElem_answers (acc : List (CosetF n n' × List (Vec n) × List (Vec n')))
    (r : Option (CosetF n n')) (i : ℕ) (hi : i < (answers PF VO G G' acc r).length) :
    (answers PF VO G G' acc r)[i] = latticeCoUnwind PF VO G G' (acc.take i) r := by
  induction acc generalizing r i with
  | nil => simp [answers] at hi
  | cons e acc ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [answers, List.getElem_cons_succ, List.take_succ_cons]
      rw [ih, latticeCoUnwind_cons]

/-- **The bound of the loop as a sum** over the levels: the cost of each level at the answer
reached before it, plus `2` per test of the loop condition. -/
theorem loopTime_eq_sum (K : Codes PF VO) (w : ℕ)
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (r : Option (CosetF n n')) :
    loopTime K G G' w acc r =
      (List.zipWith (levelCost K G G' w) acc (answers PF VO G G' acc r)).sum +
        2 * acc.length + 2 := by
  induction acc generalizing r with
  | nil => rfl
  | cons e acc ih =>
    rw [loopTime_cons, ih]
    simp only [answers, List.zipWith_cons_cons, List.sum_cons, List.length_cons]
    omega

/-- **The instruction bound of the backward pass as a sum** over the levels `acc`: the cost of each
level at the answer reached before it (`levelCost`: `10` on `none`, and on `some C` the product
`ShellCoW.prodCost e.1 C` and Theorem 2's `filtCost` on it, plus `20`), plus `2 |acc| + 52`. -/
theorem time_eq_sum (K : Codes PF VO) (w : ℕ)
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) :
    time K G G' w acc =
      (List.zipWith (levelCost K G G' w) acc
        (answers PF VO G G' acc (some (zeroRankCosetF n n')))).sum + 2 * acc.length + 52 := by
  have h := loopTime_eq_sum (G := G) (G' := G') K w acc (some (zeroRankCosetF n n'))
  unfold time
  omega

/-- At most `2 (2^r - 1)` relevant vectors, for a positive definite Gram matrix and an independent
basis of `r` vectors (`RelevantW.length_run_le`). -/
theorem length_relevantOf_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : M.PosDef)
    {L : List (Vec m)} (hL : LinearIndependent ℚ L.get) :
    (relevantOf VO M L).length ≤ 2 * (2 ^ L.length - 1) := by
  have h := RelevantW.length_run_le hM hL VO
  rwa [relevantOf, relevantF, List.length_map]

/-- The singleton records of the relevant vectors cost at most those of `2 (2^r - 1)` points. -/
theorem singCost_relevantOf_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : M.PosDef)
    {L : List (Vec m)} (hL : LinearIndependent ℚ L.get) :
    ShellCoW.singCost (relevantOf VO M L).length ≤ ShellCoW.singCost (2 * (2 ^ L.length - 1)) := by
  have h := length_relevantOf_le (VO := VO) hM hL
  unfold ShellCoW.singCost ShellCoW.SingletonsW.time ShellCoW.SingletonsW.alloc
  omega

/-- **The closed form of `relCost`**: twice the [MV13] contract's bound at the actual call argument
(`RelevantW.callBound`) plus the polynomial parts `RelevantW.polyTime`, `RelevantW.polyAlloc` at
`N = NB r (HQ m H)` columns, `relCount r` relevant vectors and the height `H = sideH M L`. -/
theorem relCost_le (CV : VoronoiCode VO) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} (hM : M.PosDef)
    {L : List (Vec m)} (hL : LinearIndependent ℚ L.get) :
    relCost CV M L ≤ 2 * RelevantW.callBound CV M L +
      RelevantW.polyTime m L.length
        (GramRealizeW.NB L.length (RelevantW.HQ m (LatticeCoW.sideH M L)))
        (2 * (2 ^ L.length - 1)) (LatticeCoW.sideH M L) +
      RelevantW.polyAlloc m L.length
        (GramRealizeW.NB L.length (RelevantW.HQ m (LatticeCoW.sideH M L)))
        (2 * (2 ^ L.length - 1)) (LatticeCoW.sideH M L) + 20 := by
  have hGH : ∀ i j, ht (M i j) ≤ LatticeCoW.sideH M L := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hLH : ∀ v ∈ L, ∀ j, ht (v j) ≤ LatticeCoW.sideH M L := htPts_le_iff.1 (le_max_right _ _)
  have h₁ := RelevantW.time_le_bound CV hM hL hGH hLH
  have h₂ := RelevantW.alloc_le_bound CV hM hL hGH hLH
  unfold relCost
  omega

/-- **The closed form of `prodCost`** (`ProdW.time_le`, `ProdW.alloc_le`). -/
theorem prodCost_le (C₁ C₂ : CosetF n n') :
    ShellCoW.prodCost C₁ C₂ ≤
      220 * (C₁.gens.length + C₂.gens.length + 1) * (C₁.d + C₂.d + 1) ^ 2 + 10 := by
  have h₁ := ProdW.time_le C₁.d C₂.d C₁.gens.length C₂.gens.length
  have h₂ := ProdW.alloc_le C₁.d C₂.d (C₁.gens.length + C₂.gens.length)
  have h₃ : ShellCoW.prodCost C₁ C₂ = ProdW.time C₁.d C₂.d C₁.gens.length C₂.gens.length +
      ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) + 10 := rfl
  have h₄ : 220 * (C₁.gens.length + C₂.gens.length + 1) * (C₁.d + C₂.d + 1) ^ 2 =
      200 * (C₁.gens.length + C₂.gens.length + 1) * (C₁.d + C₂.d + 1) ^ 2 +
        20 * (C₁.gens.length + C₂.gens.length + 1) * (C₁.d + C₂.d + 1) ^ 2 := by ring
  omega

/-- **The closed form of `filtCost`** for positive definite `G`, `G'` and independent bases `B`,
`B'` of ranks `r`, `r'`: the relevant vectors (`relCost`), the singleton records of at most
`relCount r`, `relCount r'` points, the point filter's bound at the actual inputs, and `100`. -/
theorem filtCost_le (K : Codes PF VO) (hG : G.PosDef) (hG' : G'.PosDef) {B : List (Vec n)}
    {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (w : ℕ) (C : CosetF n n') :
    filtCost K G G' w C B B' ≤ relCost K.CV G B + relCost K.CV G' B' +
      ShellCoW.singCost (2 * (2 ^ B.length - 1)) +
      ShellCoW.singCost (2 * (2 ^ B'.length - 1)) +
      K.P.time w G G' C (singletonRecords (relevantOf VO G B))
        (singletonRecords (relevantOf VO G' B')) + 100 := by
  have h₁ := singCost_relevantOf_le (VO := VO) hG hB
  have h₂ := singCost_relevantOf_le (VO := VO) hG' hB'
  unfold filtCost
  omega

end Bounds

end UnwindW

end SingleExponentialLIP.WordRAM
