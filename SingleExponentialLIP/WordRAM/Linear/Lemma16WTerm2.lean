import SingleExponentialLIP.WordRAM.Linear.Lemma16WTerm

/-!
# Lemma 16 on the word RAM: the terminal case

The terminal case of Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors* (*A balanced subspace with a small orbit*, Section 5.1: "In the latter case
`P = ker σ`. Pass to the kernel of `ρ` at index `|C| ≤ 2w²` and choose any `⌈w/3⌉` basis vectors of
`T`"; Level F `terminalF`, i.e. `termOut` of `WordRAM/Linear/Lemma16WLoop.lean`) on the word RAM, as
an instance of the contract `TermCode` of `WordRAM/Linear/Lemma16WLoop.lean`. No numbered statement
of the paper is proved here.

## The program

`TermW.program MC` (register file `nn MC + 11`: the eleven role registers `TR.*` at `0, …, 10`,
scratch at `11, …, 17`, the called programs in the bank `32 + j`), from the membership code `MC`
only:

1. `eqsBasis D.eqs` (`HalvingToolsW.EqsBasisW`), a basis `Tb` of `T`;
2. `stabF M D.gens vecAct (· = ·) Tb` (`HalvingToolsW.StabVecEqW`, the kernel of the action on
   `T`, by orbit search with the generators with inverses);
3. its transversal with inverses (`RadicalRemovalW.GLPairsOfW`);
4. `prodTransversal tr r.2` (`RemoveRadicalW.ProdTransW`);
5. `Tb.take ⌈d/3⌉ = Tb.take ((d + 2) / 3)` (`TakeVecsW`).

No cited code is called outside `StabVecEqW`, which handles the hazard of
`docs/BIGNUM_BRIEF.md` itself; every later routine writes only at or above its own frontier.

## Bounds

Under `TermValid` (`Q` positive definite, isometric `S`, `⟨D.gens⟩ ≤ ⟨S⟩`, `tr ⊆ ⟨S⟩`), with
`bq = matBits Q`: the elements of `⟨S⟩` have entries of absolute value at most
`2^{isoBits d bq}` and of at most `isoL d bq` digits (Eq. (20), Lemma 8); the orbit of `Tb` has
entries of at most `termBeta d bq (vecsBits Tb)` bits (`ratBits_vecAct_isometry`). `TermW.time` is
the sum of the instruction and cell bounds of the five routines at these bit lengths and at the
actual lengths (`|D.eqs|`, `|D.gens|`, `|Tb|`, the orbit length, `|tr|`, `|r.2|`), plus `d + 100`.

## Main results

* `vecsBits`, `ratBits_le_vecsBits`, `stabF_snd_mem_closure`, `termBeta` (Level F).
* `TermW.program MC`, `TermW.time MC`, **`TermW.exec`** (the `TermCode` contract), and
  **`termCode MC : TermCode M`** with `termCode_code` (`rfl`: the program depends only on `MC`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer

variable {d : ℕ}

/-! ### Level F -/

/-- The largest bit length of an entry of a list of vectors. -/
def vecsBits (l : List (Vec d)) : ℕ :=
  PointFilterW.Heights.lmax (l.map PointFilterW.Heights.vecBits)

/-- Every entry of a vector of the list has at most `vecsBits` bits. -/
theorem ratBits_le_vecsBits {l : List (Vec d)} {v : Vec d} (hv : v ∈ l) (j : Fin d) :
    ratBits (v j) ≤ vecsBits l :=
  (PointFilterW.Heights.ratBits_le_vecBits v j).trans
    (PointFilterW.Heights.le_lmax (List.mem_map_of_mem hv))

/-- The transversal computed by `stabF` lies in the generated group (its elements are values of
programs on the generators). -/
theorem stabF_snd_mem_closure (M : MembershipOracle) (gens : List (GL (Fin d) ℤ)) {X : Type*}
    (act : GL (Fin d) ℤ → X → X) (r : X → X → Bool) (x₀ : X) :
    ∀ t ∈ (stabF M gens act r x₀).2, t ∈ closureList gens := by
  intro t ht
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
  exact SLP.eval_mem_closure gens e.2

/-- The bit bound of the orbit of a basis of `T` (entries of at most `β₁` bits) under isometries
of a form with entries of at most `bq` bits, and of the generators: `4 β₀ d + 3 + β₀` with
`β₀ = 2 (isoB d bq + 1) + β₁` (`ratBits_vecAct_isometry`, `ratBits_rm_le`). -/
def termBeta (d bq β₁ : ℕ) : ℕ :=
  4 * (2 * (IntBoundW.isoBits d bq + 1) + β₁) * d + 3 + (2 * (IntBoundW.isoBits d bq + 1) + β₁)

/-! ### The program -/

namespace TermW

variable {M : MembershipOracle}

/-- The size of the bank of the called programs. -/
def bk (MC : MembershipCode M) : ℕ := HalvingToolsW.StabVecEqW.sb MC + 221

/-- The number of registers beyond the eleven role registers. -/
def nn (MC : MembershipCode M) : ℕ := bk MC + 21

/-- The bank: register `j` of a called program is register `32 + j`. -/
def bank (MC : MembershipCode M) {k : ℕ} (h : k ≤ bk MC) (j : Fin k) : Fin (nn MC + 11) :=
  ⟨32 + j.val, by unfold nn; have := j.2; omega⟩

/-- The bank is injective. -/
theorem bank_injective (MC : MembershipCode M) {k : ℕ} (h : k ≤ bk MC) :
    (bank MC h).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem bank_ne (MC : MembershipCode M) {k : ℕ} (h : k ≤ bk MC) (j : Fin k)
    (i : Fin (nn MC + 11)) (hi : i.val < 32) : bank MC h j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

/-- `EqsBasisW` fits the bank. -/
theorem hE (MC : MembershipCode M) : 132 ≤ bk MC := by unfold bk; omega
/-- `StabVecEqW` fits the bank. -/
theorem hS (MC : MembershipCode M) : HalvingToolsW.StabVecEqW.sb MC + 21 ≤ bk MC := by
  unfold bk; omega
/-- `GLPairsOfW` fits the bank. -/
theorem hG (MC : MembershipCode M) : 178 ≤ bk MC := by unfold bk; omega
/-- `ProdTransW` fits the bank. -/
theorem hP (MC : MembershipCode M) : 101 ≤ bk MC := by unfold bk; omega
/-- `TakeVecsW` fits the bank. -/
theorem hK (MC : MembershipCode M) : 12 ≤ bk MC := by unfold bk; omega

section Regs

variable {MC : MembershipCode M}

/-- Input: the generators (`GLListAt`). -/
abbrev pgl : Fin (nn MC + 11) := ⟨0, by omega⟩
/-- Input: the generators with inverses (`GLPairListAt`). -/
abbrev pgp : Fin (nn MC + 11) := ⟨1, by omega⟩
/-- Input: the equations of `T` (`VecListAt`). -/
abbrev peqs : Fin (nn MC + 11) := ⟨2, by omega⟩
/-- Input: the accumulated transversal (`GLPairListAt`). -/
abbrev ptr : Fin (nn MC + 11) := ⟨3, by omega⟩
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin (nn MC + 11) := ⟨4, by omega⟩
/-- `radix w` (preserved). -/
abbrev beta : Fin (nn MC + 11) := ⟨5, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half : Fin (nn MC + 11) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (nn MC + 11) := ⟨7, by omega⟩
/-- Output: the generators of the kernel (`GLListAt`). -/
abbrev resH : Fin (nn MC + 11) := ⟨8, by omega⟩
/-- Output: the transversal (`GLPairListAt`). -/
abbrev resT : Fin (nn MC + 11) := ⟨9, by omega⟩
/-- Output: the first basis vectors (`VecListAt`). -/
abbrev resS : Fin (nn MC + 11) := ⟨10, by omega⟩
/-- The basis of `T`. -/
abbrev pTb : Fin (nn MC + 11) := ⟨11, by unfold nn bk; omega⟩
/-- The transversal of the kernel (`GLListAt`). -/
abbrev pR2 : Fin (nn MC + 11) := ⟨12, by unfold nn bk; omega⟩
/-- The transversal of the kernel with inverses (`GLPairListAt`). -/
abbrev pR2p : Fin (nn MC + 11) := ⟨13, by unfold nn bk; omega⟩
/-- The number `(d + 2) / 3` of basis vectors kept. -/
abbrev cnt : Fin (nn MC + 11) := ⟨14, by unfold nn bk; omega⟩
/-- Constant two. -/
abbrev two : Fin (nn MC + 11) := ⟨15, by unfold nn bk; omega⟩
/-- Constant three. -/
abbrev three : Fin (nn MC + 11) := ⟨16, by unfold nn bk; omega⟩
/-- Scratch. -/
abbrev t : Fin (nn MC + 11) := ⟨17, by unfold nn bk; omega⟩

/-- Bank register `EqsBasisW.pe`. -/
abbrev ePe : Fin (nn MC + 11) := ⟨158, by unfold nn bk; omega⟩
/-- Bank register `EqsBasisW.beta`. -/
abbrev eBeta : Fin (nn MC + 11) := ⟨159, by unfold nn bk; omega⟩
/-- Bank register `EqsBasisW.half`. -/
abbrev eHalf : Fin (nn MC + 11) := ⟨160, by unfold nn bk; omega⟩
/-- Bank register `EqsBasisW.frontier`. -/
abbrev eFr : Fin (nn MC + 11) := ⟨161, by unfold nn bk; omega⟩
/-- Bank register `EqsBasisW.res`. -/
abbrev eRes : Fin (nn MC + 11) := ⟨162, by unfold nn bk; omega⟩
/-- Bank register `StabVecEqW.pgl`. -/
abbrev sPgl : Fin (nn MC + 11) :=
  ⟨32 + (HalvingToolsW.StabVecEqW.sb MC + 11), by unfold nn bk; omega⟩
/-- Bank register `StabVecEqW.pvs`. -/
abbrev sPvs : Fin (nn MC + 11) :=
  ⟨32 + (HalvingToolsW.StabVecEqW.sb MC + 12), by unfold nn bk; omega⟩
/-- Bank register `StabVecEqW.dd`. -/
abbrev sDd : Fin (nn MC + 11) :=
  ⟨32 + (HalvingToolsW.StabVecEqW.sb MC + 13), by unfold nn bk; omega⟩
/-- Bank register `StabVecEqW.beta`. -/
abbrev sBeta : Fin (nn MC + 11) :=
  ⟨32 + (HalvingToolsW.StabVecEqW.sb MC + 14), by unfold nn bk; omega⟩
/-- Bank register `StabVecEqW.half`. -/
abbrev sHalf : Fin (nn MC + 11) :=
  ⟨32 + (HalvingToolsW.StabVecEqW.sb MC + 15), by unfold nn bk; omega⟩
/-- Bank register `StabVecEqW.frontier`. -/
abbrev sFr : Fin (nn MC + 11) :=
  ⟨32 + (HalvingToolsW.StabVecEqW.sb MC + 16), by unfold nn bk; omega⟩
/-- Bank register `StabVecEqW.res1`. -/
abbrev sRes1 : Fin (nn MC + 11) :=
  ⟨32 + (HalvingToolsW.StabVecEqW.sb MC + 17), by unfold nn bk; omega⟩
/-- Bank register `StabVecEqW.res2`. -/
abbrev sRes2 : Fin (nn MC + 11) :=
  ⟨32 + (HalvingToolsW.StabVecEqW.sb MC + 18), by unfold nn bk; omega⟩
/-- Bank register `GLPairsOfW.pl`. -/
abbrev gPl : Fin (nn MC + 11) := ⟨196, by unfold nn bk; omega⟩
/-- Bank register `GLPairsOfW.beta`. -/
abbrev gBeta : Fin (nn MC + 11) := ⟨197, by unfold nn bk; omega⟩
/-- Bank register `GLPairsOfW.half`. -/
abbrev gHalf : Fin (nn MC + 11) := ⟨198, by unfold nn bk; omega⟩
/-- Bank register `GLPairsOfW.frontier`. -/
abbrev gFr : Fin (nn MC + 11) := ⟨199, by unfold nn bk; omega⟩
/-- Bank register `GLPairsOfW.res`. -/
abbrev gRes : Fin (nn MC + 11) := ⟨200, by unfold nn bk; omega⟩
/-- Bank register `ProdTransW.p1`. -/
abbrev qP1 : Fin (nn MC + 11) := ⟨116, by unfold nn bk; omega⟩
/-- Bank register `ProdTransW.p2`. -/
abbrev qP2 : Fin (nn MC + 11) := ⟨117, by unfold nn bk; omega⟩
/-- Bank register `ProdTransW.beta`. -/
abbrev qBeta : Fin (nn MC + 11) := ⟨118, by unfold nn bk; omega⟩
/-- Bank register `ProdTransW.frontier`. -/
abbrev qFr : Fin (nn MC + 11) := ⟨119, by unfold nn bk; omega⟩
/-- Bank register `ProdTransW.res`. -/
abbrev qRes : Fin (nn MC + 11) := ⟨120, by unfold nn bk; omega⟩
/-- Bank register `TakeVecsW.pv`. -/
abbrev kPv : Fin (nn MC + 11) := ⟨32, by unfold nn bk; omega⟩
/-- Bank register `TakeVecsW.cnt`. -/
abbrev kCnt : Fin (nn MC + 11) := ⟨33, by unfold nn bk; omega⟩
/-- Bank register `TakeVecsW.frontier`. -/
abbrev kFr : Fin (nn MC + 11) := ⟨34, by unfold nn bk; omega⟩
/-- Bank register `TakeVecsW.res`. -/
abbrev kRes : Fin (nn MC + 11) := ⟨35, by unfold nn bk; omega⟩

end Regs

/-- **The terminal case on the word RAM**: a basis `Tb` of `T` (`EqsBasisW`), the kernel of the
action on `Tb` with its transversal (`StabVecEqW`), the transversal with inverses
(`GLPairsOfW`), the product with the accumulated transversal (`ProdTransW`), and the first
`(d + 2) / 3` vectors of `Tb` (`TakeVecsW`). The program depends only on `MC`. -/
def program (MC : MembershipCode M) : Code .standard (nn MC + 11) := ram[
  ePe ← peqs; eBeta ← beta; eHalf ← half; eFr ← frontier;
  ⟪HalvingToolsW.EqsBasisW.program.rename (bank MC (hE MC))⟫;
  pTb ← eRes; frontier ← eFr;
  sPgl ← pgp; sPvs ← pTb; sDd ← dd; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(HalvingToolsW.StabVecEqW.program MC).rename (bank MC (hS MC))⟫;
  resH ← sRes1; pR2 ← sRes2; frontier ← sFr;
  gPl ← pR2; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪RadicalRemovalW.GLPairsOfW.program.rename (bank MC (hG MC))⟫;
  pR2p ← gRes; frontier ← gFr;
  qP1 ← ptr; qP2 ← pR2p; qBeta ← beta; qFr ← frontier;
  ⟪RemoveRadicalW.ProdTransW.program.rename (bank MC (hP MC))⟫;
  resT ← qRes; frontier ← qFr;
  two ← #2; three ← #3; t ← dd + two; cnt ← t / three;
  kPv ← pTb; kCnt ← cnt; kFr ← frontier;
  ⟪TakeVecsW.program.rename (bank MC (hK MC))⟫;
  resS ← kRes; frontier ← kFr ]

/-! ### The bounds -/

section Costs

variable (M : MembershipOracle)

/-- The output of the orbit search of the terminal case. -/
abbrev rr (D : HData d) : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) :=
  stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)

/-- The length of the orbit list of the basis of `T`. -/
abbrev orbLen (D : HData d) : ℕ :=
  (actOrbit (HalvingToolsW.encAct D.gens vecAct (N := D.gens.length)) (fun a b => decide (a = b))
    (HalvingToolsW.encGens D.gens.length) (eqsBasis D.eqs) (orbitFuel d)).length

/-- The orbit bit bound of the terminal case. -/
abbrev tBeta (Q : Matrix (Fin d) (Fin d) ℚ) (D : HData d) : ℕ :=
  termBeta d (PointFilterW.Heights.matBits Q) (vecsBits (eqsBasis D.eqs))

/-- The cost of the basis of `T` (instructions and cells). -/
def eCost (D : HData d) : ℕ :=
  HalvingToolsW.EqsBasisW.time D.eqs.length d (vecsBits D.eqs) +
    HalvingToolsW.EqsBasisW.alloc D.eqs.length d (vecsBits D.eqs)

/-- The cost of the orbit search (instructions and cells). -/
def sCost (MC : MembershipCode M) (Q : Matrix (Fin d) (Fin d) ℚ) (D : HData d) : ℕ :=
  HalvingToolsW.StabVecEqW.time MC d (tBeta Q D)
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) D.gens.length
      (eqsBasis D.eqs).length (orbLen D) +
    HalvingToolsW.StabVecEqW.alloc MC d (tBeta Q D)
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) D.gens.length
      (eqsBasis D.eqs).length (orbLen D)

/-- The cost of the inverses of the transversal (instructions and cells). -/
def gCost (Q : Matrix (Fin d) (Fin d) ℚ) (D : HData d) : ℕ :=
  RadicalRemovalW.GLPairsOfW.time (rr M D).2.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) +
    RadicalRemovalW.GLPairsOfW.alloc (rr M D).2.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q))

/-- The cost of the product of the transversals (instructions and cells). -/
def pCost (Q : Matrix (Fin d) (Fin d) ℚ) (D : HData d) (tr : List (GL (Fin d) ℤ)) : ℕ :=
  RemoveRadicalW.ProdTransW.time tr.length (rr M D).2.length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) +
    RemoveRadicalW.ProdTransW.alloc tr.length (rr M D).2.length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q))

/-- The cost of the first basis vectors (instructions and cells). -/
def kCost (d : ℕ) : ℕ := TakeVecsW.time ((d + 2) / 3) + TakeVecsW.alloc ((d + 2) / 3) + d

end Costs

/-- **The bound of the terminal case** (instructions, which also bound the cells): the costs of the
five routines at the bit lengths `matBits Q`, `vecsBits D.eqs`, `vecsBits (eqsBasis D.eqs)` and at
the actual lengths, plus `100`. -/
def time (MC : MembershipCode M) (_w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (_S : List (GL (Fin d) ℤ)) (D : HData d) (tr : List (GL (Fin d) ℤ)) : ℕ :=
  eCost D + sCost M MC Q D + gCost M Q D + pCost M Q D tr + kCost d + 100

/-! ### The terminal case on the word RAM -/

set_option maxHeartbeats 16000000 in
/-- **The terminal case on the word RAM** (refines `termOut M D tr`, i.e. `terminalF`, exactly), in
the shape of the contract `TermCode`: from the generators (`GLListAt` and `GLPairListAt`), the
equations of `T` (`VecListAt`) and the accumulated transversal (`GLPairListAt`) in the role
registers, under `TermValid` and with `f + time …` fitting a word, the program writes the generators
of the kernel of the action on a basis of `T` at `resH`, the product of the transversals at `resT`
and the first `(d + 2) / 3` basis vectors at `resS`, within `time MC w Q S D tr` instructions (which
also bound the cells used); memory below `f`, `d`, `radix w` and `w / 2` are unchanged. -/
theorem exec (MC : MembershipCode M) {w : ℕ} (x : Data (nn MC + 11)) {d f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {D : HData d}
    {tr : List (GL (Fin d) ℤ)} (hw : 2 ≤ w)
    (hbeta : x.regs (TR.beta (nn MC)) = radix w) (hhalf : x.regs (TR.half (nn MC)) = w / 2)
    (hf : x.regs (TR.frontier (nn MC)) = f) (hdd : x.regs (TR.dd (nn MC)) = d)
    (_hgl : GLListAt w x.mem (x.regs (TR.pgl (nn MC))) D.gens f)
    (hgp : TupleTransporterW.GLPairListAt w x.mem (x.regs (TR.pgp (nn MC))) D.gens f)
    (heqs : VecListAt w x.mem (x.regs (TR.peqs (nn MC))) D.eqs.get f)
    (htr : TupleTransporterW.GLPairListAt w x.mem (x.regs (TR.ptr (nn MC))) tr f)
    (hv : TermValid Q S D tr) (hfit : Fits w (f + time MC w Q S D tr)) :
    CitedRun w (program MC) x (TR.frontier (nn MC))
      [TR.dd (nn MC), TR.beta (nn MC), TR.half (nn MC)] f (time MC w Q S D tr) fun y =>
        GLListAt w y.mem (y.regs (TR.resH (nn MC))) (termOut M D tr).1
          (y.regs (TR.frontier (nn MC))) ∧
        TupleTransporterW.GLPairListAt w y.mem (y.regs (TR.resT (nn MC))) (termOut M D tr).2.1
          (y.regs (TR.frontier (nn MC))) ∧
        VecListAt w y.mem (y.regs (TR.resS (nn MC))) (termOut M D tr).2.2.get
          (y.regs (TR.frontier (nn MC))) := by
  obtain ⟨hQ, hS₀, hle, htrS⟩ := hv
  have hbeta' : x.regs beta = radix w := hbeta
  have hhalf' : x.regs half = w / 2 := hhalf
  have hf' : x.regs frontier = f := hf
  have hdd' : x.regs dd = d := hdd
  have hgp' : TupleTransporterW.GLPairListAt w x.mem (x.regs pgp) D.gens f := hgp
  have heqs' : VecListAt w x.mem (x.regs peqs) D.eqs.get f := heqs
  have htr' : TupleTransporterW.GLPairListAt w x.mem (x.regs ptr) tr f := htr
  -- Level-F bounds
  have hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ PointFilterW.Heights.matBits Q ∧
      (Q i j).den ≤ 2 ^ PointFilterW.Heights.matBits Q := fun i j =>
    PointFilterW.Heights.num_den_le_of_ratBits_le (PointFilterW.Heights.ratBits_le_matBits Q i j)
  have haut : ∀ g ∈ closureList S, g ∈ aut Q := fun g hg => closure_le_aut hS₀ hg
  have hgensQ : ∀ g ∈ D.gens, IsQIsometry Q g := fun g hg =>
    haut g (hle (Subgroup.subset_closure hg))
  have hLS : ∀ g ∈ closureList S, ∀ r c,
      digitLen w (g.1 r c).natAbs ≤ VecTransporterW.isoL d (PointFilterW.Heights.matBits Q) :=
    fun g hg r c => VecTransporterW.digitLen_le_isoL hw hQ hbQ g (haut g hg) r c
  have hbS : ∀ g ∈ closureList S, ∀ i j,
      (g.1 i j).natAbs ≤ 2 ^ IntBoundW.isoBits d (PointFilterW.Heights.matBits Q) :=
    fun g hg i j => IntBoundW.natAbs_entry_le_of_isQIsometry hQ hbQ (haut g hg) i j
  have hbe : ∀ v ∈ D.eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ vecsBits D.eqs ∧
      (v j).den ≤ 2 ^ vecsBits D.eqs := fun v hv j =>
    PointFilterW.Heights.num_den_le_of_ratBits_le (ratBits_le_vecsBits hv j)
  have hOb : ∀ g ∈ closureList D.gens, ∀ v ∈ vecAct g (eqsBasis D.eqs), ∀ j,
      ratBits (v j) ≤ tBeta Q D := by
    intro g hg v hv j
    have h := HalvingToolsW.ratBits_vecAct_isometry hQ hbQ hgensQ
      (β := 2 * (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q) + 1) +
        vecsBits (eqsBasis D.eqs))
      (fun v hv j => (ratBits_le_vecsBits hv j).trans (by omega)) (by omega) hg v hv j
    refine h.trans ?_
    unfold tBeta termBeta
    omega
  have hgb : ∀ g ∈ D.gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ tBeta Q D := by
    intro g hg i j
    have h := HalvingToolsW.ratBits_rm_le (hbS g (hle (Subgroup.subset_closure hg))) i j
    refine h.trans ?_
    unfold tBeta termBeta
    omega
  have hLg : ∀ g ∈ Subgroup.closure {u | u ∈ D.gens}, ∀ r c,
      digitLen w (g.1 r c).natAbs ≤ VecTransporterW.isoL d (PointFilterW.Heights.matBits Q) :=
    fun g hg => hLS g (hle hg)
  have hr2S : ∀ g ∈ (rr M D).2, g ∈ closureList S := fun g hg =>
    hle (stabF_snd_mem_closure M D.gens vecAct _ _ g hg)
  have hbr2 : ∀ g ∈ (rr M D).2, ∀ i j,
      (g.1 i j).natAbs ≤ 2 ^ IntBoundW.isoBits d (PointFilterW.Heights.matBits Q) :=
    fun g hg => hbS g (hr2S g hg)
  have hL₁ : ∀ t ∈ tr, ∀ r c,
      digitLen w (t.1 r c).natAbs ≤ VecTransporterW.isoL d (PointFilterW.Heights.matBits Q) ∧
      digitLen w (t⁻¹.1 r c).natAbs ≤ VecTransporterW.isoL d (PointFilterW.Heights.matBits Q) :=
    fun t ht r c => ⟨hLS t (htrS t ht) r c, hLS _ (inv_mem (htrS t ht)) r c⟩
  have hL₂ : ∀ t ∈ (rr M D).2, ∀ r c,
      digitLen w (t.1 r c).natAbs ≤ VecTransporterW.isoL d (PointFilterW.Heights.matBits Q) ∧
      digitLen w (t⁻¹.1 r c).natAbs ≤ VecTransporterW.isoL d (PointFilterW.Heights.matBits Q) :=
    fun t ht r c => ⟨hLS t (hr2S t ht) r c, hLS _ (inv_mem (hr2S t ht)) r c⟩
  -- the costs
  have hT : time MC w Q S D tr = eCost D + sCost M MC Q D + gCost M Q D + pCost M Q D tr +
      kCost d + 100 := rfl
  have hE₁ : eCost D = HalvingToolsW.EqsBasisW.time D.eqs.length d (vecsBits D.eqs) +
      HalvingToolsW.EqsBasisW.alloc D.eqs.length d (vecsBits D.eqs) := rfl
  have hS₁ : sCost M MC Q D = HalvingToolsW.StabVecEqW.time MC d (tBeta Q D)
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) D.gens.length
      (eqsBasis D.eqs).length (actOrbit (HalvingToolsW.encAct D.gens vecAct (N := D.gens.length))
        (fun a b => decide (a = b)) (HalvingToolsW.encGens D.gens.length) (eqsBasis D.eqs)
        (orbitFuel d)).length +
    HalvingToolsW.StabVecEqW.alloc MC d (tBeta Q D)
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) D.gens.length
      (eqsBasis D.eqs).length (actOrbit (HalvingToolsW.encAct D.gens vecAct (N := D.gens.length))
        (fun a b => decide (a = b)) (HalvingToolsW.encGens D.gens.length) (eqsBasis D.eqs)
        (orbitFuel d)).length := rfl
  have hG₁ : gCost M Q D = RadicalRemovalW.GLPairsOfW.time (rr M D).2.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) +
    RadicalRemovalW.GLPairsOfW.alloc (rr M D).2.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) := rfl
  have hP₁ : pCost M Q D tr = RemoveRadicalW.ProdTransW.time tr.length (rr M D).2.length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) +
    RemoveRadicalW.ProdTransW.alloc tr.length (rr M D).2.length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) := rfl
  have hK₁ : kCost d = TakeVecsW.time ((d + 2) / 3) + TakeVecsW.alloc ((d + 2) / 3) + d := rfl
  -- phase 1: a basis of `T`
  unfold CitedRun program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (nn MC + 11), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ ePe := Fin.ne_of_val_ne (by show r.val ≠ 158; omega)
    have n₂ : r ≠ eBeta := Fin.ne_of_val_ne (by show r.val ≠ 159; omega)
    have n₃ : r ≠ eHalf := Fin.ne_of_val_ne (by show r.val ≠ 160; omega)
    have n₄ : r ≠ eFr := Fin.ne_of_val_ne (by show r.val ≠ 161; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hlo₁', hB₁, hlo₁, hhi₁, hm₁, -, -, -, hframe₁⟩ :=
    HalvingToolsW.EqsBasisW.exec_rename (bank MC (hE MC)) (bank_injective MC (hE MC)) hw x₁
      (eqs := D.eqs) (b := vecsBits D.eqs)
      (show x₁.regs eBeta = radix w by subst hx₁; wram_simp [hbeta'])
      (show x₁.regs eHalf = w / 2 by subst hx₁; wram_simp [hhalf'])
      (show x₁.regs eFr = f by subst hx₁; wram_simp [hf'])
      (show VecListAt w x₁.mem (x₁.regs ePe) D.eqs.get f by
        rw [em₁, show x₁.regs ePe = x.regs peqs by subst hx₁; wram_simp]; exact heqs')
      hbe (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs eFr = v := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁r⟩ : ∃ v, y₁.regs eRes = v := ⟨_, rfl⟩
  have hB₁' : VecListAt w y₁.mem B₁ (eqsBasis D.eqs).get F₁ := by
    rw [← hB₁r, ← hF₁]; exact hB₁
  have hlo₁'' : f ≤ B₁ := by rw [← hB₁r]; exact hlo₁'
  have hF₁lo : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hF₁hi : F₁ ≤ f + HalvingToolsW.EqsBasisW.alloc D.eqs.length d (vecsBits D.eqs) := by
    rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (nn MC + 11), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne MC (hE MC) q r hr
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  refine WP.of_execWithin hy₁ ?_
  have y₁pgp : y₁.regs pgp = x.regs pgp := by rw [k₁ pgp (by simp), g₁ pgp (by simp)]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by simp), g₁ dd (by simp), hdd']
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), g₁ beta (by simp), hbeta']
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), g₁ half (by simp), hhalf']
  -- phase 2: the kernel of the action on the basis
  wram_exec [hB₁r, hF₁, y₁pgp, y₁dd, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (nn MC + 11), r.val < 32 → r ≠ pTb → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ sPgl := Fin.ne_of_val_ne (by
      show r.val ≠ 32 + (HalvingToolsW.StabVecEqW.sb MC + 11); omega)
    have n₂ : r ≠ sPvs := Fin.ne_of_val_ne (by
      show r.val ≠ 32 + (HalvingToolsW.StabVecEqW.sb MC + 12); omega)
    have n₃ : r ≠ sDd := Fin.ne_of_val_ne (by
      show r.val ≠ 32 + (HalvingToolsW.StabVecEqW.sb MC + 13); omega)
    have n₄ : r ≠ sBeta := Fin.ne_of_val_ne (by
      show r.val ≠ 32 + (HalvingToolsW.StabVecEqW.sb MC + 14); omega)
    have n₅ : r ≠ sHalf := Fin.ne_of_val_ne (by
      show r.val ≠ 32 + (HalvingToolsW.StabVecEqW.sb MC + 15); omega)
    have n₆ : r ≠ sFr := Fin.ne_of_val_ne (by
      show r.val ≠ 32 + (HalvingToolsW.StabVecEqW.sb MC + 16); omega)
    subst hx₂
    wram_simp
  have x₂pTb : x₂.regs pTb = B₁ := by subst hx₂; wram_simp
  have x₂fr : x₂.regs frontier = F₁ := by subst hx₂; wram_simp
  have x₂sFr : x₂.regs sFr = F₁ := by subst hx₂; wram_simp
  have x₂sDd : x₂.regs sDd = d := by subst hx₂; wram_simp
  have x₂sBeta : x₂.regs sBeta = radix w := by subst hx₂; wram_simp
  have x₂sHalf : x₂.regs sHalf = w / 2 := by subst hx₂; wram_simp
  have x₂sPgl : x₂.regs sPgl = x.regs pgp := by subst hx₂; wram_simp
  have x₂sPvs : x₂.regs sPvs = B₁ := by subst hx₂; wram_simp
  obtain ⟨y₂, hy₂, hR1, hR2, hlo₂, hhi₂, hm₂, -, -, -, -, -, hframe₂⟩ :=
    HalvingToolsW.StabVecEqW.exec_rename MC (bank MC (hS MC)) (bank_injective MC (hS MC)) hw x₂
      (gens := D.gens) (vs₀ := eqsBasis D.eqs) (β := tBeta Q D)
      (L := VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) (f := F₁)
      hQ hgensQ hOb hgb hLg (show x₂.regs sFr = F₁ from x₂sFr) (show x₂.regs sDd = d from x₂sDd)
      (show x₂.regs sBeta = radix w from x₂sBeta) (show x₂.regs sHalf = w / 2 from x₂sHalf)
      (show TupleTransporterW.GLPairListAt w x₂.mem (x₂.regs sPgl) D.gens F₁ by
        rw [em₂, x₂sPgl]; exact (hgp'.mono_mem m₁).mono hF₁lo)
      (show VecListAt w x₂.mem (x₂.regs sPvs) (eqsBasis D.eqs).get F₁ by
        rw [em₂, x₂sPvs]; exact hB₁')
      (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs sFr = v := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ v, y₂.regs sRes1 = v := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₂.regs sRes2 = v := ⟨_, rfl⟩
  have hR1' : GLListAt w y₂.mem H₂ (rr M D).1 F₂ := by rw [← hH₂, ← hF₂]; exact hR1
  have hR2' : GLListAt w y₂.mem R₂ (rr M D).2 F₂ := by rw [← hR₂, ← hF₂]; exact hR2
  have hF₂lo : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hF₂hi : F₂ ≤ F₁ + HalvingToolsW.StabVecEqW.alloc MC d (tBeta Q D)
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) D.gens.length
      (eqsBasis D.eqs).length (actOrbit (HalvingToolsW.encAct D.gens vecAct (N := D.gens.length))
        (fun a b => decide (a = b)) (HalvingToolsW.encGens D.gens.length) (eqsBasis D.eqs)
        (orbitFuel d)).length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (nn MC + 11), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hframe₂ r fun q => bank_ne MC (hS MC) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  refine WP.of_execWithin hy₂ ?_
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp), g₂ beta (by simp) (by simp) (by simp), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by simp), g₂ half (by simp) (by simp) (by simp), y₁half]
  have y₂dd : y₂.regs dd = d := by rw [k₂ dd (by simp), g₂ dd (by simp) (by simp) (by simp), y₁dd]
  have y₂pTb : y₂.regs pTb = B₁ := by rw [k₂ pTb (by simp), x₂pTb]
  have y₂ptr : y₂.regs ptr = x.regs ptr := by
    rw [k₂ ptr (by simp), g₂ ptr (by simp) (by simp) (by simp), k₁ ptr (by simp),
      g₁ ptr (by simp)]
  -- phase 3: the inverses of the transversal
  wram_exec [hH₂, hR₂, hF₂, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin (nn MC + 11), r.val < 32 → r ≠ resH → r ≠ pR2 → r ≠ frontier →
      x₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ gPl := Fin.ne_of_val_ne (by show r.val ≠ 196; omega)
    have n₂ : r ≠ gBeta := Fin.ne_of_val_ne (by show r.val ≠ 197; omega)
    have n₃ : r ≠ gHalf := Fin.ne_of_val_ne (by show r.val ≠ 198; omega)
    have n₄ : r ≠ gFr := Fin.ne_of_val_ne (by show r.val ≠ 199; omega)
    subst hx₃
    wram_simp
  have x₃resH : x₃.regs resH = H₂ := by subst hx₃; wram_simp
  have x₃fr : x₃.regs frontier = F₂ := by subst hx₃; wram_simp
  obtain ⟨y₃, hy₃, hres₃, hP₃, hlo₃, hhi₃, hm₃, -, -, -, hframe₃⟩ :=
    RadicalRemovalW.GLPairsOfW.exec_rename (bank MC (hG MC)) (bank_injective MC (hG MC)) hw x₃
      (S := (rr M D).2) (b := IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) (f := F₂)
      (show x₃.regs gFr = F₂ by subst hx₃; wram_simp)
      (show x₃.regs gBeta = radix w by subst hx₃; wram_simp)
      (show x₃.regs gHalf = w / 2 by subst hx₃; wram_simp)
      (show GLListAt w x₃.mem (x₃.regs gPl) (rr M D).2 F₂ by
        rw [em₃, show x₃.regs gPl = R₂ by subst hx₃; wram_simp]; exact hR2')
      hbr2 (hfit.of_le (by omega))
  have hres₃' : y₃.regs gRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs gFr = v := ⟨_, rfl⟩
  have hP₃' : TupleTransporterW.GLPairListAt w y₃.mem F₂ (rr M D).2 F₃ := by
    rw [← hF₃]; exact hP₃
  have hlo₃' : F₂ + 1 + (rr M D).2.length ≤ y₃.regs gFr := hlo₃
  have hF₃lo : F₂ ≤ F₃ := by rw [← hF₃]; omega
  have hF₃hi : F₃ ≤ F₂ + RadicalRemovalW.GLPairsOfW.alloc (rr M D).2.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) := by rw [← hF₃]; exact hhi₃
  have k₃ : ∀ r : Fin (nn MC + 11), r.val < 32 → y₃.regs r = x₃.regs r :=
    fun r hr => hframe₃ r fun q => bank_ne MC (hG MC) q r hr
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hm₃ c hc, em₃]
  refine WP.of_execWithin hy₃ ?_
  have y₃beta : y₃.regs beta = radix w := by
    rw [k₃ beta (by simp), g₃ beta (by simp) (by simp) (by simp) (by simp), y₂beta]
  have y₃ptr : y₃.regs ptr = x.regs ptr := by
    rw [k₃ ptr (by simp), g₃ ptr (by simp) (by simp) (by simp) (by simp), y₂ptr]
  -- phase 4: the product of the transversals
  wram_exec [hres₃', hF₃, y₃beta, y₃ptr]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have g₄ : ∀ r : Fin (nn MC + 11), r.val < 32 → r ≠ pR2p → r ≠ frontier →
      x₄.regs r = y₃.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ qP1 := Fin.ne_of_val_ne (by show r.val ≠ 116; omega)
    have n₂ : r ≠ qP2 := Fin.ne_of_val_ne (by show r.val ≠ 117; omega)
    have n₃ : r ≠ qBeta := Fin.ne_of_val_ne (by show r.val ≠ 118; omega)
    have n₄ : r ≠ qFr := Fin.ne_of_val_ne (by show r.val ≠ 119; omega)
    subst hx₄
    wram_simp
  have hm₁₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [m₃ c (by omega), m₂ c (by omega), m₁ c hc]
  obtain ⟨y₄, hy₄, hres₄, hP₄, hhi₄, hm₄, -, -, -, hframe₄⟩ :=
    RemoveRadicalW.ProdTransW.exec_rename (bank MC (hP MC)) (bank_injective MC (hP MC)) hw x₄
      (L := VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) (T₁ := tr)
      (T₂ := (rr M D).2) (f := F₃)
      (show x₄.regs qFr = F₃ by subst hx₄; wram_simp)
      (show x₄.regs qBeta = radix w by subst hx₄; wram_simp)
      (show TupleTransporterW.GLPairListAt w x₄.mem (x₄.regs qP1) tr F₃ by
        rw [em₄, show x₄.regs qP1 = x.regs ptr by subst hx₄; wram_simp]
        exact (htr'.mono_mem hm₁₃).mono (by omega))
      (show TupleTransporterW.GLPairListAt w x₄.mem (x₄.regs qP2) (rr M D).2 F₃ by
        rw [em₄, show x₄.regs qP2 = F₂ by subst hx₄; wram_simp]; exact hP₃')
      hL₁ hL₂ (hfit.of_le (by omega))
  have hres₄' : y₄.regs qRes = F₃ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs qFr = v := ⟨_, rfl⟩
  have hP₄' : TupleTransporterW.GLPairListAt w y₄.mem F₃ (prodTransversal tr (rr M D).2) F₄ := by
    rw [← hF₄]; exact hP₄
  have hF₄lo : F₃ ≤ F₄ := by have := hP₄'.1; omega
  have hF₄hi : F₄ ≤ F₃ + RemoveRadicalW.ProdTransW.alloc tr.length (rr M D).2.length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ r : Fin (nn MC + 11), r.val < 32 → y₄.regs r = x₄.regs r :=
    fun r hr => hframe₄ r fun q => bank_ne MC (hP MC) q r hr
  have m₄ : ∀ c < F₃, y₄.mem c = y₃.mem c := fun c hc => by rw [hm₄ c hc, em₄]
  refine WP.of_execWithin hy₄ ?_
  have y₄dd : y₄.regs dd = d := by
    rw [k₄ dd (by simp), g₄ dd (by simp) (by simp) (by simp), k₃ dd (by simp),
      g₃ dd (by simp) (by simp) (by simp) (by simp), y₂dd]
  have y₄pTb : y₄.regs pTb = B₁ := by
    rw [k₄ pTb (by simp), g₄ pTb (by simp) (by simp) (by simp), k₃ pTb (by simp),
      g₃ pTb (by simp) (by simp) (by simp) (by simp), y₂pTb]
  have f2 : Fits w 2 := (fits_self w).of_le hw
  have f3 : Fits w 3 := hfit.of_le (by omega)
  have fd2 : Fits w (d + 2) := hfit.of_le (by omega)
  have fd3 : Fits w ((d + 2) / 3) := hfit.of_le (by omega)
  -- phase 5: the first basis vectors
  wram_exec [hres₄', hF₄, y₄dd, y₄pTb]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ r : Fin (nn MC + 11), r.val < 32 → r ≠ resT → r ≠ frontier → r ≠ two →
      r ≠ three → r ≠ t → r ≠ cnt → x₅.regs r = y₄.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : r ≠ kPv := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ kCnt := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ kFr := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    subst hx₅
    wram_simp
  have x₅resT : x₅.regs resT = F₃ := by subst hx₅; wram_simp
  have hm₁₄ : ∀ c < F₁, y₄.mem c = y₁.mem c := fun c hc => by
    rw [m₄ c (by omega), m₃ c (by omega), m₂ c hc]
  obtain ⟨y₅, hy₅, hres₅, hV₅, hlo₅, hhi₅, hm₅, -, -, hframe₅⟩ :=
    TakeVecsW.exec_rename (bank MC (hK MC)) (bank_injective MC (hK MC)) hw x₅
      (l := eqsBasis D.eqs) (c := (d + 2) / 3) (f := F₄)
      (show x₅.regs kFr = F₄ by subst hx₅; wram_simp)
      (show x₅.regs kCnt = (d + 2) / 3 by subst hx₅; wram_simp)
      (show VecListAt w x₅.mem (x₅.regs kPv) (eqsBasis D.eqs).get F₄ by
        rw [em₅, show x₅.regs kPv = B₁ by subst hx₅; wram_simp]
        exact Proj.vecListAt_mono (hB₁'.mono_mem hm₁₄) (by omega))
      (hfit.of_le (by omega))
  have hres₅' : y₅.regs kRes = F₄ := hres₅
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs kFr = v := ⟨_, rfl⟩
  have hV₅' : VecListAt w y₅.mem F₄ ((eqsBasis D.eqs).take ((d + 2) / 3)).get F₅ := by
    rw [← hF₅]; exact hV₅
  have hF₅lo : F₄ ≤ F₅ := by rw [← hF₅]; exact hlo₅
  have hF₅hi : F₅ ≤ F₄ + TakeVecsW.alloc ((d + 2) / 3) := by rw [← hF₅]; exact hhi₅
  have k₅ : ∀ r : Fin (nn MC + 11), r.val < 32 → y₅.regs r = x₅.regs r :=
    fun r hr => hframe₅ r fun q => bank_ne MC (hK MC) q r hr
  have m₅ : ∀ c < F₄, y₅.mem c = y₄.mem c := fun c hc => by rw [hm₅ c hc, em₅]
  refine WP.of_execWithin hy₅ ?_
  have y₅resH : y₅.regs resH = H₂ := by
    rw [k₅ resH (by simp), g₅ resH (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), k₄ resH (by simp), g₄ resH (by simp) (by simp) (by simp), k₃ resH (by simp),
      x₃resH]
  have y₅resT : y₅.regs resT = F₃ := by rw [k₅ resT (by simp), x₅resT]
  have y₅dd : y₅.regs dd = x.regs dd := by
    rw [k₅ dd (by simp), g₅ dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), y₄dd, hdd']
  have y₅beta : y₅.regs beta = x.regs beta := by
    rw [k₅ beta (by simp), g₅ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), k₄ beta (by simp), g₄ beta (by simp) (by simp) (by simp), y₃beta, hbeta']
  have y₅half : y₅.regs half = x.regs half := by
    rw [k₅ half (by simp), g₅ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), k₄ half (by simp), g₄ half (by simp) (by simp) (by simp), k₃ half (by simp),
      g₃ half (by simp) (by simp) (by simp) (by simp), y₂half, hhalf']
  have hm₂₅ : ∀ c < F₂, y₅.mem c = y₂.mem c := fun c hc => by
    rw [m₅ c (by omega), m₄ c (by omega), m₃ c hc]
  wram_exec [hres₅', hF₅]
  refine ⟨⟨?_, ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun i hi => ?_⟩
  · wram_simp
    rw [y₅resH]
    exact (hR1'.mono_mem hm₂₅).mono (by omega)
  · wram_simp
    rw [y₅resT]
    exact (hP₄'.mono_mem m₅).mono (by omega)
  · wram_simp
    exact hV₅'
  · wram_simp
    rw [m₅ a (by omega), m₄ a (by omega), hm₁₃ a ha]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · wram_simp; exact y₅dd
    · wram_simp; exact y₅beta
    · wram_simp; exact y₅half

end TermW

/-- **The terminal case of Lemma 16 as a `TermCode`** (`termOut M D tr = terminalF …`), from the
membership code `MC` only: the program `TermW.program MC`, the bound `TermW.time MC`, the contract
`TermW.exec`. -/
def termCode {M : MembershipOracle} (MC : MembershipCode M) : TermCode M where
  n := TermW.nn MC
  code := TermW.program MC
  time := TermW.time MC
  exec := TermW.exec MC

/-- **The program of the terminal code depends only on the membership code** (`rfl`). -/
theorem termCode_code {M : MembershipOracle} (MC : MembershipCode M) :
    (termCode MC).code = TermW.program MC :=
  rfl

/-- The bound of the terminal code. -/
theorem termCode_time {M : MembershipOracle} (MC : MembershipCode M) :
    (termCode MC).time = TermW.time MC :=
  rfl

end SingleExponentialLIP.WordRAM.Lemma16W
