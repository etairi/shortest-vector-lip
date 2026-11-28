import SingleExponentialLIP.WordRAM.Linear.Lemma16WStepF
import SingleExponentialLIP.WordRAM.Linear.HalvingTools6
import SingleExponentialLIP.WordRAM.Groups.PointFilter5

/-!
# Lemma 16 on the word RAM: the balanced tail of the halving step

The balanced outcome of the halving step (Lemma 14 of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors*, Section 5.1; `balTailF` of
`WordRAM/Linear/Lemma16WStepF.lean`): "If the sum is balanced, its stabilizer in `P₀` has index
at most `2^{#summands}`": the stabilizer `r₃ = stabF M g₂ vecAct spanEqB Sb` of the subspace
spanned by `Sb` (orbit search on subspaces, `HalvingToolsW.StabVecSpanW`), and the product
`prodTransversal t₁ (prodTransversal t₂ r₃.2)` of the three transversals (`GLPairsOfW` for the
inverses, `ProdTransW` twice). No numbered statement of the paper is proved here.

## The program `BalTailW.program C`

Own registers `pg2 0` (the generators `g₂` with inverses, `GLPairListAt`), `pSb 1` (`Sb`,
`VecListAt`), `pt1 2`, `pt2 3` (the transversals `t₁`, `t₂`, `GLListAt`), `dd 4`, `beta 5`,
`half 6`, `frontier 7`, outputs `resH 8` (`r₃.1`, `GLListAt`) and `resT 9` (the product,
`GLPairListAt`); the called programs run in the bank `32 + j`. The program depends only on the
membership code `C`. `BalTailW.exec`: exact, for isometries of a positive definite `Q`, within
`cost C Q g₂ Sb t₁ t₂ βS` (instructions and cells; bit lengths of `Q` and of `Sb`, lengths, the
orbit length).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.BalancedSplitF Algorithm.PairStabilizer

namespace BalTailW

variable {M : MembershipOracle}

/-- The size of the bank. -/
abbrev bk (C : MembershipCode M) : ℕ := HalvingToolsW.StabVecSpanW.sb C + 21 + 178

/-- The bank: register `j` of a called program is register `32 + j`. -/
def bank (C : MembershipCode M) {k : ℕ} (h : k ≤ bk C) (j : Fin k) : Fin (32 + bk C) :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem bank_injective (C : MembershipCode M) {k : ℕ} (h : k ≤ bk C) : (bank C h).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem bank_ne (C : MembershipCode M) {k : ℕ} (h : k ≤ bk C) (j : Fin k) (i : Fin (32 + bk C))
    (hi : i.val < 32) : bank C h j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

/-- `StabVecSpanW` fits the bank. -/
theorem hV (C : MembershipCode M) : HalvingToolsW.StabVecSpanW.sb C + 21 ≤ bk C := by
  unfold bk; omega

/-- `GLPairsOfW` fits the bank. -/
theorem hGP (C : MembershipCode M) : 178 ≤ bk C := by unfold bk; omega

/-- `ProdTransW` fits the bank. -/
theorem hPT (C : MembershipCode M) : 101 ≤ bk C := by unfold bk; omega

section Regs

variable {C : MembershipCode M}

/-- Input: the generators `g₂` with inverses (`GLPairListAt`; preserved). -/
abbrev pg2 : Fin (32 + bk C) := ⟨0, by omega⟩
/-- Input: the basis `Sb` (`VecListAt`; preserved). -/
abbrev pSb : Fin (32 + bk C) := ⟨1, by omega⟩
/-- Input: the transversal `t₁` (`GLListAt`; preserved). -/
abbrev pt1 : Fin (32 + bk C) := ⟨2, by omega⟩
/-- Input: the transversal `t₂` (`GLListAt`; preserved). -/
abbrev pt2 : Fin (32 + bk C) := ⟨3, by omega⟩
/-- The dimension `d` (preserved). -/
abbrev dd : Fin (32 + bk C) := ⟨4, by omega⟩
/-- `radix w` (preserved). -/
abbrev beta : Fin (32 + bk C) := ⟨5, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half : Fin (32 + bk C) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + bk C) := ⟨7, by omega⟩
/-- Output: the generators of `r₃` (`GLListAt`). -/
abbrev resH : Fin (32 + bk C) := ⟨8, by omega⟩
/-- Output: the product of the transversals (`GLPairListAt`). -/
abbrev resT : Fin (32 + bk C) := ⟨9, by omega⟩
/-- The transversal of `r₃` (`GLListAt`). -/
abbrev r32 : Fin (32 + bk C) := ⟨10, by omega⟩
/-- `t₁` with inverses. -/
abbrev q1 : Fin (32 + bk C) := ⟨11, by omega⟩
/-- `t₂` with inverses. -/
abbrev q2 : Fin (32 + bk C) := ⟨12, by omega⟩
/-- `r₃.2` with inverses. -/
abbrev q3 : Fin (32 + bk C) := ⟨13, by omega⟩
/-- `prodTransversal t₂ r₃.2`. -/
abbrev pp : Fin (32 + bk C) := ⟨14, by omega⟩

/-- Bank register `StabVecSpanW.pgl`. -/
abbrev vPgl : Fin (32 + bk C) := ⟨32 + (HalvingToolsW.StabVecSpanW.sb C + 11), by unfold bk; omega⟩
/-- Bank register `StabVecSpanW.pvs`. -/
abbrev vPvs : Fin (32 + bk C) := ⟨32 + (HalvingToolsW.StabVecSpanW.sb C + 12), by unfold bk; omega⟩
/-- Bank register `StabVecSpanW.dd`. -/
abbrev vDd : Fin (32 + bk C) := ⟨32 + (HalvingToolsW.StabVecSpanW.sb C + 13), by unfold bk; omega⟩
/-- Bank register `StabVecSpanW.beta`. -/
abbrev vBeta : Fin (32 + bk C) := ⟨32 + (HalvingToolsW.StabVecSpanW.sb C + 14), by unfold bk; omega⟩
/-- Bank register `StabVecSpanW.half`. -/
abbrev vHalf : Fin (32 + bk C) := ⟨32 + (HalvingToolsW.StabVecSpanW.sb C + 15), by unfold bk; omega⟩
/-- Bank register `StabVecSpanW.frontier`. -/
abbrev vFr : Fin (32 + bk C) := ⟨32 + (HalvingToolsW.StabVecSpanW.sb C + 16), by unfold bk; omega⟩
/-- Bank register `StabVecSpanW.res1`. -/
abbrev vRes1 : Fin (32 + bk C) := ⟨32 + (HalvingToolsW.StabVecSpanW.sb C + 17), by unfold bk; omega⟩
/-- Bank register `StabVecSpanW.res2`. -/
abbrev vRes2 : Fin (32 + bk C) := ⟨32 + (HalvingToolsW.StabVecSpanW.sb C + 18), by unfold bk; omega⟩
/-- Bank register `GLPairsOfW.pl`. -/
abbrev gPl : Fin (32 + bk C) := ⟨196, by unfold bk; omega⟩
/-- Bank register `GLPairsOfW.beta`. -/
abbrev gBeta : Fin (32 + bk C) := ⟨197, by unfold bk; omega⟩
/-- Bank register `GLPairsOfW.half`. -/
abbrev gHalf : Fin (32 + bk C) := ⟨198, by unfold bk; omega⟩
/-- Bank register `GLPairsOfW.frontier`. -/
abbrev gFr : Fin (32 + bk C) := ⟨199, by unfold bk; omega⟩
/-- Bank register `GLPairsOfW.res`. -/
abbrev gRes : Fin (32 + bk C) := ⟨200, by unfold bk; omega⟩
/-- Bank register `ProdTransW.p1`. -/
abbrev tP1 : Fin (32 + bk C) := ⟨116, by unfold bk; omega⟩
/-- Bank register `ProdTransW.p2`. -/
abbrev tP2 : Fin (32 + bk C) := ⟨117, by unfold bk; omega⟩
/-- Bank register `ProdTransW.beta`. -/
abbrev tBeta : Fin (32 + bk C) := ⟨118, by unfold bk; omega⟩
/-- Bank register `ProdTransW.frontier`. -/
abbrev tFr : Fin (32 + bk C) := ⟨119, by unfold bk; omega⟩
/-- Bank register `ProdTransW.res`. -/
abbrev tRes : Fin (32 + bk C) := ⟨120, by unfold bk; omega⟩

end Regs

/-- **The stabilizer call** (`StabVecSpanW`). -/
def stabCall (C : MembershipCode M) : Code .standard (32 + bk C) := ram[
  vPgl ← pg2; vPvs ← pSb; vDd ← dd; vBeta ← beta; vHalf ← half; vFr ← frontier;
  ⟪(HalvingToolsW.StabVecSpanW.program C).rename (bank C (hV C))⟫;
  resH ← vRes1; r32 ← vRes2; frontier ← vFr ]

/-- **A list with inverses** (`GLPairsOfW`) from `src` into `dst`. -/
def pairsCall (C : MembershipCode M) (src dst : Fin (32 + bk C)) : Code .standard (32 + bk C) :=
  ram[ gPl ← src; gBeta ← beta; gHalf ← half; gFr ← frontier;
    ⟪RadicalRemovalW.GLPairsOfW.program.rename (bank C (hGP C))⟫; dst ← gRes; frontier ← gFr ]

/-- **A product of transversals** (`ProdTransW`) of `a` and `b` into `dst`. -/
def prodCall (C : MembershipCode M) (a b dst : Fin (32 + bk C)) : Code .standard (32 + bk C) :=
  ram[ tP1 ← a; tP2 ← b; tBeta ← beta; tFr ← frontier;
    ⟪RemoveRadicalW.ProdTransW.program.rename (bank C (hPT C))⟫; dst ← tRes; frontier ← tFr ]

/-- **The balanced tail on the word RAM.** -/
def program (C : MembershipCode M) : Code .standard (32 + bk C) := ram[
  ⟪stabCall C⟫; ⟪pairsCall C pt1 q1⟫; ⟪pairsCall C pt2 q2⟫; ⟪pairsCall C r32 q3⟫;
  ⟪prodCall C q2 q3 pp⟫; ⟪prodCall C q1 pp resT⟫ ]

/-- The own registers outside `W` keep their values. -/
def Keeps (C : MembershipCode M) (x y : Data (32 + bk C)) (W : List (Fin (32 + bk C))) : Prop :=
  ∀ i : Fin (32 + bk C), i.val < 32 → i ∉ W → y.regs i = x.regs i

/-! ### The calls -/

/-- The length of the orbit list of the stabilizer search of `Sb`. -/
abbrev orbLen {d : ℕ} (g₂ : List (GL (Fin d) ℤ)) (Sb : List (Vec d)) : ℕ :=
  (actOrbit (HalvingToolsW.encAct g₂ vecAct (N := g₂.length)) spanEqB
    (HalvingToolsW.encGens g₂.length) Sb (orbitFuel d)).length

set_option maxHeartbeats 8000000 in
/-- **The stabilizer call.** -/
theorem stabCall_exec (C : MembershipCode M) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bk C))
    {d f β L : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {g₂ : List (GL (Fin d) ℤ)} {Sb : List (Vec d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hg₂ : TupleTransporterW.GLPairListAt w x.mem (x.regs pg2) g₂ f)
    (hSb : VecListAt w x.mem (x.regs pSb) Sb.get f) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ g₂, IsQIsometry Q g)
    (hOb : ∀ g ∈ closureList g₂, ∀ v ∈ vecAct g Sb, ∀ j, ratBits (v j) ≤ β)
    (hgb : ∀ g ∈ g₂, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ g₂}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + HalvingToolsW.StabVecSpanW.alloc C d β L g₂.length Sb.length
      (orbLen g₂ Sb))) :
    ∃ y, ExecWithin w (stabCall C) x y
        (HalvingToolsW.StabVecSpanW.time C d β L g₂.length Sb.length
          (orbLen g₂ Sb) + 9) ∧
      GLListAt w y.mem (y.regs resH) (stabF M g₂ vecAct spanEqB Sb).1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs r32) (stabF M g₂ vecAct spanEqB Sb).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + HalvingToolsW.StabVecSpanW.alloc C d β L g₂.length Sb.length
        (orbLen g₂ Sb) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps C x y [resH, r32, frontier] := by
  unfold stabCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bk C), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ vPgl :=
      Fin.ne_of_val_ne (by show r.val ≠ 32 + (HalvingToolsW.StabVecSpanW.sb C + 11); omega)
    have n₁ : r ≠ vPvs :=
      Fin.ne_of_val_ne (by show r.val ≠ 32 + (HalvingToolsW.StabVecSpanW.sb C + 12); omega)
    have n₂ : r ≠ vDd :=
      Fin.ne_of_val_ne (by show r.val ≠ 32 + (HalvingToolsW.StabVecSpanW.sb C + 13); omega)
    have n₃ : r ≠ vBeta :=
      Fin.ne_of_val_ne (by show r.val ≠ 32 + (HalvingToolsW.StabVecSpanW.sb C + 14); omega)
    have n₄ : r ≠ vHalf :=
      Fin.ne_of_val_ne (by show r.val ≠ 32 + (HalvingToolsW.StabVecSpanW.sb C + 15); omega)
    have n₅ : r ≠ vFr :=
      Fin.ne_of_val_ne (by show r.val ≠ 32 + (HalvingToolsW.StabVecSpanW.sb C + 16); omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs vPgl = x.regs pg2 := by subst hx₁; wram_simp
  have e₁ : x₁.regs vPvs = x.regs pSb := by subst hx₁; wram_simp
  have e₂ : x₁.regs vDd = d := by subst hx₁; wram_simp [hdd]
  have e₃ : x₁.regs vBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs vHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₅ : x₁.regs vFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, ⟨o₁, o₂, o₃, o₄, o₅, -⟩, hframe⟩ := ExecWithin.rename_post
    (bank_injective C (hV C))
    (HalvingToolsW.StabVecSpanW.exec C hw (x₁.comap (bank C (hV C))) (Q := Q) hQ hgens hOb hgb hL
      (show x₁.regs vFr = f from e₅) (show x₁.regs vDd = d from e₂)
      (show x₁.regs vBeta = radix w from e₃) (show x₁.regs vHalf = w / 2 from e₄)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs vPgl) g₂ f by rw [e₀, em₁]; exact hg₂)
      (show VecListAt w x₁.mem (x₁.regs vPvs) Sb.get f by rw [e₁, em₁]; exact hSb) hfit)
  have k₁ : ∀ r : Fin (32 + bk C), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne C (hV C) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs vFr = v := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ v, y₁.regs vRes1 = v := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ v, y₁.regs vRes2 = v := ⟨_, rfl⟩
  have o₁' : GLListAt w y₁.mem H₁ (stabF M g₂ vecAct spanEqB Sb).1 F₁ := by
    rw [← hH₁, ← hF₁]; exact o₁
  have o₂' : GLListAt w y₁.mem T₁ (stabF M g₂ vecAct spanEqB Sb).2 F₁ := by
    rw [← hT₁, ← hF₁]; exact o₂
  have o₃' : f ≤ F₁ := by rw [← hF₁]; exact o₃
  have o₄' : F₁ ≤ f + HalvingToolsW.StabVecSpanW.alloc C d β L g₂.length Sb.length
      (orbLen g₂ Sb) := by rw [← hF₁]; exact o₄
  have o₅' : ∀ a < f, y₁.mem a = x.mem a := fun a ha => (o₅ a ha).trans (congrFun em₁ a)
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hF₁, hH₁, hT₁]
  refine ⟨by simp only [orbLen]; omega, ?_, ?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  all_goals try wram_simp
  · exact o₁'
  · exact o₂'
  · exact o₃'
  · exact o₄'
  · exact o₅' a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **A list with inverses** from `src` into `dst`. -/
theorem pairsCall_exec (C : MembershipCode M) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bk C))
    {d b f : ℕ} {S : List (GL (Fin d) ℤ)} (src dst : Fin (32 + bk C))
    (hdst : dst.val < 32) (hdf : dst ≠ frontier)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hS : GLListAt w x.mem (x.regs src) S f) (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + RadicalRemovalW.GLPairsOfW.alloc S.length d b)) :
    ∃ y, ExecWithin w (pairsCall C src dst) x y (RadicalRemovalW.GLPairsOfW.time S.length d b + 8) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs dst) S (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + RadicalRemovalW.GLPairsOfW.alloc S.length d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps C x y [dst, frontier] := by
  unfold pairsCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bk C), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ gPl := Fin.ne_of_val_ne (by show r.val ≠ 196; omega)
    have n₁ : r ≠ gBeta := Fin.ne_of_val_ne (by show r.val ≠ 197; omega)
    have n₂ : r ≠ gHalf := Fin.ne_of_val_ne (by show r.val ≠ 198; omega)
    have n₃ : r ≠ gFr := Fin.ne_of_val_ne (by show r.val ≠ 199; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs gPl = x.regs src := by subst hx₁; wram_simp
  have e₁ : x₁.regs gBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs gHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs gFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, c₅, -, -, -, hframe⟩ :=
    RadicalRemovalW.GLPairsOfW.exec_rename (bank C (hGP C)) (bank_injective C (hGP C)) hw x₁
      (b := b) (show x₁.regs gFr = f from e₃) (show x₁.regs gBeta = radix w from e₁)
      (show x₁.regs gHalf = w / 2 from e₂)
      (show GLListAt w x₁.mem (x₁.regs gPl) S f by rw [e₀, em₁]; exact hS) hb hfit
  have k₁ : ∀ r : Fin (32 + bk C), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne C (hGP C) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs gFr = v := ⟨_, rfl⟩
  have c₁' : y₁.regs gRes = f := c₁
  have c₂' : TupleTransporterW.GLPairListAt w y₁.mem f S F₁ := by rw [← hF₁]; exact c₂
  have c₃' : f + 1 + S.length ≤ F₁ := by rw [← hF₁]; exact c₃
  have c₄' : F₁ ≤ f + RadicalRemovalW.GLPairsOfW.alloc S.length d b := by rw [← hF₁]; exact c₄
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', hF₁]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hdf, Function.update_self]
    exact c₂'
  · wram_simp
    omega
  · wram_simp
    exact c₄'
  · wram_simp
    rw [c₅ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 8000000 in
/-- **A product of transversals** of `a` and `b` into `dst`. -/
theorem prodCall_exec (C : MembershipCode M) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bk C))
    {d L f : ℕ} {T₁ T₂ : List (GL (Fin d) ℤ)} (a b dst : Fin (32 + bk C))
    (hb : b.val < 32) (hdst : dst.val < 32) (hdf : dst ≠ frontier)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hT₁ : TupleTransporterW.GLPairListAt w x.mem (x.regs a) T₁ f)
    (hT₂ : TupleTransporterW.GLPairListAt w x.mem (x.regs b) T₂ f)
    (hL₁ : ∀ t ∈ T₁, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hL₂ : ∀ t ∈ T₂, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L)) :
    ∃ y, ExecWithin w (prodCall C a b dst) x y
        (RemoveRadicalW.ProdTransW.time T₁.length T₂.length d L + 8) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs dst) (prodTransversal T₁ T₂)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L ∧
      (∀ c < f, y.mem c = x.mem c) ∧ Keeps C x y [dst, frontier] := by
  unfold prodCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bk C), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₀ : r ≠ tP1 := Fin.ne_of_val_ne (by show r.val ≠ 116; omega)
    have n₁ : r ≠ tP2 := Fin.ne_of_val_ne (by show r.val ≠ 117; omega)
    have n₂ : r ≠ tBeta := Fin.ne_of_val_ne (by show r.val ≠ 118; omega)
    have n₃ : r ≠ tFr := Fin.ne_of_val_ne (by show r.val ≠ 119; omega)
    subst hx₁
    wram_simp
  have e₀ : x₁.regs tP1 = x.regs a := by subst hx₁; wram_simp
  have e₁ : x₁.regs tP2 = x.regs b := by subst hx₁; wram_simp
  have e₂ : x₁.regs tBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs tFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, c₁, c₂, c₃, c₄, -, -, -, hframe⟩ :=
    RemoveRadicalW.ProdTransW.exec_rename (bank C (hPT C)) (bank_injective C (hPT C)) hw x₁
      (L := L) (show x₁.regs tFr = f from e₃) (show x₁.regs tBeta = radix w from e₂)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs tP1) T₁ f by rw [e₀, em₁]; exact hT₁)
      (show TupleTransporterW.GLPairListAt w x₁.mem (x₁.regs tP2) T₂ f by rw [e₁, em₁]; exact hT₂)
      hL₁ hL₂ hfit
  have k₁ : ∀ r : Fin (32 + bk C), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe r fun q => bank_ne C (hPT C) q r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs tFr = v := ⟨_, rfl⟩
  have c₁' : y₁.regs tRes = f := c₁
  have c₂' : TupleTransporterW.GLPairListAt w y₁.mem f (prodTransversal T₁ T₂) F₁ := by
    rw [← hF₁]; exact c₂
  have c₃' : F₁ ≤ f + RemoveRadicalW.ProdTransW.alloc T₁.length T₂.length d L := by
    rw [← hF₁]; exact c₃
  have c₅' : f ≤ F₁ := by have := c₂'.1; omega
  refine WP.of_execWithin hy₁ ?_
  wram_exec [c₁', hF₁]
  refine ⟨?_, ?_, ?_, fun c hc => ?_, fun i hi hW => ?_⟩
  · simp only [Data.set_regs, Data.set_mem]
    rw [Function.update_of_ne hdf, Function.update_self]
    exact c₂'
  · wram_simp
    exact c₅'
  · wram_simp
    exact c₃'
  · wram_simp
    rw [c₄ c hc, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    simp only [Data.set_regs, Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [k₁ i hi, g₁ i hi]

/-! ### The balanced tail -/

variable {d : ℕ}

/-- The bit bound of the orbit points (`ratBits_vecAct_isometry`) and of the generators, for
entries of `Sb` of at most `βS` bits. -/
abbrev betaO (Q : Matrix (Fin d) (Fin d) ℚ) (βS : ℕ) : ℕ :=
  4 * (βS + 2 * (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q) + 1)) * d +
    2 * (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q) + 1) + 3

/-- **The cost of the balanced tail** (instructions and cells): the stabilizer search, the three
lists with inverses, the two products, at the bit lengths of `Q`, the bit bound `βS` of `Sb`,
the lengths and the orbit length. -/
def cost (C : MembershipCode M) (Q : Matrix (Fin d) (Fin d) ℚ) (g₂ : List (GL (Fin d) ℤ))
    (Sb : List (Vec d)) (t₁ t₂ : List (GL (Fin d) ℤ)) (βS : ℕ) : ℕ :=
  HalvingToolsW.StabVecSpanW.time C d (betaO Q βS)
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) g₂.length Sb.length
      (orbLen g₂ Sb) +
    HalvingToolsW.StabVecSpanW.alloc C d (betaO Q βS)
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) g₂.length Sb.length
      (orbLen g₂ Sb) +
    RadicalRemovalW.GLPairsOfW.time t₁.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) +
    RadicalRemovalW.GLPairsOfW.alloc t₁.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) +
    RadicalRemovalW.GLPairsOfW.time t₂.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) +
    RadicalRemovalW.GLPairsOfW.alloc t₂.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) +
    RadicalRemovalW.GLPairsOfW.time (stabF M g₂ vecAct spanEqB Sb).2.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) +
    RadicalRemovalW.GLPairsOfW.alloc (stabF M g₂ vecAct spanEqB Sb).2.length d
      (IntBoundW.isoBits d (PointFilterW.Heights.matBits Q)) +
    RemoveRadicalW.ProdTransW.time t₂.length (stabF M g₂ vecAct spanEqB Sb).2.length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) +
    RemoveRadicalW.ProdTransW.alloc t₂.length (stabF M g₂ vecAct spanEqB Sb).2.length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) +
    RemoveRadicalW.ProdTransW.time t₁.length
      (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2).length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) +
    RemoveRadicalW.ProdTransW.alloc t₁.length
      (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2).length d
      (VecTransporterW.isoL d (PointFilterW.Heights.matBits Q)) + 100

/-- The transversal of a stabilizer lies in the group (values of programs on the generators). -/
theorem stabF_snd_mem (gens : List (GL (Fin d) ℤ)) {X : Type*} (act : GL (Fin d) ℤ → X → X)
    (r : X → X → Bool) (x₀ : X) : ∀ t ∈ (stabF M gens act r x₀).2, t ∈ closureList gens := by
  intro t ht
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
  exact SLP.eval_mem_closure gens e.2

set_option maxHeartbeats 32000000 in
/-- **The balanced tail on the word RAM** (refines `balTailF M g₂ Sb t₁ t₂`). For `Q`-isometries
`g₂` (with inverses, `GLPairListAt`), `t₁`, `t₂` (`GLListAt`) of a positive definite `Q`, a list
`Sb` (`VecListAt`) with entries of at most `βS` bits, all below the frontier `f`, the program writes
the generators `(stabF M g₂ vecAct spanEqB Sb).1` of the stabilizer of the span of `Sb` at `resH`
(`GLListAt`) and `prodTransversal t₁ (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2)` at
`resT` (`GLPairListAt`), within `cost C Q g₂ Sb t₁ t₂ βS` instructions (which also bound the
cells used). Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode M) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bk C)) {f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {g₂ t₁ t₂ : List (GL (Fin d) ℤ)} {Sb : List (Vec d)} {βS : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hg₂ : TupleTransporterW.GLPairListAt w x.mem (x.regs pg2) g₂ f)
    (hSb : VecListAt w x.mem (x.regs pSb) Sb.get f)
    (ht₁ : GLListAt w x.mem (x.regs pt1) t₁ f) (ht₂ : GLListAt w x.mem (x.regs pt2) t₂ f)
    (hQ : Q.PosDef) (hiso₂ : ∀ g ∈ g₂, IsQIsometry Q g) (hiso₁ : ∀ t ∈ t₁, IsQIsometry Q t)
    (hisoT : ∀ t ∈ t₂, IsQIsometry Q t) (hβS : ∀ v ∈ Sb, ∀ j, ratBits (v j) ≤ βS)
    (hfit : Fits w (f + cost C Q g₂ Sb t₁ t₂ βS)) :
    ∃ y, ExecWithin w (program C) x y (cost C Q g₂ Sb t₁ t₂ βS) ∧
      GLListAt w y.mem (y.regs resH) (stabF M g₂ vecAct spanEqB Sb).1 (y.regs frontier) ∧
      TupleTransporterW.GLPairListAt w y.mem (y.regs resT)
        (prodTransversal t₁ (prodTransversal t₂ (stabF M g₂ vecAct spanEqB Sb).2))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + cost C Q g₂ Sb t₁ t₂ βS ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps C x y [resH, resT, r32, q1, q2, q3, pp, frontier] := by
  have hbQ := PointFilterClosed.le_matBits Q
  set b := IntBoundW.isoBits d (PointFilterW.Heights.matBits Q) with hbdef
  set L := VecTransporterW.isoL d (PointFilterW.Heights.matBits Q) with hLdef
  set r₃ := stabF M g₂ vecAct spanEqB Sb with hr₃
  have hc : cost C Q g₂ Sb t₁ t₂ βS =
      HalvingToolsW.StabVecSpanW.time C d (betaO Q βS) L g₂.length Sb.length (orbLen g₂ Sb) +
      HalvingToolsW.StabVecSpanW.alloc C d (betaO Q βS) L g₂.length Sb.length (orbLen g₂ Sb) +
      RadicalRemovalW.GLPairsOfW.time t₁.length d b + RadicalRemovalW.GLPairsOfW.alloc t₁.length d b +
      RadicalRemovalW.GLPairsOfW.time t₂.length d b + RadicalRemovalW.GLPairsOfW.alloc t₂.length d b +
      RadicalRemovalW.GLPairsOfW.time r₃.2.length d b +
      RadicalRemovalW.GLPairsOfW.alloc r₃.2.length d b +
      RemoveRadicalW.ProdTransW.time t₂.length r₃.2.length d L +
      RemoveRadicalW.ProdTransW.alloc t₂.length r₃.2.length d L +
      RemoveRadicalW.ProdTransW.time t₁.length (prodTransversal t₂ r₃.2).length d L +
      RemoveRadicalW.ProdTransW.alloc t₁.length (prodTransversal t₂ r₃.2).length d L + 100 := rfl
  have haut₂ : closureList g₂ ≤ aut Q := closure_le_aut hiso₂
  have hr₃aut : ∀ t ∈ r₃.2, t ∈ aut Q := fun t ht => haut₂ (stabF_snd_mem g₂ vecAct _ _ t ht)
  have hbS : ∀ g ∈ aut Q, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b := fun g hg i j =>
    IntBoundW.natAbs_entry_le_of_isQIsometry hQ hbQ hg i j
  have hLS : ∀ g ∈ aut Q, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L := fun g hg r c =>
    VecTransporterW.digitLen_le_isoL hw hQ hbQ g hg r c
  have hOb : ∀ g ∈ closureList g₂, ∀ v ∈ vecAct g Sb, ∀ j, ratBits (v j) ≤ betaO Q βS := by
    intro g hg v hv j
    have h := HalvingToolsW.ratBits_vecAct_isometry hQ hbQ hiso₂ (β := βS + 2 * (b + 1))
      (fun v hv j => (hβS v hv j).trans (by omega)) (by omega) hg v hv j
    refine h.trans ?_
    show _ ≤ 4 * (βS + 2 * (b + 1)) * d + 2 * (b + 1) + 3
    omega
  have hgb : ∀ g ∈ g₂, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ betaO Q βS := by
    intro g hg i j
    have h := HalvingToolsW.ratBits_rm_le (hbS g (hiso₂ g hg)) i j
    refine h.trans ?_
    show _ ≤ 4 * (βS + 2 * (b + 1)) * d + 2 * (b + 1) + 3
    omega
  have hLpair : ∀ T : List (GL (Fin d) ℤ), (∀ t ∈ T, t ∈ aut Q) → ∀ t ∈ T, ∀ r c,
      digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L :=
    fun T hT t ht r c => ⟨hLS t (hT t ht) r c, hLS _ (inv_mem (hT t ht)) r c⟩
  refine WP.exists_execWithin ?_
  unfold program
  -- the stabilizer
  obtain ⟨y₁, hy₁, a₁, a₂, a₃, a₄, a₅, a₆⟩ :=
    stabCall_exec C hw x (Q := Q) (β := betaO Q βS) (L := L) hbeta hhalf hf hdd hg₂ hSb hQ hiso₂
      hOb hgb (fun g hg r c => hLS g (haut₂ hg) r c) (hfit.of_le (by rw [hc] at *; omega))
  refine WP.seq ?_
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at a₁ a₂ a₃ a₄
  have y₁beta : y₁.regs beta = radix w := by rw [a₆ beta (by simp) (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [a₆ half (by simp) (by simp), hhalf]
  -- `t₁` with inverses
  obtain ⟨y₂, hy₂, b₁, b₂, b₃, b₄, b₅⟩ :=
    pairsCall_exec C hw y₁ (b := b) (S := t₁) pt1 q1 (by simp) (by simp) y₁beta y₁half hF₁
      (by rw [a₆ pt1 (by simp) (by simp)]; exact (ht₁.mono_mem a₅).mono a₃)
      (fun t ht => hbS t (hiso₁ t ht)) (hfit.of_le (by rw [hc] at *; omega))
  refine WP.seq ?_
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at b₁ b₂ b₃
  have y₂beta : y₂.regs beta = radix w := by rw [b₅ beta (by simp) (by simp), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by rw [b₅ half (by simp) (by simp), y₁half]
  have m₂₀ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [b₄ a (by omega), a₅ a ha]
  -- `t₂` with inverses
  obtain ⟨y₃, hy₃, c₁, c₂, c₃, c₄, c₅⟩ :=
    pairsCall_exec C hw y₂ (b := b) (S := t₂) pt2 q2 (by simp) (by simp) y₂beta y₂half hF₂
      (by rw [b₅ pt2 (by simp) (by simp), a₆ pt2 (by simp) (by simp)]
          exact (ht₂.mono_mem m₂₀).mono (by omega))
      (fun t ht => hbS t (hisoT t ht)) (hfit.of_le (by rw [hc] at *; omega))
  refine WP.seq ?_
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at c₁ c₂ c₃
  have y₃beta : y₃.regs beta = radix w := by rw [c₅ beta (by simp) (by simp), y₂beta]
  have y₃half : y₃.regs half = w / 2 := by rw [c₅ half (by simp) (by simp), y₂half]
  have m₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [c₄ a (by omega), b₄ a ha]
  -- `r₃.2` with inverses
  obtain ⟨y₄, hy₄, d₁, d₂, d₃, d₄, d₅⟩ :=
    pairsCall_exec C hw y₃ (b := b) (S := r₃.2) r32 q3 (by simp) (by simp) y₃beta y₃half hF₃
      (by rw [c₅ r32 (by simp) (by simp), b₅ r32 (by simp) (by simp)]
          exact (a₂.mono_mem m₃₁).mono (by omega))
      (fun t ht => hbS t (hr₃aut t ht)) (hfit.of_le (by rw [hc] at *; omega))
  refine WP.seq ?_
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hF₄] at d₁ d₂ d₃
  have y₄beta : y₄.regs beta = radix w := by rw [d₅ beta (by simp) (by simp), y₃beta]
  -- `prodTransversal t₂ r₃.2`
  obtain ⟨y₅, hy₅, e₁, e₂, e₃, e₄, e₅⟩ :=
    prodCall_exec C hw y₄ (L := L) (T₁ := t₂) (T₂ := r₃.2) q2 q3 pp (by simp) (by simp) (by simp)
      y₄beta hF₄
      (by rw [d₅ q2 (by simp) (by simp)]
          exact (c₁.mono_mem fun a ha => d₄ a ha).mono d₂)
      d₁ (hLpair t₂ fun t ht => hisoT t ht) (hLpair r₃.2 hr₃aut)
      (hfit.of_le (by rw [hc] at *; omega))
  refine WP.seq ?_
  refine WP.of_execWithin hy₅ ?_
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs frontier = v := ⟨_, rfl⟩
  rw [hF₅] at e₁ e₂ e₃
  have y₅beta : y₅.regs beta = radix w := by rw [e₅ beta (by simp) (by simp), y₄beta]
  have hprodAut : ∀ t ∈ prodTransversal t₂ r₃.2, t ∈ aut Q :=
    LoopW.mem_of_mem_prodTransversal (fun t ht => hisoT t ht) hr₃aut
  -- `prodTransversal t₁ (prodTransversal t₂ r₃.2)`
  obtain ⟨y₆, hy₆, g₁, g₂', g₃, g₄, g₅⟩ :=
    prodCall_exec C hw y₅ (L := L) (T₁ := t₁) (T₂ := prodTransversal t₂ r₃.2) q1 pp resT
      (by simp) (by simp) (by simp) y₅beta hF₅
      (by rw [e₅ q1 (by simp) (by simp), d₅ q1 (by simp) (by simp), c₅ q1 (by simp) (by simp)]
          exact (b₁.mono_mem fun a ha => by rw [e₄ a (by omega), d₄ a (by omega), c₄ a ha]).mono
            (by omega))
      e₁ (hLpair t₁ fun t ht => hiso₁ t ht) (hLpair _ hprodAut)
      (hfit.of_le (by rw [hc] at *; omega))
  refine WP.of_execWithin hy₆ ?_
  refine ⟨by rw [hc]; omega, ?_, g₁, by omega, by rw [hc]; omega, fun a ha => ?_, fun i hi hW => ?_⟩
  · rw [g₅ resH (by simp) (by simp), e₅ resH (by simp) (by simp), d₅ resH (by simp) (by simp),
      c₅ resH (by simp) (by simp), b₅ resH (by simp) (by simp)]
    exact (a₁.mono_mem fun a ha => by
      rw [g₄ a (by omega), e₄ a (by omega), d₄ a (by omega), c₄ a (by omega), b₄ a ha]).mono
        (by omega)
  · rw [g₄ a (by omega), e₄ a (by omega), d₄ a (by omega), c₄ a (by omega), b₄ a (by omega),
      a₅ a ha]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hW
    rw [g₅ i hi (by simp [h₂, h₈]), e₅ i hi (by simp [h₇, h₈]), d₅ i hi (by simp [h₆, h₈]),
      c₅ i hi (by simp [h₅, h₈]), b₅ i hi (by simp [h₄, h₈]), a₆ i hi (by simp [h₁, h₃, h₈])]

end BalTailW

end SingleExponentialLIP.WordRAM.Lemma16W
