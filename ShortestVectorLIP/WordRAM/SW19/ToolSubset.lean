import ShortestVectorLIP.WordRAM.SW19.ToolBasic

/-!
# [SW19] on the word RAM: the action on sets of vertices for the orbit search (M9, W1)

`Algorithm.SW19.subsetOrbit S Y = PairStabilizer.actOrbit subsetAct subsetEqB S Y N!`
(`Algorithm/SW19/Toolkit.lean`) is the orbit of a set of vertices `Y` under `⟨S⟩`, and the
Schreier generators of its stabilizer are `PairStabilizer.actSchreierOf subsetAct subsetEqB S L`.
The generic orbit search `PairStabW.ActOrbitW` of `WordRAM/Groups/PairStabilizer.lean` refines
`actOrbit` and `actSchreierOf` for any point layout (`PtRep`), action program (`ActCode`) and test
program (`EqvCode`). This file provides the three for sets of vertices. It proves no numbered
statement of [SW19] or of the paper.

* `vsetRep : PtRep (fun N => Finset (Fin N))`: the layout `VSetAt` (size `0`; the costs depend on
  the degree only).
* `unitRep' : PtRep (fun _ => Unit)`: the empty context of the test.
* `subsetActCode : ActCode vsetRep subsetAct`: `FinsetActW` (the image `Y.image σ`, which is
  `subsetAct σ Y`) on the registers `0, …, 11`, with the degree, `radix w` and `w / 2` in
  `12, 13, 14`; `time N _ = FinsetActW.time N`.
* `subsetEqCode : EqvCode vsetRep unitRep' (fun _ => subsetEqB)`: `FinsetEqW` (the flag of `a = b`)
  on the registers `0, …, 10`, with the context, degree, `radix w`, `w / 2` and frontier in
  `11, …, 15`; `time N _ _ = FinsetEqW.time N`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19 PairStabW

/-- **Sets of vertices as points of the orbit search**: `VSetAt`, size `0`. -/
def vsetRep : PtRep (fun N => Finset (Fin N)) where
  At w m p s f := VSetAt w m p s f
  mono_mem h hm := VSetAt.mono_mem h hm
  mono h hf := VSetAt.mono h hf
  size _ := 0

/-- **The empty context.** -/
def unitRep' : PtRep (fun _ => Unit) where
  At _ _ _ _ _ := True
  mono_mem _ _ := trivial
  mono _ _ := trivial
  size _ := 0

/-! ### The action -/

namespace SubsetActW

/-- The registers of `FinsetActW`: register `j` is register `j`. -/
def fb (j : Fin 12) : Fin 15 := Fin.castAdd 3 j

/-- Input: the permutation (`FinsetActW.pg`). -/
abbrev pg : Fin 15 := fb HalvingToolsW.FinsetActW.pg
/-- Input: the set (`FinsetActW.ps`). -/
abbrev px : Fin 15 := fb HalvingToolsW.FinsetActW.ps
/-- The degree (unused by the program). -/
abbrev nn : Fin 15 := 12
/-- `radix w` (unused by the program). -/
abbrev beta : Fin 15 := 13
/-- `w / 2` (unused by the program). -/
abbrev half : Fin 15 := 14
/-- The frontier (`FinsetActW.frontier`). -/
abbrev frontier : Fin 15 := fb HalvingToolsW.FinsetActW.frontier
/-- Output (`FinsetActW.res`). -/
abbrev res : Fin 15 := fb HalvingToolsW.FinsetActW.res

/-- The program: `FinsetActW` on the low registers. -/
def program : Code .standard 15 := HalvingToolsW.FinsetActW.program.rename fb

theorem fb_injective : fb.Injective := Fin.castAdd_injective 12 3

theorem fb_ne (j : Fin 12) (r : Fin 15) (hr : 12 ≤ r.val) : fb j ≠ r := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [fb, Fin.val_castAdd] at h₁
  omega

end SubsetActW

/-- **The action on sets of vertices on the word RAM** (`subsetAct σ Y = σ(Y)`), as an `ActCode`
of the generic orbit search. -/
def subsetActCode : ActCode vsetRep subsetAct where
  r := 15
  code := SubsetActW.program
  pg := SubsetActW.pg
  px := SubsetActW.px
  nn := SubsetActW.nn
  beta := SubsetActW.beta
  half := SubsetActW.half
  frontier := SubsetActW.frontier
  res := SubsetActW.res
  roles_nodup := by decide
  time N _ := HalvingToolsW.FinsetActW.time N
  size_act _ _ := rfl
  exec {w} x {N f g p} _ _ _ _ hf hg hp hfit := by
    have hal : HalvingToolsW.FinsetActW.alloc N = N + 1 := rfl
    have ht : HalvingToolsW.FinsetActW.time N = 9 * N + 12 := rfl
    obtain ⟨y, hy, hres, hout, hfr, hmem, hpg, hps, hframe⟩ :=
      HalvingToolsW.FinsetActW.exec_rename SubsetActW.fb SubsetActW.fb_injective x (σ := g)
        (s := p) hf hg hp (hfit.of_le (by rw [hal, ht]; omega))
    refine ⟨y, hy, ?_, by rw [hfr]; omega, by rw [hfr, hal, ht]; omega, hmem, fun r hr => ?_⟩
    · show VSetAt w y.mem (y.regs SubsetActW.res) (subsetAct g p) (y.regs SubsetActW.frontier)
      rw [hres, subsetAct, map_toEmbedding_eq_image]
      exact hout
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact hpg
      · exact hps
      · exact hframe _ fun j => SubsetActW.fb_ne j _ (by decide)
      · exact hframe _ fun j => SubsetActW.fb_ne j _ (by decide)
      · exact hframe _ fun j => SubsetActW.fb_ne j _ (by decide)

/-! ### The equality test -/

namespace SubsetEqW

/-- The registers of `FinsetEqW`: register `j` is register `j`. -/
def fb (j : Fin 11) : Fin 16 := Fin.castAdd 5 j

/-- Input: the context (unused). -/
abbrev pc : Fin 16 := 11
/-- Input: the first set (`FinsetEqW.pa`). -/
abbrev pa : Fin 16 := fb HalvingToolsW.FinsetEqW.pa
/-- Input: the second set (`FinsetEqW.pb`). -/
abbrev pb : Fin 16 := fb HalvingToolsW.FinsetEqW.pb
/-- The degree (unused). -/
abbrev nn : Fin 16 := 12
/-- `radix w` (unused). -/
abbrev beta : Fin 16 := 13
/-- `w / 2` (unused). -/
abbrev half : Fin 16 := 14
/-- The frontier (unchanged). -/
abbrev frontier : Fin 16 := 15
/-- Output (`FinsetEqW.flag`). -/
abbrev flag : Fin 16 := fb HalvingToolsW.FinsetEqW.flag

/-- The program: `FinsetEqW` on the low registers. -/
def program : Code .standard 16 := HalvingToolsW.FinsetEqW.program.rename fb

theorem fb_injective : fb.Injective := Fin.castAdd_injective 11 5

theorem fb_ne (j : Fin 11) (r : Fin 16) (hr : 11 ≤ r.val) : fb j ≠ r := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [fb, Fin.val_castAdd] at h₁
  omega

end SubsetEqW

/-- **The equality test of sets of vertices on the word RAM** (`subsetEqB`), as an `EqvCode` of
the generic orbit search. -/
def subsetEqCode : EqvCode vsetRep unitRep' (fun _ => subsetEqB) where
  r := 16
  code := SubsetEqW.program
  pc := SubsetEqW.pc
  pa := SubsetEqW.pa
  pb := SubsetEqW.pb
  nn := SubsetEqW.nn
  beta := SubsetEqW.beta
  half := SubsetEqW.half
  frontier := SubsetEqW.frontier
  flag := SubsetEqW.flag
  roles_nodup := by decide
  time N _ _ := HalvingToolsW.FinsetEqW.time N
  exec {w} x {N f c a b} _ _ _ _ hf _ ha hb hfit := by
    obtain ⟨y, hy, hflag, hmem, hpa, hpb, hframe⟩ :=
      HalvingToolsW.FinsetEqW.exec_rename SubsetEqW.fb SubsetEqW.fb_injective x (a := a) (b := b)
        (f := f) ha hb (hfit.of_le (by omega))
    have hfr : y.regs SubsetEqW.frontier = f := by
      rw [hframe _ fun j => SubsetEqW.fb_ne j _ (by decide), hf]
    refine ⟨y, hy, ?_, by rw [hfr], by rw [hfr]; omega, fun a' _ => by rw [hmem],
      fun r hr => ?_⟩
    · show y.regs SubsetEqW.flag = (subsetEqB a b).toNat
      rw [hflag, subsetEqB]
      by_cases hab : a = b
      · rw [ite_eq_left hab, decide_eq_true hab]; rfl
      · rw [ite_eq_right hab, decide_eq_false hab]; rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hframe _ fun j => SubsetEqW.fb_ne j _ (by decide)
      · exact hpa
      · exact hpb
      · exact hframe _ fun j => SubsetEqW.fb_ne j _ (by decide)
      · exact hframe _ fun j => SubsetEqW.fb_ne j _ (by decide)
      · exact hframe _ fun j => SubsetEqW.fb_ne j _ (by decide)

/-- The number of registers of the orbit search for sets of vertices. -/
theorem bk_subset : ActOrbitW.bk subsetActCode subsetEqCode = 16 := rfl

end ShortestVectorLIP.WordRAM.SW19W
