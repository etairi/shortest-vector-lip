import ShortestVectorLIP.WordRAM.SW19.CoApiBranch
import ShortestVectorLIP.WordRAM.Groups.RadicalRemoval5

/-!
# [SW19, Lemma 3] on the word RAM: CL_Point (M9, W3)

CL_Point (`clPoint`, `Algorithm/SW19/CLPoint.lean`) makes no request, so its coroutine finishes in
its first transition. This file gives the coroutine (procedure `0` of the one coroutine of
`WordRAM/SW19/CoApi.lean`) and its word-RAM transitions (`ProcTrans`). It proves no numbered
statement of [SW19] or of the paper.

## Level F

* `pointCo O` (no states), `pointCo_computes : ProcComputes O 0 (pointCo O) (fun _ => 0)`,
  `pointProc O : ProcCo O 0`, `calls_pointCo` (no requests).
* `foldl_pointMinStep_take_succ`: the scan for the minimal image, one orbit entry at a time;
  `map_fst_pstab_eq`: the generators are those of the last state of the stabilizer chain.

## `PointStartW` (`7 + (20 + bkP C)` registers; `OrbitTransversalW`, `PermMul` and `PStabW C`
share the bank `27 + j`)

From the request `[0, N, v, →D]`: the orbit list of `v` under `⟨S⟩` with the transversal
permutations (`OrbitTransversalW`); the entry whose point has the least label under `ρ` (a scan,
the earlier entry on ties, exactly `pointBest`); `ρ δ` (`PermMul`); the point stabilizer
`(pstabChain O S [v]).perms` (`PStabW C`); the coset node; the done record.
`time C N s = OrbitTransversalW.time N s + N * 15 + PermMul.time N + PStabW.time C N s 1 + 80`,
`alloc C N s = OrbitTransversalW.alloc N + PermMul.alloc N + PStabW.alloc C N s 1 + 6`, charged
together (`cost`), with `s = |D.2|`.

## Main results

* `PointStartW.exec`: the start transition writes `GYieldAt` of `(pointCo O).start (.point N v D)`;
* `pointTrans C : ProcTrans 0 (pointCo O)`, with `O` the oracle of `C`; `pointTrans_codeData`
  (the codes depend only on `C`), `pointTrans_startTime`;
* `PointStartW.cost_mono`, the `PolyB` lemmas and **`PointClosed.pointStart_cost_closed`**:
  `∃ A e, ∀ N s, PointStartW.cost C N s ≤ A (N + s + 1)^e`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle)

/-- **CL_Point as a coroutine**: it finishes at once, with no state. -/
def pointCo : GStepCo Req Req Ans where
  σ := Empty
  start
    | .point N v D => .done ⟨N, clPoint O N v D⟩
    | _ => .done sw19Ans₀
  resume s _ := s.elim

variable {O}

/-- **CL_Point computes the step on its requests.** -/
theorem pointCo_computes : ProcComputes O 0 (pointCo O) (fun _ => 0) := by
  intro f r hr
  cases r with
  | point N v D => rfl
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- **CL_Point as procedure `0`.** -/
def pointProc (O : MembershipOracle) : ProcCo O 0 :=
  ⟨pointCo O, fun _ => 0, pointCo_computes⟩

/-- **CL_Point makes no request.** -/
theorem calls_pointCo (f : Req → Ans) (N : ℕ) (v : Fin N) (D : LCoset N) :
    GYield.calls (pointCo O).resume f 0 ((pointCo O).start (.point N v D)) = [] :=
  rfl

/-- The scan for the minimal image over the first `k + 1` entries. -/
theorem foldl_pointMinStep_take_succ {N : ℕ} (ρ : Equiv.Perm (Fin N)) (L : List (Fin N × SLP))
    (b : Fin N × SLP) {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).foldl (pointMinStep ρ) b =
      pointMinStep ρ ((L.take k).foldl (pointMinStep ρ) b) L[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

/-- The generators of CL_Point are those of the last state of the stabilizer chain. -/
theorem map_fst_pstab_eq {N : ℕ} (S : List (Equiv.Perm (Fin N))) (βs : List (Fin N)) :
    (PermGroup.pstab O S βs).map Prod.fst = (PermGroup.pstabChain O S βs).perms := by
  simp [PermGroup.pstab, PermGroup.ChainState.perms, List.map_map, Function.comp_def]

end LevelF

/-! ### The states (there are none) -/

/-- The states of CL_Point (none). -/
def pointStateRep (O : MembershipOracle) : MemRep (pointCo O).σ :=
  ⟨fun _ _ _ s _ => s.elim, fun {_ _ _ _ s} _ _ => s.elim, fun {_ _ _ s} _ _ => s.elim⟩

/-! ### `PointStartW` -/

namespace PointStartW

open RadicalRemovalW

variable {O : MembershipOracle}

/-- The registers of the shared bank. -/
abbrev bkP (C : MembershipCode O) : ℕ := 16 + (110 + OrderW.bk C)

/-- The degree `N`. -/
abbrev n {M : ℕ} : Fin (7 + (20 + M)) := ⟨7, by omega⟩
/-- The vertex `v`. -/
abbrev vv {M : ℕ} : Fin (7 + (20 + M)) := ⟨8, by omega⟩
/-- The coset node of `D`. -/
abbrev pd {M : ℕ} : Fin (7 + (20 + M)) := ⟨9, by omega⟩
/-- The representative `ρ`. -/
abbrev prho {M : ℕ} : Fin (7 + (20 + M)) := ⟨10, by omega⟩
/-- The generators `S`. -/
abbrev pS {M : ℕ} : Fin (7 + (20 + M)) := ⟨11, by omega⟩
/-- The orbit list. -/
abbrev ql {M : ℕ} : Fin (7 + (20 + M)) := ⟨12, by omega⟩
/-- Its length. -/
abbrev len {M : ℕ} : Fin (7 + (20 + M)) := ⟨13, by omega⟩
/-- The index of the best entry. -/
abbrev b {M : ℕ} : Fin (7 + (20 + M)) := ⟨14, by omega⟩
/-- The label of its point. -/
abbrev bv {M : ℕ} : Fin (7 + (20 + M)) := ⟨15, by omega⟩
/-- The entry index. -/
abbrev k {M : ℕ} : Fin (7 + (20 + M)) := ⟨16, by omega⟩
/-- Scratch. -/
abbrev t {M : ℕ} : Fin (7 + (20 + M)) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev u {M : ℕ} : Fin (7 + (20 + M)) := ⟨18, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (7 + (20 + M)) := ⟨19, by omega⟩
/-- Constant three. -/
abbrev three {M : ℕ} : Fin (7 + (20 + M)) := ⟨20, by omega⟩
/-- The transversal permutation of the best entry. -/
abbrev pp {M : ℕ} : Fin (7 + (20 + M)) := ⟨21, by omega⟩
/-- The representative `ρ δ`. -/
abbrev rep {M : ℕ} : Fin (7 + (20 + M)) := ⟨22, by omega⟩
/-- The array `[v]`. -/
abbrev pts {M : ℕ} : Fin (7 + (20 + M)) := ⟨23, by omega⟩
/-- The last state of the stabilizer chain. -/
abbrev stc {M : ℕ} : Fin (7 + (20 + M)) := ⟨24, by omega⟩
/-- The generators of the point stabilizer. -/
abbrev gens {M : ℕ} : Fin (7 + (20 + M)) := ⟨25, by omega⟩
/-- The coset node of the output. -/
abbrev nd {M : ℕ} : Fin (7 + (20 + M)) := ⟨26, by omega⟩

/-- The shared bank: register `j` of a routine with at most `bkP C` registers is register
`27 + j`. -/
def abank (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkP C) (j : Fin kk) :
    Fin (7 + (20 + bkP C)) :=
  ⟨27 + j.val, by have := j.2; omega⟩

theorem abank_injective (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkP C) :
    (abank C hk).Injective := by
  intro a c e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkP C) (j : Fin kk)
    (r : Fin (7 + (20 + bkP C))) (hr : r.val < 27) : abank C hk j ≠ r := by
  intro e
  have := congrArg Fin.val e
  simp only [abank] at this
  omega

theorem le_orb (C : MembershipCode O) : 47 ≤ bkP C := by unfold bkP; omega
theorem le_mul (C : MembershipCode O) : 12 ≤ bkP C := by unfold bkP; omega

section Roles

variable {C : MembershipCode O}

/-- `OrbitTransversalW` in the shared bank. -/
abbrev obank (C : MembershipCode O) : Fin 47 → Fin (7 + (20 + bkP C)) := abank C (le_orb C)
/-- `PermMul` in the shared bank. -/
abbrev mbank (C : MembershipCode O) : Fin 12 → Fin (7 + (20 + bkP C)) := abank C (le_mul C)
/-- `PStabW C` in the shared bank. -/
abbrev sbank (C : MembershipCode O) : Fin (bkP C) → Fin (7 + (20 + bkP C)) := abank C le_rfl

/-- Bank register `OrbitTransversalW.pg`. -/
abbrev oPg : Fin (7 + (20 + bkP C)) := obank C OrbitTransversalW.pg
/-- Bank register `OrbitTransversalW.nn`. -/
abbrev oNn : Fin (7 + (20 + bkP C)) := obank C OrbitTransversalW.nn
/-- Bank register `OrbitTransversalW.bp`. -/
abbrev oBp : Fin (7 + (20 + bkP C)) := obank C OrbitTransversalW.bp
/-- Bank register `OrbitTransversalW.frontier`. -/
abbrev oFr : Fin (7 + (20 + bkP C)) := obank C OrbitTransversalW.frontier
/-- Bank register `OrbitTransversalW.res`. -/
abbrev oRes : Fin (7 + (20 + bkP C)) := obank C OrbitTransversalW.res
/-- Bank register `PermMul.pa`. -/
abbrev mPa : Fin (7 + (20 + bkP C)) := mbank C PermMul.pa
/-- Bank register `PermMul.pb`. -/
abbrev mPb : Fin (7 + (20 + bkP C)) := mbank C PermMul.pb
/-- Bank register `PermMul.frontier`. -/
abbrev mFr : Fin (7 + (20 + bkP C)) := mbank C PermMul.frontier
/-- Bank register `PermMul.res`. -/
abbrev mRes : Fin (7 + (20 + bkP C)) := mbank C PermMul.res
/-- Bank register `PStabW.pS`. -/
abbrev sPS : Fin (7 + (20 + bkP C)) := sbank C (PStabW.pS (C := C))
/-- Bank register `PStabW.nn`. -/
abbrev sNn : Fin (7 + (20 + bkP C)) := sbank C (PStabW.nn (C := C))
/-- Bank register `PStabW.beta`. -/
abbrev sBeta : Fin (7 + (20 + bkP C)) := sbank C (PStabW.beta (C := C))
/-- Bank register `PStabW.half`. -/
abbrev sHalf : Fin (7 + (20 + bkP C)) := sbank C (PStabW.half (C := C))
/-- Bank register `PStabW.frontier`. -/
abbrev sFr : Fin (7 + (20 + bkP C)) := sbank C (PStabW.frontier (C := C))
/-- Bank register `PStabW.res`. -/
abbrev sRes : Fin (7 + (20 + bkP C)) := sbank C (PStabW.res (C := C))
/-- Bank register `PStabW.pts`. -/
abbrev sPts : Fin (7 + (20 + bkP C)) := sbank C (PStabW.pts (C := C))
/-- Bank register `PStabW.np`. -/
abbrev sNp : Fin (7 + (20 + bkP C)) := sbank C (PStabW.np (C := C))

end Roles

/-- The bank registers of the routine are distinct. -/
theorem oroles (C : MembershipCode O) :
    (oPg (C := C)) ≠ oNn ∧
    (oPg (C := C)) ≠ oBp ∧
    (oPg (C := C)) ≠ oFr ∧
    (oNn (C := C)) ≠ oBp ∧
    (oNn (C := C)) ≠ oFr ∧
    (oBp (C := C)) ≠ oFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-- The bank registers of the routine are distinct. -/
theorem mroles (C : MembershipCode O) :
    (mPa (C := C)) ≠ mPb ∧
    (mPa (C := C)) ≠ mFr ∧
    (mPb (C := C)) ≠ mFr := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-- The bank registers of the routine are distinct. -/
theorem sroles (C : MembershipCode O) :
    (sPS (C := C)) ≠ sNn ∧
    (sPS (C := C)) ≠ sBeta ∧
    (sPS (C := C)) ≠ sHalf ∧
    (sPS (C := C)) ≠ sPts ∧
    (sPS (C := C)) ≠ sNp ∧
    (sPS (C := C)) ≠ sFr ∧
    (sNn (C := C)) ≠ sBeta ∧
    (sNn (C := C)) ≠ sHalf ∧
    (sNn (C := C)) ≠ sPts ∧
    (sNn (C := C)) ≠ sNp ∧
    (sNn (C := C)) ≠ sFr ∧
    (sBeta (C := C)) ≠ sHalf ∧
    (sBeta (C := C)) ≠ sPts ∧
    (sBeta (C := C)) ≠ sNp ∧
    (sBeta (C := C)) ≠ sFr ∧
    (sHalf (C := C)) ≠ sPts ∧
    (sHalf (C := C)) ≠ sNp ∧
    (sHalf (C := C)) ≠ sFr ∧
    (sPts (C := C)) ≠ sNp ∧
    (sPts (C := C)) ≠ sFr ∧
    (sNp (C := C)) ≠ sFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this


section Program

variable (C : MembershipCode O)

/-- `OrbitTransversalW` in its bank. -/
def orbCode : Code .standard (7 + (20 + bkP C)) := OrbitTransversalW.program.rename (obank C)
/-- `PermMul` in its bank. -/
def mulCode : Code .standard (7 + (20 + bkP C)) := PermMul.program.rename (mbank C)
/-- `PStabW C` in its bank. -/
def pstabCode : Code .standard (7 + (20 + bkP C)) := (PStabW.program C).rename (sbank C)

/-- One entry of the scan: keep the entry `k` if its point has a smaller label. -/
def scanBody : Code .standard (7 + (20 + bkP C)) := ram[
  t ← k * three; t ← t + ql; t ← t + one; t ← *t; u ← prho + one; u ← u + t; u ← *u;
  if u < bv then [ b ← k; bv ← u ] else [ b ← b ]; k ← k + one ]

/-- All entries after the first. -/
def scanLoop : Code .standard (7 + (20 + bkP C)) := .loop (.lt k len) (scanBody C)

/-- **The start transition of CL_Point.** -/
def startCode : Code .standard (7 + (20 + bkP C)) := ram[
  one ← #1; three ← #3;
  t ← coPa + one; n ← *t; t ← t + one; vv ← *t; t ← t + one; pd ← *t;
  t ← pd + one; prho ← *t; t ← t + one; pS ← *t;
  oPg ← pS; oNn ← n; oBp ← vv; oFr ← coFr; ⟪orbCode C⟫; ql ← oRes; coFr ← oFr;
  len ← *ql; b ← #0; t ← ql + one; t ← *t; u ← prho + one; u ← u + t; bv ← *u; k ← #1;
  ⟪scanLoop C⟫;
  t ← b * three; t ← t + ql; t ← t + three; pp ← *t;
  mPa ← prho; mPb ← pp; mFr ← coFr; ⟪mulCode C⟫; rep ← mRes; coFr ← mFr;
  pts ← coFr; *pts ← vv; t ← pts + one; coFr ← t;
  sPS ← pS; sNn ← n; sBeta ← coBeta; sHalf ← coHalf; sPts ← pts; sNp ← one; sFr ← coFr;
  ⟪pstabCode C⟫; stc ← sRes; coFr ← sFr;
  t ← stc + one; gens ← *t;
  nd ← coFr; *nd ← one; t ← nd + one; *t ← rep; t ← t + one; *t ← gens; t ← t + one;
  coRes ← t; *coRes ← one; t ← coRes + one; *t ← nd; t ← t + one; coFr ← t ]

/-- The resumption (never run: CL_Point has no state). -/
def resumeCode : Code .standard (7 + (20 + bkP C)) := ram[ t ← t ]

end Program

/-! #### Costs -/

/-- The instruction bound of the start transition for degree `N` and `s` generators. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ :=
  OrbitTransversalW.time N s + N * 15 + PermMul.time N + PStabW.time C N s 1 + 80

/-- The cells used by the start transition. -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ :=
  OrbitTransversalW.alloc N + PermMul.alloc N + PStabW.alloc C N s 1 + 6

/-- The bound charged to the procedure (time and cells). -/
def cost (C : MembershipCode O) (N s : ℕ) : ℕ := time C N s + alloc C N s

/-! #### The scan -/

/-- The invariant of the scan after the entries `0, …, j - 1` (`L` the orbit list at `Q`, `ρ` at
`R`): the best entry so far, as in `pointBest`. -/
def SInv (C : MembershipCode O) {N : ℕ} (x₀ : Data (7 + (20 + bkP C))) (ρ : Equiv.Perm (Fin N))
    (L : List (Fin N × SLP)) (v : Fin N) (j : ℕ) (y : Data (7 + (20 + bkP C))) : Prop :=
  y.mem = x₀.mem ∧ ∃ bi, y.regs b = bi ∧ ∃ (hb : bi < j) (hj : j ≤ L.length),
    L[bi] = (L.take j).foldl (pointMinStep ρ) (v, []) ∧ y.regs bv = (ρ L[bi].1 : ℕ) ∧
      ∀ r : Fin (7 + (20 + bkP C)), r ≠ t → r ≠ u → r ≠ b → r ≠ bv → r ≠ k →
        y.regs r = x₀.regs r

theorem scan_step (C : MembershipCode O) {w N Q R F : ℕ} {S : List (Equiv.Perm (Fin N))}
    {ρ : Equiv.Perm (Fin N)} {v : Fin N} {x₀ : Data (7 + (20 + bkP C))}
    (hL : OrbitListAt w x₀.mem Q S (PermGroup.orbitTransversal S v) F)
    (hρ : PermAt w x₀.mem R ρ F) (hql : x₀.regs ql = Q) (hprho : x₀.regs prho = R)
    (hone : x₀.regs one = 1) (hthree : x₀.regs three = 3) (hfit : Fits w F)
    (y : Data (7 + (20 + bkP C)))
    (hy : SInv C x₀ ρ (PermGroup.orbitTransversal S v) v (y.regs k) y)
    (hlt : y.regs k < (PermGroup.orbitTransversal S v).length) :
    ∃ z, ExecWithin w (scanBody C) y z 13 ∧
      SInv C x₀ ρ (PermGroup.orbitTransversal S v) v (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ymem, bi, hbi, hb, hjL, hbest, hbv, yregs⟩ := hy
  have hLf := hL.1
  have hent := hL.2.2 j hlt
  have yql : y.regs ql = Q := by
    rw [yregs ql (by simp) (by simp) (by simp) (by simp) (by simp), hql]
  have yprho : y.regs prho = R := by
    rw [yregs prho (by simp) (by simp) (by simp) (by simp) (by simp), hprho]
  have yone : y.regs one = 1 := by
    rw [yregs one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have ythree : y.regs three = 3 := by
    rw [yregs three (by simp) (by simp) (by simp) (by simp) (by simp), hthree]
  have hpt : x₀.mem (Q + 1 + 3 * j) = ((PermGroup.orbitTransversal S v)[j].1 : ℕ) := hent.1
  have hρv : x₀.mem (R + 1 + ((PermGroup.orbitTransversal S v)[j].1 : ℕ)) =
      (ρ (PermGroup.orbitTransversal S v)[j].1 : ℕ) := hρ.2.2 _
  have hRf := hρ.1
  have hptlt : ((PermGroup.orbitTransversal S v)[j].1 : ℕ) < N :=
    (PermGroup.orbitTransversal S v)[j].1.2
  have e1 : j * 3 + Q + 1 = Q + 1 + 3 * j := by ring
  have f1 : Fits w (j * 3) := hfit.of_le (by omega)
  have f2 : Fits w (j * 3 + Q) := hfit.of_le (by omega)
  have f3 : Fits w (j * 3 + Q + 1) := hfit.of_le (by omega)
  have f4 : Fits w (R + 1) := hfit.of_le (by omega)
  have f5 : Fits w (R + 1 + ((PermGroup.orbitTransversal S v)[j].1 : ℕ)) := hfit.of_le (by omega)
  have f6 : Fits w (j + 1) := hfit.of_le (by omega)
  have r1 : y.mem (j * 3 + Q + 1) = ((PermGroup.orbitTransversal S v)[j].1 : ℕ) := by
    rw [ymem, e1, hpt]
  have r2 : y.mem (R + 1 + ((PermGroup.orbitTransversal S v)[j].1 : ℕ)) =
      (ρ (PermGroup.orbitTransversal S v)[j].1 : ℕ) := by rw [ymem, hρv]
  have hstep := foldl_pointMinStep_take_succ ρ (PermGroup.orbitTransversal S v) (v, []) hlt
  unfold scanBody
  by_cases hc : (ρ (PermGroup.orbitTransversal S v)[j].1 : ℕ) <
      (ρ (PermGroup.orbitTransversal S v)[bi].1 : ℕ)
  · wram_exec [hj, ythree, yql, yone, r1, yprho, r2, hbv, hc]
    refine ⟨⟨by wram_simp [ymem], j, by wram_simp, by omega, by omega, ?_, ?_,
      fun r h₁ h₂ h₃ h₄ h₅ => ?_⟩, by wram_simp⟩
    · rw [hstep, ← hbest, pointMinStep, ite_eq_left (Fin.lt_def.2 hc)]
    · wram_simp
    · wram_simp
      exact yregs r h₁ h₂ h₃ h₄ h₅
  · wram_exec [hj, ythree, yql, yone, r1, yprho, r2, hbv, hc]
    refine ⟨⟨by wram_simp [ymem], bi, by wram_simp [hbi], by omega, by omega, ?_, ?_,
      fun r h₁ h₂ h₃ h₄ h₅ => ?_⟩, by wram_simp⟩
    · rw [hstep, ← hbest, pointMinStep, ite_eq_right (fun h => hc (Fin.lt_def.1 h))]
    · wram_simp [hbv]
    · wram_simp
      exact yregs r h₁ h₂ h₃ h₄ h₅

set_option maxHeartbeats 16000000 in
/-- **The start transition of CL_Point on the word RAM.** With a request `.point N v D` at `coPa`
(`CoReqAt`) below the frontier `f`, `radix w` in `coBeta`, `w / 2` in `coHalf`, and
`f + cost C N |D.2|` fitting a word, the program writes the done record of `⟨N, clPoint O N v D⟩`
(the coset node of the output) at the address in `coRes`, within `cost C N |D.2|` instructions, as
a contract in the shape of `ProcTrans`. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (20 + bkP C)))
    {f N : ℕ} {v : Fin N} {D : LCoset N} (hf : x.regs coFr = f) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hq : CoReqAt w x.mem (x.regs coPa) (.point N v D) f)
    (hfit : Fits w (f + cost C N D.2.length)) :
    CitedRun w (startCode C) x coFr [coEnv, coBeta, coHalf] f (cost C N D.2.length)
      fun y => GYieldAt coRep (pointStateRep O) w y.mem (y.regs coRes)
        (.done ⟨N, clPoint O N v D⟩) (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs coPa = p := ⟨_, rfl⟩
  rw [hP] at hq
  obtain ⟨hPf, -, hN, hv, hD⟩ := hq
  have hN' : x.mem (P + 1) = N := hN
  have hv' : x.mem (P + 2) = (v : ℕ) := hv
  obtain ⟨Pd, hPd⟩ : ∃ p, x.mem (P + 3) = p := ⟨_, rfl⟩
  have hD' : LCosetAt w x.mem Pd D f := by rw [← hPd]; exact hD
  have hPdf := hD'.1
  obtain ⟨R, hR⟩ : ∃ p, x.mem (Pd + 1) = p := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ p, x.mem (Pd + 2) = p := ⟨_, rfl⟩
  have hρ : PermAt w x.mem R D.1 f := by rw [← hR]; exact hD'.rep
  have hS : PermListAt w x.mem Sp D.2 f := by rw [← hSp]; exact hD'.gens
  have hRf := hρ.1
  have hcost : cost C N D.2.length = time C N D.2.length + alloc C N D.2.length := rfl
  have hal : alloc C N D.2.length = OrbitTransversalW.alloc N + PermMul.alloc N +
      PStabW.alloc C N D.2.length 1 + 6 := rfl
  have htm : time C N D.2.length = OrbitTransversalW.time N D.2.length + N * 15 +
      PermMul.time N + PStabW.time C N D.2.length 1 + 80 := rfl
  obtain ⟨Lrest, hLeq⟩ := PermGroup.orbitTransversal_eq_cons D.2 v
  have hLlen := PermGroup.length_orbitTransversal_le D.2 v
  have hL0 : (PermGroup.orbitTransversal D.2 v)[0]'(by rw [hLeq]; simp) = (v, []) := by
    simp [hLeq]
  have hLpos : 1 ≤ (PermGroup.orbitTransversal D.2 v).length := by rw [hLeq]; simp
  have f1 : Fits w 3 := hfit.of_le (by rw [hcost, hal]; unfold OrbitTransversalW.alloc; omega)
  obtain ⟨do1, do2, do3, do4, do5, do6⟩ := oroles C
  obtain ⟨dm1, dm2, dm3⟩ := mroles C
  obtain ⟨ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16,
    ds17, ds18, ds19, ds20, ds21⟩ := sroles C
  have fP : Fits w (P + 3) := hfit.of_le (by omega)
  have fPd : Fits w (Pd + 2) := hfit.of_le (by omega)
  unfold startCode
  -- the orbit
  wram_exec [hP, hN', hv', hPd, hR, hSp, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (OrbitTransversalW.exec (z₁.comap (obank C)) (N := N) (S := D.2) (β := v) (f := f)
      (by show z₁.regs oFr = f; subst hz₁; wram_simp [hf])
      (by show z₁.regs oNn = N; subst hz₁; wram_simp [hN'])
      (by show z₁.regs oBp = (v : ℕ); subst hz₁; wram_simp [hv'])
      (by show PermListAt w z₁.mem (z₁.regs oPg) D.2 f; rw [em₁]; subst hz₁; wram_simp [hSp]
          exact hS)
      (hfit.of_le (by rw [hcost, hal]; omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hres₁, hL₁, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (7 + (20 + bkP C)), r.val < 27 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => abank_ne C _ j r hr
  have hres₁' : u₁.regs oRes = f := hres₁
  have hL₁' : OrbitListAt w u₁.mem f D.2 (PermGroup.orbitTransversal D.2 v) (u₁.regs oFr) := hL₁
  have hlo₁' : f + 1 + 4 * N ≤ u₁.regs oFr := hlo₁
  have hhi₁' : u₁.regs oFr ≤ f + OrbitTransversalW.alloc N := hhi₁
  obtain ⟨F₁, hF₁⟩ : ∃ p, u₁.regs oFr = p := ⟨_, rfl⟩
  rw [hF₁] at hL₁' hlo₁' hhi₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hρ₁ : PermAt w u₁.mem R D.1 F₁ := (hρ.mono_mem u₁low).mono (by omega)
  have u₁prho : u₁.regs prho = R := by rw [k₁ prho (by simp)]; subst hz₁; wram_simp [hR]
  have u₁pS : u₁.regs pS = Sp := by rw [k₁ pS (by simp)]; subst hz₁; wram_simp [hSp]
  have u₁n : u₁.regs n = N := by rw [k₁ n (by simp)]; subst hz₁; wram_simp [hN']
  have u₁vv : u₁.regs vv = (v : ℕ) := by rw [k₁ vv (by simp)]; subst hz₁; wram_simp [hv']
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp
  have u₁three : u₁.regs three = 3 := by rw [k₁ three (by simp)]; subst hz₁; wram_simp
  have u₁beta : u₁.regs coBeta = radix w := by
    rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs coHalf = w / 2 := by
    rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp [hhalf]
  have u₁env : u₁.regs coEnv = x.regs coEnv := by rw [k₁ coEnv (by simp)]; subst hz₁; wram_simp
  have hLf := hL₁'.1
  have hlen₁ : u₁.mem f = (PermGroup.orbitTransversal D.2 v).length := hL₁'.2.1
  have hpt0 : u₁.mem (f + 1) = (v : ℕ) := by
    have := (hL₁'.2.2 0 hLpos).1
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, hL0]
  have hρv : u₁.mem (R + 1 + (v : ℕ)) = (D.1 v : ℕ) := hρ₁.2.2 v
  have fF₁ : Fits w F₁ := hfit.of_le (by rw [hcost, hal]; omega)
  have fR : Fits w (R + 1 + (v : ℕ)) := hfit.of_le (by have := v.2; omega)
  -- the scan
  wram_exec [hres₁', hF₁, hlen₁, hpt0, u₁prho, hρv, u₁one]
  refine WP.name fun z₂ hz₂ => ?_
  have z₂k : z₂.regs k = 1 := by subst hz₂; wram_simp
  have hI₂ : SInv C z₂ D.1 (PermGroup.orbitTransversal D.2 v) v (z₂.regs k) z₂ := by
    rw [z₂k]
    refine ⟨rfl, 0, by subst hz₂; wram_simp, by omega, hLpos, ?_, ?_, fun r _ _ _ _ _ => rfl⟩
    · rw [hL0, List.take_one]
      simp [hLeq, pointMinStep]
    · subst hz₂; wram_simp; rw [hL0]
  obtain ⟨z₃, hz₃, ⟨z₃mem, bi, hbi, hb, hjL, hbest, hbv, z₃regs⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := len) (body := scanBody C)
      (N := (PermGroup.orbitTransversal D.2 v).length) (T := 13)
      (SInv C z₂ D.1 (PermGroup.orbitTransversal D.2 v) v)
      (fun y hy => by
        obtain ⟨-, -, -, -, -, -, -, hreg⟩ := hy
        rw [hreg len (by simp) (by simp) (by simp) (by simp) (by simp)]
        subst hz₂; wram_simp [hlen₁])
      (scan_step C (x₀ := z₂) (Q := f) (R := R) (F := F₁)
        (by rw [show z₂.mem = u₁.mem by subst hz₂; rfl]; exact hL₁')
        (by rw [show z₂.mem = u₁.mem by subst hz₂; rfl]; exact hρ₁)
        (by subst hz₂; wram_simp [hres₁']) (by subst hz₂; wram_simp [u₁prho])
        (by subst hz₂; wram_simp [u₁one]) (by subst hz₂; wram_simp [u₁three]) fF₁)
      (by rw [z₂k]; exact hLpos) hI₂
  rw [z₂k] at hz₃
  have hbest' : (PermGroup.orbitTransversal D.2 v)[bi] = pointBest D v := by
    rw [hbest, List.take_of_length_le le_rfl]
    rfl
  have z₂mem : z₂.mem = u₁.mem := by subst hz₂; rfl
  have z₃reg : ∀ r : Fin (7 + (20 + bkP C)), r ≠ t → r ≠ u → r ≠ b → r ≠ bv → r ≠ k →
      z₃.regs r = z₂.regs r := z₃regs
  have hperm : u₁.mem (f + 3 + 3 * bi) = _ := rfl
  have hentb := (hL₁'.2.2 bi hb).2.2
  rw [hbest'] at hentb
  obtain ⟨Pp, hPp⟩ : ∃ p, u₁.mem (f + 3 + 3 * bi) = p := ⟨_, rfl⟩
  rw [hPp] at hentb
  have e3 : bi * 3 + f + 3 = f + 3 + 3 * bi := by ring
  have rpp : z₃.mem (bi * 3 + f + 3) = Pp := by rw [z₃mem, z₂mem, e3, hPp]
  have z₃ql : z₃.regs ql = f := by
    rw [z₃reg ql (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hz₂
    wram_simp [hres₁']
  have z₃three : z₃.regs three = 3 := by
    rw [z₃reg three (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hz₂
    wram_simp [u₁three]
  have z₃prho : z₃.regs prho = R := by
    rw [z₃reg prho (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hz₂
    wram_simp [u₁prho]
  have z₃fr : z₃.regs coFr = F₁ := by
    rw [z₃reg coFr (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hz₂
    wram_simp [hF₁]
  have fb : Fits w (bi * 3 + f + 3) := fF₁.of_le (by omega)
  have fb1 : Fits w (bi * 3) := fF₁.of_le (by omega)
  have fb2 : Fits w (bi * 3 + f) := fF₁.of_le (by omega)
  -- the representative `ρ δ`
  refine WP.of_execWithin hz₃ ?_
  wram_exec [hbi, z₃three, z₃ql, rpp, z₃prho, z₃fr]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₁.mem := by subst hz₄; exact z₃mem.trans z₂mem
  wram_call (PermMul.exec (z₄.comap (mbank C)) (σ := D.1)
      (τ := SLP.eval D.2 (pointBest D v).2) (f := F₁)
      (by show z₄.regs mFr = F₁; subst hz₄; wram_simp [z₃fr])
      (by show PermAt w z₄.mem (z₄.regs mPa) D.1 F₁; rw [em₄]; subst hz₄; wram_simp [z₃prho]
          exact hρ₁)
      (by show PermAt w z₄.mem (z₄.regs mPb) _ F₁; rw [em₄]; subst hz₄; wram_simp; exact hentb)
      (hfit.of_le (by rw [hcost, hal]; omega)))
    renamed (abank_injective C _) with u₄ ⟨⟨hres₄, hrep₄, hhi₄, hmem₄, -, -⟩, hframe₄⟩
  have k₄ : ∀ r : Fin (7 + (20 + bkP C)), r.val < 27 → u₄.regs r = z₄.regs r :=
    fun r hr => hframe₄ r fun j => abank_ne C _ j r hr
  have hres₄' : u₄.regs mRes = F₁ := hres₄
  have hrep₄' : PermAt w u₄.mem F₁ (D.1 * SLP.eval D.2 (pointBest D v).2) (u₄.regs mFr) := hrep₄
  have hhi₄' : u₄.regs mFr ≤ F₁ + PermMul.alloc N := hhi₄
  have hPMA : PermMul.alloc N = N + 1 := rfl
  have hF₂ : u₄.regs mFr = F₁ + (N + 1) := by have := hrep₄'.1; rw [hPMA] at hhi₄'; omega
  rw [hF₂] at hrep₄'
  have u₄low : ∀ c < F₁, u₄.mem c = u₁.mem c := fun c hc => by rw [hmem₄ c hc, em₄]
  have z₄reg : ∀ r : Fin (7 + (20 + bkP C)), r.val < 27 → r ≠ t → r ≠ pp →
      z₄.regs r = z₃.regs r := by
    intro r hr h₁ h₂
    have h₃ : r ≠ mPa := (abank_ne C _ _ r hr).symm
    have h₄ : r ≠ mPb := (abank_ne C _ _ r hr).symm
    have h₅ : r ≠ mFr := (abank_ne C _ _ r hr).symm
    subst hz₄; wram_simp
  have u₄z₂ : ∀ r : Fin (7 + (20 + bkP C)), r.val < 27 → r ≠ t → r ≠ pp → r ≠ u → r ≠ b →
      r ≠ bv → r ≠ k → u₄.regs r = z₂.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [k₄ r hr, z₄reg r hr h₁ h₂, z₃reg r h₁ h₃ h₄ h₅ h₆]
  have u₄vv : u₄.regs vv = (v : ℕ) := by
    rw [u₄z₂ vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hz₂; wram_simp [u₁vv]
  have u₄pS : u₄.regs pS = Sp := by
    rw [u₄z₂ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hz₂; wram_simp [u₁pS]
  have u₄n : u₄.regs n = N := by
    rw [u₄z₂ n (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hz₂; wram_simp [u₁n]
  have u₄one : u₄.regs one = 1 := by
    rw [u₄z₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hz₂; wram_simp [u₁one]
  have u₄beta : u₄.regs coBeta = radix w := by
    rw [u₄z₂ coBeta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hz₂; wram_simp [u₁beta]
  have u₄half : u₄.regs coHalf = w / 2 := by
    rw [u₄z₂ coHalf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hz₂; wram_simp [u₁half]
  have u₄env : u₄.regs coEnv = x.regs coEnv := by
    rw [u₄z₂ coEnv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hz₂; wram_simp [u₁env]
  have hS₄ : PermListAt w u₄.mem Sp D.2 (F₁ + (N + 1)) :=
    (hS.mono_mem fun c hc => by rw [u₄low c (by omega), u₁low c hc]).mono (by omega)
  have fF₂ : Fits w (F₁ + (N + 1) + 1) := hfit.of_le (by rw [hcost, hal]; omega)
  -- the point stabilizer
  wram_exec [hres₄', hF₂, u₄vv, u₄one, u₄pS, u₄n, u₄beta, u₄half]
  refine WP.name fun z₅ hz₅ => ?_
  have hpts₅ : WordsAt z₅.mem (F₁ + (N + 1)) ([v].map Fin.val) (F₁ + (N + 1) + 1) := by
    refine ⟨by simp, fun a ha => ?_⟩
    simp only [List.map_cons, List.map_nil, List.length_singleton] at ha ⊢
    have ha0 : a = 0 := by omega
    subst ha0
    subst hz₅
    wram_simp
    rfl
  have z₅fr : z₅.regs sFr = F₁ + (N + 1) + 1 := by subst hz₅; wram_simp
  have z₅nn : z₅.regs sNn = N := by subst hz₅; wram_simp
  have z₅beta : z₅.regs sBeta = radix w := by subst hz₅; wram_simp
  have z₅half : z₅.regs sHalf = w / 2 := by subst hz₅; wram_simp
  have z₅ps : z₅.regs sPS = Sp := by subst hz₅; wram_simp
  have z₅pts : z₅.regs sPts = F₁ + (N + 1) := by subst hz₅; wram_simp
  have z₅np : z₅.regs sNp = [v].length := by subst hz₅; wram_simp; rfl
  have z₅low : ∀ c < F₁ + (N + 1), z₅.mem c = u₄.mem c := fun c hc => by
    subst hz₅; wram_simp
  have hS₅ : PermListAt w z₅.mem (z₅.regs sPS) D.2 (F₁ + (N + 1) + 1) := by
    rw [z₅ps]
    exact (hS₄.mono_mem z₅low).mono (by omega)
  wram_call (PStabW.exec C hw (z₅.comap (sbank C)) (N := N) (f := F₁ + (N + 1) + 1)
      (P := F₁ + (N + 1)) (S := D.2) (βs := [v]) z₅fr z₅nn z₅beta z₅half hS₅ z₅pts z₅np hpts₅
      (hfit.of_le (by rw [hcost, hal]; simp only [List.length_singleton]; omega)))
    renamed (abank_injective C _) with u₅ ⟨⟨hst₅, hlo₅, hhi₅, hmem₅, -, -, -, -, -, -⟩,
      hframe₅⟩
  have k₅ : ∀ r : Fin (7 + (20 + bkP C)), r.val < 27 → u₅.regs r = z₅.regs r :=
    fun r hr => hframe₅ r fun j => abank_ne C _ j r hr
  have hst₅' : StabChainAt w u₅.mem (u₅.regs sRes) (PermGroup.pstabChain O D.2 [v])
      (u₅.regs sFr) := hst₅
  have hlo₅' : F₁ + (N + 1) + 1 ≤ u₅.regs sRes := hlo₅
  have hhi₅' : u₅.regs sFr ≤ F₁ + (N + 1) + 1 + PStabW.alloc C N D.2.length [v].length := hhi₅
  simp only [List.length_singleton] at hhi₅'
  have hstf := hst₅'.1
  obtain ⟨St, hSt⟩ : ∃ p, u₅.regs sRes = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ p, u₅.regs sFr = p := ⟨_, rfl⟩
  rw [hSt, hF₃] at hst₅'
  rw [hSt] at hlo₅' hstf
  rw [hF₃] at hhi₅' hstf
  obtain ⟨Gn, hGn⟩ : ∃ p, u₅.mem (St + 1) = p := ⟨_, rfl⟩
  have hgens : PermListAt w u₅.mem Gn (PermGroup.pstabChain O D.2 [v]).perms F₃ := by
    rw [← hGn]; exact hst₅'.2.2.1
  have u₅low : ∀ c < F₁ + (N + 1) + 1, u₅.mem c = z₅.mem c := hmem₅
  have em₅ : ∀ c < F₁ + (N + 1), z₅.mem c = u₄.mem c := fun c hc => by subst hz₅; wram_simp
  have hrep₅ : PermAt w u₅.mem F₁ (D.1 * SLP.eval D.2 (pointBest D v).2) F₃ :=
    (hrep₄'.mono_mem fun c hc => by rw [u₅low c (by omega), em₅ c hc]).mono (by omega)
  have z₅reg : ∀ r : Fin (7 + (20 + bkP C)), r.val < 27 → r ≠ rep → r ≠ coFr → r ≠ pts →
      r ≠ t → z₅.regs r = u₄.regs r := by
    intro r hr h₁ h₂ h₃ h₄; subst hz₅; wram_simp
  have u₅one : u₅.regs one = 1 := by
    rw [k₅ one (by simp), z₅reg one (by simp) (by simp) (by simp) (by simp) (by simp),
      u₄one]
  have u₅rep : u₅.regs rep = F₁ := by rw [k₅ rep (by simp)]; subst hz₅; wram_simp [hres₄']
  have u₅beta : u₅.regs coBeta = radix w := by
    rw [k₅ coBeta (by simp), z₅reg coBeta (by simp) (by simp) (by simp) (by simp)
      (by simp), u₄beta]
  have u₅half : u₅.regs coHalf = w / 2 := by
    rw [k₅ coHalf (by simp), z₅reg coHalf (by simp) (by simp) (by simp) (by simp)
      (by simp), u₄half]
  have u₅env : u₅.regs coEnv = x.regs coEnv := by
    rw [k₅ coEnv (by simp), z₅reg coEnv (by simp) (by simp) (by simp) (by simp)
      (by simp), u₄env]
  have hlow : ∀ c < f, u₅.mem c = x.mem c := fun c hc => by
    rw [u₅low c (by omega), em₅ c (by omega), u₄low c (by omega), u₁low c hc]
  have fE : Fits w (F₃ + 5) := hfit.of_le (by rw [hcost, hal]; omega)
  have ept : PStabW.time C N D.2.length [v].length = PStabW.time C N D.2.length 1 := rfl
  have eal : PStabW.alloc C N D.2.length [v].length = PStabW.alloc C N D.2.length 1 := rfl
  -- the coset node and the done record
  wram_exec [hSt, hF₃, hGn, u₅one, u₅rep]
  refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hcost, hal]; omega,
    fun c hc => by wram_simp; exact hlow c hc, ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
    show LCosetAt w _ _ (clPoint O N v D) _
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · wram_simp
      exact (hrep₅.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · show PermListAt w _ _ ((PermGroup.pstab O D.2 [v]).map Prod.fst) _
      rw [map_fst_pstab_eq]
      wram_simp
      exact (hgens.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · wram_simp [u₅env]
    · wram_simp [u₅beta, hbeta]
    · wram_simp [u₅half, hhalf]

end PointStartW

/-- **The transitions of CL_Point** (procedure `0`), for the oracle `O` of the membership code
`C`: the start transition `PointStartW`; there is no state, so the resumption never runs. -/
def pointTrans {O : MembershipOracle} (C : MembershipCode O) : ProcTrans 0 (pointCo O) where
  StateAt := pointStateRep O
  state_tag := fun {_ _ _ s _} _ => s.elim
  rk := 20 + PointStartW.bkP C
  startCode := PointStartW.startCode C
  resumeCode := PointStartW.resumeCode C
  startTime := fun _ q => match q with
    | .point N _ D => PointStartW.cost C N D.2.length
    | _ => 0
  resumeTime := fun _ _ _ => 0
  exec_start := fun {w} x {f} {q} hq hw hbeta hhalf hf hreq hfit => by
    cases q with
    | point N v D => exact PointStartW.exec C hw x hf hbeta hhalf hreq hfit
    | diag n A D => simp [Req.rank] at hq
    | int N T D => simp [Req.rank] at hq
    | hyper N x D => simp [Req.rank] at hq
    | set N x D => simp [Req.rank] at hq
    | obj N X D => simp [Req.rank] at hq
  exec_resume := fun {_} _ {_} {s} _ _ _ _ _ _ _ => s.elim

/-- **One fixed program**: the codes and the register count of CL_Point depend only on the
membership code `C` (no instance data). -/
theorem pointTrans_codeData {O : MembershipOracle} (C : MembershipCode O) :
    (pointTrans C).rk = 20 + PointStartW.bkP C ∧
      (pointTrans C).startCode = PointStartW.startCode C ∧
      (pointTrans C).resumeCode = PointStartW.resumeCode C :=
  ⟨rfl, rfl, rfl⟩

/-- The start time of CL_Point on its requests. -/
theorem pointTrans_startTime {O : MembershipOracle} (C : MembershipCode O) (w N : ℕ) (v : Fin N)
    (D : LCoset N) :
    (pointTrans C).startTime w (.point N v D) = PointStartW.cost C N D.2.length :=
  rfl

/-! ### Costs of CL_Point: monotonicity and closed forms -/

namespace PointStartW

variable {O : MembershipOracle}

theorem time_mono (C : MembershipCode O) {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    time C N s ≤ time C N' s' := by
  unfold time
  gcongr

theorem alloc_mono (C : MembershipCode O) {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    alloc C N s ≤ alloc C N' s' := by
  unfold alloc
  gcongr

theorem cost_mono (C : MembershipCode O) {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    cost C N s ≤ cost C N' s' :=
  Nat.add_le_add (time_mono C hN hs) (alloc_mono C hN hs)

end PointStartW

namespace PointClosed

variable {O : MembershipOracle} {α : Type*} {sz : SizeFun α}

/-- `PointStartW.time` is `PolyB`. -/
@[fun_prop]
theorem pointStart_time_polyB (C : MembershipCode O) {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => PointStartW.time C (N a) (s a)) := by
  unfold PointStartW.time; fun_prop

/-- `PointStartW.alloc` is `PolyB`. -/
@[fun_prop]
theorem pointStart_alloc_polyB (C : MembershipCode O) {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => PointStartW.alloc C (N a) (s a)) := by
  unfold PointStartW.alloc; fun_prop

/-- `PointStartW.cost` is `PolyB`. -/
@[fun_prop]
theorem pointStart_cost_polyB (C : MembershipCode O) {N s : α → ℕ} (hN : PolyB sz N)
    (hs : PolyB sz s) : PolyB sz (fun a => PointStartW.cost C (N a) (s a)) := by
  unfold PointStartW.cost; fun_prop

/-- **Closed form of the start time of CL_Point**: polynomial in the degree `N` and the number `s`
of generators of `Δρ` (for a fixed membership code `C`). -/
theorem pointStart_cost_closed (C : MembershipCode O) :
    ∃ A e, ∀ N s, PointStartW.cost C N s ≤ A * (N + s + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => PointStartW.cost C p.1 p.2) := by
    have := ToolClosed.pair_fst_polyB; have := ToolClosed.pair_snd_polyB; fun_prop
  exact ⟨A, e, fun N s => h (N, s)⟩

end PointClosed

end ShortestVectorLIP.WordRAM.SW19W
