import ShortestVectorLIP.WordRAM.KL90.RepW9
import ShortestVectorLIP.WordRAM.KL90.CostW
import ShortestVectorLIP.Tools.ExtractWitness

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the running time and the code

The instruction bound `RepW.time C N a b` and the cell bound `RepW.alloc C N a b` of the program
`RepW.program C` (`WordRAM/KL90/RepW9.lean`) are put in the growth class `PolyB` of
`Cost/PolyB.lean` (`f x ≤ A (sz x + 1)^e`) by the `fun_prop` automation, through compositional
lemmas for the costs of all the programs of stage W6 (prefixed `rep10_`) and for the worst-case
envelopes over lengths (`rep10_env1_polyB`, `rep10_env2_polyB`). The constant of the cited bound is
then read off the `PolyB` certificate by `extract_witness` (`Tools/ExtractWitness.lean`), so that it
and the code are computable. No result of the paper is proved here.

## Main results

* `rep10_total_polyB`: `RepW.time + RepW.alloc` is `PolyB` in `N + |gG| + |gK|`;
* `rep10_exists_c`: `∃ c ≥ 2, ∀ N a b, RepW.time C N a b + RepW.alloc C N a b ≤
  citedPolyBound c (N + a + b)`; `kl90RepConst C` and `kl90RepConst_spec`: the constant read off
  this proof and its bound;
* **`kl90RepCode C : SimpleQuotientRepCode (kl90SimpleQuotientRepOracle O)`**: [LST26, Thm. 2.11]
  on the word RAM for any membership code `C`, within `(c (s + 1))^c` instructions,
  `s = N + |gG| + |gK|`; `kl90RepCode_code`: its program is `RepW.program C` (one fixed program).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

variable {O : MembershipOracle}

/-- Left multiplication costs `PermMul.time N`. -/
theorem rep10_elemAct_time (N s : ℕ) : elemActCode.time N s = PermMul.time N := rfl

/-- The coset test costs `congrTime C N cs + 6`. -/
theorem rep10_cosetEq_time (C : MembershipCode O) (N cs s : ℕ) :
    (cosetEqCode C).time N cs s = PairSetEqvW.congrTime C N cs + 6 := rfl

/-- The equality test costs `PermEq.time N`. -/
theorem rep10_permEq_time (N cs s : ℕ) : permEqCode.time N cs s = PermEq.time N := rfl

/-! ### Envelopes -/

section Envelopes

variable {α : Type*} {sz : SizeFun α}

theorem rep10_pair_fst {f : α → ℕ} (hf : PolyB sz f) :
    PolyB (fun p : α × ℕ => sz p.1 + p.2) (fun p => f p.1) := by
  obtain ⟨A, e, h⟩ := hf
  refine ⟨A, e, fun p => ?_⟩
  show f p.1 ≤ A * (sz p.1 + p.2 + 1) ^ e
  exact (h p.1).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) e))

theorem rep10_pair_snd : PolyB (fun p : α × ℕ => sz p.1 + p.2) (fun p => p.2) :=
  PolyB.of_le_size fun _ => Nat.le_add_left _ _

theorem rep10_trip_fst {f : α → ℕ} (hf : PolyB sz f) :
    PolyB (fun p : α × ℕ × ℕ => sz p.1 + p.2.1 + p.2.2) (fun p => f p.1) := by
  obtain ⟨A, e, h⟩ := hf
  refine ⟨A, e, fun p => ?_⟩
  show f p.1 ≤ A * (sz p.1 + p.2.1 + p.2.2 + 1) ^ e
  exact (h p.1).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) e))

theorem rep10_trip_snd : PolyB (fun p : α × ℕ × ℕ => sz p.1 + p.2.1 + p.2.2) (fun p => p.2.1) :=
  PolyB.of_le_size fun _ => by omega

theorem rep10_trip_thd : PolyB (fun p : α × ℕ × ℕ => sz p.1 + p.2.1 + p.2.2) (fun p => p.2.2) :=
  PolyB.of_le_size fun _ => by omega

/-- **The envelope over one length is polynomial**, for a polynomial bound in the size and the
length and a polynomial range. -/
theorem rep10_env1_polyB {n : α → ℕ} {g : α → ℕ → ℕ}
    (hg : PolyB (fun p : α × ℕ => sz p.1 + p.2) (fun p => g p.1 p.2)) (hn : PolyB sz n) :
    PolyB sz (fun x => RepW.env1 (n x) (g x)) := by
  obtain ⟨A, e, h⟩ := hg
  have hB : PolyB sz (fun x => A * (sz x + n x + 1) ^ e) :=
    (PolyB.const A).mul (((PolyB.size.add hn).add (PolyB.const 1)).pow e)
  refine hB.mono fun x => ?_
  unfold RepW.env1
  refine Finset.sup_le fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hx := h (x, i)
  refine le_trans hx ?_
  exact Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (by show sz x + i + 1 ≤ sz x + n x + 1; omega) e)

/-- **The envelope over two lengths is polynomial.** -/
theorem rep10_env2_polyB {n m : α → ℕ} {g : α → ℕ → ℕ → ℕ}
    (hg : PolyB (fun p : α × ℕ × ℕ => sz p.1 + p.2.1 + p.2.2) (fun p => g p.1 p.2.1 p.2.2))
    (hn : PolyB sz n) (hm : PolyB sz m) :
    PolyB sz (fun x => FinRepW.env2 (n x) (m x) (g x)) := by
  obtain ⟨A, e, h⟩ := hg
  have hB : PolyB sz (fun x => A * (sz x + n x + m x + 1) ^ e) :=
    (PolyB.const A).mul ((((PolyB.size.add hn).add hm).add (PolyB.const 1)).pow e)
  refine hB.mono fun x => ?_
  unfold FinRepW.env2
  refine Finset.sup_le fun i hi => Finset.sup_le fun j hj => ?_
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have hx := h (x, i, j)
  refine le_trans hx ?_
  exact Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (by show sz x + i + j + 1 ≤ sz x + n x + m x + 1; omega) e)

end Envelopes

/-! ### Compositional bounds -/

section Costs

variable {α : Type*} {sz : SizeFun α} (C : MembershipCode O)

/-! #### Leaves -/

@[fun_prop]
theorem rep10_permEq_time_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun x => PermEq.time (N x)) := by
  unfold PermEq.time; fun_prop

@[fun_prop]
theorem rep10_permFn_time_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun x => PermFnW.time (m x)) := by
  unfold PermFnW.time; fun_prop

@[fun_prop]
theorem rep10_ptsOf_time_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun x => PtsOfW.time (m x)) := by
  unfold PtsOfW.time; fun_prop

@[fun_prop]
theorem rep10_ptsOf_alloc_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun x => PtsOfW.alloc (m x)) := by
  unfold PtsOfW.alloc; fun_prop

@[fun_prop]
theorem rep10_natShr1_time_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun x => NatShr1.time (m x)) := by
  unfold NatShr1.time; fun_prop

@[fun_prop]
theorem rep10_natShr1_alloc_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun x => NatShr1.alloc (m x)) := by
  unfold NatShr1.alloc; fun_prop

@[fun_prop]
theorem rep10_natDivMod_time_polyB {n la lb : α → ℕ} (hn : PolyB sz n) (hla : PolyB sz la)
    (hlb : PolyB sz lb) : PolyB sz (fun x => NatDivMod.time (n x) (la x) (lb x)) := by
  unfold NatDivMod.time; fun_prop

@[fun_prop]
theorem rep10_natDivMod_alloc_polyB {n la lb : α → ℕ} (hn : PolyB sz n) (hla : PolyB sz la)
    (hlb : PolyB sz lb) : PolyB sz (fun x => NatDivMod.alloc (n x) (la x) (lb x)) := by
  unfold NatDivMod.alloc; fun_prop

/-! #### Orbit enumerations -/

set_option maxHeartbeats 2000000 in
@[fun_prop]
theorem rep10_aoCos_time_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hcs : PolyB sz cs) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x =>
      ActOrbitFW.time elemActCode (cosetEqCode C) (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitFW.time ActOrbitW.roundTime ActOrbitW.entryTime ActOrbitW.taskTime
  simp only [rep10_elemAct_time, rep10_cosetEq_time]
  fun_prop

set_option maxHeartbeats 2000000 in
@[fun_prop]
theorem rep10_aoCos_alloc_polyB {N cs s ℓ : α → ℕ} (hN : PolyB sz N) (hcs : PolyB sz cs)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ActOrbitW.alloc elemActCode (cosetEqCode C) (N x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitW.alloc ActOrbitW.entryAlloc
  simp only [rep10_elemAct_time, rep10_cosetEq_time]
  fun_prop

set_option maxHeartbeats 2000000 in
@[fun_prop]
theorem rep10_aoEq_time_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ActOrbitFW.time elemActCode permEqCode (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitFW.time ActOrbitW.roundTime ActOrbitW.entryTime ActOrbitW.taskTime
  simp only [rep10_elemAct_time, rep10_permEq_time]
  fun_prop

set_option maxHeartbeats 2000000 in
@[fun_prop]
theorem rep10_aoEq_alloc_polyB {N cs s ℓ : α → ℕ} (hN : PolyB sz N) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ActOrbitW.alloc elemActCode permEqCode (N x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitW.alloc ActOrbitW.entryAlloc
  simp only [rep10_elemAct_time, rep10_permEq_time]
  fun_prop

@[fun_prop]
theorem rep10_cosetPts_lenB_polyB {s K : α → ℕ} (hs : PolyB sz s) (hK : PolyB sz K) :
    PolyB sz (fun x => CosetPtsW.lenB (s x) (K x)) := by
  unfold CosetPtsW.lenB; fun_prop

@[fun_prop]
theorem rep10_cosetPts_time_polyB {N s h K : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s)
    (hh : PolyB sz h) (hK : PolyB sz K) :
    PolyB sz (fun x => CosetPtsW.time C (N x) (s x) (h x) (K x)) := by
  unfold CosetPtsW.time
  have hl := rep10_cosetPts_lenB_polyB hs hK
  have h1 := rep10_aoCos_time_polyB C (s := fun _ => 0) hN hs hh hl
  have h2 := rep10_ptsOf_time_polyB hl
  have h3 := PointFilterClosedTailPolyB.PermOne.time_polyB hN
  exact ((h3.add h1).add h2).add (PolyB.const 30)

set_option maxHeartbeats 2000000 in
@[fun_prop]
theorem rep10_cosetPts_alloc_polyB {N s h K : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s)
    (hh : PolyB sz h) (hK : PolyB sz K) :
    PolyB sz (fun x => CosetPtsW.alloc C (N x) (s x) (h x) (K x)) := by
  unfold CosetPtsW.alloc ActOrbitFW.alloc; fun_prop

@[fun_prop]
theorem rep10_elems_lenB_polyB {s K : α → ℕ} (hs : PolyB sz s) (hK : PolyB sz K) :
    PolyB sz (fun x => ElementsW.lenB (s x) (K x)) := by
  unfold ElementsW.lenB; fun_prop

set_option maxHeartbeats 2000000 in
@[fun_prop]
theorem rep10_elems_time_polyB {N s K : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s)
    (hK : PolyB sz K) : PolyB sz (fun x => ElementsW.time (N x) (s x) (K x)) := by
  unfold ElementsW.time; fun_prop

set_option maxHeartbeats 2000000 in
@[fun_prop]
theorem rep10_elems_alloc_polyB {N s K : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s)
    (hK : PolyB sz K) : PolyB sz (fun x => ElementsW.alloc (N x) (s x) (K x)) := by
  unfold ElementsW.alloc ActOrbitFW.alloc; fun_prop

/-! #### Induced permutations -/

@[fun_prop]
theorem rep10_actImg_pointTime_polyB {N cs s m : α → ℕ} (hN : PolyB sz N) (hcs : PolyB sz cs)
    (hm : PolyB sz m) :
    PolyB sz (fun x =>
      ActImagesW.pointTime elemActCode (cosetEqCode C) (N x) (cs x) (s x) (m x)) := by
  unfold ActImagesW.pointTime
  simp only [rep10_elemAct_time, rep10_cosetEq_time]
  fun_prop

@[fun_prop]
theorem rep10_actImg_genTime_polyB {N cs s m : α → ℕ} (hN : PolyB sz N) (hcs : PolyB sz cs)
    (hm : PolyB sz m) :
    PolyB sz (fun x =>
      ActImagesW.genTime elemActCode (cosetEqCode C) (N x) (cs x) (s x) (m x)) := by
  unfold ActImagesW.genTime; fun_prop

@[fun_prop]
theorem rep10_actImg_time_polyB {N ns m cs s : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hm : PolyB sz m) (hcs : PolyB sz cs) :
    PolyB sz (fun x =>
      ActImagesW.time elemActCode (cosetEqCode C) (N x) (ns x) (m x) (cs x) (s x)) := by
  unfold ActImagesW.time; fun_prop

@[fun_prop]
theorem rep10_actImg_alloc_polyB {N ns m cs s : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hm : PolyB sz m) (hcs : PolyB sz cs) :
    PolyB sz (fun x =>
      ActImagesW.alloc elemActCode (cosetEqCode C) (N x) (ns x) (m x) (cs x) (s x)) := by
  unfold ActImagesW.alloc
  simp only [rep10_elemAct_time, rep10_cosetEq_time]
  fun_prop

/-! #### The guard, the coset trick, the climb -/

@[fun_prop]
theorem rep10_repGuard_time_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepGuardW.time C (N x) (a x) (b x)) := by
  unfold RepGuardW.time; fun_prop

@[fun_prop]
theorem rep10_repGuard_alloc_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepGuardW.alloc C (N x) (a x) (b x)) := by
  unfold RepGuardW.alloc; fun_prop

@[fun_prop]
theorem rep10_ctSub_time_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => CtSubW.time C (N x) (a x) (b x)) := by
  unfold CtSubW.time CtSubW.iterTime; fun_prop

@[fun_prop]
theorem rep10_ctSub_alloc_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => CtSubW.alloc C (N x) (a x) (b x)) := by
  unfold CtSubW.alloc CtSubW.iterAlloc; fun_prop

@[fun_prop]
theorem rep10_climb_time_polyB {N a h l : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hh : PolyB sz h) (hl : PolyB sz l) :
    PolyB sz (fun x => ClimbW.time C (N x) (a x) (h x) (l x)) := by
  unfold ClimbW.time ClimbW.iterTime; fun_prop

@[fun_prop]
theorem rep10_climb_alloc_polyB {N h l : α → ℕ} (hN : PolyB sz N) (hh : PolyB sz h)
    (hl : PolyB sz l) : PolyB sz (fun x => ClimbW.alloc C (N x) (h x) (l x)) := by
  unfold ClimbW.alloc ClimbW.iterAlloc; fun_prop

/-! #### The order test, the candidates, the index test -/

@[fun_prop]
theorem rep10_altDeg_time_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun x => AltDegW.time C (N x) (s x)) := by
  unfold AltDegW.time AltDegW.testTime IsAltTestW.factIterTime; fun_prop

@[fun_prop]
theorem rep10_altDeg_alloc_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun x => AltDegW.alloc C (N x) (s x)) := by
  unfold AltDegW.alloc IsAltTestW.factIterAlloc; fun_prop

@[fun_prop]
theorem rep10_idxTest_time_polyB {N h : α → ℕ} (hN : PolyB sz N) (hh : PolyB sz h) :
    PolyB sz (fun x => IdxTestW.time C (N x) (h x)) := by
  unfold IdxTestW.time; fun_prop

@[fun_prop]
theorem rep10_idxTest_alloc_polyB {N h : α → ℕ} (hN : PolyB sz N) (hh : PolyB sz h) :
    PolyB sz (fun x => IdxTestW.alloc C (N x) (h x)) := by
  unfold IdxTestW.alloc; fun_prop

@[fun_prop]
theorem rep10_kantorCand_time_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun x => KantorCandW.time C (N x) (s x)) := by
  unfold KantorCandW.time; fun_prop

@[fun_prop]
theorem rep10_kantorCand_alloc_polyB {N s : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun x => KantorCandW.alloc C (N x) (s x)) := by
  unfold KantorCandW.alloc; fun_prop

/-! #### The search -/

@[fun_prop]
theorem rep10_search_limB_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => SearchW.limB (p x) (a x)) := by
  unfold SearchW.limB; fun_prop

@[fun_prop]
theorem rep10_search_iterT_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => SearchW.iterT C (p x) (a x)) := by
  unfold SearchW.iterT SearchW.candT SearchW.testT; fun_prop

@[fun_prop]
theorem rep10_search_iterA_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => SearchW.iterA C (p x) (a x)) := by
  unfold SearchW.iterA SearchW.candA; fun_prop

@[fun_prop]
theorem rep10_search_time_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => SearchW.time C (p x) (a x)) := by
  unfold SearchW.time SearchW.setupT; fun_prop

@[fun_prop]
theorem rep10_search_alloc_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => SearchW.alloc C (p x) (a x)) := by
  unfold SearchW.alloc SearchW.wordsB; fun_prop

/-! #### The last step -/

@[fun_prop]
theorem rep10_finRep_mB_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => FinRepW.mB (p x) (a x)) := by
  unfold FinRepW.mB; fun_prop

@[fun_prop]
theorem rep10_finRep_cosetT_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => FinRepW.cosetT C (p x) (a x)) := by
  unfold FinRepW.cosetT
  exact rep10_env2_polyB (g := fun x h K => CosetPtsW.time C (p x) (a x) h K)
    (rep10_cosetPts_time_polyB C (rep10_trip_fst hp) (rep10_trip_fst ha) rep10_trip_snd
      rep10_trip_thd) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem rep10_finRep_cosetA_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => FinRepW.cosetA C (p x) (a x)) := by
  unfold FinRepW.cosetA
  exact rep10_env2_polyB (g := fun x h K => CosetPtsW.alloc C (p x) (a x) h K)
    (rep10_cosetPts_alloc_polyB C (rep10_trip_fst hp) (rep10_trip_fst ha) rep10_trip_snd
      rep10_trip_thd) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem rep10_finRep_imgT_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => FinRepW.imgT C (p x) (a x)) := by
  unfold FinRepW.imgT
  exact rep10_env2_polyB
    (g := fun x h m => ActImagesW.time elemActCode (cosetEqCode C) (p x) (a x) m h 0)
    (rep10_actImg_time_polyB C (rep10_trip_fst hp) (rep10_trip_fst ha) rep10_trip_thd
      rep10_trip_snd) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem rep10_finRep_imgA_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => FinRepW.imgA C (p x) (a x)) := by
  unfold FinRepW.imgA
  exact rep10_env2_polyB
    (g := fun x h m => ActImagesW.alloc elemActCode (cosetEqCode C) (p x) (a x) m h 0)
    (rep10_actImg_alloc_polyB C (rep10_trip_fst hp) (rep10_trip_fst ha) rep10_trip_thd
      rep10_trip_snd) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem rep10_finRep_time_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => FinRepW.time C (p x) (a x)) := by
  unfold FinRepW.time; fun_prop

@[fun_prop]
theorem rep10_finRep_alloc_polyB {p a : α → ℕ} (hp : PolyB sz p) (ha : PolyB sz a) :
    PolyB sz (fun x => FinRepW.alloc C (p x) (a x)) := by
  unfold FinRepW.alloc; fun_prop

/-! #### The procedure -/

@[fun_prop]
theorem rep10_rep_yB_polyB {N a : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a) :
    PolyB sz (fun x => RepW.yB (N x) (a x)) := by
  unfold RepW.yB; fun_prop

@[fun_prop]
theorem rep10_rep_mBd_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.mBd (N x) (a x) (b x)) := by
  unfold RepW.mBd; fun_prop

@[fun_prop]
theorem rep10_rep_cos1T_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.cos1T C (N x) (a x) (b x)) := by
  unfold RepW.cos1T
  exact rep10_env1_polyB (g := fun x h => CosetPtsW.time C (N x) (a x) h (N x))
    (rep10_cosetPts_time_polyB C (rep10_pair_fst hN) (rep10_pair_fst ha) rep10_pair_snd
      (rep10_pair_fst hN)) (by fun_prop)

@[fun_prop]
theorem rep10_rep_cos1A_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.cos1A C (N x) (a x) (b x)) := by
  unfold RepW.cos1A
  exact rep10_env1_polyB (g := fun x h => CosetPtsW.alloc C (N x) (a x) h (N x))
    (rep10_cosetPts_alloc_polyB C (rep10_pair_fst hN) (rep10_pair_fst ha) rep10_pair_snd
      (rep10_pair_fst hN)) (by fun_prop)

@[fun_prop]
theorem rep10_rep_climbT_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.climbT C (N x) (a x) (b x)) := by
  unfold RepW.climbT
  exact rep10_env2_polyB (g := fun x h l => ClimbW.time C (N x) (a x) h l)
    (rep10_climb_time_polyB C (rep10_trip_fst hN) (rep10_trip_fst ha) rep10_trip_snd
      rep10_trip_thd) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem rep10_rep_climbA_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.climbA C (N x) (a x) (b x)) := by
  unfold RepW.climbA
  exact rep10_env2_polyB (g := fun x h l => ClimbW.alloc C (N x) h l)
    (rep10_climb_alloc_polyB C (rep10_trip_fst hN) rep10_trip_snd rep10_trip_thd)
    (by fun_prop) (by fun_prop)

@[fun_prop]
theorem rep10_rep_cos2T_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.cos2T C (N x) (a x) (b x)) := by
  unfold RepW.cos2T
  exact rep10_env1_polyB (g := fun x h => CosetPtsW.time C (N x) (a x) h (N x))
    (rep10_cosetPts_time_polyB C (rep10_pair_fst hN) (rep10_pair_fst ha) rep10_pair_snd
      (rep10_pair_fst hN)) (by fun_prop)

@[fun_prop]
theorem rep10_rep_cos2A_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.cos2A C (N x) (a x) (b x)) := by
  unfold RepW.cos2A
  exact rep10_env1_polyB (g := fun x h => CosetPtsW.alloc C (N x) (a x) h (N x))
    (rep10_cosetPts_alloc_polyB C (rep10_pair_fst hN) (rep10_pair_fst ha) rep10_pair_snd
      (rep10_pair_fst hN)) (by fun_prop)

@[fun_prop]
theorem rep10_rep_imgT_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.imgT C (N x) (a x) (b x)) := by
  unfold RepW.imgT
  exact rep10_env2_polyB
    (g := fun x h m => ActImagesW.time elemActCode (cosetEqCode C) (N x) (a x) m h 0)
    (rep10_actImg_time_polyB C (rep10_trip_fst hN) (rep10_trip_fst ha) rep10_trip_thd
      rep10_trip_snd) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem rep10_rep_imgA_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.imgA C (N x) (a x) (b x)) := by
  unfold RepW.imgA
  exact rep10_env2_polyB
    (g := fun x h m => ActImagesW.alloc elemActCode (cosetEqCode C) (N x) (a x) m h 0)
    (rep10_actImg_alloc_polyB C (rep10_trip_fst hN) (rep10_trip_fst ha) rep10_trip_thd
      rep10_trip_snd) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem rep10_rep_finT_polyB {N a : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a) :
    PolyB sz (fun x => RepW.finT C (N x) (a x)) := by
  unfold RepW.finT
  exact rep10_env1_polyB (g := fun x p => FinRepW.time C p (a x))
    (rep10_finRep_time_polyB C rep10_pair_snd (rep10_pair_fst ha)) (by fun_prop)

@[fun_prop]
theorem rep10_rep_finA_polyB {N a : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a) :
    PolyB sz (fun x => RepW.finA C (N x) (a x)) := by
  unfold RepW.finA
  exact rep10_env1_polyB (g := fun x p => FinRepW.alloc C p (a x))
    (rep10_finRep_alloc_polyB C rep10_pair_snd (rep10_pair_fst ha)) (by fun_prop)

@[fun_prop]
theorem rep10_rep_time_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.time C (N x) (a x) (b x)) := by
  unfold RepW.time RepW.partAT RepW.partBT; fun_prop

@[fun_prop]
theorem rep10_rep_alloc_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepW.alloc C (N x) (a x) (b x)) := by
  unfold RepW.alloc RepW.partAA RepW.partBA; fun_prop

end Costs

/-! ### The cited bound -/

/-- **The bounds of the procedure are polynomial** in `N + |gG| + |gK|`. -/
theorem rep10_total_polyB (C : MembershipCode O) :
    PolyB (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1 + q.2.2)
      (fun q => RepW.time C q.1 q.2.1 q.2.2 + RepW.alloc C q.1 q.2.1 q.2.2) := by
  have h1 : PolyB (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1 + q.2.2) (fun q => q.1) :=
    PolyB.of_le_size fun _ => by omega
  have h2 : PolyB (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1 + q.2.2) (fun q => q.2.1) :=
    PolyB.of_le_size fun _ => by omega
  have h3 : PolyB (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1 + q.2.2) (fun q => q.2.2) :=
    PolyB.of_le_size fun _ => by omega
  fun_prop

/-- A polynomial bound `A (x + 1)^e` is a cited bound with a constant at least `2`. -/
theorem rep10_le_citedPolyBound {A e x y : ℕ} (h : y ≤ A * (x + 1) ^ e) :
    y ≤ citedPolyBound (max 2 (max A e)) x := by
  unfold citedPolyBound
  set c := max 2 (max A e)
  have h1 : 1 ≤ c := le_trans (by norm_num) (le_max_left _ _)
  have hA : A ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : e ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  calc y ≤ A * (x + 1) ^ e := h
    _ ≤ c ^ c * (x + 1) ^ c := by
      gcongr
      · exact le_trans hA (by
          calc c = c ^ 1 := (pow_one c).symm
            _ ≤ c ^ c := Nat.pow_le_pow_right h1 h1)
    _ = (c * (x + 1)) ^ c := (mul_pow c (x + 1) c).symm

/-- **The constant of the cited bound.** -/
theorem rep10_exists_c (C : MembershipCode O) :
    ∃ c, 2 ≤ c ∧ ∀ N a b,
      RepW.time C N a b + RepW.alloc C N a b ≤ citedPolyBound c (N + a + b) := by
  obtain ⟨A, e, h⟩ := rep10_total_polyB C
  exact ⟨max 2 (max A e), le_max_left _ _, fun N a b => rep10_le_citedPolyBound (h (N, a, b))⟩

/-- **The constant of the cited bound of [LST26]**: the witness of `rep10_exists_c C`, read off its
proof by `extract_witness` (a computable term in `C`); `kl90RepConst_spec` is its bound. -/
extract_witness kl90RepConst (C : MembershipCode O) := rep10_exists_c C

/-- The cited bound of a size `s` is at least `s + 2` for `c ≥ 2`. -/
theorem rep10_add_two_le {c s : ℕ} (hc : 2 ≤ c) : s + 2 ≤ citedPolyBound c s := by
  unfold citedPolyBound
  have h1 : c * (s + 1) ≤ (c * (s + 1)) ^ c := Nat.le_self_pow (by omega) _
  have h2 : 2 * (s + 1) ≤ c * (s + 1) := Nat.mul_le_mul_right _ hc
  omega

/-- The size of a pair of generator lists. -/
theorem rep10_permListsSize_pair {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    permListsSize [gG, gK] = N + gG.length + gK.length := by
  simp [permListsSize]
  omega

/-- The number of images is at most the number of generators. -/
theorem rep10_length_run_le {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))) :
    (simpleQuotRun O gG gK).2.length ≤ gG.length := by
  by_cases h : repGuard O gG gK = true
  · rw [simpleQuotRun_of_repGuard h]
    exact (List.length_map _).le
  · rw [simpleQuotRun_of_not_repGuard O (by simpa using h)]
    exact Nat.zero_le _

/-! ### The code -/

/-- **[LST26, Thm. 2.11] on the word RAM**: the code of `kl90SimpleQuotientRepOracle O` from any
membership code `C`, the program `RepW.program C` within `(c (s + 1))^c` instructions,
`s = N + |gG| + |gK|`, the constant `c := kl90RepConst C` read off `rep10_exists_c C`. -/
def kl90RepCode (C : MembershipCode O) :
    SimpleQuotientRepCode (kl90SimpleQuotientRepOracle O) where
  r := 32 + RepW.RB C
  code := RepW.program C
  pG := RepW.pG
  pK := RepW.pK
  beta := RepW.beta
  half := RepW.half
  frontier := RepW.frontier
  res := RepW.res
  roles_nodup := by simp [Fin.ext_iff]
  c := kl90RepConst C
  run_size := fun {N} gG gK => by
    have hc := (kl90RepConst_spec C).1
    have h1 := simpleQuotRun_fst_le (O := O) gG gK
    have h2 := rep10_length_run_le (O := O) gG gK
    have h3 := rep10_add_two_le (s := N + gG.length + gK.length) hc
    show (simpleQuotRun O gG gK).1 + (simpleQuotRun O gG gK).2.length ≤ _
    rw [rep10_permListsSize_pair]
    omega
  exec := fun {w} x {N f} {gG gK} hw hbeta hhalf hf hG hK hfit => by
    have hT := (kl90RepConst_spec C).2 N gG.length gK.length
    rw [← rep10_permListsSize_pair] at hT
    obtain ⟨y, hy, hout, hlo, hhi, hmem, hkeep⟩ :=
      RepW.exec C hw x hf hbeta hhalf hG hK (hfit.of_le (by omega))
    refine ⟨y, hy.mono (by omega), hout, hlo, by omega, hmem, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact hkeep _ (by simp)

/-- **One fixed program**: the code of `kl90RepCode C` is `RepW.program C`. -/
theorem kl90RepCode_code (C : MembershipCode O) : (kl90RepCode C).code = RepW.program C := rfl

/-- The register count of `kl90RepCode C`. -/
theorem kl90RepCode_r (C : MembershipCode O) : (kl90RepCode C).r = 32 + RepW.RB C := rfl

end ShortestVectorLIP.WordRAM.KL90W
