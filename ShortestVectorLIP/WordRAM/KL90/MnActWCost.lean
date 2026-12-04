import ShortestVectorLIP.WordRAM.KL90.MnActW
import ShortestVectorLIP.WordRAM.KL90.KLW23Cost

/-!
# [KL90] stage W5 on the word RAM: the running time of the coset action

The instruction bound `MnActW.time C n s t` of the coset action of Luk87 §6 (`MnActW.lean`) is the
monotone envelope of the costs of kl-w6's `RepGuardW`, `CtSubW`, `CosetPtsW` and kl-w1c's
`ActImagesW` (with the action `elemActCode` and the coset test `cosetEqCode C`). This file puts
these costs in the growth class `PolyB` of `Cost/PolyB.lean` by `fun_prop` and proves the cited
bound of the code `mnActCodeW C`. No result of the paper is proved here.

## Main results

* compositional `PolyB` lemmas (`@[fun_prop]`, prefixed `mnw_`) for `RepGuardW.time/alloc`,
  `CtSubW.iterTime/iterAlloc/time/alloc`, `ActOrbitW.taskTime/entryTime/roundTime/entryAlloc/alloc`
  and `ActOrbitFW.time` (for `elemActCode` and `cosetEqCode C`), `PtsOfW.time/alloc`,
  `CosetPtsW.lenB/time/alloc`, `ActImagesW.pointTime/genTime/time/alloc`;
* `MnActW.onB_polyB`, `MnActW.rawB_polyB`;
* **`mnActCodeW_exists_time_le C`**: `∃ c, 2 ≤ c ∧ ∀ n s t, (mnActCodeW C).time n s t ≤
  citedPolyBound c (n + s + t)`; its constant `mnActConst C`, read off the proof by
  `extract_witness` (`Tools/ExtractWitness.lean`), and `mnActConst_spec`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

variable {O : MembershipOracle}

/-- The action code of left multiplication costs `PermMul.time N`. -/
theorem mnw_elemActCode_time (N s : ℕ) : elemActCode.time N s = PermMul.time N := rfl

/-- The coset test costs `congrTime C N cs + 6`. -/
theorem mnw_cosetEqCode_time (C : MembershipCode O) (N cs s : ℕ) :
    (cosetEqCode C).time N cs s = PairSetEqvW.congrTime C N cs + 6 := rfl

section PolyBLemmas

variable {α : Type*} {sz : SizeFun α} (C : MembershipCode O)

/-! ### `RepGuardW`, `CtSubW` -/

/-- `RepGuardW.time` is `PolyB`. -/
@[fun_prop]
theorem mnw_repGuard_time_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepGuardW.time C (N x) (a x) (b x)) := by
  unfold RepGuardW.time; fun_prop

/-- `RepGuardW.alloc` is `PolyB`. -/
@[fun_prop]
theorem mnw_repGuard_alloc_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => RepGuardW.alloc C (N x) (a x) (b x)) := by
  unfold RepGuardW.alloc; fun_prop

/-- `CtSubW.iterTime` is `PolyB`. -/
@[fun_prop]
theorem mnw_ctSub_iterTime_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => CtSubW.iterTime C (N x) (a x) (b x)) := by
  unfold CtSubW.iterTime; fun_prop

/-- `CtSubW.iterAlloc` is `PolyB`. -/
@[fun_prop]
theorem mnw_ctSub_iterAlloc_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => CtSubW.iterAlloc C (N x) (a x) (b x)) := by
  unfold CtSubW.iterAlloc; fun_prop

/-- `CtSubW.time` is `PolyB`. -/
@[fun_prop]
theorem mnw_ctSub_time_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => CtSubW.time C (N x) (a x) (b x)) := by
  unfold CtSubW.time; fun_prop

/-- `CtSubW.alloc` is `PolyB`. -/
@[fun_prop]
theorem mnw_ctSub_alloc_polyB {N a b : α → ℕ} (hN : PolyB sz N) (ha : PolyB sz a)
    (hb : PolyB sz b) : PolyB sz (fun x => CtSubW.alloc C (N x) (a x) (b x)) := by
  unfold CtSubW.alloc; fun_prop

/-! ### The orbit enumeration with left multiplication and the coset test -/

/-- `ActOrbitW.taskTime` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actOrbitW_taskTime_polyB {N cs s ℓ : α → ℕ} (hN : PolyB sz N) (hcs : PolyB sz cs)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ActOrbitW.taskTime elemActCode (cosetEqCode C) (N x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitW.taskTime
  simp only [mnw_elemActCode_time, mnw_cosetEqCode_time]
  fun_prop

/-- `ActOrbitW.entryTime` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actOrbitW_entryTime_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N)
    (hns : PolyB sz ns) (hcs : PolyB sz cs) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x =>
      ActOrbitW.entryTime elemActCode (cosetEqCode C) (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitW.entryTime; fun_prop

/-- `ActOrbitW.roundTime` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actOrbitW_roundTime_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N)
    (hns : PolyB sz ns) (hcs : PolyB sz cs) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x =>
      ActOrbitW.roundTime elemActCode (cosetEqCode C) (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitW.roundTime; fun_prop

/-- `ActOrbitW.entryAlloc` (left multiplication) is `PolyB`. -/
@[fun_prop]
theorem mnw_actOrbitW_entryAlloc_polyB {N s ℓ : α → ℕ} (hN : PolyB sz N) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ActOrbitW.entryAlloc elemActCode (N x) (s x) (ℓ x)) := by
  unfold ActOrbitW.entryAlloc
  simp only [mnw_elemActCode_time]
  fun_prop

/-- `ActOrbitW.alloc` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actOrbitW_alloc_polyB {N cs s ℓ : α → ℕ} (hN : PolyB sz N) (hcs : PolyB sz cs)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ActOrbitW.alloc elemActCode (cosetEqCode C) (N x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitW.alloc
  simp only [mnw_cosetEqCode_time]
  fun_prop

/-- `ActOrbitFW.time` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actOrbitFW_time_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N)
    (hns : PolyB sz ns) (hcs : PolyB sz cs) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x =>
      ActOrbitFW.time elemActCode (cosetEqCode C) (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitFW.time; fun_prop

/-! ### `CosetPtsW` -/

/-- `PtsOfW.time` is `PolyB`. -/
@[fun_prop]
theorem mnw_ptsOf_time_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun x => PtsOfW.time (m x)) := by
  unfold PtsOfW.time; fun_prop

/-- `PtsOfW.alloc` is `PolyB`. -/
@[fun_prop]
theorem mnw_ptsOf_alloc_polyB {m : α → ℕ} (hm : PolyB sz m) :
    PolyB sz (fun x => PtsOfW.alloc (m x)) := by
  unfold PtsOfW.alloc; fun_prop

/-- `CosetPtsW.lenB` is `PolyB`. -/
@[fun_prop]
theorem mnw_cosetPts_lenB_polyB {s K : α → ℕ} (hs : PolyB sz s) (hK : PolyB sz K) :
    PolyB sz (fun x => CosetPtsW.lenB (s x) (K x)) := by
  unfold CosetPtsW.lenB; fun_prop

/-- `CosetPtsW.time` is `PolyB`. -/
@[fun_prop]
theorem mnw_cosetPts_time_polyB {N s h K : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s)
    (hh : PolyB sz h) (hK : PolyB sz K) :
    PolyB sz (fun x => CosetPtsW.time C (N x) (s x) (h x) (K x)) := by
  unfold CosetPtsW.time; fun_prop

/-- `CosetPtsW.alloc` is `PolyB`. -/
@[fun_prop]
theorem mnw_cosetPts_alloc_polyB {N s h K : α → ℕ} (hN : PolyB sz N) (hs : PolyB sz s)
    (hh : PolyB sz h) (hK : PolyB sz K) :
    PolyB sz (fun x => CosetPtsW.alloc C (N x) (s x) (h x) (K x)) := by
  unfold CosetPtsW.alloc ActOrbitFW.alloc; fun_prop

/-! ### `ActImagesW` -/

/-- `ActImagesW.pointTime` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actImages_pointTime_polyB {N cs s m : α → ℕ} (hN : PolyB sz N) (hcs : PolyB sz cs)
    (hm : PolyB sz m) :
    PolyB sz (fun x =>
      ActImagesW.pointTime elemActCode (cosetEqCode C) (N x) (cs x) (s x) (m x)) := by
  unfold ActImagesW.pointTime
  simp only [mnw_elemActCode_time, mnw_cosetEqCode_time]
  fun_prop

/-- `ActImagesW.genTime` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actImages_genTime_polyB {N cs s m : α → ℕ} (hN : PolyB sz N) (hcs : PolyB sz cs)
    (hm : PolyB sz m) :
    PolyB sz (fun x =>
      ActImagesW.genTime elemActCode (cosetEqCode C) (N x) (cs x) (s x) (m x)) := by
  unfold ActImagesW.genTime; fun_prop

/-- `ActImagesW.time` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actImages_time_polyB {N ns m cs s : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hm : PolyB sz m) (hcs : PolyB sz cs) :
    PolyB sz (fun x =>
      ActImagesW.time elemActCode (cosetEqCode C) (N x) (ns x) (m x) (cs x) (s x)) := by
  unfold ActImagesW.time; fun_prop

/-- `ActImagesW.alloc` (left multiplication, coset test) is `PolyB`. -/
@[fun_prop]
theorem mnw_actImages_alloc_polyB {N ns m cs s : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hm : PolyB sz m) (hcs : PolyB sz cs) :
    PolyB sz (fun x =>
      ActImagesW.alloc elemActCode (cosetEqCode C) (N x) (ns x) (m x) (cs x) (s x)) := by
  unfold ActImagesW.alloc
  simp only [mnw_elemActCode_time, mnw_cosetEqCode_time]
  fun_prop

/-! ### `MnActW` -/

/-- `MnActW.onB` is `PolyB`. -/
@[fun_prop]
theorem MnActW.onB_polyB {n s h : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) (hh : PolyB sz h) :
    PolyB sz (fun x => MnActW.onB C (n x) (s x) (h x)) := by
  unfold MnActW.onB; fun_prop

end PolyBLemmas

/-- The size of a triple. -/
abbrev mnwTriSize (q : ℕ × ℕ × ℕ) : ℕ := q.1 + q.2.1 + q.2.2

/-- **`MnActW.rawB` is `PolyB`** in the sum of its arguments. -/
theorem MnActW.rawB_polyB (C : MembershipCode O) :
    PolyB mnwTriSize (fun q => MnActW.rawB C q.1 q.2.1 q.2.2) := by
  have h1 : PolyB mnwTriSize (fun q => q.1) := PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  have h2 : PolyB mnwTriSize (fun q => q.2.1) :=
    PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  have h3 : PolyB mnwTriSize (fun q => q.2.2) :=
    PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  obtain ⟨A, e, hAe⟩ := MnActW.onB_polyB C h1 h2 h3
  have hsum : PolyB mnwTriSize (fun q => MnActW.onSum C q.1 q.2.1 q.2.2) := by
    unfold MnActW.onSum
    refine PolyB.sum_range (g := fun q => A * (q.1 + q.2.1 + (q.1 * q.1 + q.2.2) + 1) ^ e)
      (by fun_prop) (by fun_prop) fun q h hh => ?_
    refine (hAe (q.1, q.2.1, h)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ e))
    simp only [mnwTriSize]
    omega
  unfold MnActW.rawB MnActW.mainT
  fun_prop

/-- **The coset action within a cited polynomial bound**: `(mnActCodeW C).time n s t ≤
citedPolyBound c (n + s + t)` for a constant `c ≥ 2`. -/
theorem mnActCodeW_exists_time_le (C : MembershipCode O) :
    ∃ c, 2 ≤ c ∧ ∀ n s t, (mnActCodeW C).time n s t ≤ citedPolyBound c (n + s + t) := by
  obtain ⟨A, e, hAe⟩ := MnActW.rawB_polyB C
  refine ⟨max 1 (max (max 2 A) (e + 3)), le_trans (le_max_left 2 A)
    (le_trans (le_max_left _ _) (le_max_right 1 _)), fun n s t => ?_⟩
  have h := mnwEnv3_le (B := MnActW.rawB C) (A := A) (e := e) (fun i j k => hAe (i, j, k)) n s t
  exact le_citedPolyBound_of_polyBound (h.trans (Nat.mul_le_mul_right _ (le_max_right 2 A)))

/-- **The constant of the cited bound of the coset action**: the witness of
`mnActCodeW_exists_time_le C`, read off its proof by `extract_witness` (a computable term in `C`);
`mnActConst_spec` is its bound. -/
extract_witness mnActConst (C : MembershipCode O) := mnActCodeW_exists_time_le C

end ShortestVectorLIP.WordRAM.KL90W
