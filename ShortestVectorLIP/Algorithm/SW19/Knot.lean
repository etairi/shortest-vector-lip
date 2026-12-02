import ShortestVectorLIP.Algorithm.SW19.Framework
import ShortestVectorLIP.Algorithm.GenCoroutine

/-!
# [SW19]: the frozen procedure specifications compose into the oracle (M9, F3)

The step specifications of `Algorithm/SW19/Spec.lean` describe one level of each procedure, as a
function of the procedures it calls. This file ties them together, bottom-up along the call
hierarchy of [SW19] (CL_Point < CL_Match < CL_Int < CL_Hyper < CL_Set < CL_Object), and obtains a
`CanonLabelingOracle`. It is the check that the frozen interface is coherent; the recursion tied
here by well-founded recursion is a proof device. The oracle that replaces [SW19] runs the
computable `GMachine.fuelRec (assemble …)` (stage F7), which must be shown to agree with these
functions (or to satisfy `IsCL` directly) for fuel at least the potential bound (stages F7/F8).

## Main definitions

* `knot μ step`: one self-recursive procedure tied by well-founded recursion on the measure `μ`:
  `knot μ step x D = step g x D`, where `g` is `knot μ step` on instances of smaller measure and
  the trivial coset `(1, [])` elsewhere.
* `diagKnot`, `intKnot`, `hyperKnot`, `setKnot`, `objKnot`: the procedures tied bottom-up.
* `knotOracle`: the oracle from the six step specifications.
* `Req.rank`: the level of a request in the call hierarchy.

## Main results

* `isCL_knot`: if `step` maps canonical labelings of the instances of measure `< m` to canonical
  labelings of those of measure `≤ m`, and the measure is isomorphism invariant, then
  `knot μ step` is a canonical labeling function.
* `isCL_diagKnot`, …, `isCL_objKnot`, and `knotOracle`: from `PointSpec`, `DiagStepSpec`,
  `IntStepSpec`, `HyperStepSpec`, `SetStepSpec` and `ObjStepSpec`.
* **Fuel suffices** (`fuelRec_eq_of_fix`, for stages F7/F8): if `F` is a fixed point of a step on
  a set of requests closed under the requests read, and every read request has smaller potential,
  then `GMachine.fuelRec` with fuel above the potential computes `F`.
* **No procedure calls upward** (`assemble_congr`): the one step function `assemble` reads the
  recursion at a request only on requests of the same or a lower rank, and CL_Point and CL_Int
  (which are not self-recursive) only on requests of a strictly lower rank
  (`assemble_point_congr`, `assemble_int_congr`). This matches [SW19]: CL_Point calls nothing,
  CL_Match calls CL_Point and itself, CL_Int calls CL_Match, CL_Hyper calls CL_Int and itself,
  CL_Set calls CL_Int, CL_Hyper and itself, CL_Object calls CL_Point, CL_Int, CL_Set and itself.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

/-! ### One recursion tied by well-founded recursion -/

section Knot

variable {N : ℕ} {I : Type*}

/-- One self-recursive procedure tied by well-founded recursion on the measure `μ`: the recursion
passed to `step` at `(x, D)` answers the instances of smaller measure and returns the trivial
coset elsewhere. -/
def knot (μ : I → LCoset N → ℕ) (step : (I → LCoset N → LCoset N) → I → LCoset N → LCoset N)
    (x : I) (D : LCoset N) : LCoset N :=
  step (fun y D' => if _h : μ y D' < μ x D then knot μ step y D' else (1, [])) x D
termination_by μ x D

theorem knot_eq (μ : I → LCoset N → ℕ)
    (step : (I → LCoset N → LCoset N) → I → LCoset N → LCoset N) (x : I) (D : LCoset N) :
    knot μ step x D =
      step (fun y D' => if μ y D' < μ x D then knot μ step y D' else (1, [])) x D := by
  rw [knot]
  simp only [dite_eq_ite]

/-- **Tying one recursion**: a step that extends canonical labelings from the instances of measure
`< m` to those of measure `≤ m`, for an isomorphism invariant measure, yields a canonical labeling
function. -/
theorem isCL_knot {emb : I → HFObj N} {Valid : I → LCoset N → Prop} {μ : I → LCoset N → ℕ}
    (hμ : MeasureInv emb Valid μ)
    {step : (I → LCoset N → LCoset N) → I → LCoset N → LCoset N}
    (hstep : ∀ (g : I → LCoset N → LCoset N) (m : ℕ),
      IsCL emb (fun x D => Valid x D ∧ μ x D < m) g →
      IsCL emb (fun x D => Valid x D ∧ μ x D ≤ m) (step g)) :
    IsCL emb Valid (knot μ step) := by
  refine isCL_of_forall_eq hμ fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hG : IsCL emb (fun x D => Valid x D ∧ μ x D < m)
        (fun y D' => if μ y D' < m then knot μ step y D' else (1, [])) :=
      (isCL_lt_of_forall_eq hμ ih).congr fun x D hx => by
        rw [ite_eq_left hx.2]
    refine ((hstep _ m hG).mono fun x D h => ⟨h.1, h.2.le⟩).congr fun x D hx => ?_
    rw [knot_eq, hx.2]

end Knot

/-! ### The procedures tied bottom-up -/

section Compose

variable (point : ∀ N : ℕ, PointFn N) (diag : ∀ n : ℕ, PointFn (n + n) → DiagFn n → DiagFn n)
  (μd : ∀ n : ℕ, Finset (Fin n) → LCoset (n + n) → ℕ) (int : ∀ N : ℕ, DiagFn N → IntFn N)
  (hyper : ∀ N : ℕ, IntFn N → HyperFn N → HyperFn N) (μh : ∀ N : ℕ, HyperInst N → LCoset N → ℕ)
  (set : ∀ N : ℕ, IntFn N → HyperFn N → SetFn N → SetFn N)
  (μs : ∀ N : ℕ, SetInst N → LCoset N → ℕ)
  (obj : ∀ N : ℕ, PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N)
  (μo : ∀ N : ℕ, HFObj N → LCoset N → ℕ)

/-- CL_Match on the diagonal, tied by well-founded recursion on `μd`. -/
def diagKnot (n : ℕ) : DiagFn n :=
  knot (μd n) (diag n (point (n + n)))

/-- CL_Int, from the tied CL_Match. -/
def intKnot (N : ℕ) : IntFn N :=
  int N (diagKnot point diag μd N)

/-- CL_Hyper, tied by well-founded recursion on `μh`. -/
def hyperKnot (N : ℕ) : HyperFn N :=
  knot (μh N) (hyper N (intKnot point diag μd int N))

/-- CL_Set, tied by well-founded recursion on `μs`. -/
def setKnot (N : ℕ) : SetFn N :=
  knot (μs N) (set N (intKnot point diag μd int N) (hyperKnot point diag μd int hyper μh N))

/-- CL_Object, tied by well-founded recursion on `μo`. -/
def objKnot (N : ℕ) : ObjFn N :=
  knot (μo N) (obj N (point N) (intKnot point diag μd int N)
    (setKnot point diag μd int hyper μh set μs N))

variable {point diag μd int hyper μh set μs obj μo}

theorem isCL_diagKnot (hP : PointSpec point) (hD : DiagStepSpec diag μd) (n : ℕ) :
    IsCL diagEmb diagValid (diagKnot point diag μd n) :=
  isCL_knot (hD.1 n) fun g m hg => hD.2 n (point (n + n)) g m (hP (n + n)) hg

theorem isCL_intKnot (hP : PointSpec point) (hD : DiagStepSpec diag μd) (hI : IntStepSpec int)
    (N : ℕ) : IsCL intEmb intValid (intKnot point diag μd int N) :=
  hI N _ (isCL_diagKnot hP hD N)

theorem isCL_hyperKnot (hP : PointSpec point) (hD : DiagStepSpec diag μd)
    (hI : IntStepSpec int) (hH : HyperStepSpec hyper μh) (N : ℕ) :
    IsCL hyperEmb hyperValid (hyperKnot point diag μd int hyper μh N) :=
  isCL_knot (hH.1 N) fun g m hg => hH.2 N _ g m (isCL_intKnot hP hD hI N) hg

theorem isCL_setKnot (hP : PointSpec point) (hD : DiagStepSpec diag μd) (hI : IntStepSpec int)
    (hH : HyperStepSpec hyper μh) (hS : SetStepSpec set μs) (N : ℕ) :
    IsCL setEmb setValid (setKnot point diag μd int hyper μh set μs N) :=
  isCL_knot (hS.1 N) fun g m hg =>
    hS.2 N _ _ g m (isCL_intKnot hP hD hI N) (isCL_hyperKnot hP hD hI hH N) hg

theorem isCL_objKnot (hP : PointSpec point) (hD : DiagStepSpec diag μd) (hI : IntStepSpec int)
    (hH : HyperStepSpec hyper μh) (hS : SetStepSpec set μs) (hO : ObjStepSpec obj μo)
    (N : ℕ) : IsCL objEmb objValid (objKnot point diag μd int hyper μh set μs obj μo N) :=
  isCL_knot (hO.1 N) fun g m hg =>
    hO.2 N _ _ _ g m (hP N) (isCL_intKnot hP hD hI N) (isCL_setKnot hP hD hI hH hS N) hg

/-- **The six step specifications give the oracle of [SW19]** (with the procedures tied by
well-founded recursion, a proof device; the computable oracle is stage F7's). -/
def knotOracle (hP : PointSpec point) (hD : DiagStepSpec diag μd) (hI : IntStepSpec int)
    (hH : HyperStepSpec hyper μh) (hS : SetStepSpec set μs) (hO : ObjStepSpec obj μo) :
    CanonLabelingOracle :=
  toOracle (fun {N} X D => objKnot point diag μd int hyper μh set μs obj μo N X D)
    fun N => isCL_objKnot hP hD hI hH hS hO N

/-- The specifications are jointly satisfiable, so the oracle hypothesis they replace is
non-vacuous (the witnesses of `Algorithm/SW19/SpecSat.lean` combine). -/
theorem nonempty_oracle_of_specs (hP : PointSpec point) (hD : DiagStepSpec diag μd)
    (hI : IntStepSpec int) (hH : HyperStepSpec hyper μh) (hS : SetStepSpec set μs)
    (hO : ObjStepSpec obj μo) : Nonempty CanonLabelingOracle :=
  ⟨knotOracle hP hD hI hH hS hO⟩

end Compose

/-! ### No upward calls -/

/-- The level of a request in the call hierarchy of [SW19]. -/
def Req.rank : Req → ℕ
  | .point .. => 0
  | .diag .. => 1
  | .int .. => 2
  | .hyper .. => 3
  | .set .. => 4
  | .obj .. => 5

section NoUpwardCalls

variable {point : ∀ N : ℕ, PointFn N} {diag : ∀ n : ℕ, PointFn (n + n) → DiagFn n → DiagFn n}
  {int : ∀ N : ℕ, DiagFn N → IntFn N} {hyper : ∀ N : ℕ, IntFn N → HyperFn N → HyperFn N}
  {set : ∀ N : ℕ, IntFn N → HyperFn N → SetFn N → SetFn N}
  {obj : ∀ N : ℕ, PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N} {g g' : Req → Ans}

theorem pointFn_congr {N : ℕ} (h : ∀ v D, g (.point N v D) = g' (.point N v D)) :
    pointFn g N = pointFn g' N := by
  funext v D
  simp only [pointFn, h]

theorem diagFn_congr {n : ℕ} (h : ∀ A D, g (.diag n A D) = g' (.diag n A D)) :
    diagFn g n = diagFn g' n := by
  funext A D
  simp only [diagFn, h]

theorem intFn_congr {N : ℕ} (h : ∀ T D, g (.int N T D) = g' (.int N T D)) :
    intFn g N = intFn g' N := by
  funext T D
  simp only [intFn, h]

theorem hyperFn_congr {N : ℕ} (h : ∀ x D, g (.hyper N x D) = g' (.hyper N x D)) :
    hyperFn g N = hyperFn g' N := by
  funext x D
  simp only [hyperFn, h]

theorem setFn_congr {N : ℕ} (h : ∀ x D, g (.set N x D) = g' (.set N x D)) :
    setFn g N = setFn g' N := by
  funext x D
  simp only [setFn, h]

theorem objFn_congr {N : ℕ} (h : ∀ X D, g (.obj N X D) = g' (.obj N X D)) :
    objFn g N = objFn g' N := by
  funext X D
  simp only [objFn, h]

/-- **No procedure calls upward**: the step at `r` depends on the recursion only through the
requests of rank at most the rank of `r`. -/
theorem assemble_congr (r : Req) (h : ∀ s, s.rank ≤ r.rank → g s = g' s) :
    assemble point diag int hyper set obj g r = assemble point diag int hyper set obj g' r := by
  cases r with
  | point N v D => rfl
  | diag n A D =>
    simp only [assemble]
    rw [pointFn_congr fun v D' => h (.point (n + n) v D') (by simp [Req.rank]),
      diagFn_congr fun A' D' => h (.diag n A' D') (by simp [Req.rank])]
  | int N T D =>
    simp only [assemble]
    rw [diagFn_congr fun A' D' => h (.diag N A' D') (by simp [Req.rank])]
  | hyper N x D =>
    simp only [assemble]
    rw [intFn_congr fun T' D' => h (.int N T' D') (by simp [Req.rank]),
      hyperFn_congr fun x' D' => h (.hyper N x' D') (by simp [Req.rank])]
  | set N x D =>
    simp only [assemble]
    rw [intFn_congr fun T' D' => h (.int N T' D') (by simp [Req.rank]),
      hyperFn_congr fun x' D' => h (.hyper N x' D') (by simp [Req.rank]),
      setFn_congr fun x' D' => h (.set N x' D') (by simp [Req.rank])]
  | obj N X D =>
    simp only [assemble]
    rw [pointFn_congr fun v D' => h (.point N v D') (by simp [Req.rank]),
      intFn_congr fun T' D' => h (.int N T' D') (by simp [Req.rank]),
      setFn_congr fun x' D' => h (.set N x' D') (by simp [Req.rank]),
      objFn_congr fun X' D' => h (.obj N X' D') (by simp [Req.rank])]

/-- CL_Point reads no request. -/
theorem assemble_point_congr (N : ℕ) (v : Fin N) (D : LCoset N) :
    assemble point diag int hyper set obj g (.point N v D) =
      assemble point diag int hyper set obj g' (.point N v D) :=
  rfl

/-- CL_Int reads only requests of strictly lower rank (CL_Match). -/
theorem assemble_int_congr (N : ℕ) (T D : LCoset N) (h : ∀ s, s.rank < 2 → g s = g' s) :
    assemble point diag int hyper set obj g (.int N T D) =
      assemble point diag int hyper set obj g' (.int N T D) := by
  simp only [assemble]
  rw [diagFn_congr fun A' D' => h (.diag N A' D') (by simp [Req.rank])]

end NoUpwardCalls

/-! ### Fuel (for stages F7 and F8) -/

/-- **Fuel suffices**: let `F` be a fixed point of `step` on a set `S` of requests, and let the step
at a request `r` of `S` depend on the recursion only through the requests `s` with `Reads r s`,
which lie in `S` and have smaller potential. Then the fuel recursion `GMachine.fuelRec` with fuel
above the potential computes `F`. (`Reads r s` may be "`s` is read by `step F` at `r`", so it may
depend on the correct answers.) -/
theorem fuelRec_eq_of_fix {Q A : Type} (a₀ : A) (step : (Q → A) → Q → A) (F : Q → A)
    (S : Q → Prop) (pot : Q → ℕ) (Reads : Q → Q → Prop)
    (hfix : ∀ r, S r → step F r = F r)
    (hguard : ∀ r, S r → ∀ g : Q → A, (∀ s, Reads r s → g s = F s) → step g r = step F r)
    (hreads : ∀ r s, S r → Reads r s → S s ∧ pot s < pot r) :
    ∀ (k : ℕ) (r : Q), S r → pot r < k → GMachine.fuelRec a₀ step k r = F r := by
  intro k
  induction k with
  | zero => exact fun r _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro r hr hk
    rw [GMachine.fuelRec_succ, hguard r hr _ fun s hs => ih s (hreads r s hr hs).1
      (lt_of_lt_of_le (hreads r s hr hs).2 (Nat.lt_succ_iff.1 hk)), hfix r hr]

end ShortestVectorLIP.Algorithm.SW19
