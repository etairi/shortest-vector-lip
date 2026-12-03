import ShortestVectorLIP.WordRAM.KL90.PrimActW
import ShortestVectorLIP.WordRAM.KL90.MaxBlockCostW

/-!
# [KL90] on the word RAM: polynomial costs of the generic action programs

The instruction and cell bounds of the generic programs on an action of permutations on points
(`ActCode R act`, the action, and `EqvCode R RC rel`, the test): the orbit search
`ActOrbitW` (`WordRAM/Groups/PairStabilizer.lean`), its capped variant `ActOrbitFW`
(`ActionW.lean`), the orbit points `OrbitPtsW`, the induced permutations `ActImagesW` and the
action on a minimal block system `PrimActW`. They are put in the growth class `PolyB` of
`Cost/PolyB.lean` for any action and test whose costs are `PolyB` at the arguments at which the
programs call them (hypotheses `hCa`, `hCe`, as `FirstRepsW.time_polyB` of `MaxBlockCostW.lean`).
The lemmas are not `@[fun_prop]` (their hypotheses on the codes' costs are not compositional);
apply them directly and pass the result to `fun_prop` as a local hypothesis. No result of the paper
is proved here.

## Main results

* `polyB_comp_sum₂`, `polyB_comp_sum₃`: a bound polynomial in the sum of its arguments composes
  polynomially (to obtain `hCa`, `hCe` from code-level bounds);
* `ActOrbitW.taskTime_polyB`, `entryTime_polyB`, `roundTime_polyB`, `entryAlloc_polyB`,
  `alloc_polyB`, `time_polyB`; `ActOrbitFW.time_polyB`, `ActOrbitFW.alloc_polyB`;
* `OrbitPtsW.time_polyB`, `OrbitPtsW.alloc_polyB`;
* `ActImagesW.pointTime_polyB`, `genTime_polyB`, `time_polyB`, `alloc_polyB`;
* `PrimActW.time_polyB`, `PrimActW.alloc_polyB`.

The order computation `OrderW` has `OrderW.time_polyB`, `OrderW.alloc_polyB`
(`Cost/PointFilterClosedTailPolyB.lean`, `@[fun_prop]`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90 PairStabW

/-! ### Composition with bounds in the sum of the arguments -/

section Compose

variable {α : Type*} {sz : SizeFun α}

/-- A bound polynomial in the sum of its two arguments composes polynomially. -/
theorem polyB_comp_sum₂ {F : ℕ → ℕ → ℕ}
    (hF : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => F q.1 q.2)) {a b : α → ℕ}
    (ha : PolyB sz a) (hb : PolyB sz b) : PolyB sz (fun x => F (a x) (b x)) := by
  obtain ⟨A, e, h⟩ := hF
  have hB : PolyB sz (fun x => A * (a x + b x + 1) ^ e) := by fun_prop
  exact hB.mono fun x => h (a x, b x)

/-- A bound polynomial in the sum of its three arguments composes polynomially. -/
theorem polyB_comp_sum₃ {F : ℕ → ℕ → ℕ → ℕ}
    (hF : PolyB (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1 + q.2.2) (fun q => F q.1 q.2.1 q.2.2))
    {a b c : α → ℕ} (ha : PolyB sz a) (hb : PolyB sz b) (hc : PolyB sz c) :
    PolyB sz (fun x => F (a x) (b x) (c x)) := by
  obtain ⟨A, e, h⟩ := hF
  have hB : PolyB sz (fun x => A * (a x + b x + c x + 1) ^ e) := by fun_prop
  exact hB.mono fun x => h (a x, b x, c x)

end Compose

/-! ### The orbit search -/

section Orbit

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}
  {α : Type*} {sz : SizeFun α} (Ca : ActCode R act) (Ce : EqvCode R RC rel)

/-- `ActOrbitW.taskTime` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActOrbitW.taskTime_polyB {N cs s ℓ : α → ℕ} (hN : PolyB sz N) (hℓ : PolyB sz ℓ)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActOrbitW.taskTime Ca Ce (N x) (cs x) (s x) (ℓ x)) := by
  unfold ActOrbitW.taskTime; fun_prop

/-- `ActOrbitW.entryTime` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActOrbitW.entryTime_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hℓ : PolyB sz ℓ) (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActOrbitW.entryTime Ca Ce (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  have h := ActOrbitW.taskTime_polyB Ca Ce hN hℓ hCa hCe
  unfold ActOrbitW.entryTime; fun_prop

/-- `ActOrbitW.roundTime` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActOrbitW.roundTime_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hℓ : PolyB sz ℓ) (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActOrbitW.roundTime Ca Ce (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  have h := ActOrbitW.entryTime_polyB Ca Ce hN hns hℓ hCa hCe
  unfold ActOrbitW.roundTime; fun_prop

/-- `ActOrbitW.time` (the orbit search) is `PolyB` for `PolyB` costs of the action and the
test. -/
theorem ActOrbitW.time_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hℓ : PolyB sz ℓ) (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActOrbitW.time Ca Ce (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  have h := ActOrbitW.roundTime_polyB Ca Ce hN hns hℓ hCa hCe
  unfold ActOrbitW.time; fun_prop

/-- `ActOrbitW.entryAlloc` is `PolyB` for a `PolyB` cost of the action. -/
theorem ActOrbitW.entryAlloc_polyB {N s ℓ : α → ℕ} (hN : PolyB sz N) (hℓ : PolyB sz ℓ)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x)) :
    PolyB sz (fun x => ActOrbitW.entryAlloc Ca (N x) (s x) (ℓ x)) := by
  unfold ActOrbitW.entryAlloc; fun_prop

/-- `ActOrbitW.alloc` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActOrbitW.alloc_polyB {N cs s ℓ : α → ℕ} (hN : PolyB sz N) (hℓ : PolyB sz ℓ)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActOrbitW.alloc Ca Ce (N x) (cs x) (s x) (ℓ x)) := by
  have h := ActOrbitW.entryAlloc_polyB Ca hN hℓ hCa
  unfold ActOrbitW.alloc; fun_prop

/-- `ActOrbitFW.time` (the capped orbit enumeration) is `PolyB` for `PolyB` costs of the action
and the test. -/
theorem ActOrbitFW.time_polyB {N ns cs s ℓ : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hℓ : PolyB sz ℓ) (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActOrbitFW.time Ca Ce (N x) (ns x) (cs x) (s x) (ℓ x)) := by
  have h := ActOrbitW.roundTime_polyB Ca Ce hN hns hℓ hCa hCe
  unfold ActOrbitFW.time; fun_prop

/-- `ActOrbitFW.alloc` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActOrbitFW.alloc_polyB {N cs s ℓ : α → ℕ} (hN : PolyB sz N) (hℓ : PolyB sz ℓ)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActOrbitFW.alloc Ca Ce (N x) (cs x) (s x) (ℓ x)) :=
  ActOrbitW.alloc_polyB Ca Ce hN hℓ hCa hCe

/-- `OrbitPtsW.time` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem OrbitPtsW.time_polyB {N ns cs s fc : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hfc : PolyB sz fc) (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => OrbitPtsW.time Ca Ce (N x) (ns x) (cs x) (s x) (fc x)) := by
  have h := ActOrbitFW.time_polyB Ca Ce hN hns hfc hCa hCe
  unfold OrbitPtsW.time PtsOfW.time; fun_prop

/-- `OrbitPtsW.alloc` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem OrbitPtsW.alloc_polyB {N cs s fc : α → ℕ} (hN : PolyB sz N) (hfc : PolyB sz fc)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => OrbitPtsW.alloc Ca Ce (N x) (cs x) (s x) (fc x)) := by
  have h := ActOrbitFW.alloc_polyB Ca Ce hN hfc hCa hCe
  unfold OrbitPtsW.alloc PtsOfW.alloc; fun_prop

end Orbit

/-! ### Induced permutations -/

section Images

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}
  {α : Type*} {sz : SizeFun α} (Ca : ActCode R act) (Ce : EqvCode R RC rel)

/-- `ActImagesW.pointTime` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActImagesW.pointTime_polyB {N cs s m : α → ℕ} (hm : PolyB sz m)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActImagesW.pointTime Ca Ce (N x) (cs x) (s x) (m x)) := by
  unfold ActImagesW.pointTime; fun_prop

/-- `ActImagesW.genTime` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActImagesW.genTime_polyB {N cs s m : α → ℕ} (hm : PolyB sz m)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActImagesW.genTime Ca Ce (N x) (cs x) (s x) (m x)) := by
  have h := ActImagesW.pointTime_polyB Ca Ce hm hCa hCe
  unfold ActImagesW.genTime PermFnW.time; fun_prop

/-- `ActImagesW.time` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActImagesW.time_polyB {N ns m cs s : α → ℕ} (hns : PolyB sz ns) (hm : PolyB sz m)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActImagesW.time Ca Ce (N x) (ns x) (m x) (cs x) (s x)) := by
  have h := ActImagesW.genTime_polyB Ca Ce hm hCa hCe
  unfold ActImagesW.time; fun_prop

/-- `ActImagesW.alloc` is `PolyB` for `PolyB` costs of the action and the test. -/
theorem ActImagesW.alloc_polyB {N ns m cs s : α → ℕ} (hns : PolyB sz ns) (hm : PolyB sz m)
    (hCa : PolyB sz fun x => Ca.time (N x) (s x))
    (hCe : PolyB sz fun x => Ce.time (N x) (cs x) (s x + s x)) :
    PolyB sz (fun x => ActImagesW.alloc Ca Ce (N x) (ns x) (m x) (cs x) (s x)) := by
  unfold ActImagesW.alloc; fun_prop

end Images

/-! ### The action on a minimal block system -/

section Prim

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}
  {α : Type*} {sz : SizeFun α} (Ca : ActCode R act) (Ce : EqvCode R RC rel)

/-- The fixed codes `finActCode` and `labEqCode` used by `PrimActW` have `PolyB` costs. -/
private theorem primAct_fixed_polyB {m : α → ℕ} :
    (PolyB sz fun x => finActCode.time (m x) 0) ∧
      (PolyB sz fun x => labEqCode.time (m x) 0 (0 + 0)) ∧
        (PolyB sz fun x => labEqCode.time (m x) 0 0) :=
  ⟨PolyB.const 10, PolyB.const 12, PolyB.const 12⟩

/-- `PrimActW.time` is `PolyB` for `PolyB` costs of the action and the test at points of size
`0` (the points of `PrimActW` are taken of size `0`). -/
theorem PrimActW.time_polyB {N ns cs F m b : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hF : PolyB sz F) (hm : PolyB sz m) (hb : PolyB sz b)
    (hCa : PolyB sz fun x => Ca.time (N x) 0) (hCe : PolyB sz fun x => Ce.time (N x) (cs x) 0) :
    PolyB sz (fun x => PrimActW.time Ca Ce (N x) (ns x) (cs x) (F x) (m x) (b x)) := by
  have hCe' : PolyB sz fun x => Ce.time (N x) (cs x) (0 + 0) := hCe
  obtain ⟨f1, f2, f3⟩ := primAct_fixed_polyB (sz := sz) (m := m)
  have h1 : PolyB sz fun x => OrbitPtsW.time Ca Ce (N x) (ns x) (cs x) 0 (F x) :=
    OrbitPtsW.time_polyB (s := fun _ => 0) Ca Ce hN hns hF hCa hCe'
  have h2 : PolyB sz fun x => ActImagesW.time Ca Ce (N x) (ns x) (m x) (cs x) 0 :=
    ActImagesW.time_polyB (s := fun _ => 0) Ca Ce hns hm hCa hCe'
  have h3 : PolyB sz fun x => FirstRepsW.time labEqCode (m x) 0 :=
    FirstRepsW.time_polyB (cs := fun _ => 0) labEqCode hm f3
  have h4 : PolyB sz fun x => ActImagesW.time finActCode labEqCode (m x) (ns x) (b x) 0 0 :=
    ActImagesW.time_polyB (s := fun _ => 0) (cs := fun _ => 0) finActCode labEqCode hns hb f1 f2
  unfold PrimActW.time; fun_prop

/-- `PrimActW.alloc` is `PolyB` for `PolyB` costs of the action and the test at points of size
`0`. -/
theorem PrimActW.alloc_polyB {N ns cs F m b : α → ℕ} (hN : PolyB sz N) (hns : PolyB sz ns)
    (hF : PolyB sz F) (hm : PolyB sz m) (hb : PolyB sz b)
    (hCa : PolyB sz fun x => Ca.time (N x) 0) (hCe : PolyB sz fun x => Ce.time (N x) (cs x) 0) :
    PolyB sz (fun x => PrimActW.alloc Ca Ce (N x) (ns x) (cs x) (F x) (m x) (b x)) := by
  have hCe' : PolyB sz fun x => Ce.time (N x) (cs x) (0 + 0) := hCe
  obtain ⟨f1, f2, f3⟩ := primAct_fixed_polyB (sz := sz) (m := m)
  have h1 : PolyB sz fun x => OrbitPtsW.alloc Ca Ce (N x) (cs x) 0 (F x) :=
    OrbitPtsW.alloc_polyB (s := fun _ => 0) Ca Ce hN hF hCa hCe'
  have h2 : PolyB sz fun x => ActImagesW.alloc Ca Ce (N x) (ns x) (m x) (cs x) 0 :=
    ActImagesW.alloc_polyB (s := fun _ => 0) Ca Ce hns hm hCa hCe'
  have h3 : PolyB sz fun x => FirstRepsW.alloc labEqCode (m x) 0 :=
    FirstRepsW.alloc_polyB (cs := fun _ => 0) labEqCode hm f3
  have h4 : PolyB sz fun x => ActImagesW.alloc finActCode labEqCode (m x) (ns x) (b x) 0 0 :=
    ActImagesW.alloc_polyB (s := fun _ => 0) (cs := fun _ => 0) finActCode labEqCode hns hb f1 f2
  unfold PrimActW.alloc; fun_prop

end Prim

end ShortestVectorLIP.WordRAM.KL90W
