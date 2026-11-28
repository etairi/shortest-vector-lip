import SingleExponentialLIP.Cost.PolyB.ShellBranch
import SingleExponentialLIP.WordRAM.Groups.CosetRelGL
import SingleExponentialLIP.WordRAM.Shell.BaseCosets
import SingleExponentialLIP.WordRAM.Groups.CosetOps

/-!
# Growth classes of the word-RAM cost functions: cosets of the shell step

Compositional growth lemmas (`Cost/PolyB.lean`), tagged `@[fun_prop]`, for the cost functions of the
coset routines of the shell step of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*: relations and integrality checks of `GL` cosets
(`WordRAM/Groups/CosetRelGL.lean`), the cosets of the base cases (`WordRAM/Shell/BaseCosets.lean`:
point images, coefficients, permutations to `GL`), and the coset operations
(`WordRAM/Groups/CosetOps.lean`: conjugation, orthogonal products, rebasing). Continues
`Cost/PolyB/ShellBranch.lean`.

## Main results

* `F_polyB` for each such cost function `F`, for `PolyB` arguments, except as follows.
* `relSolBound_expB`: the Bareiss bound `stageEntryBound m (d + 1) 2^{(d + 2) b}` of the relation
  solver is a magnitude bound (`ExpB`); it enters time bounds only through `relK`
  (`⌊log₂ relSolBound⌋ + 1`), which is `PolyB`.
* `BaseCosetsW.BaseCaseW.inBits_polyB`, `gramDigits_polyB` are reducible (not `fun_prop` lemmas).

The statements are generated and proved as described in `Cost/PolyB/ShellData.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `WordRAM/Groups/CosetRelGL.lean` -/

/-- `ColTableW.time` is polynomial (`PolyB`) for `PolyB` `m`, `d`. -/
@[fun_prop]
theorem ColTableW.time_polyB {m d : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) :
    PolyB sz (fun x => ColTableW.time (m x) (d x)) := by
  unfold ColTableW.time; fun_prop

/-- `relSolBound` is single-exponential (`ExpB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem relSolBound_expB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) (hb : PolyB sz b) :
    ExpB sz (fun x => relSolBound (m x) (d x) (b x)) := by
  unfold relSolBound; fun_prop

/-- `relK` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem relK_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) (hb : PolyB sz b) :
    PolyB sz (fun x => relK (m x) (d x) (b x)) := by
  unfold relK; fun_prop

/-- `SolveAllW.bodyTime` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem SolveAllW.bodyTime_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d)
    (hb : PolyB sz b) :
    PolyB sz (fun x => SolveAllW.bodyTime (m x) (d x) (b x)) := by
  unfold SolveAllW.bodyTime; fun_prop

/-- `SolveAllW.time` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem SolveAllW.time_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) (hb : PolyB sz b) :
    PolyB sz (fun x => SolveAllW.time (m x) (d x) (b x)) := by
  unfold SolveAllW.time; fun_prop

/-- `CoordsW.time` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem CoordsW.time_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) (hb : PolyB sz b) :
    PolyB sz (fun x => CoordsW.time (m x) (d x) (b x)) := by
  unfold CoordsW.time; fun_prop

/-- `IntCheckW.time` is polynomial (`PolyB`) for `PolyB` `d`. -/
@[fun_prop]
theorem IntCheckW.time_polyB {d : α → ℕ} (hd : PolyB sz d) :
    PolyB sz (fun x => IntCheckW.time (d x)) := by
  unfold IntCheckW.time; fun_prop

/-- `ProdCheckW.time` is polynomial (`PolyB`) for `PolyB` `d`, `β`, `ℓ`. -/
@[fun_prop]
theorem ProdCheckW.time_polyB {d β ℓ : α → ℕ} (hd : PolyB sz d) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ProdCheckW.time (d x) (β x) (ℓ x)) := by
  unfold ProdCheckW.time; fun_prop

/-- `RelGLW.tail2Time` is polynomial (`PolyB`) for `PolyB` `d`, `β`, `ℓ`. -/
@[fun_prop]
theorem RelGLW.tail2Time_polyB {d β ℓ : α → ℕ} (hd : PolyB sz d) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RelGLW.tail2Time (d x) (β x) (ℓ x)) := by
  unfold RelGLW.tail2Time; fun_prop

/-- `RelGLW.time` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem RelGLW.time_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) (hb : PolyB sz b) :
    PolyB sz (fun x => RelGLW.time (m x) (d x) (b x)) := by
  unfold RelGLW.time; fun_prop

/-- `ColTableW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `d`. -/
@[fun_prop]
theorem ColTableW.alloc_polyB {m d : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) :
    PolyB sz (fun x => ColTableW.alloc (m x) (d x)) := by
  unfold ColTableW.alloc; fun_prop

/-- `SolveAllW.stepAlloc` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem SolveAllW.stepAlloc_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d)
    (hb : PolyB sz b) :
    PolyB sz (fun x => SolveAllW.stepAlloc (m x) (d x) (b x)) := by
  unfold SolveAllW.stepAlloc; fun_prop

/-- `SolveAllW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem SolveAllW.alloc_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d)
    (hb : PolyB sz b) :
    PolyB sz (fun x => SolveAllW.alloc (m x) (d x) (b x)) := by
  unfold SolveAllW.alloc; fun_prop

/-- `CoordsW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem CoordsW.alloc_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) (hb : PolyB sz b) :
    PolyB sz (fun x => CoordsW.alloc (m x) (d x) (b x)) := by
  unfold CoordsW.alloc; fun_prop

/-- `IntCheckW.alloc` is polynomial (`PolyB`) for `PolyB` `d`. -/
@[fun_prop]
theorem IntCheckW.alloc_polyB {d : α → ℕ} (hd : PolyB sz d) :
    PolyB sz (fun x => IntCheckW.alloc (d x)) := by
  unfold IntCheckW.alloc; fun_prop

/-- `ProdCheckW.alloc` is polynomial (`PolyB`) for `PolyB` `d`, `β`, `ℓ`. -/
@[fun_prop]
theorem ProdCheckW.alloc_polyB {d β ℓ : α → ℕ} (hd : PolyB sz d) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ProdCheckW.alloc (d x) (β x) (ℓ x)) := by
  unfold ProdCheckW.alloc; fun_prop

/-- `RelGLW.tail2Alloc` is polynomial (`PolyB`) for `PolyB` `d`, `β`, `ℓ`. -/
@[fun_prop]
theorem RelGLW.tail2Alloc_polyB {d β ℓ : α → ℕ} (hd : PolyB sz d) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RelGLW.tail2Alloc (d x) (β x) (ℓ x)) := by
  unfold RelGLW.tail2Alloc; fun_prop

/-- `RelGLW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `d`, `b`. -/
@[fun_prop]
theorem RelGLW.alloc_polyB {m d b : α → ℕ} (hm : PolyB sz m) (hd : PolyB sz d) (hb : PolyB sz b) :
    PolyB sz (fun x => RelGLW.alloc (m x) (d x) (b x)) := by
  unfold RelGLW.alloc; fun_prop

/-! ### `WordRAM/Shell/BaseCosets.lean` -/

/-- `BaseCosetsW.BaseCaseW.inBits` is polynomial (`PolyB`) for `PolyB` `H`. Not a `fun_prop` lemma:
`BaseCosetsW.BaseCaseW.inBits` is reducible, and `fun_prop` unfolds it. -/
theorem BaseCosetsW.BaseCaseW.inBits_polyB {H : α → ℕ} (hH : PolyB sz H) :
    PolyB sz (fun x => BaseCosetsW.BaseCaseW.inBits (H x)) := by
  unfold BaseCosetsW.BaseCaseW.inBits; fun_prop

/-- `BaseCosetsW.BaseCaseW.gramDigits` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `H`. Not a
`fun_prop` lemma: `BaseCosetsW.BaseCaseW.gramDigits` is reducible, and `fun_prop` unfolds it. -/
theorem BaseCosetsW.BaseCaseW.gramDigits_polyB {n n' H : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hH : PolyB sz H) :
    PolyB sz (fun x => BaseCosetsW.BaseCaseW.gramDigits (n x) (n' x) (H x)) := by
  unfold BaseCosetsW.BaseCaseW.gramDigits; fun_prop

/-- `BaseCosetsW.CoeffsW.time` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`, `d`. -/
@[fun_prop]
theorem BaseCosetsW.CoeffsW.time_polyB {n A β d : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) (hd : PolyB sz d) :
    PolyB sz (fun x => BaseCosetsW.CoeffsW.time (n x) (A x) (β x) (d x)) := by
  unfold BaseCosetsW.CoeffsW.time; fun_prop

/-- `BaseCosetsW.PointImagesW.imgTime` is polynomial (`PolyB`) for `PolyB` `n'`, `A`, `β`, `ℓ`. -/
@[fun_prop]
theorem BaseCosetsW.PointImagesW.imgTime_polyB {n' A β ℓ : α → ℕ} (hn' : PolyB sz n')
    (hA : PolyB sz A) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => BaseCosetsW.PointImagesW.imgTime (n' x) (A x) (β x) (ℓ x)) := by
  unfold BaseCosetsW.PointImagesW.imgTime; fun_prop

/-- `BaseCosetsW.PointImagesW.time` is polynomial (`PolyB`) for `PolyB` `n'`, `A`, `d`, `β`, `ℓ`. -/
@[fun_prop]
theorem BaseCosetsW.PointImagesW.time_polyB {n' A d β ℓ : α → ℕ} (hn' : PolyB sz n')
    (hA : PolyB sz A) (hd : PolyB sz d) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => BaseCosetsW.PointImagesW.time (n' x) (A x) (d x) (β x) (ℓ x)) := by
  unfold BaseCosetsW.PointImagesW.time; fun_prop

/-- `BaseCosetsW.PermGLW.time` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `d`, `β`, `ℓ`, `b`. -/
@[fun_prop]
theorem BaseCosetsW.PermGLW.time_polyB {n A d β ℓ b : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hd : PolyB sz d) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b) :
    PolyB sz (fun x => BaseCosetsW.PermGLW.time (n x) (A x) (d x) (β x) (ℓ x) (b x)) := by
  unfold BaseCosetsW.PermGLW.time; fun_prop

/-- `BaseCosetsW.PointCosetTail.genTime` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `d`, `β`,
`ℓ`, `b`. -/
@[fun_prop]
theorem BaseCosetsW.PointCosetTail.genTime_polyB {n A d β ℓ b : α → ℕ} (hn : PolyB sz n)
    (hA : PolyB sz A) (hd : PolyB sz d) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b) :
    PolyB sz (fun x => BaseCosetsW.PointCosetTail.genTime (n x) (A x) (d x) (β x) (ℓ x) (b x)) := by
  unfold BaseCosetsW.PointCosetTail.genTime; fun_prop

/-- `BaseCosetsW.PointCosetTail.time` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `d`, `M`,
`β₁`, `β`, `ℓ`, `b`. -/
@[fun_prop]
theorem BaseCosetsW.PointCosetTail.time_polyB {n n' A d M β₁ β ℓ b : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hM : PolyB sz M) (hβ₁ : PolyB sz β₁)
    (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b) :
    PolyB sz (fun x => BaseCosetsW.PointCosetTail.time (n x) (n' x) (A x) (d x) (M x) (β₁ x) (β x)
      (ℓ x) (b x)) := by
  unfold BaseCosetsW.PointCosetTail.time; fun_prop

/-- `BaseCosetsW.spanHt` is polynomial (`PolyB`) for `PolyB` `A`, `n`, `H`. -/
@[fun_prop]
theorem BaseCosetsW.spanHt_polyB {A n H : α → ℕ} (hA : PolyB sz A) (hn : PolyB sz n)
    (hH : PolyB sz H) :
    PolyB sz (fun x => BaseCosetsW.spanHt (A x) (n x) (H x)) := by
  unfold BaseCosetsW.spanHt; fun_prop

/-- `BaseCosetsW.coeffBits` is polynomial (`PolyB`) for `PolyB` `A`, `n`, `H`. -/
@[fun_prop]
theorem BaseCosetsW.coeffBits_polyB {A n H : α → ℕ} (hA : PolyB sz A) (hn : PolyB sz n)
    (hH : PolyB sz H) :
    PolyB sz (fun x => BaseCosetsW.coeffBits (A x) (n x) (H x)) := by
  unfold BaseCosetsW.coeffBits; fun_prop

/-- `BaseCosetsW.imgBits` is polynomial (`PolyB`) for `PolyB` `A`, `n`, `H`. -/
@[fun_prop]
theorem BaseCosetsW.imgBits_polyB {A n H : α → ℕ} (hA : PolyB sz A) (hn : PolyB sz n)
    (hH : PolyB sz H) :
    PolyB sz (fun x => BaseCosetsW.imgBits (A x) (n x) (H x)) := by
  unfold BaseCosetsW.imgBits; fun_prop

/-- `BaseCosetsW.relBits` is polynomial (`PolyB`) for `PolyB` `A`, `n`, `H`. -/
@[fun_prop]
theorem BaseCosetsW.relBits_polyB {A n H : α → ℕ} (hA : PolyB sz A) (hn : PolyB sz n)
    (hH : PolyB sz H) :
    PolyB sz (fun x => BaseCosetsW.relBits (A x) (n x) (H x)) := by
  unfold BaseCosetsW.relBits; fun_prop

/-- `BaseCosetsW.PointCosetW.tailTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `d`, `M`,
`H`. -/
@[fun_prop]
theorem BaseCosetsW.PointCosetW.tailTime_polyB {n n' A d M H : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hM : PolyB sz M) (hH : PolyB sz H) :
    PolyB sz (fun x => BaseCosetsW.PointCosetW.tailTime (n x) (n' x) (A x) (d x) (M x) (H x)) := by
  unfold BaseCosetsW.PointCosetW.tailTime; fun_prop

/-- `BaseCosetsW.CoeffsW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`, `d`. -/
@[fun_prop]
theorem BaseCosetsW.CoeffsW.alloc_polyB {n A β d : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) (hd : PolyB sz d) :
    PolyB sz (fun x => BaseCosetsW.CoeffsW.alloc (n x) (A x) (β x) (d x)) := by
  unfold BaseCosetsW.CoeffsW.alloc; fun_prop

/-- `BaseCosetsW.PointImagesW.imgAlloc` is polynomial (`PolyB`) for `PolyB` `n'`, `A`, `β`, `ℓ`. -/
@[fun_prop]
theorem BaseCosetsW.PointImagesW.imgAlloc_polyB {n' A β ℓ : α → ℕ} (hn' : PolyB sz n')
    (hA : PolyB sz A) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => BaseCosetsW.PointImagesW.imgAlloc (n' x) (A x) (β x) (ℓ x)) := by
  unfold BaseCosetsW.PointImagesW.imgAlloc; fun_prop

/-- `BaseCosetsW.PointImagesW.alloc` is polynomial (`PolyB`) for `PolyB` `n'`, `A`, `d`, `β`, `ℓ`.
-/
@[fun_prop]
theorem BaseCosetsW.PointImagesW.alloc_polyB {n' A d β ℓ : α → ℕ} (hn' : PolyB sz n')
    (hA : PolyB sz A) (hd : PolyB sz d) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => BaseCosetsW.PointImagesW.alloc (n' x) (A x) (d x) (β x) (ℓ x)) := by
  unfold BaseCosetsW.PointImagesW.alloc; fun_prop

/-- `BaseCosetsW.PermGLW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `d`, `β`, `ℓ`, `b`. -/
@[fun_prop]
theorem BaseCosetsW.PermGLW.alloc_polyB {n A d β ℓ b : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hd : PolyB sz d) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b) :
    PolyB sz (fun x => BaseCosetsW.PermGLW.alloc (n x) (A x) (d x) (β x) (ℓ x) (b x)) := by
  unfold BaseCosetsW.PermGLW.alloc; fun_prop

/-- `BaseCosetsW.PointCosetTail.genAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `d`, `β`,
`ℓ`, `b`. -/
@[fun_prop]
theorem BaseCosetsW.PointCosetTail.genAlloc_polyB {n A d β ℓ b : α → ℕ} (hn : PolyB sz n)
    (hA : PolyB sz A) (hd : PolyB sz d) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b) :
    PolyB sz (fun x => BaseCosetsW.PointCosetTail.genAlloc (n x) (A x) (d x) (β x) (ℓ x)
      (b x)) := by
  unfold BaseCosetsW.PointCosetTail.genAlloc; fun_prop

/-- `BaseCosetsW.PointCosetTail.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `d`, `M`,
`β₁`, `β`, `ℓ`, `b`. -/
@[fun_prop]
theorem BaseCosetsW.PointCosetTail.alloc_polyB {n n' A d M β₁ β ℓ b : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hM : PolyB sz M) (hβ₁ : PolyB sz β₁)
    (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b) :
    PolyB sz (fun x => BaseCosetsW.PointCosetTail.alloc (n x) (n' x) (A x) (d x) (M x) (β₁ x) (β x)
      (ℓ x) (b x)) := by
  unfold BaseCosetsW.PointCosetTail.alloc; fun_prop

/-- `BaseCosetsW.PointCosetW.tailAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `d`,
`M`, `H`. -/
@[fun_prop]
theorem BaseCosetsW.PointCosetW.tailAlloc_polyB {n n' A d M H : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hM : PolyB sz M) (hH : PolyB sz H) :
    PolyB sz (fun x => BaseCosetsW.PointCosetW.tailAlloc (n x) (n' x) (A x) (d x) (M x) (H x)) := by
  unfold BaseCosetsW.PointCosetW.tailAlloc; fun_prop

/-! ### `WordRAM/Groups/CosetOps.lean` -/

/-- `VecCatW.time` is polynomial (`PolyB`) for `PolyB` `d₁`, `d₂`. -/
@[fun_prop]
theorem VecCatW.time_polyB {d₁ d₂ : α → ℕ} (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂) :
    PolyB sz (fun x => VecCatW.time (d₁ x) (d₂ x)) := by
  unfold VecCatW.time; fun_prop

/-- `BlockW.time` is polynomial (`PolyB`) for `PolyB` `D`. -/
@[fun_prop]
theorem BlockW.time_polyB {D : α → ℕ} (hD : PolyB sz D) :
    PolyB sz (fun x => BlockW.time (D x)) := by
  unfold BlockW.time; fun_prop

/-- `BlocksW.time` is polynomial (`PolyB`) for `PolyB` `m`, `D`. -/
@[fun_prop]
theorem BlocksW.time_polyB {m D : α → ℕ} (hm : PolyB sz m) (hD : PolyB sz D) :
    PolyB sz (fun x => BlocksW.time (m x) (D x)) := by
  unfold BlocksW.time; fun_prop

/-- `ProdW.gensTime` is polynomial (`PolyB`) for `PolyB` `D`, `m₁`, `m₂`. -/
@[fun_prop]
theorem ProdW.gensTime_polyB {D m₁ m₂ : α → ℕ} (hD : PolyB sz D) (hm₁ : PolyB sz m₁)
    (hm₂ : PolyB sz m₂) :
    PolyB sz (fun x => ProdW.gensTime (D x) (m₁ x) (m₂ x)) := by
  unfold ProdW.gensTime; fun_prop

/-- `ProdW.time` is polynomial (`PolyB`) for `PolyB` `d₁`, `d₂`, `m₁`, `m₂`. -/
@[fun_prop]
theorem ProdW.time_polyB {d₁ d₂ m₁ m₂ : α → ℕ} (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂)
    (hm₁ : PolyB sz m₁) (hm₂ : PolyB sz m₂) :
    PolyB sz (fun x => ProdW.time (d₁ x) (d₂ x) (m₁ x) (m₂ x)) := by
  unfold ProdW.time; fun_prop

/-- `VecCatW.alloc` is polynomial (`PolyB`) for `PolyB` `d₁`, `d₂`. -/
@[fun_prop]
theorem VecCatW.alloc_polyB {d₁ d₂ : α → ℕ} (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂) :
    PolyB sz (fun x => VecCatW.alloc (d₁ x) (d₂ x)) := by
  unfold VecCatW.alloc; fun_prop

/-- `BlockW.alloc` is polynomial (`PolyB`) for `PolyB` `D`. -/
@[fun_prop]
theorem BlockW.alloc_polyB {D : α → ℕ} (hD : PolyB sz D) :
    PolyB sz (fun x => BlockW.alloc (D x)) := by
  unfold BlockW.alloc; fun_prop

/-- `ProdW.alloc` is polynomial (`PolyB`) for `PolyB` `d₁`, `d₂`, `m`. -/
@[fun_prop]
theorem ProdW.alloc_polyB {d₁ d₂ m : α → ℕ} (hd₁ : PolyB sz d₁) (hd₂ : PolyB sz d₂)
    (hm : PolyB sz m) :
    PolyB sz (fun x => ProdW.alloc (d₁ x) (d₂ x) (m x)) := by
  unfold ProdW.alloc; fun_prop

/-- `HeaderW.time` is polynomial (`PolyB`) for `PolyB` `n`. -/
@[fun_prop]
theorem HeaderW.time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun x => HeaderW.time (n x)) := by
  unfold HeaderW.time; fun_prop

/-- `ColsOfIntW.time` is polynomial (`PolyB`) for `PolyB` `d`. -/
@[fun_prop]
theorem ColsOfIntW.time_polyB {d : α → ℕ} (hd : PolyB sz d) :
    PolyB sz (fun x => ColsOfIntW.time (d x)) := by
  unfold ColsOfIntW.time; fun_prop

/-- `ColCombW.time` is polynomial (`PolyB`) for `PolyB` `e`, `m`, `n`, `β`. -/
@[fun_prop]
theorem ColCombW.time_polyB {e m n β : α → ℕ} (he : PolyB sz e) (hm : PolyB sz m) (hn : PolyB sz n)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => ColCombW.time (e x) (m x) (n x) (β x)) := by
  unfold ColCombW.time; fun_prop

/-- `ConjW.bits1` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`. -/
@[fun_prop]
theorem ConjW.bits1_polyB {d β₀ : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀) :
    PolyB sz (fun x => ConjW.bits1 (d x) (β₀ x)) := by
  unfold ConjW.bits1; fun_prop

/-- `ConjW.bits3` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`. -/
@[fun_prop]
theorem ConjW.bits3_polyB {d β₀ : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀) :
    PolyB sz (fun x => ConjW.bits3 (d x) (β₀ x)) := by
  unfold ConjW.bits3; fun_prop

/-- `ConjW.bits2` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`. -/
@[fun_prop]
theorem ConjW.bits2_polyB {d β₀ : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀) :
    PolyB sz (fun x => ConjW.bits2 (d x) (β₀ x)) := by
  unfold ConjW.bits2; fun_prop

/-- `ConjW.bits4` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`. -/
@[fun_prop]
theorem ConjW.bits4_polyB {d β₀ : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀) :
    PolyB sz (fun x => ConjW.bits4 (d x) (β₀ x)) := by
  unfold ConjW.bits4; fun_prop

/-- `ConjW.bitsT` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`. -/
@[fun_prop]
theorem ConjW.bitsT_polyB {d β₀ : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀) :
    PolyB sz (fun x => ConjW.bitsT (d x) (β₀ x)) := by
  unfold ConjW.bitsT; fun_prop

/-- `ConjW.time` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`. -/
@[fun_prop]
theorem ConjW.time_polyB {d β₀ : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀) :
    PolyB sz (fun x => ConjW.time (d x) (β₀ x)) := by
  unfold ConjW.time; fun_prop

/-- `RebaseW.bodyTime` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`, `m`. -/
@[fun_prop]
theorem RebaseW.bodyTime_polyB {d β₀ m : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀)
    (hm : PolyB sz m) :
    PolyB sz (fun x => RebaseW.bodyTime (d x) (β₀ x) (m x)) := by
  unfold RebaseW.bodyTime; fun_prop

/-- `RebaseW.beta0` is polynomial (`PolyB`) for `PolyB` `n`, `d`, `b`, `βg`. -/
@[fun_prop]
theorem RebaseW.beta0_polyB {n d b βg : α → ℕ} (hn : PolyB sz n) (hd : PolyB sz d) (hb : PolyB sz b)
    (hβg : PolyB sz βg) :
    PolyB sz (fun x => RebaseW.beta0 (n x) (d x) (b x) (βg x)) := by
  unfold RebaseW.beta0; fun_prop

/-- `RebaseW.betaR` is polynomial (`PolyB`) for `PolyB` `n`, `d`, `b`, `βr`. -/
@[fun_prop]
theorem RebaseW.betaR_polyB {n d b βr : α → ℕ} (hn : PolyB sz n) (hd : PolyB sz d) (hb : PolyB sz b)
    (hβr : PolyB sz βr) :
    PolyB sz (fun x => RebaseW.betaR (n x) (d x) (b x) (βr x)) := by
  unfold RebaseW.betaR; fun_prop

/-- `RebaseW.time` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[fun_prop]
theorem RebaseW.time_polyB {n n' d b βg βr m : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hd : PolyB sz d) (hb : PolyB sz b) (hβg : PolyB sz βg) (hβr : PolyB sz βr) (hm : PolyB sz m) :
    PolyB sz (fun x => RebaseW.time (n x) (n' x) (d x) (b x) (βg x) (βr x) (m x)) := by
  unfold RebaseW.time; fun_prop

/-- `RebaseListW.time` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[fun_prop]
theorem RebaseListW.time_polyB {n n' d b βg βr m : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hd : PolyB sz d) (hb : PolyB sz b) (hβg : PolyB sz βg) (hβr : PolyB sz βr) (hm : PolyB sz m) :
    PolyB sz (fun x => RebaseListW.time (n x) (n' x) (d x) (b x) (βg x) (βr x) (m x)) := by
  unfold RebaseListW.time; fun_prop

/-- `ColsOfIntW.alloc` is polynomial (`PolyB`) for `PolyB` `d`. -/
@[fun_prop]
theorem ColsOfIntW.alloc_polyB {d : α → ℕ} (hd : PolyB sz d) :
    PolyB sz (fun x => ColsOfIntW.alloc (d x)) := by
  unfold ColsOfIntW.alloc; fun_prop

/-- `ColCombW.alloc` is polynomial (`PolyB`) for `PolyB` `e`, `m`, `n`, `β`. -/
@[fun_prop]
theorem ColCombW.alloc_polyB {e m n β : α → ℕ} (he : PolyB sz e) (hm : PolyB sz m) (hn : PolyB sz n)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => ColCombW.alloc (e x) (m x) (n x) (β x)) := by
  unfold ColCombW.alloc; fun_prop

/-- `ConjW.alloc` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`. -/
@[fun_prop]
theorem ConjW.alloc_polyB {d β₀ : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀) :
    PolyB sz (fun x => ConjW.alloc (d x) (β₀ x)) := by
  unfold ConjW.alloc; fun_prop

/-- `RebaseW.stepAlloc` is polynomial (`PolyB`) for `PolyB` `d`, `β₀`, `m`. -/
@[fun_prop]
theorem RebaseW.stepAlloc_polyB {d β₀ m : α → ℕ} (hd : PolyB sz d) (hβ₀ : PolyB sz β₀)
    (hm : PolyB sz m) :
    PolyB sz (fun x => RebaseW.stepAlloc (d x) (β₀ x) (m x)) := by
  unfold RebaseW.stepAlloc; fun_prop

/-- `RebaseW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[fun_prop]
theorem RebaseW.alloc_polyB {n n' d b βg βr m : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hd : PolyB sz d) (hb : PolyB sz b) (hβg : PolyB sz βg) (hβr : PolyB sz βr) (hm : PolyB sz m) :
    PolyB sz (fun x => RebaseW.alloc (n x) (n' x) (d x) (b x) (βg x) (βr x) (m x)) := by
  unfold RebaseW.alloc; fun_prop

/-- `RebaseListW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[fun_prop]
theorem RebaseListW.alloc_polyB {n n' d b βg βr m : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hd : PolyB sz d) (hb : PolyB sz b) (hβg : PolyB sz βg) (hβr : PolyB sz βr) (hm : PolyB sz m) :
    PolyB sz (fun x => RebaseListW.alloc (n x) (n' x) (d x) (b x) (βg x) (βr x) (m x)) := by
  unfold RebaseListW.alloc; fun_prop

end SingleExponentialLIP.WordRAM
