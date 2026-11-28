import SingleExponentialLIP.Cost.PolyB.Step5Groups
import SingleExponentialLIP.WordRAM.Shell.ShellData
import SingleExponentialLIP.WordRAM.Machine.Step5Co
import SingleExponentialLIP.WordRAM.Machine.Step5Triples

/-!
# Growth classes of the word-RAM cost functions: the frame and the level comparisons of Step 5

Compositional growth lemmas (`Cost/PolyB.lean`), tagged `@[fun_prop]`, for the cost functions of the
frame of Step 5 of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors* (§3.3, "Spanning stars"): the eligible pivots, levels and level values
(`WordRAM/Shell/ShellData.lean`: `ShellW.EligibleW`, `ShellW.MemQW`, `ShellW.LevelValuesW`,
`ShellW.LevelW`), the sides, ranks and greedy pivots of Eq. (15) (`WordRAM/Machine/Step5Co.lean`:
`Step5CoW.SideW`, `Step5CoW.RankW`, `Step5CoW.GreedyW` and the list routines), and the level
comparisons (`WordRAM/Machine/Step5Triples.lean`: `Step5TriplesW`, with the bit and digit bounds
`cL`, `cbF`, `cdF` of the centered levels). Continues `Cost/PolyB/Step5Groups.lean`.

## Main results

* `F_polyB` for each such cost function `F`, for `PolyB` arguments.
* `Step5CoW.SideW.cL_polyB`, `Step5CoW.GreedyW.lenB_polyB` and `Step5TriplesW.cL_polyB` are
  reducible (not `fun_prop` lemmas).

The statements are generated and proved as described in `Cost/PolyB/Step5Groups.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `WordRAM/Shell/ShellData.lean` -/

/-- `ShellW.EligibleW.bodyTime` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellW.EligibleW.bodyTime_polyB {n k ℓ L : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.EligibleW.bodyTime (n x) (k x) (ℓ x) (L x)) := by
  unfold ShellW.EligibleW.bodyTime; fun_prop

/-- `ShellW.EligibleW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellW.EligibleW.time_polyB {n k ℓ L : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.EligibleW.time (n x) (k x) (ℓ x) (L x)) := by
  unfold ShellW.EligibleW.time; fun_prop

/-- `ShellW.EligibleW.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellW.EligibleW.alloc_polyB {k ℓ L : α → ℕ} (hk : PolyB sz k) (hℓ : PolyB sz ℓ)
    (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.EligibleW.alloc (k x) (ℓ x) (L x)) := by
  unfold ShellW.EligibleW.alloc; fun_prop

/-- `ShellW.MemQW.time` is polynomial (`PolyB`) for `PolyB` `k`, `L`. -/
@[fun_prop]
theorem ShellW.MemQW.time_polyB {k L : α → ℕ} (hk : PolyB sz k) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.MemQW.time (k x) (L x)) := by
  unfold ShellW.MemQW.time; fun_prop

/-- `ShellW.LevelValuesW.bodyTime` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellW.LevelValuesW.bodyTime_polyB {n k ℓ L : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.LevelValuesW.bodyTime (n x) (k x) (ℓ x) (L x)) := by
  unfold ShellW.LevelValuesW.bodyTime; fun_prop

/-- `ShellW.LevelValuesW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellW.LevelValuesW.time_polyB {n k ℓ L : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.LevelValuesW.time (n x) (k x) (ℓ x) (L x)) := by
  unfold ShellW.LevelValuesW.time; fun_prop

/-- `ShellW.LevelW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellW.LevelW.time_polyB {n k ℓ L : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.LevelW.time (n x) (k x) (ℓ x) (L x)) := by
  unfold ShellW.LevelW.time; fun_prop

/-- `ShellW.MemQW.alloc` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem ShellW.MemQW.alloc_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.MemQW.alloc (L x)) := by
  unfold ShellW.MemQW.alloc; fun_prop

/-- `ShellW.LevelValuesW.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem ShellW.LevelValuesW.alloc_polyB {k ℓ L : α → ℕ} (hk : PolyB sz k) (hℓ : PolyB sz ℓ)
    (hL : PolyB sz L) :
    PolyB sz (fun x => ShellW.LevelValuesW.alloc (k x) (ℓ x) (L x)) := by
  unfold ShellW.LevelValuesW.alloc; fun_prop

/-! ### `WordRAM/Machine/Step5Co.lean` -/

/-- `Step5CoW.SideW.cL` is polynomial (`PolyB`) for `PolyB` `n`, `β`. Not a `fun_prop` lemma:
`Step5CoW.SideW.cL` is reducible, and `fun_prop` unfolds it. -/
theorem Step5CoW.SideW.cL_polyB {n β : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5CoW.SideW.cL (n x) (β x)) := by
  unfold Step5CoW.SideW.cL; fun_prop

/-- `Step5CoW.IdxOfW.time` is polynomial (`PolyB`) for `PolyB` `nz`, `nx`. -/
@[fun_prop]
theorem Step5CoW.IdxOfW.time_polyB {nz nx : α → ℕ} (hnz : PolyB sz nz) (hnx : PolyB sz nx) :
    PolyB sz (fun x => Step5CoW.IdxOfW.time (nz x) (nx x)) := by
  unfold Step5CoW.IdxOfW.time; fun_prop

/-- `Step5CoW.SideW.time` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`. -/
@[fun_prop]
theorem Step5CoW.SideW.time_polyB {n A β : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5CoW.SideW.time (n x) (A x) (β x)) := by
  unfold Step5CoW.SideW.time; fun_prop

/-- `Step5CoW.SideW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`. -/
@[fun_prop]
theorem Step5CoW.SideW.alloc_polyB {n A β : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5CoW.SideW.alloc (n x) (A x) (β x)) := by
  unfold Step5CoW.SideW.alloc; fun_prop

/-- `Step5CoW.RankW.time` is polynomial (`PolyB`) for `PolyB` `n`, `N`, `β`. -/
@[fun_prop]
theorem Step5CoW.RankW.time_polyB {n N β : α → ℕ} (hn : PolyB sz n) (hN : PolyB sz N)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5CoW.RankW.time (n x) (N x) (β x)) := by
  unfold Step5CoW.RankW.time; fun_prop

/-- `Step5CoW.GreedyW.lenB` is polynomial (`PolyB`) for `PolyB` `A`. Not a `fun_prop` lemma:
`Step5CoW.GreedyW.lenB` is reducible, and `fun_prop` unfolds it. -/
theorem Step5CoW.GreedyW.lenB_polyB {A : α → ℕ} (hA : PolyB sz A) :
    PolyB sz (fun x => Step5CoW.GreedyW.lenB (A x)) := by
  unfold Step5CoW.GreedyW.lenB; fun_prop

/-- `Step5CoW.GreedyW.candTime` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`, `L`. -/
@[fun_prop]
theorem Step5CoW.GreedyW.candTime_polyB {n A β L : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5CoW.GreedyW.candTime (n x) (A x) (β x) (L x)) := by
  unfold Step5CoW.GreedyW.candTime; fun_prop

/-- `Step5CoW.VSnocW.time` is polynomial (`PolyB`) for `PolyB` `na`. -/
@[fun_prop]
theorem Step5CoW.VSnocW.time_polyB {na : α → ℕ} (hna : PolyB sz na) :
    PolyB sz (fun x => Step5CoW.VSnocW.time (na x)) := by
  unfold Step5CoW.VSnocW.time; fun_prop

/-- `Step5CoW.ISnocW.time` is polynomial (`PolyB`) for `PolyB` `na`. -/
@[fun_prop]
theorem Step5CoW.ISnocW.time_polyB {na : α → ℕ} (hna : PolyB sz na) :
    PolyB sz (fun x => Step5CoW.ISnocW.time (na x)) := by
  unfold Step5CoW.ISnocW.time; fun_prop

/-- `Step5CoW.GreedyW.appendTime` is polynomial (`PolyB`) for `PolyB` `k`. -/
@[fun_prop]
theorem Step5CoW.GreedyW.appendTime_polyB {k : α → ℕ} (hk : PolyB sz k) :
    PolyB sz (fun x => Step5CoW.GreedyW.appendTime (k x)) := by
  unfold Step5CoW.GreedyW.appendTime; fun_prop

/-- `Step5CoW.GreedyW.roundTime` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`, `L`. -/
@[fun_prop]
theorem Step5CoW.GreedyW.roundTime_polyB {n A β L : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5CoW.GreedyW.roundTime (n x) (A x) (β x) (L x)) := by
  unfold Step5CoW.GreedyW.roundTime; fun_prop

/-- `Step5CoW.GreedyW.time` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`, `L`. -/
@[fun_prop]
theorem Step5CoW.GreedyW.time_polyB {n A β L : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5CoW.GreedyW.time (n x) (A x) (β x) (L x)) := by
  unfold Step5CoW.GreedyW.time; fun_prop

/-- `Step5CoW.RankW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `N`, `β`. -/
@[fun_prop]
theorem Step5CoW.RankW.alloc_polyB {n N β : α → ℕ} (hn : PolyB sz n) (hN : PolyB sz N)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5CoW.RankW.alloc (n x) (N x) (β x)) := by
  unfold Step5CoW.RankW.alloc; fun_prop

/-- `Step5CoW.GreedyW.candAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`, `L`. -/
@[fun_prop]
theorem Step5CoW.GreedyW.candAlloc_polyB {n A β L : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5CoW.GreedyW.candAlloc (n x) (A x) (β x) (L x)) := by
  unfold Step5CoW.GreedyW.candAlloc; fun_prop

/-- `Step5CoW.VSnocW.alloc` is polynomial (`PolyB`) for `PolyB` `na`. -/
@[fun_prop]
theorem Step5CoW.VSnocW.alloc_polyB {na : α → ℕ} (hna : PolyB sz na) :
    PolyB sz (fun x => Step5CoW.VSnocW.alloc (na x)) := by
  unfold Step5CoW.VSnocW.alloc; fun_prop

/-- `Step5CoW.ISnocW.alloc` is polynomial (`PolyB`) for `PolyB` `na`. -/
@[fun_prop]
theorem Step5CoW.ISnocW.alloc_polyB {na : α → ℕ} (hna : PolyB sz na) :
    PolyB sz (fun x => Step5CoW.ISnocW.alloc (na x)) := by
  unfold Step5CoW.ISnocW.alloc; fun_prop

/-- `Step5CoW.GreedyW.appendAlloc` is polynomial (`PolyB`) for `PolyB` `k`. -/
@[fun_prop]
theorem Step5CoW.GreedyW.appendAlloc_polyB {k : α → ℕ} (hk : PolyB sz k) :
    PolyB sz (fun x => Step5CoW.GreedyW.appendAlloc (k x)) := by
  unfold Step5CoW.GreedyW.appendAlloc; fun_prop

/-- `Step5CoW.GreedyW.roundAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`, `L`. -/
@[fun_prop]
theorem Step5CoW.GreedyW.roundAlloc_polyB {n A β L : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5CoW.GreedyW.roundAlloc (n x) (A x) (β x) (L x)) := by
  unfold Step5CoW.GreedyW.roundAlloc; fun_prop

/-- `Step5CoW.GreedyW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`, `L`. -/
@[fun_prop]
theorem Step5CoW.GreedyW.alloc_polyB {n A β L : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5CoW.GreedyW.alloc (n x) (A x) (β x) (L x)) := by
  unfold Step5CoW.GreedyW.alloc; fun_prop

/-- `Step5CoW.ConcatW.time` is polynomial (`PolyB`) for `PolyB` `na`, `nb`. -/
@[fun_prop]
theorem Step5CoW.ConcatW.time_polyB {na nb : α → ℕ} (hna : PolyB sz na) (hnb : PolyB sz nb) :
    PolyB sz (fun x => Step5CoW.ConcatW.time (na x) (nb x)) := by
  unfold Step5CoW.ConcatW.time; fun_prop

/-- `Step5CoW.ConcatW.alloc` is polynomial (`PolyB`) for `PolyB` `na`, `nb`. -/
@[fun_prop]
theorem Step5CoW.ConcatW.alloc_polyB {na nb : α → ℕ} (hna : PolyB sz na) (hnb : PolyB sz nb) :
    PolyB sz (fun x => Step5CoW.ConcatW.alloc (na x) (nb x)) := by
  unfold Step5CoW.ConcatW.alloc; fun_prop

/-! ### `WordRAM/Machine/Step5Triples.lean` -/

/-- `Step5TriplesW.cL` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `β`. Not a `fun_prop` lemma:
`Step5TriplesW.cL` is reducible, and `fun_prop` unfolds it. -/
theorem Step5TriplesW.cL_polyB {n n' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.cL (n x) (n' x) (β x)) := by
  unfold Step5TriplesW.cL; fun_prop

/-- `Step5TriplesW.levelsTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`, `L`.
-/
@[fun_prop]
theorem Step5TriplesW.levelsTime_polyB {n n' A A' β L : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5TriplesW.levelsTime (n x) (n' x) (A x) (A' x) (β x) (L x)) := by
  unfold Step5TriplesW.levelsTime; fun_prop

/-- `Step5TriplesW.testTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.testTime_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.testTime (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.testTime; fun_prop

/-- `Step5TriplesW.frontTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.frontTime_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.frontTime (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.frontTime; fun_prop

/-- `Step5TriplesW.cbF` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.cbF_polyB {n A β : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.cbF (n x) (A x) (β x)) := by
  unfold Step5TriplesW.cbF; fun_prop

/-- `Step5TriplesW.cdF` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.cdF_polyB {n A β : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.cdF (n x) (A x) (β x)) := by
  unfold Step5TriplesW.cdF; fun_prop

/-- `Step5TriplesW.rhoTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.rhoTime_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.rhoTime (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.rhoTime; fun_prop

/-- `Step5TriplesW.tripleTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.tripleTime_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.tripleTime (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.tripleTime; fun_prop

/-- `Step5TriplesW.pairTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.pairTime_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.pairTime (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.pairTime; fun_prop

/-- `Step5TriplesW.levelsAlloc` is polynomial (`PolyB`) for `PolyB` `A`, `A'`, `β`, `L`. -/
@[fun_prop]
theorem Step5TriplesW.levelsAlloc_polyB {A A' β L : α → ℕ} (hA : PolyB sz A) (hA' : PolyB sz A')
    (hβ : PolyB sz β) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5TriplesW.levelsAlloc (A x) (A' x) (β x) (L x)) := by
  unfold Step5TriplesW.levelsAlloc; fun_prop

/-- `Step5TriplesW.frontAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.frontAlloc_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.frontAlloc (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.frontAlloc; fun_prop

/-- `Step5TriplesW.rhoAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.rhoAlloc_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.rhoAlloc (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.rhoAlloc; fun_prop

/-- `Step5TriplesW.tripleAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.tripleAlloc_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.tripleAlloc (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.tripleAlloc; fun_prop

/-- `Step5TriplesW.pairAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `A'`, `β`. -/
@[fun_prop]
theorem Step5TriplesW.pairAlloc_polyB {n n' A A' β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hA' : PolyB sz A') (hβ : PolyB sz β) :
    PolyB sz (fun x => Step5TriplesW.pairAlloc (n x) (n' x) (A x) (A' x) (β x)) := by
  unfold Step5TriplesW.pairAlloc; fun_prop

end SingleExponentialLIP.WordRAM
