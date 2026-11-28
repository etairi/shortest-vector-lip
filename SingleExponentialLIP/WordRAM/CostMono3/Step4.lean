import SingleExponentialLIP.WordRAM.CostMono2
import SingleExponentialLIP.WordRAM.Machine.Step4Co
import SingleExponentialLIP.WordRAM.Machine.Step4Co2
import SingleExponentialLIP.WordRAM.Machine.Step4Co3
import SingleExponentialLIP.WordRAM.Machine.Step4Co4
import SingleExponentialLIP.WordRAM.Machine.Step4Co5

/-!
# Monotonicity of the word-RAM cost functions, VI: Step 4

Continuation of `WordRAM/CostMono2.lean` for the word-RAM modules integrated after it (*Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, Algorithm 1.1; see
`WordRAM/CostMono3.lean` for the overview): `@[gcongr]` lemmas `F_mono` for the cost functions of
Step 4 (`Machine/Step4Co`–`Step4Co5`), monotone in all their explicit natural-number arguments that
do not occur in later types: the projections `Step4CoW.ProjFListW`, the key filter `KeyFilterW`, the
sides `SideW` and the backward images `BwdW`. Every lemma is proved by `unfold F; gcongr`, in an
order where the lemmas of the functions that `F` calls come first.

## Functions without a lemma

The transition bounds of Step 4 are stated at the actual data and take the word size `w` as their
only natural-number argument, which enters only through abstract instruction bounds of the codes:
`Step4CoW.finTime` (Lemma 18's assembly, `AssemblyCode.time`) and `advTime` (the table loop, which
ends with `finTime`) of `Machine/Step4Co3`, and `labelTime` (the point filter,
`PointFilterCode.time`, then `advTime`), `postTime`, `resumeTime` of `Machine/Step4Co5`. Nothing is
assumed about these fields (as for `ShellCoW.resumeTime` in `CostMono2`), so `w` is fixed and they
get no lemma. `Machine/Step4Co2` and `Step4Co4` have no cost function with an explicit
natural-number argument: their bounds (`Step4CoW.sideCost`, `rdCost`, `frameCost`, `startTime`,
`reqTime`, …) are functions of the data only, and `Step4CoW.loopμ` is the potential of the table
loop (`advTime` while it runs), not a cost bound.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `WordRAM/Machine/Step4Co.lean` -/

/-- `Step4CoW.BwdW.stepAlloc` is monotone in `n`, `n'`, `d`, `b`, `β`. -/
@[gcongr] theorem Step4CoW.BwdW.stepAlloc_mono {n n₂ n' n'₂ d d₂ b b₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd : d ≤ d₂) (hb : b ≤ b₂) (hβ : β ≤ β₂) :
    Step4CoW.BwdW.stepAlloc n n' d b β ≤ Step4CoW.BwdW.stepAlloc n₂ n'₂ d₂ b₂ β₂ := by
  unfold Step4CoW.BwdW.stepAlloc; gcongr

/-- `Step4CoW.BwdW.alloc` is monotone in `n`, `n'`, `d`, `b`, `β`, `k`. -/
@[gcongr] theorem Step4CoW.BwdW.alloc_mono {n n₂ n' n'₂ d d₂ b b₂ β β₂ k k₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd : d ≤ d₂) (hb : b ≤ b₂) (hβ : β ≤ β₂) (hk : k ≤ k₂) :
    Step4CoW.BwdW.alloc n n' d b β k ≤ Step4CoW.BwdW.alloc n₂ n'₂ d₂ b₂ β₂ k₂ := by
  unfold Step4CoW.BwdW.alloc; gcongr

/-- `Step4CoW.BwdW.stepTime` is monotone in `n`, `n'`, `d`, `b`, `β`. -/
@[gcongr] theorem Step4CoW.BwdW.stepTime_mono {n n₂ n' n'₂ d d₂ b b₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd : d ≤ d₂) (hb : b ≤ b₂) (hβ : β ≤ β₂) :
    Step4CoW.BwdW.stepTime n n' d b β ≤ Step4CoW.BwdW.stepTime n₂ n'₂ d₂ b₂ β₂ := by
  unfold Step4CoW.BwdW.stepTime; gcongr

/-- `Step4CoW.BwdW.time` is monotone in `n`, `n'`, `d`, `b`, `β`, `k`. -/
@[gcongr] theorem Step4CoW.BwdW.time_mono {n n₂ n' n'₂ d d₂ b b₂ β β₂ k k₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd : d ≤ d₂) (hb : b ≤ b₂) (hβ : β ≤ β₂) (hk : k ≤ k₂) :
    Step4CoW.BwdW.time n n' d b β k ≤ Step4CoW.BwdW.time n₂ n'₂ d₂ b₂ β₂ k₂ := by
  unfold Step4CoW.BwdW.time; gcongr

/-- `Step4CoW.KeyFilterW.alloc` is monotone in `k`, `ℓ`. -/
@[gcongr] theorem Step4CoW.KeyFilterW.alloc_mono {k k' ℓ ℓ' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') :
    Step4CoW.KeyFilterW.alloc k ℓ ≤ Step4CoW.KeyFilterW.alloc k' ℓ' := by
  unfold Step4CoW.KeyFilterW.alloc; gcongr

/-- `Step4CoW.KeyFilterW.bodyTime` is monotone in `n`, `ℓ`. -/
@[gcongr] theorem Step4CoW.KeyFilterW.bodyTime_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') :
    Step4CoW.KeyFilterW.bodyTime n ℓ ≤ Step4CoW.KeyFilterW.bodyTime n' ℓ' := by
  unfold Step4CoW.KeyFilterW.bodyTime; gcongr

/-- `Step4CoW.KeyFilterW.time` is monotone in `n`, `k`, `ℓ`. -/
@[gcongr] theorem Step4CoW.KeyFilterW.time_mono {n n' k k' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') :
    Step4CoW.KeyFilterW.time n k ℓ ≤ Step4CoW.KeyFilterW.time n' k' ℓ' := by
  unfold Step4CoW.KeyFilterW.time; gcongr

/-- `Step4CoW.ProjFListW.alloc` is monotone in `n`, `k`, `r`, `β`, `ℓ`. -/
@[gcongr] theorem Step4CoW.ProjFListW.alloc_mono {n n' k k' r r' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hr : r ≤ r') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    Step4CoW.ProjFListW.alloc n k r β ℓ ≤ Step4CoW.ProjFListW.alloc n' k' r' β' ℓ' := by
  unfold Step4CoW.ProjFListW.alloc; gcongr

/-- `Step4CoW.ProjFListW.time` is monotone in `n`, `k`, `r`, `β`, `ℓ`. -/
@[gcongr] theorem Step4CoW.ProjFListW.time_mono {n n' k k' r r' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hr : r ≤ r') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    Step4CoW.ProjFListW.time n k r β ℓ ≤ Step4CoW.ProjFListW.time n' k' r' β' ℓ' := by
  unfold Step4CoW.ProjFListW.time; gcongr

/-- `Step4CoW.SideW.alloc` is monotone in `n`, `k`, `r`, `β`, `ℓ`, `ℓ'`. -/
@[gcongr] theorem Step4CoW.SideW.alloc_mono {n n₂ k k₂ r r₂ β β₂ ℓ ℓ₂ ℓ' ℓ'₂ : ℕ} (hn : n ≤ n₂)
    (hk : k ≤ k₂) (hr : r ≤ r₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) (hℓ' : ℓ' ≤ ℓ'₂) :
    Step4CoW.SideW.alloc n k r β ℓ ℓ' ≤ Step4CoW.SideW.alloc n₂ k₂ r₂ β₂ ℓ₂ ℓ'₂ := by
  unfold Step4CoW.SideW.alloc; gcongr

/-- `Step4CoW.SideW.bodyTime` is monotone in `n`, `k`, `ℓ'`. -/
@[gcongr] theorem Step4CoW.SideW.bodyTime_mono {n n' k k' ℓ' ℓ'' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hℓ' : ℓ' ≤ ℓ'') :
    Step4CoW.SideW.bodyTime n k ℓ' ≤ Step4CoW.SideW.bodyTime n' k' ℓ'' := by
  unfold Step4CoW.SideW.bodyTime; gcongr

/-- `Step4CoW.SideW.time` is monotone in `n`, `k`, `r`, `β`, `ℓ`, `ℓ'`. -/
@[gcongr] theorem Step4CoW.SideW.time_mono {n n₂ k k₂ r r₂ β β₂ ℓ ℓ₂ ℓ' ℓ'₂ : ℕ} (hn : n ≤ n₂)
    (hk : k ≤ k₂) (hr : r ≤ r₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) (hℓ' : ℓ' ≤ ℓ'₂) :
    Step4CoW.SideW.time n k r β ℓ ℓ' ≤ Step4CoW.SideW.time n₂ k₂ r₂ β₂ ℓ₂ ℓ'₂ := by
  unfold Step4CoW.SideW.time; gcongr

end SingleExponentialLIP.WordRAM
