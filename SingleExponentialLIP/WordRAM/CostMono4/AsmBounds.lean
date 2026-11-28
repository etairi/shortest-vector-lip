import SingleExponentialLIP.WordRAM.CostMono4.Bounds
import SingleExponentialLIP.Cost.AsmBounds
import SingleExponentialLIP.Cost.AsmBounds2
import SingleExponentialLIP.Cost.AsmBounds3
import SingleExponentialLIP.Cost.AsmBounds4
import SingleExponentialLIP.Cost.AsmBounds5
import SingleExponentialLIP.Cost.AsmBounds6
import SingleExponentialLIP.Cost.AsmBounds7

/-!
# Monotonicity of the word-RAM cost functions, XIII: the bounds of Lemma 18's assembly

Continuation of `WordRAM/CostMono4/Bounds.lean` (see `WordRAM/CostMono4.lean` for the overview):
`@[gcongr]` lemmas for every natural-number-valued definition with an explicit natural-number
argument of `Cost/AsmBounds`–`AsmBounds7`: the bounds of the transitions of Lemma 18's assembly
(`AsmBounds.pairBd`, `advBd`, `nextBd`, `startBd`, `resumeBd`, `asmStepBound`, and the time bound
`asmTimeBound`) and the heights of its data (`AsmBounds.asmCoordHt`, …, `asmStepHt`, `asmLvlHt`,
`asmSpanHt`, `asmAnsHt`, `asmRootHt`, and the depth `asmDepth`). Each is proved by
`unfold F; gcongr` (`asmSHt`: with the side goal `1 ≤ n' + 1` closed by `omega`), in an order where
the lemmas of the functions that `F` calls come first. `AsmBounds.asmGrpHt_mono'` varies all
arguments (`AsmBounds.asmGrpHt_mono` keeps `n` fixed). `Cost/AsmBounds2`, `AsmBounds5` define no
such function.

## The depth of the recursion

`AsmBounds.asmLvlHt c n h₀ j` (the height bound at depth `j`: `asmStepHt c n` iterated `j` times
from `h₀`) is monotone in `c`, `n`, `h₀` (`AsmBounds.asmLvlHt_mono'`, by induction on `j`, with `j`
fixed), but in `j` only for a positive dimension: `AsmBounds.asmStepHt c 0 h = 4` for every `h`, so
`AsmBounds.asmLvlHt_not_mono_depth : asmLvlHt 0 0 5 1 < asmLvlHt 0 0 5 0`. With the side condition
`0 < n'`, `AsmBounds.asmLvlHt_mono''` (`@[gcongr]`) varies all four arguments (from the existing
`AsmBounds.asmLvlHt_mono`, in `j` for `1 ≤ n`).
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `Cost/AsmBounds.lean` -/

/-- `AsmBounds.pairBd` is monotone in `BP`, `B1`. -/
@[gcongr] theorem AsmBounds.pairBd_mono {BP BP' B1 B1' : ℕ} (hBP : BP ≤ BP') (hB1 : B1 ≤ B1') :
    AsmBounds.pairBd BP B1 ≤ AsmBounds.pairBd BP' B1' := by
  unfold AsmBounds.pairBd; gcongr

/-- `AsmBounds.advBd` is monotone in `A`, `BP`, `B1`, `B2`. -/
@[gcongr] theorem AsmBounds.advBd_mono {A A' BP BP' B1 B1' B2 B2' : ℕ} (hA : A ≤ A')
    (hBP : BP ≤ BP') (hB1 : B1 ≤ B1') (hB2 : B2 ≤ B2') :
    AsmBounds.advBd A BP B1 B2 ≤ AsmBounds.advBd A' BP' B1' B2' := by
  unfold AsmBounds.advBd; gcongr

/-- `AsmBounds.nextBd` is monotone in `A`, `BP`, `BN`, `B1`, `B2`, `BM`. -/
@[gcongr] theorem AsmBounds.nextBd_mono {A A' BP BP' BN BN' B1 B1' B2 B2' BM BM' : ℕ} (hA : A ≤ A')
    (hBP : BP ≤ BP') (hBN : BN ≤ BN') (hB1 : B1 ≤ B1') (hB2 : B2 ≤ B2') (hBM : BM ≤ BM') :
    AsmBounds.nextBd A BP BN B1 B2 BM ≤ AsmBounds.nextBd A' BP' BN' B1' B2' BM' := by
  unfold AsmBounds.nextBd; gcongr

/-- `AsmBounds.startBd` is monotone in `A`, `BP`, `BL`, `BF`, `BN`, `B1`, `B2`, `BM`. -/
@[gcongr] theorem AsmBounds.startBd_mono {A A' BP BP' BL BL' BF BF' BN BN' B1 B1' B2 B2' BM BM' : ℕ}
    (hA : A ≤ A') (hBP : BP ≤ BP') (hBL : BL ≤ BL') (hBF : BF ≤ BF') (hBN : BN ≤ BN')
    (hB1 : B1 ≤ B1') (hB2 : B2 ≤ B2') (hBM : BM ≤ BM') :
    AsmBounds.startBd A BP BL BF BN B1 B2 BM ≤
      AsmBounds.startBd A' BP' BL' BF' BN' B1' B2' BM' := by
  unfold AsmBounds.startBd; gcongr

/-- `AsmBounds.resumeBd` is monotone in `A`, `NR`, `BP`, `BN`, `B1`, `B2`, `BM`. -/
@[gcongr] theorem AsmBounds.resumeBd_mono {A A' NR NR' BP BP' BN BN' B1 B1' B2 B2' BM BM' : ℕ}
    (hA : A ≤ A') (hNR : NR ≤ NR') (hBP : BP ≤ BP') (hBN : BN ≤ BN') (hB1 : B1 ≤ B1')
    (hB2 : B2 ≤ B2') (hBM : BM ≤ BM') :
    AsmBounds.resumeBd A NR BP BN B1 B2 BM ≤ AsmBounds.resumeBd A' NR' BP' BN' B1' B2' BM' := by
  unfold AsmBounds.resumeBd; gcongr

/-- `AsmBounds.asmStepBound` is monotone in `BP`, `BL`, `BF`, `BN`, `B1`, `B2`, `BM`. -/
@[gcongr] theorem AsmBounds.asmStepBound_mono {B : AsmBounds.AsmBd}
    {BP BP' BL BL' BF BF' BN BN' B1 B1' B2 B2' BM BM' : ℕ} (hBP : BP ≤ BP') (hBL : BL ≤ BL')
    (hBF : BF ≤ BF') (hBN : BN ≤ BN') (hB1 : B1 ≤ B1') (hB2 : B2 ≤ B2') (hBM : BM ≤ BM') :
    AsmBounds.asmStepBound B BP BL BF BN B1 B2 BM ≤
      AsmBounds.asmStepBound B BP' BL' BF' BN' B1' B2' BM' := by
  unfold AsmBounds.asmStepBound; gcongr

/-! ### `Cost/AsmBounds3.lean` -/

/-- `AsmBounds.asmCoordHt` is monotone in `d`, `b`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmCoordHt_mono {d d' b b' : ℕ}
    (hd : d ≤ d') (hb : b ≤ b') :
    AsmBounds.asmCoordHt d b ≤ AsmBounds.asmCoordHt d' b' := by
  unfold AsmBounds.asmCoordHt; gcongr

/-- `AsmBounds.asmActHt` is monotone in `d`, `h`, `hg`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmActHt_mono {d d' h h' hg hg' : ℕ}
    (hd : d ≤ d') (hh : h ≤ h') (hhg : hg ≤ hg') :
    AsmBounds.asmActHt d h hg ≤ AsmBounds.asmActHt d' h' hg' := by
  unfold AsmBounds.asmActHt; gcongr

/-- `AsmBounds.asmQHt` is monotone in `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmQHt_mono {n n' h h' : ℕ} (hn : n ≤ n')
    (hh : h ≤ h') :
    AsmBounds.asmQHt n h ≤ AsmBounds.asmQHt n' h' := by
  unfold AsmBounds.asmQHt; gcongr

/-- `AsmBounds.asmSHt` is monotone in `c`, `n`, `h`. The side goal `1 ≤ _ + 1` of a power is closed
by `omega`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmSHt_mono {c c' n n' h h' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hh : h ≤ h') :
    AsmBounds.asmSHt c n h ≤ AsmBounds.asmSHt c' n' h' := by
  unfold AsmBounds.asmSHt
  gcongr
  omega

/-- `AsmBounds.asmW1Ht` is monotone in `c`, `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmW1Ht_mono {c c' n n' h h' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hh : h ≤ h') :
    AsmBounds.asmW1Ht c n h ≤ AsmBounds.asmW1Ht c' n' h' := by
  unfold AsmBounds.asmW1Ht; gcongr

/-- `AsmBounds.asmH1` is monotone in `c`, `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmH1_mono {c c' n n' h h' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hh : h ≤ h') :
    AsmBounds.asmH1 c n h ≤ AsmBounds.asmH1 c' n' h' := by
  unfold AsmBounds.asmH1; gcongr

/-- `AsmBounds.asmBHt` is monotone in `c`, `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmBHt_mono {c c' n n' h h' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hh : h ≤ h') :
    AsmBounds.asmBHt c n h ≤ AsmBounds.asmBHt c' n' h' := by
  unfold AsmBounds.asmBHt; gcongr

/-- `AsmBounds.asmGrpHt` is monotone in `d`, `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmGrpHt_mono' {d d' n n' h h' : ℕ}
    (hd : d ≤ d') (hn : n ≤ n') (hh : h ≤ h') :
    AsmBounds.asmGrpHt d n h ≤ AsmBounds.asmGrpHt d' n' h' := by
  unfold AsmBounds.asmGrpHt; gcongr

/-- `AsmBounds.asmRelHt` is monotone in `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmRelHt_mono {n n' h h' : ℕ} (hn : n ≤ n')
    (hh : h ≤ h') :
    AsmBounds.asmRelHt n h ≤ AsmBounds.asmRelHt n' h' := by
  unfold AsmBounds.asmRelHt; gcongr

/-- `AsmBounds.asmLabHt` is monotone in `c`, `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmLabHt_mono {c c' n n' h h' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hh : h ≤ h') :
    AsmBounds.asmLabHt c n h ≤ AsmBounds.asmLabHt c' n' h' := by
  unfold AsmBounds.asmLabHt; gcongr

/-- `AsmBounds.asmStepHt` is monotone in `c`, `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmStepHt_mono {c c' n n' h h' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hh : h ≤ h') :
    AsmBounds.asmStepHt c n h ≤ AsmBounds.asmStepHt c' n' h' := by
  unfold AsmBounds.asmStepHt; gcongr

/-- `AsmBounds.asmLvlHt` is monotone in `c`, `n`, `h₀`. The depth is fixed (by induction on it):
`asmLvlHt` is monotone in the depth only for a positive dimension (`AsmBounds.asmLvlHt_mono''`,
`AsmBounds.asmLvlHt_not_mono_depth`). -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmLvlHt_mono' {j c c' n n' h₀ h₀' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hh₀ : h₀ ≤ h₀') :
    AsmBounds.asmLvlHt c n h₀ j ≤ AsmBounds.asmLvlHt c' n' h₀' j := by
  induction j with
  | zero => exact hh₀
  | succ j ih => exact AsmBounds.asmStepHt_mono hc hn ih

/-- `AsmBounds.asmLvlHt` is monotone in `c`, `n`, `h₀` and in the depth `j`, for a positive
dimension `n'` (the side condition of `AsmBounds.asmLvlHt_mono`: then `h ≤ asmStepHt c n' h`). -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmLvlHt_mono'' {c c' n n' h₀ h₀' j j' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hh₀ : h₀ ≤ h₀') (hj : j ≤ j') (hn' : 0 < n') :
    AsmBounds.asmLvlHt c n h₀ j ≤ AsmBounds.asmLvlHt c' n' h₀' j' :=
  (AsmBounds.asmLvlHt_mono' hc hn hh₀).trans (AsmBounds.asmLvlHt_mono hn' h₀' hj)

/-- `AsmBounds.asmLvlHt` is not monotone in the depth at `n = 0`: there `asmStepHt c 0 h = 4` for
every `h`, so `asmLvlHt 0 0 5 1 = 4 < 5 = asmLvlHt 0 0 5 0`. -/
theorem _root_.SingleExponentialLIP.AsmBounds.asmLvlHt_not_mono_depth :
    AsmBounds.asmLvlHt 0 0 5 1 < AsmBounds.asmLvlHt 0 0 5 0 := by
  decide

/-! ### `Cost/AsmBounds4.lean` -/

/-- `AsmBounds.asmSpanHt` is monotone in `n`, `A`, `H`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmSpanHt_mono {n n' A A' H H' : ℕ}
    (hn : n ≤ n') (hA : A ≤ A') (hH : H ≤ H') :
    AsmBounds.asmSpanHt n A H ≤ AsmBounds.asmSpanHt n' A' H' := by
  unfold AsmBounds.asmSpanHt; gcongr

/-- `AsmBounds.asmAnsHt` is monotone in `n`, `n'`, `A`, `H`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmAnsHt_mono {n n₂ n' n'₂ A A₂ H H₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) :
    AsmBounds.asmAnsHt n n' A H ≤ AsmBounds.asmAnsHt n₂ n'₂ A₂ H₂ := by
  unfold AsmBounds.asmAnsHt; gcongr

/-- `AsmBounds.asmDepth` is monotone in `n`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmDepth_mono {n n' : ℕ} (hn : n ≤ n') :
    AsmBounds.asmDepth n ≤ AsmBounds.asmDepth n' := by
  unfold AsmBounds.asmDepth; gcongr

/-! ### `Cost/AsmBounds6.lean` -/

/-- `AsmBounds.asmRootHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.AsmBounds.asmRootHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ}
    (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    AsmBounds.asmRootHt c n n' b₀ ≤ AsmBounds.asmRootHt c₂ n₂ n'₂ b₀₂ := by
  unfold AsmBounds.asmRootHt; gcongr

/-! ### `Cost/AsmBounds7.lean` -/

/-- `AsmBounds.asmTimeBound` is monotone in `c`, `n`, `S`. -/
@[gcongr] theorem AsmBounds.asmTimeBound_mono {c c' n n' S S' : ℕ} (hc : c ≤ c') (hn : n ≤ n')
    (hS : S ≤ S') :
    AsmBounds.asmTimeBound c n S ≤ AsmBounds.asmTimeBound c' n' S' := by
  unfold AsmBounds.asmTimeBound; gcongr

end SingleExponentialLIP.WordRAM
