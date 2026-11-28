import SingleExponentialLIP.Cost.ShellStepBounds2
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples9

/-!
# Uniform bounds for the costs of Step 5 on the word RAM (Lemma 20, Theorem 3)

Step 5 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3, "Spanning stars": the greedy pivots of
Eq. (15), the cosets `M_{z,z'}` of Eq. (16), the cosets `C_w` of Eq. (17), Lemmas 5 and 17) runs
on the word RAM as the transition code `Step5TuplesW.step5Code K G G' SM`
(`WordRAM/Machine/Step5Tuples9.lean`). Its instruction bounds are stated at the actual data of
the transitions. This module bounds every component of them by explicit compositions of the
library's cost functions at **uniform** parameters, passing from the actual values to the bounds
by the monotonicity lemmas of `CostMono`, `CostMono2` (`gcongr`):

* the frame and the level comparisons: `frameBound`, `triplesBound`;
* the data of the tuple phase (`CtxW`): `ctxBound`, whose tuple count
  `max (|Z'|.descFactorial |zs|) 1` is bounded by a parameter `T` (Eq. (34) gives `T = 2^{32 n}`,
  `Cost/Step5Bounds2.lean`);
* one tuple (`TupStepW`): the part before the rank test (`tupFrontBound`), the named gluing
  (`GlueFoldW`, Lemma 5: `glue2Bound`, `glueStepBound`, `glueFoldBound` and the cell versions,
  one bound per piece; `glueFold_le` for at most `A` pieces, `glueFoldN_le` for at most
  `N ≤ A + 1`, as in the table of `Cost/Step5Bounds4.lean`) and the target basis of the star
  lattice request (`LatticeCoW.quotPoly`): `tupStepBound`;
* the tuple loop (`LoopW`): `loopTime_le_of_forall` bounds `LoopW.loopTime` by the **full** number
  of remaining tuples times the bound of one tuple plus the merge (the loop exits early at the
  first successful gluing, so `loopTime` is not monotone in the iteration count, but every
  iteration it does run is bounded); `mergeBound` (Lemma 17, `MergeW`);
* the coset `C_w` (`CosetW`: product, point filter, rebase): `cosetBound`;
* the transitions: `enterBound` (entering the tuple phase, with the table routine bounded by a
  parameter `BM`), `starBound` (resuming a state of the tuple phase), **`step5Bound`** (all
  transitions; linear in `PB` and `BM`, `step5Bound_eq_add`), and `step5Code_startTime_le`,
  `step5Code_resumeTime_level_le`, `step5Code_resumeTime_star_le` at the code
  `Step5TuplesW.step5Code K G G' SM`.

The hypotheses of the bounds are uniform facts on the actual data: sizes and heights of the
frame (`FrameFacts`), uniform bounds on the compact cosets met (`CosetBd`, `GlueHts`), the
point filter's cost (`Step5PointFilterTimeLe`, in the style of
`ShellStepBounds.ShellPointFilterTimeLe`, for its two uses: on the external products of the
gluing steps and on `G_w ⊕ L_w`). No closed form is attempted.
-/

namespace SingleExponentialLIP.WordRAM.Step5Bounds

open Cslib.WordRAM Algorithm SingleExponentialLIP.ShellStepBounds
  SingleExponentialLIP.WordRAM.ShellStepBounds

variable {n n' : ℕ}

/-! ### Uniform bounds on compact cosets and bit lengths -/

/-- **Uniform bounds on a compact coset**: rank at most `d`, at most `m` generators, and all
entries (reference basis, representative images, generators) of height at most `h`. -/
structure CosetBd (d m h : ℕ) (C : CosetF n n') : Prop where
  /-- The rank. -/
  d_le : C.d ≤ d
  /-- The number of generators. -/
  gens_le : C.gens.length ≤ m
  /-- The heights. -/
  ht_le : htCoset C ≤ h

/-- A rational of height at most `h` has at most `2 h` bits. -/
theorem step5_ratBits_le {q : ℚ} {h : ℕ} (hq : ht q ≤ h) : ratBits q ≤ 2 * h :=
  (SectionsW.ratBits_le_two_mul_ht q).trans (Nat.mul_le_mul_left 2 hq)

/-- `GlueW.bitsVecs` from a bound on every entry. -/
theorem step5_bitsVecs_le {k m : ℕ} {V : Fin k → Vec m} {β : ℕ}
    (h : ∀ i j, ratBits (V i j) ≤ β) : GlueW.bitsVecs V ≤ β :=
  Finset.sup_le fun i _ => Finset.sup_le fun j _ => h i j

/-- `GlueW.bitsPts` from a bound on every entry. -/
theorem step5_bitsPts_le {m : ℕ} {P : List (Vec m)} {β : ℕ}
    (h : ∀ x ∈ P, ∀ j, ratBits (x j) ≤ β) : GlueW.bitsPts P ≤ β :=
  step5_bitsVecs_le fun i j => h _ (List.get_mem P i) j

/-- `GlueW.listBits` from a bound on every element. -/
theorem step5_listBits_le {l : List ℚ} {β : ℕ} (h : ∀ q ∈ l, ratBits q ≤ β) :
    GlueW.listBits l ≤ β := by
  induction l with
  | nil => simp [GlueW.listBits]
  | cons q l ih =>
    simp only [GlueW.listBits, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h q List.mem_cons_self) (ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

/-- The heights of the entries of a vector `extInl x`/`extInr x`-style append with a zero half
(`Fin.append x 0`, `Fin.append 0 x`) are those of `x` or `ht 0 = 2`. -/
theorem step5_ht_append_zero_le {x : Vec n} {h : ℕ} (hx : ∀ j, ht (x j) ≤ h) (j : Fin (n + n)) :
    ht (Fin.append x 0 j) ≤ max h 2 ∧ ht (Fin.append 0 x j) ≤ max h 2 := by
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left, Pi.zero_apply, ht_zero]
    exact ⟨(hx i).trans (le_max_left _ _), le_max_right _ _⟩
  | right i =>
    rw [Fin.append_right, Fin.append_right, Pi.zero_apply, ht_zero]
    exact ⟨le_max_right _ _, (hx i).trans (le_max_left _ _)⟩

/-! ### The frame and the level comparisons -/

/-- **The bound of the frame** (`Step5CoW.FrameW.time`: both shells' correlation tables,
thresholds, eligible pivots and indices, and the greedy pivots of Eq. (15)) for at most `A`
points per side and data of height at most `H` (bit bound `2 H`). -/
def frameBound (n n' A H : ℕ) : ℕ :=
  Step5CoW.SideW.time n A (2 * H) + Step5CoW.SideW.alloc n A (2 * H) +
    Step5CoW.SideW.time n' A (2 * H) + Step5CoW.SideW.alloc n' A (2 * H) +
    Step5CoW.GreedyW.time n A (2 * H) (Step5CoW.SideW.cL n (2 * H)) +
    Step5CoW.GreedyW.alloc n A (2 * H) (Step5CoW.SideW.cL n (2 * H)) + 100

/-- **`Step5CoW.FrameW.time` at the uniform bounds.** -/
theorem frameTime_le (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    {a : Machine.Step5Args n n'} {A H : ℕ} (hA : a.2.1.length ≤ A) (hA' : a.2.2.1.length ≤ A)
    (hH : Step5CoW.dataHt G G' a ≤ H) : Step5CoW.FrameW.time G G' a ≤ frameBound n n' A H := by
  have hβ : Step5CoW.fβ G G' a ≤ 2 * H := Nat.mul_le_mul_left 2 hH
  have hL : Step5CoW.SideW.cL n (Step5CoW.fβ G G' a) ≤ Step5CoW.SideW.cL n (2 * H) :=
    Step5CoW.SideW.cL_mono le_rfl hβ
  unfold Step5CoW.FrameW.time frameBound
  gcongr

/-- **The bound of the level comparisons** (`Step5TriplesW.time`: `|zs| · |X'|` pairs) for at
most `A` points per side and pivots, and data of height at most `H`. -/
def triplesBound (n n' A H : ℕ) : ℕ :=
  A * (A * (Step5TriplesW.pairTime n n' A A (2 * H) + 2) + 20) +
    A * (A * Step5TriplesW.pairAlloc n n' A A (2 * H)) + 60

/-- **`Step5TriplesW.time` at the uniform bounds.** -/
theorem triplesTime_le (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ)
    {fr : Step5CoFrame n n'} {A H : ℕ} (hz : fr.zs.length ≤ A) (hX : fr.X.length ≤ A)
    (hX' : fr.X'.length ≤ A) (hH : Step5CoW.dataHt G G' (fr.D, fr.X, fr.X', fr.rho2, fr.rho2') ≤ H) :
    Step5TriplesW.time G G' w fr ≤ triplesBound n n' A H := by
  have hβ : Step5TriplesW.frβ G G' fr ≤ 2 * H := Nat.mul_le_mul_left 2 hH
  unfold Step5TriplesW.time triplesBound
  gcongr


/-! ### The facts about a frame -/

/-- **The facts about the frame of a Step 5 call used by the bounds** (proved for the executed
calls at Level F in `Cost/Step5Bounds2.lean`, from `ShellReqFacts` and `Step5PivotFacts`): at most
`A` points per side and pivots, the pivots in `X`, heights at most `H ≥ 2` for `G`, `G'`, the
points, the squared radii and the integral bases of both spans (at most `n` vectors each), and at
most `T` tuple trials `max (|Z'|.descFactorial |zs|) 1` (Eq. (34)). -/
structure FrameFacts (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (A H T : ℕ) (fr : Step5CoFrame n n') : Prop where
  /-- At most `A` source points. -/
  len_X : fr.X.length ≤ A
  /-- At most `A` target points. -/
  len_X' : fr.X'.length ≤ A
  /-- At most `A` pivots. -/
  len_zs : fr.zs.length ≤ A
  /-- The pivots are source points. -/
  zs_sub : ∀ z ∈ fr.zs, z ∈ fr.X
  /-- The height bound is at least `ht 0 = 2`. -/
  two_le : 2 ≤ H
  /-- The entries of `G`. -/
  htG : ∀ i j, ht (G i j) ≤ H
  /-- The entries of `G'`. -/
  htG' : ∀ i j, ht (G' i j) ≤ H
  /-- The source points. -/
  htX : ∀ x ∈ fr.X, ∀ k, ht (x k) ≤ H
  /-- The target points. -/
  htX' : ∀ x ∈ fr.X', ∀ k, ht (x k) ≤ H
  /-- The source squared radius. -/
  htρ : ht fr.rho2 ≤ H
  /-- The target squared radius. -/
  htρ' : ht fr.rho2' ≤ H
  /-- The integral basis of `ℤX` has at most `n` vectors. -/
  span_len : (spanBasis HO fr.X).length ≤ n
  /-- The integral basis of `ℤX'` has at most `n` vectors. -/
  span_len' : (spanBasis HO fr.X').length ≤ n
  /-- The entries of the integral basis of `ℤX`. -/
  htSpan : ∀ v ∈ spanBasis HO fr.X, ∀ k, ht (v k) ≤ H
  /-- The entries of the integral basis of `ℤX'`. -/
  htSpan' : ∀ v ∈ spanBasis HO fr.X', ∀ k, ht (v k) ≤ H
  /-- The tuple trials (Eq. (34)). -/
  tuples : max ((Step5TuplesW.tgtF G' fr).length.descFactorial fr.zs.length) 1 ≤ T

namespace FrameFacts

variable {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {A H T : ℕ} {fr : Step5CoFrame n n'}

/-- The height of the data of the frame. -/
theorem dataHt_le (h : FrameFacts HO G G' A H T fr) :
    Step5CoW.dataHt G G' (fr.D, fr.X, fr.X', fr.rho2, fr.rho2') ≤ H :=
  max_le (max_le (htMat_le_iff.2 h.htG) (htMat_le_iff.2 h.htG'))
    (max_le (max_le (htPts_le_iff.2 h.htX) (htPts_le_iff.2 h.htX')) (max_le h.htρ h.htρ'))

/-- The eligible target pivots are target points. -/
theorem mem_tgtF {x : Vec n'} (hx : x ∈ Step5TuplesW.tgtF G' fr) : x ∈ fr.X' :=
  (mem_eligibleF.1 hx).1

/-- At most `A` eligible target pivots. -/
theorem len_tgtF (h : FrameFacts HO G G' A H T fr) : (Step5TuplesW.tgtF G' fr).length ≤ A :=
  (List.length_filter_le _ _).trans h.len_X'

/-- At most `T` candidate tuples. -/
theorem len_jsF (h : FrameFacts HO G G' A H T fr) : (Step5TuplesW.jsF G' fr).length ≤ T := by
  rw [Step5TuplesW.length_jsF]
  exact (le_max_left _ _).trans h.tuples

/-- The target pivot of an index has entries of height at most `H` (an eligible target pivot, or
the default `0`). -/
theorem ht_tgtAt (h : FrameFacts HO G G' A H T fr) (j : ℕ) (k : Fin n') :
    ht (Step5TuplesW.tgtAt G' fr j k) ≤ H := by
  by_cases hj : j < (Step5TuplesW.tgtF G' fr).length
  · rw [Step5TuplesW.tgtAt, List.getD_eq_getElem _ _ hj]
    exact h.htX' _ (mem_tgtF (List.getElem_mem hj)) k
  · rw [Step5TuplesW.tgtAt, List.getD_eq_default _ _ (by omega), Pi.zero_apply, ht_zero]
    exact h.two_le

/-- The entries of the target pivots of a tuple have height at most `H`. -/
theorem ht_wsOf (h : FrameFacts HO G G' A H T fr) (js : List ℕ) :
    ∀ x ∈ Step5TuplesW.wsOf G' fr js, ∀ k, ht (x k) ≤ H := by
  intro x hx k
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact h.ht_tgtAt j k

/-- The entries of `ws.getD i 0` for a tuple `ws` of target pivots. -/
theorem ht_getD_wsOf (h : FrameFacts HO G G' A H T fr) (js : List ℕ) (i : ℕ) (k : Fin n') :
    ht ((Step5TuplesW.wsOf G' fr js).getD i 0 k) ≤ H := by
  by_cases hi : i < (Step5TuplesW.wsOf G' fr js).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h.ht_wsOf js _ (List.getElem_mem hi) k
  · rw [List.getD_eq_default _ _ (by omega), Pi.zero_apply, ht_zero]
    exact h.two_le

end FrameFacts

/-- A point of a star is the pivot or a point of the shell. -/
theorem step5_mem_starF {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}
    {z x : Vec n} (hx : x ∈ starF G X rho2 s z) : x = z ∨ x ∈ X := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_filter hx)

/-- The entries of a star have height at most `H` if those of the pivot and of the shell do. -/
theorem step5_ht_starF {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}
    {z : Vec n} {H : ℕ} (hz : ∀ k, ht (z k) ≤ H) (hX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H) :
    ∀ x ∈ starF G X rho2 s z, ∀ k, ht (x k) ≤ H := by
  intro x hx k
  rcases step5_mem_starF hx with rfl | hx
  · exact hz k
  · exact hX x hx k

/-- The entries of the concatenated stars have height at most `H` if those of the pivots and of
the shell do. -/
theorem step5_ht_starsOfF {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}
    {zs : List (Vec n)} {H : ℕ} (hz : ∀ z ∈ zs, ∀ k, ht (z k) ≤ H)
    (hX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H) : ∀ x ∈ starsOfF G X rho2 s zs, ∀ k, ht (x k) ≤ H := by
  intro x hx k
  simp only [starsOfF, List.mem_flatMap] at hx
  obtain ⟨z, hz', hx⟩ := hx
  exact step5_ht_starF (hz z hz') hX x hx k

/-! ### The data of the tuple phase (`CtxW`) -/

/-- **The bound of the data of the tuple phase** (`Step5TuplesW.CtxW.time`: canonical indices,
radices, the tuple count, the source stars, the integral bases of `ℤX'` and `ℤX` [KB79], the
source basis of the star lattice requests (Lemma 1), the records) for at most `A` points and
pivots, data of height at most `H`, at most `T` tuple trials and the constant `cH` of [KB79]. -/
def ctxBound (cH n n' A T H : ℕ) : ℕ :=
  100 + (Step5TuplesW.CanonW.time n' A (2 * H) + 5) + (A + ShellW.VecEqW.alloc (2 * H)) +
    (Step5TuplesW.RadixW.time A + 5) + (A + T + A + 1) +
    (Step5TuplesW.StarsW.time n A A (2 * H) (Step5TriplesW.cL n n' (2 * H)) + 10) +
    Step5TuplesW.StarsW.alloc A A (2 * H) (Step5TriplesW.cL n n' (2 * H)) +
    (spanTimeBound cH n' A H + 7) + spanAllocBound cH n' A H +
    (spanTimeBound cH n A H + 7) + spanAllocBound cH n A H +
    (LatticeCoW.quotPoly cH n n (A * (A + 1)) H + 8) +
    (ShellCoW.SingletonsW.time A + 5) + ShellCoW.SingletonsW.alloc A +
    (Step5TuplesW.PivRecsW.time A A + 5) + (12 * (A + A) + 8) +
    (ShellCoW.SingletonsW.time A + 5) + ShellCoW.SingletonsW.alloc A

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- **`Step5TuplesW.CtxW.time` at the uniform bounds**, for a frame meeting `FrameFacts`. -/
theorem ctxTime_le (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) {fr : Step5CoFrame n n'} {A H T : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr) :
    Step5TuplesW.CtxW.time K G G' w fr ≤ ctxBound K.CH.c n n' A T H := by
  have hβ : Step5TriplesW.frβ G G' fr ≤ 2 * H := Nat.mul_le_mul_left 2 hf.dataHt_le
  have hZ := hf.len_tgtF
  have c₁ := Step5TuplesW.CanonW.time_mono (le_refl n') hZ hβ
  have c₂ := ShellW.VecEqW.alloc_mono hβ
  have c₃ := Step5TuplesW.RadixW.time_mono hf.len_zs
  have hL : Step5TriplesW.cL n n' (Step5TriplesW.frβ G G' fr) ≤ Step5TriplesW.cL n n' (2 * H) :=
    Step5TriplesW.cL_mono le_rfl le_rfl hβ
  have c₄ := Step5TuplesW.StarsW.time_mono (le_refl n) hf.len_X hf.len_zs hβ hL
  have c₅ := Step5TuplesW.StarsW.alloc_mono hf.len_X hf.len_zs hβ hL
  have c₆ := spanTime_le_bound K.CH hf.len_X' hf.htX'
  have c₇ := spanAlloc_le_bound K.CH hf.len_X' hf.htX'
  have c₈ := spanTime_le_bound K.CH hf.len_X hf.htX
  have c₉ := spanAlloc_le_bound K.CH hf.len_X hf.htX
  have hst : (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs).length ≤ A * (A + 1) :=
    (Step5CoW.length_starsOfF_le fr.zs).trans
      (Nat.mul_le_mul hf.len_zs (Nat.succ_le_succ hf.len_X))
  have hq : LatticeCoW.quotH G (spanBasis (LatticeCoW.hermiteOf O) fr.X)
      (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) ≤ H :=
    max_le (htMat_le_iff.2 hf.htG) (max_le (htPts_le_iff.2 hf.htSpan)
      (htPts_le_iff.2 (step5_ht_starsOfF (fun z hz => hf.htX z (hf.zs_sub z hz)) hf.htX)))
  have c₁₀ := (LatticeCoW.quotCost_le K.CH G (spanBasis (LatticeCoW.hermiteOf O) fr.X)
    (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs)).trans
    (LatticeCoW.quotPoly_mono (le_refl K.CH.c) (le_refl n) hf.span_len hst hq)
  have c₁₁ := ShellCoW.SingletonsW.time_mono hf.len_X
  have c₁₂ := ShellCoW.SingletonsW.alloc_mono hf.len_X
  have c₁₃ := Step5TuplesW.PivRecsW.time_mono hf.len_X hf.len_zs
  have c₁₄ := ShellCoW.SingletonsW.time_mono hf.len_X'
  have c₁₅ := ShellCoW.SingletonsW.alloc_mono hf.len_X'
  have hT := hf.tuples
  have hX := hf.len_X
  have hz := hf.len_zs
  unfold Step5TuplesW.CtxW.time ctxBound
  omega

/-! ### One tuple: the part before the rank test, and the target basis -/

/-- **The bound of the part of one tuple before the rank test** (`TupStepW.frontTime`: decoding
the tuple, its target stars, the rank test's elimination) at a cursor at most `T`. -/
def tupFrontBound (n n' A T H : ℕ) : ℕ :=
  45 + (Step5TuplesW.DecodeW.time A A + 8) + (A + A * A) + (A * 25 + 15) + (3 * A + 3) +
    (Step5TuplesW.StarsW.time n' A A (2 * H) (Step5TriplesW.cL n n' (2 * H)) + 10) +
    Step5TuplesW.StarsW.alloc A A (2 * H) (Step5TriplesW.cL n n' (2 * H)) +
    (Step5CoW.RankW.time n' (A * (A + 1)) (2 * H) + 6) +
    Step5CoW.RankW.alloc n' (A * (A + 1)) (2 * H) + A + T + 2

/-- **`TupStepW.frontTime` at the uniform bounds.** -/
theorem tupFrontTime_le (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    {HO : HermiteOracle} {fr : Step5CoFrame n n'} {A H T t : ℕ}
    (hf : FrameFacts HO G G' A H T fr) (ht : t ≤ T) :
    Step5TuplesW.TupStepW.frontTime G G' fr t ≤ tupFrontBound n n' A T H := by
  have hβ : Step5TriplesW.frβ G G' fr ≤ 2 * H := Nat.mul_le_mul_left 2 hf.dataHt_le
  have hL : Step5TriplesW.cL n n' (Step5TriplesW.frβ G G' fr) ≤ Step5TriplesW.cL n n' (2 * H) :=
    Step5TriplesW.cL_mono le_rfl le_rfl hβ
  have hZ := hf.len_tgtF
  have hz := hf.len_zs
  have hX' := hf.len_X'
  have hzX : fr.zs.length * (fr.X'.length + 1) ≤ A * (A + 1) :=
    Nat.mul_le_mul hz (Nat.succ_le_succ hX')
  have hzZ : fr.zs.length * (Step5TuplesW.tgtF G' fr).length ≤ A * A := Nat.mul_le_mul hz hZ
  have c₁ := Step5TuplesW.DecodeW.time_mono hz hZ
  have c₂ := Step5TuplesW.StarsW.time_mono (le_refl n') hX' hz hβ hL
  have c₃ := Step5TuplesW.StarsW.alloc_mono hX' hz hβ hL
  have c₄ := Step5CoW.RankW.time_mono (le_refl n') hzX hβ
  have c₅ := Step5CoW.RankW.alloc_mono (le_refl n') hzX hβ
  unfold Step5TuplesW.TupStepW.frontTime tupFrontBound
  omega

/-- **The target basis of the star lattice request of a tuple** (`LatticeCoW.quotCost` in
`TupStepW.time`) at the uniform bounds. -/
theorem tupQuot_le (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {fr : Step5CoFrame n n'} {A H T : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr) (js : List ℕ)
    (hjs : js.length = fr.zs.length) :
    LatticeCoW.quotCost K.CH G' (spanBasis (LatticeCoW.hermiteOf O) fr.X')
        (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')
          (Step5TuplesW.wsOf G' fr js)) ≤
      LatticeCoW.quotPoly K.CH.c n' n (A * (A + 1)) H := by
  have hst : (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')
      (Step5TuplesW.wsOf G' fr js)).length ≤ A * (A + 1) := by
    refine (Step5CoW.length_starsOfF_le _).trans (Nat.mul_le_mul ?_ (Nat.succ_le_succ hf.len_X'))
    rw [List.length_map, hjs]
    exact hf.len_zs
  have hq : LatticeCoW.quotH G' (spanBasis (LatticeCoW.hermiteOf O) fr.X')
      (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')
        (Step5TuplesW.wsOf G' fr js)) ≤ H :=
    max_le (htMat_le_iff.2 hf.htG') (max_le (htPts_le_iff.2 hf.htSpan')
      (htPts_le_iff.2 (step5_ht_starsOfF (hf.ht_wsOf js) hf.htX')))
  exact (LatticeCoW.quotCost_le K.CH G' _ _).trans
    (LatticeCoW.quotPoly_mono (le_refl K.CH.c) (le_refl n') hf.span_len' hst hq)


/-! ### The point filter's cost (hypothesis) -/

/-- **The hypothesis on the cost of the point filter in Step 5** (in the style of
`ShellStepBounds.ShellPointFilterTimeLe`), for its two uses, on the arguments that occur:

* `glue`: in a gluing step of Lemma 5 (`GlueW.Glue2W`), the external product `C₁ ⊕ C₂` (metric
  `extGram`) of two cosets with the uniform bounds `CosetBd d m h` (the accumulated gluing and the
  coset `M_{zᵢ,wᵢ}` of the table), filtered by the cross records of the concatenated stars `P₁`
  (at most `A (A + 1)` points) and the next star `P₂` (at most `A + 1` points), on both sides, with
  entries of height at most `H`;
* `coset`: the coset `C_w` of Eq. (17) (`Step5TuplesW.CosetW`), the product `G_w ⊕ L_w` of a coset
  with the bounds `CosetBd d m h` (the named gluing) and a coset with the bounds `CosetBd dL mL hL`
  (the answer of the star lattice request), filtered by the records `pivotRecordsF` of at most `A`
  points and `A` pivots per side of height at most `H`.

In both cases `P.time w` is at most `PB`. -/
structure Step5PointFilterTimeLe (P : ShellCoW.PointFilterCode PF) (w : ℕ)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (A H d m h dL mL hL PB : ℕ) : Prop where
  /-- The gluing steps. -/
  glue : ∀ (C₁ C₂ : CosetF n n') (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n')),
    CosetBd d m h C₁ → CosetBd d m h C₂ → P₁.length ≤ A * (A + 1) → P₂.length ≤ A + 1 →
    P₁'.length ≤ A * (A + 1) → P₂'.length ≤ A + 1 → (∀ x ∈ P₁, ∀ j, ht (x j) ≤ H) →
    (∀ x ∈ P₂, ∀ j, ht (x j) ≤ H) → (∀ x ∈ P₁', ∀ j, ht (x j) ≤ H) →
    (∀ x ∈ P₂', ∀ j, ht (x j) ≤ H) →
    P.time w (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') ≤ PB
  /-- The cosets `C_w`. -/
  coset : ∀ (C₁ C₂ : CosetF n n') (L zs : List (Vec n)) (L' ws : List (Vec n')),
    CosetBd d m h C₁ → CosetBd dL mL hL C₂ → L.length ≤ A → zs.length ≤ A → L'.length ≤ A →
    ws.length ≤ A → (∀ x ∈ L, ∀ j, ht (x j) ≤ H) → (∀ x ∈ zs, ∀ j, ht (x j) ≤ H) →
    (∀ x ∈ L', ∀ j, ht (x j) ≤ H) → (∀ x ∈ ws, ∀ j, ht (x j) ≤ H) →
    P.time w G G' (C₁.prod C₂) (pivotRecordsF L zs) (pivotRecordsF L' ws) ≤ PB

/-! ### Two-piece gluing (`GlueW.Glue2W`, Lemma 5) -/

/-- The integral basis of `ℤB` has at most `n` vectors (`HermiteOracle.linearIndependent`: the
Hermite rows are independent in `ℤⁿ`). -/
theorem step5_length_spanBasis_le (H : HermiteOracle) (B : List (Vec n)) :
    (spanBasis H B).length ≤ n := by
  rw [spanBasis, List.length_ofFn]
  have := (H.linearIndependent (intRows B)).fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using this

/-- **The height bound of `spanBasis` on at most `a` vectors** of height at most `H` in dimension
`n` (Lemma 1, `ht_spanBasis_le`). -/
def gbHt (n a H : ℕ) : ℕ := a * a + a * ((a * n + 1) * H) + 2

/-- The entries of `spanBasis` of at most `a` vectors of height at most `H` have height at most
`gbHt n a H`. -/
theorem step5_ht_spanBasis_le (O : SquareHNFOracle) {B : List (Vec n)} {a H : ℕ}
    (ha : B.length ≤ a) (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    ∀ v ∈ spanBasis (LatticeCoW.hermiteOf O) B, ∀ j, ht (v j) ≤ gbHt n a H := by
  intro v hv j
  refine (ht_spanBasis_le O.toHNFOracle hB hv j).trans ?_
  unfold gbHt
  gcongr

/-- **The bit bound of the cross values** `⟨x, y⟩` of points of height at most `H`
(`glueValues`). -/
def valBits (n n' H : ℕ) : ℕ := 2 * ((n + n') * (n + n') * (3 * H + 1) + 2)

/-- The cross values have at most `valBits n n' H` bits. -/
theorem step5_listBits_glueValues_le {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')} {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hG' : ∀ i j, ht (G' i j) ≤ H)
    (hP₁ : ∀ x ∈ P₁, ∀ j, ht (x j) ≤ H) (hP₂ : ∀ x ∈ P₂, ∀ j, ht (x j) ≤ H)
    (hP₁' : ∀ x ∈ P₁', ∀ j, ht (x j) ≤ H) (hP₂' : ∀ x ∈ P₂', ∀ j, ht (x j) ≤ H) :
    GlueW.listBits (glueValues G G' P₁ P₂ P₁' P₂') ≤ valBits n n' H := by
  refine step5_listBits_le fun q hq => ?_
  have hn : n * n * (3 * H + 1) + 2 ≤ (n + n') * (n + n') * (3 * H + 1) + 2 := by gcongr <;> omega
  have hn' : n' * n' * (3 * H + 1) + 2 ≤ (n + n') * (n + n') * (3 * H + 1) + 2 := by
    gcongr <;> omega
  rcases List.mem_append.1 hq with hq | hq
  · simp only [crossValues, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨x, hx, y, hy, rfl⟩ := hq
    exact step5_ratBits_le ((ht_form_le hG (hP₁ x hx) (hP₂ y hy)).trans hn)
  · simp only [crossValues, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨x, hx, y, hy, rfl⟩ := hq
    exact step5_ratBits_le ((ht_form_le hG' (hP₁' x hx) (hP₂' y hy)).trans hn')

/-- The bit bound of the inputs of a gluing step. -/
theorem step5_inBits_le {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')} {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hG' : ∀ i j, ht (G' i j) ≤ H)
    (hP₁ : ∀ x ∈ P₁, ∀ j, ht (x j) ≤ H) (hP₂ : ∀ x ∈ P₂, ∀ j, ht (x j) ≤ H)
    (hP₁' : ∀ x ∈ P₁', ∀ j, ht (x j) ≤ H) (hP₂' : ∀ x ∈ P₂', ∀ j, ht (x j) ≤ H) :
    GlueW.Glue2W.inBits G G' P₁ P₂ P₁' P₂' ≤ 2 * H := by
  unfold GlueW.Glue2W.inBits
  exact max_le (step5_bitsVecs_le fun i j => step5_ratBits_le (hG i j))
    (max_le (step5_bitsVecs_le fun i j => step5_ratBits_le (hG' i j))
      (max_le (step5_bitsPts_le fun x hx j => step5_ratBits_le (hP₁ x hx j))
        (max_le (step5_bitsPts_le fun x hx j => step5_ratBits_le (hP₂ x hx j))
          (max_le (step5_bitsPts_le fun x hx j => step5_ratBits_le (hP₁' x hx j))
            (step5_bitsPts_le fun x hx j => step5_ratBits_le (hP₂' x hx j))))))

/-- The reference basis of the external product has at most `2 max(h, 2)` bits per entry. -/
theorem step5_bitsVecs_extProd_src_le {C₁ C₂ : CosetF n n'} {h : ℕ} (hC₁ : htCoset C₁ ≤ h)
    (hC₂ : htCoset C₂ ≤ h) : GlueW.bitsVecs (extProd C₁ C₂).src ≤ 2 * max h 2 := by
  refine step5_bitsVecs_le fun t j => step5_ratBits_le ?_
  induction t using Fin.addCases with
  | left i =>
    rw [extProd_src_castAdd, extInl_apply]
    exact (step5_ht_append_zero_le (fun k => (htCoset_le_iff.1 hC₁).1 i k) j).1
  | right i =>
    rw [extProd_src_natAdd, extInr_apply]
    exact (step5_ht_append_zero_le (fun k => (htCoset_le_iff.1 hC₂).1 i k) j).2

/-- The base bits of the descent: the reference bases of both pieces and the integral basis of
the glued points. -/
theorem step5_baseBits_le (O : SquareHNFOracle) {P₁ P₂ : List (Vec n)} {C₁ C₂ : CosetF n n'}
    {a H h : ℕ} (ha : (P₁ ++ P₂).length ≤ a) (hP : ∀ x ∈ P₁ ++ P₂, ∀ j, ht (x j) ≤ H)
    (hC₁ : htCoset C₁ ≤ h) (hC₂ : htCoset C₂ ≤ h) :
    GlueW.Glue2W.baseBits O P₁ P₂ C₁ C₂ ≤ max (2 * h) (2 * gbHt n a H) := by
  unfold GlueW.Glue2W.baseBits
  refine max_le_max ?_ ?_
  · refine step5_bitsVecs_le fun t j => step5_ratBits_le ?_
    induction t using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (htCoset_le_iff.1 hC₁).1 i j
    | right i => rw [Fin.append_right]; exact (htCoset_le_iff.1 hC₂).1 i j
  · exact step5_bitsPts_le fun v hv j => step5_ratBits_le (step5_ht_spanBasis_le O ha hP v hv j)

/-- **The bound of one two-piece gluing step** (`GlueW.Glue2W.time`: the front with the external
products and the cross records, the point filter `PB`, and the descent of the surviving coset:
the integral basis [KB79], `DescW` and the pruning `MatPruneW`), for pieces of at most `a₁`, `a₂`
points per side of height at most `H`, cosets with the bounds `CosetBd d m h`, and point filter
outputs with at most `mP` generators and entries (and descended generators) of at most `βP`
bits. -/
def glue2Bound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' a₁ a₂ H d m h mP βP PB : ℕ) : ℕ :=
  (GlueW.FrontW.time n n' a₁ a₂ a₁ a₂ d d m m (2 * H) (valBits n n' H) + 30) + (PB + 20) +
    (VecCatW.time a₁ a₂ + spanTimeBound cH n (a₁ + a₂) H +
      GlueW.DescW.time n n' d d n mP (max (2 * h) (2 * gbHt n (a₁ + a₂) H)) βP (2 * max h 2)
        βP +
      MatPruneW.time MC mP n βP + 160)

/-- **The cell bound of one two-piece gluing step** (`GlueW.Glue2W.alloc`). -/
def glue2AllocBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' a₁ a₂ H d m h mP βP PB : ℕ) : ℕ :=
  GlueW.FrontW.alloc n n' a₁ a₂ a₁ a₂ d d m m (2 * H) + PB +
    (VecCatW.alloc a₁ a₂ + spanAllocBound cH n (a₁ + a₂) H +
      GlueW.DescW.alloc n n' d d n mP (max (2 * h) (2 * gbHt n (a₁ + a₂) H)) βP (2 * max h 2)
        βP +
      MatPruneW.alloc MC mP n + 8)

/-- `Glue2W.tailTime` on a surviving coset. -/
theorem step5_tailTime_some (K : GlueW.GlueCodes PF MO O) (P₁ P₂ : List (Vec n))
    (C₁ C₂ : CosetF n n')
    (p : (Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)) :
    GlueW.Glue2W.tailTime K P₁ P₂ C₁ C₂ (some p) = GlueW.Glue2W.someTime K P₁ P₂ C₁ C₂ p + 40 :=
  rfl

/-- `Glue2W.tailAlloc` on a surviving coset. -/
theorem step5_tailAlloc_some (K : GlueW.GlueCodes PF MO O) (P₁ P₂ : List (Vec n))
    (C₁ C₂ : CosetF n n')
    (p : (Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)) :
    GlueW.Glue2W.tailAlloc K P₁ P₂ C₁ C₂ (some p) = GlueW.Glue2W.someAlloc K P₁ P₂ C₁ C₂ p + 6 :=
  rfl

/-- **A two-piece gluing step at the uniform bounds** (instructions and cells). -/
theorem glue2_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}
    {C₁ C₂ : CosetF n n'} {a₁ a₂ H d m h mP βP PB : ℕ}
    (h₁ : P₁.length ≤ a₁) (h₂ : P₂.length ≤ a₂) (h₁' : P₁'.length ≤ a₁) (h₂' : P₂'.length ≤ a₂)
    (hG : ∀ i j, ht (G i j) ≤ H) (hG' : ∀ i j, ht (G' i j) ≤ H)
    (hP₁ : ∀ x ∈ P₁, ∀ j, ht (x j) ≤ H) (hP₂ : ∀ x ∈ P₂, ∀ j, ht (x j) ≤ H)
    (hP₁' : ∀ x ∈ P₁', ∀ j, ht (x j) ≤ H) (hP₂' : ∀ x ∈ P₂', ∀ j, ht (x j) ≤ H)
    (hC₁ : CosetBd d m h C₁) (hC₂ : CosetBd d m h C₂)
    (hPB : K.P.time w (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') ≤ PB)
    (hout : ∀ p, PF.run (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') = some p →
      p.2.length ≤ mP ∧ GlueW.bitsVecs p.1 ≤ βP ∧ GlueW.bitsGLs p.2 ≤ βP ∧
        GlueW.bitsGLs (GlueW.Glue2W.descGens O P₁ P₂ C₁ C₂ p.2) ≤ βP) :
    GlueW.Glue2W.time K w G G' P₁ P₂ P₁' P₂' C₁ C₂ ≤
        glue2Bound K.CH.c K.MC n n' a₁ a₂ H d m h mP βP PB ∧
      GlueW.Glue2W.alloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ ≤
        glue2AllocBound K.CH.c K.MC n n' a₁ a₂ H d m h mP βP PB := by
  have hin := step5_inBits_le hG hG' hP₁ hP₂ hP₁' hP₂'
  have hval := step5_listBits_glueValues_le hG hG' hP₁ hP₂ hP₁' hP₂'
  have f₁ := GlueW.FrontW.time_mono (le_refl n) (le_refl n') h₁ h₂ h₁' h₂' hC₁.d_le hC₂.d_le
    hC₁.gens_le hC₂.gens_le hin hval
  have f₂ := GlueW.FrontW.alloc_mono (le_refl n) (le_refl n') h₁ h₂ h₁' h₂' hC₁.d_le hC₂.d_le
    hC₁.gens_le hC₂.gens_le hin
  have hlen : (P₁ ++ P₂).length ≤ a₁ + a₂ := by rw [List.length_append]; omega
  have hPP : ∀ x ∈ P₁ ++ P₂, ∀ j, ht (x j) ≤ H := fun x hx j =>
    (List.mem_append.1 hx).elim (fun hx => hP₁ x hx j) (fun hx => hP₂ x hx j)
  have s₁ := spanTime_le_bound K.CH hlen hPP
  have s₂ := spanAlloc_le_bound K.CH hlen hPP
  have v₁ := VecCatW.time_mono h₁ h₂
  have v₂ := VecCatW.alloc_mono h₁ h₂
  have hbB := step5_baseBits_le O hlen hPP hC₁.ht_le hC₂.ht_le
  have hext := step5_bitsVecs_extProd_src_le hC₁.ht_le hC₂.ht_le
  have hgB : (GlueW.Glue2W.gBasis O P₁ P₂).length ≤ n :=
    step5_length_spanBasis_le (LatticeCoW.hermiteOf O) (P₁ ++ P₂)
  unfold GlueW.Glue2W.time GlueW.Glue2W.alloc GlueW.Glue2W.frontTime GlueW.Glue2W.frontAlloc
    GlueW.Glue2W.pfTime GlueW.Glue2W.pfAlloc glue2Bound glue2AllocBound
  rcases hrun : PF.run (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') with _ | p
  · simp only [GlueW.Glue2W.tailTime, GlueW.Glue2W.tailAlloc]
    constructor <;> omega
  · obtain ⟨hm, hr, hg, hdg⟩ := hout p hrun
    have hdl : (GlueW.Glue2W.descGens O P₁ P₂ C₁ C₂ p.2).length ≤ mP :=
      (List.length_filterMap_le _ _).trans hm
    have d₁ := GlueW.DescW.time_mono (le_refl n) (le_refl n') hC₁.d_le hC₂.d_le hgB hm hbB hr
      hext hg
    have d₂ := GlueW.DescW.alloc_mono (le_refl n) (le_refl n') hC₁.d_le hC₂.d_le hgB hm hbB hr
      hext hg
    have p₁ := MatPruneW.time_mono (C := K.MC) hdl hgB hdg
    have p₂ := MatPruneW.alloc_mono (C := K.MC) hdl hgB
    rw [step5_tailTime_some, step5_tailAlloc_some, GlueW.Glue2W.someTime,
      GlueW.Glue2W.someAlloc]
    constructor <;> omega


/-! ### Gluing `k` pieces (`GlueW.GlueFoldW`, Lemma 5) -/

/-- **Uniform facts about one gluing of `k` pieces** (`glueF … k P P' C` as `GlueW.GlueFoldW`
runs it, Lemma 5): every prefix gluing (`glueF` on the first `i` pieces) and every piece coset
meets `CosetBd d m h`, and every output `p` of the point filter in a gluing step (on the external
product of the prefix gluing and the next piece coset, filtered by the cross records of the
concatenated points and the next piece) has at most `mP` generators, entries of at most `βP` bits,
and descended generators (`GlueW.Glue2W.descGens`) of at most `βP` bits. These are Level-F facts
about the executed gluings. -/
structure GlueHts (PF : PointFilter) (MO : MembershipOracle) (O : SquareHNFOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ}
    (P : Fin k → List (Vec n)) (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n'))
    (d m h mP βP : ℕ) : Prop where
  /-- The prefix gluings. -/
  prefix_bd : ∀ (i : ℕ) (hi : i ≤ k) (A : CosetF n n'),
    glueF PF MO (LatticeCoW.hermiteOf O) G G' i (GlueW.restrF P i hi) (GlueW.restrF P' i hi)
      (GlueW.restrF C i hi) = some A → CosetBd d m h A
  /-- The piece cosets. -/
  piece_bd : ∀ (i : ℕ) (hi : i < k) (c : CosetF n n'), C ⟨i, hi⟩ = some c → CosetBd d m h c
  /-- The outputs of the point filter in the gluing steps. -/
  out_bd : ∀ (i : ℕ) (hi : i < k) (A c : CosetF n n') p,
    glueF PF MO (LatticeCoW.hermiteOf O) G G' i (GlueW.restrF P i hi.le)
      (GlueW.restrF P' i hi.le) (GlueW.restrF C i hi.le) = some A →
    C ⟨i, hi⟩ = some c →
    PF.run (extGram G) (extGram G') (extProd A c)
      (pairRecords G (glueValues G G' (piecePts (GlueW.restrF P i hi.le)) (P ⟨i, hi⟩)
        (piecePts (GlueW.restrF P' i hi.le)) (P' ⟨i, hi⟩)) (piecePts (GlueW.restrF P i hi.le))
        (P ⟨i, hi⟩))
      (pairRecords G' (glueValues G G' (piecePts (GlueW.restrF P i hi.le)) (P ⟨i, hi⟩)
        (piecePts (GlueW.restrF P' i hi.le)) (P' ⟨i, hi⟩)) (piecePts (GlueW.restrF P' i hi.le))
        (P' ⟨i, hi⟩)) = some p →
    p.2.length ≤ mP ∧ GlueW.bitsVecs p.1 ≤ βP ∧ GlueW.bitsGLs p.2 ≤ βP ∧
      GlueW.bitsGLs (GlueW.Glue2W.descGens O (piecePts (GlueW.restrF P i hi.le)) (P ⟨i, hi⟩) A c
        p.2) ≤ βP

/-- The concatenated points of the first `i` pieces number at most `i B`. -/
theorem step5_length_piecePts_restrF_le {α : Type*} {k : ℕ} {P : Fin k → List α} {B : ℕ}
    (hP : ∀ j, (P j).length ≤ B) : ∀ (i : ℕ) (hi : i ≤ k),
      (piecePts (GlueW.restrF P i hi)).length ≤ i * B
  | 0, _ => by simp [piecePts]
  | i + 1, hi => by
    rw [GlueW.piecePts_restrF_succ P i hi, List.length_append, Nat.succ_mul]
    have h₁ := step5_length_piecePts_restrF_le hP i (by omega)
    have h₂ := hP ⟨i, by omega⟩
    omega

/-- The concatenated points of the first `i` pieces have the height bound of the pieces. -/
theorem step5_ht_piecePts_restrF {k : ℕ} {P : Fin k → List (Vec n)} {H : ℕ}
    (hP : ∀ j, ∀ x ∈ P j, ∀ l, ht (x l) ≤ H) (i : ℕ) (hi : i ≤ k) :
    ∀ x ∈ piecePts (GlueW.restrF P i hi), ∀ l, ht (x l) ≤ H := by
  intro x hx l
  obtain ⟨j, hj⟩ := mem_piecePts.1 hx
  exact hP (Fin.castLE hi j) x hj l

/-- **The bound of one iteration of the gluing fold** (`GlueW.GlueFoldW.stepTime`): the gluing
step on at most `A (A + 1)` accumulated and `A + 1` new points per side, and the
concatenations. -/
def glueStepBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A H d m h mP βP PB : ℕ) : ℕ :=
  glue2Bound cH MC n n' (A * (A + 1)) (A + 1) H d m h mP βP PB + 50 +
    VecCatW.time (A * (A + 1)) (A + 1) + VecCatW.time (A * (A + 1)) (A + 1) + 60

/-- **The cell bound of one iteration of the gluing fold** (`GlueW.GlueFoldW.stepAlloc`). -/
def glueStepAllocBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A H d m h mP βP PB : ℕ) : ℕ :=
  glue2AllocBound cH MC n n' (A * (A + 1)) (A + 1) H d m h mP βP PB +
    VecCatW.alloc (A * (A + 1)) (A + 1) + VecCatW.alloc (A * (A + 1)) (A + 1)

/-- **One iteration of the gluing fold at the uniform bounds**, for at most `A + 1` pieces of at
most `A + 1` points of height at most `H` per side, under `GlueHts` and the point filter
hypothesis. -/
theorem glueStep_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {A H d m h mP βP PB dL mL hL : ℕ} (hk : k ≤ A + 1) (hP : ∀ i, (P i).length ≤ A + 1)
    (hP' : ∀ i, (P' i).length ≤ A + 1) (hPH : ∀ i, ∀ x ∈ P i, ∀ j, ht (x j) ≤ H)
    (hPH' : ∀ i, ∀ x ∈ P' i, ∀ j, ht (x j) ≤ H) (hG : ∀ i j, ht (G i j) ≤ H)
    (hG' : ∀ i j, ht (G' i j) ≤ H) (hgl : GlueHts PF MO O G G' P P' C d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) (i : ℕ) :
    GlueW.GlueFoldW.stepTime K w G G' P P' C i ≤
        glueStepBound K.CH.c K.MC n n' A H d m h mP βP PB ∧
      GlueW.GlueFoldW.stepAlloc K w G G' P P' C i ≤
        glueStepAllocBound K.CH.c K.MC n n' A H d m h mP βP PB := by
  unfold GlueW.GlueFoldW.stepTime GlueW.GlueFoldW.stepAlloc
  by_cases hi : i < k
  · simp only [hi, ↓reduceDIte]
    have hq₁ : (piecePts (GlueW.restrF P i hi.le)).length ≤ A * (A + 1) :=
      (step5_length_piecePts_restrF_le hP i hi.le).trans (Nat.mul_le_mul_right _ (by omega))
    have hq₁' : (piecePts (GlueW.restrF P' i hi.le)).length ≤ A * (A + 1) :=
      (step5_length_piecePts_restrF_le hP' i hi.le).trans (Nat.mul_le_mul_right _ (by omega))
    have hq₂ := hP ⟨i, hi⟩
    have hq₂' := hP' ⟨i, hi⟩
    have hh₁ := step5_ht_piecePts_restrF hPH i hi.le
    have hh₁' := step5_ht_piecePts_restrF hPH' i hi.le
    have hh₂ := hPH ⟨i, hi⟩
    have hh₂' := hPH' ⟨i, hi⟩
    have v₁ := VecCatW.time_mono hq₁ hq₂
    have v₂ := VecCatW.time_mono hq₁' hq₂'
    have v₃ := VecCatW.alloc_mono hq₁ hq₂
    have v₄ := VecCatW.alloc_mono hq₁' hq₂'
    unfold glueStepBound glueStepAllocBound
    rcases hA : glueF PF MO (LatticeCoW.hermiteOf O) G G' i (GlueW.restrF P i hi.le)
        (GlueW.restrF P' i hi.le) (GlueW.restrF C i hi.le) with _ | A₀
    · simp only [GlueW.GlueFoldW.pickTime, GlueW.GlueFoldW.pickAlloc]
      constructor <;> omega
    rcases hc : C ⟨i, hi⟩ with _ | c
    · simp only [GlueW.GlueFoldW.pickTime, GlueW.GlueFoldW.pickAlloc]
      constructor <;> omega
    have hA₀ := hgl.prefix_bd i hi.le A₀ hA
    have hc₀ := hgl.piece_bd i hi c hc
    obtain ⟨g₁, g₂⟩ := glue2_le K w hq₁ hq₂ hq₁' hq₂' hG hG' hh₁ hh₂ hh₁' hh₂' hA₀ hc₀
      (hPF.glue A₀ c _ _ _ _ hA₀ hc₀ hq₁ hq₂ hq₁' hq₂' hh₁ hh₂ hh₁' hh₂')
      (fun p hp => hgl.out_bd i hi A₀ c p hA hc hp)
    simp only [GlueW.GlueFoldW.pickTime, GlueW.GlueFoldW.pickAlloc]
    constructor <;> omega
  · simp only [hi, ↓reduceDIte]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- `restTime` from per-iteration bounds. -/
theorem step5_restTime_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')} {S : ℕ}
    (hS : ∀ i, GlueW.GlueFoldW.stepTime K w G G' P P' C i ≤ S) :
    ∀ j i, GlueW.GlueFoldW.restTime K w G G' P P' C j i ≤ j * (S + 2) + 2
  | 0, i => by simp only [GlueW.GlueFoldW.restTime]; omega
  | j + 1, i => by
    have h₁ := hS i
    have h₂ := step5_restTime_le K w hS j (i + 1)
    simp only [GlueW.GlueFoldW.restTime]
    rw [Nat.succ_mul]
    omega

/-- `allocUpTo` from per-iteration bounds. -/
theorem step5_allocUpTo_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')} {S : ℕ}
    (hS : ∀ i, GlueW.GlueFoldW.stepAlloc K w G G' P P' C i ≤ S) :
    ∀ i, GlueW.GlueFoldW.allocUpTo K w G G' P P' C i ≤ i * S
  | 0 => by simp only [GlueW.GlueFoldW.allocUpTo]; omega
  | i + 1 => by
    have h₁ := hS i
    have h₂ := step5_allocUpTo_le K w hS i
    simp only [GlueW.GlueFoldW.allocUpTo]
    rw [Nat.succ_mul]
    omega

/-- **The bound of a gluing of at most `A` pieces** (`GlueW.GlueFoldW.time` plus
`GlueW.GlueFoldW.alloc`): `A` iterations at the per-iteration bounds. -/
def glueFoldBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A H d m h mP βP PB : ℕ) : ℕ :=
  A * (glueStepBound cH MC n n' A H d m h mP βP PB + 2) + 47 +
    (A * glueStepAllocBound cH MC n n' A H d m h mP βP PB + 10)

/-- **A gluing of at most `A` pieces at the uniform bounds** (instructions plus cells). -/
theorem glueFold_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {A H d m h mP βP PB dL mL hL : ℕ} (hk : k ≤ A) (hP : ∀ i, (P i).length ≤ A + 1)
    (hP' : ∀ i, (P' i).length ≤ A + 1) (hPH : ∀ i, ∀ x ∈ P i, ∀ j, ht (x j) ≤ H)
    (hPH' : ∀ i, ∀ x ∈ P' i, ∀ j, ht (x j) ≤ H) (hG : ∀ i j, ht (G i j) ≤ H)
    (hG' : ∀ i j, ht (G' i j) ≤ H) (hgl : GlueHts PF MO O G G' P P' C d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    GlueW.GlueFoldW.time K w G G' P P' C + GlueW.GlueFoldW.alloc K w G G' P P' C ≤
      glueFoldBound K.CH.c K.MC n n' A H d m h mP βP PB := by
  have hst := fun i => glueStep_le K w (hk.trans (Nat.le_succ A)) hP hP' hPH hPH' hG hG' hgl hPF i
  have h₁ := step5_restTime_le K w (fun i => (hst i).1) k 0
  have h₂ := step5_allocUpTo_le K w (fun i => (hst i).2) k
  have h₃ : k * (glueStepBound K.CH.c K.MC n n' A H d m h mP βP PB + 2) ≤
      A * (glueStepBound K.CH.c K.MC n n' A H d m h mP βP PB + 2) := Nat.mul_le_mul_right _ hk
  have h₄ : k * glueStepAllocBound K.CH.c K.MC n n' A H d m h mP βP PB ≤
      A * glueStepAllocBound K.CH.c K.MC n n' A H d m h mP βP PB := Nat.mul_le_mul_right _ hk
  unfold GlueW.GlueFoldW.time GlueW.GlueFoldW.alloc glueFoldBound
  omega

/-- **A gluing of at most `N ≤ A + 1` pieces at the uniform bounds** (instructions plus cells),
as `glueFold_le`; the gluings of the table of Step 5 have `|LV| + 1 ≤ |X| + 1` pieces. -/
theorem glueFoldN_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {N A H d m h mP βP PB dL mL hL : ℕ} (hk : k ≤ N) (hN : N ≤ A + 1)
    (hP : ∀ i, (P i).length ≤ A + 1) (hP' : ∀ i, (P' i).length ≤ A + 1)
    (hPH : ∀ i, ∀ x ∈ P i, ∀ j, ht (x j) ≤ H) (hPH' : ∀ i, ∀ x ∈ P' i, ∀ j, ht (x j) ≤ H)
    (hG : ∀ i j, ht (G i j) ≤ H) (hG' : ∀ i j, ht (G' i j) ≤ H)
    (hgl : GlueHts PF MO O G G' P P' C d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    GlueW.GlueFoldW.time K w G G' P P' C + GlueW.GlueFoldW.alloc K w G G' P P' C ≤
      N * (glueStepBound K.CH.c K.MC n n' A H d m h mP βP PB + 2) + 47 +
        (N * glueStepAllocBound K.CH.c K.MC n n' A H d m h mP βP PB + 10) := by
  have hst := fun i => glueStep_le K w (hk.trans hN) hP hP' hPH hPH' hG hG' hgl hPF i
  have h₁ := step5_restTime_le K w (fun i => (hst i).1) k 0
  have h₂ := step5_allocUpTo_le K w (fun i => (hst i).2) k
  have h₃ : k * (glueStepBound K.CH.c K.MC n n' A H d m h mP βP PB + 2) ≤
      N * (glueStepBound K.CH.c K.MC n n' A H d m h mP βP PB + 2) := Nat.mul_le_mul_right _ hk
  have h₄ : k * glueStepAllocBound K.CH.c K.MC n n' A H d m h mP βP PB ≤
      N * glueStepAllocBound K.CH.c K.MC n n' A H d m h mP βP PB := Nat.mul_le_mul_right _ hk
  unfold GlueW.GlueFoldW.time GlueW.GlueFoldW.alloc
  omega

/-! ### One tuple (`TupStepW`) -/

/-- **The bound of one tuple** (`Step5TuplesW.TupStepW.time`): the part before the rank test,
the named gluing of at most `A` pieces, and twice the target basis of the star lattice
request. -/
def tupStepBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A T H d m h mP βP PB : ℕ) : ℕ :=
  tupFrontBound n n' A T H + glueFoldBound cH MC n n' A H d m h mP βP PB +
    2 * LatticeCoW.quotPoly cH n' n (A * (A + 1)) H + 40

/-- The source stars of a frame meeting `FrameFacts`: at most `A + 1` points of height at most
`H`. -/
theorem srcP_facts {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {HO : HermiteOracle} {fr : Step5CoFrame n n'} {A H T : ℕ}
    (hf : FrameFacts HO G G' A H T fr) :
    (∀ i, (Step5TuplesW.TupStepW.srcP G fr i).length ≤ A + 1) ∧
      ∀ i, ∀ x ∈ Step5TuplesW.TupStepW.srcP G fr i, ∀ j, ht (x j) ≤ H :=
  ⟨fun _ => (Step5CoW.length_starF_le _).trans (Nat.succ_le_succ hf.len_X),
    fun i => step5_ht_starF (hf.htX _ (hf.zs_sub _ (List.get_mem fr.zs i))) hf.htX⟩

/-- The target stars of a tuple of a frame meeting `FrameFacts`: at most `A + 1` points of height
at most `H`. -/
theorem tgtP_facts {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {HO : HermiteOracle} {fr : Step5CoFrame n n'} {A H T : ℕ}
    (hf : FrameFacts HO G G' A H T fr) (js : List ℕ) :
    (∀ i, (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.wsOf G' fr js) i).length ≤ A + 1) ∧
      ∀ i, ∀ x ∈ Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.wsOf G' fr js) i, ∀ j,
        ht (x j) ≤ H :=
  ⟨fun _ => (Step5CoW.length_starF_le _).trans (Nat.succ_le_succ hf.len_X'),
    fun i => step5_ht_starF (hf.ht_getD_wsOf js i) hf.htX'⟩

/-- **One tuple at the uniform bounds** (`TupStepW.time`), at a cursor `t ≤ T`, under
`GlueHts` for its named gluing and the point filter hypothesis. -/
theorem tupStepTime_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {fr : Step5CoFrame n n'} {Mt : Step5CoTable n n'}
    {A H T d m h mP βP PB dL mL hL t : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr) (ht : t ≤ T)
    (hgl : GlueHts PF MO O G G' (Step5TuplesW.TupStepW.srcP G fr)
      (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.TupStepW.wsT G' fr t))
      (Step5TuplesW.TupStepW.cosP fr Mt (Step5TuplesW.TupStepW.wsT G' fr t)) d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    Step5TuplesW.TupStepW.time K w G G' fr Mt t ≤
      tupStepBound K.CH.c K.MC n n' A T H d m h mP βP PB := by
  have h₁ := tupFrontTime_le G G' hf ht
  obtain ⟨hs₁, hs₂⟩ := srcP_facts hf
  obtain ⟨ht₁, ht₂⟩ := tgtP_facts hf (Step5TuplesW.decodeF fr.zs.length (Step5TuplesW.clF G' fr) t)
  have h₂ : GlueW.GlueFoldW.time K w G G' (Step5TuplesW.TupStepW.srcP G fr)
        (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.TupStepW.wsT G' fr t))
        (Step5TuplesW.TupStepW.cosP fr Mt (Step5TuplesW.TupStepW.wsT G' fr t)) +
      GlueW.GlueFoldW.alloc K w G G' (Step5TuplesW.TupStepW.srcP G fr)
        (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.TupStepW.wsT G' fr t))
        (Step5TuplesW.TupStepW.cosP fr Mt (Step5TuplesW.TupStepW.wsT G' fr t)) ≤
      glueFoldBound K.CH.c K.MC n n' A H d m h mP βP PB :=
    glueFold_le K w hf.len_zs hs₁ ht₁ hs₂ ht₂ hf.htG hf.htG' hgl hPF
  have h₃ : LatticeCoW.quotCost K.CH G' (spanBasis (LatticeCoW.hermiteOf O) fr.X')
        (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')
          (Step5TuplesW.TupStepW.wsT G' fr t)) ≤
      LatticeCoW.quotPoly K.CH.c n' n (A * (A + 1)) H :=
    tupQuot_le K G G' hf (Step5TuplesW.decodeF fr.zs.length (Step5TuplesW.clF G' fr) t)
      (Step5TuplesW.length_decodeF _ _ _)
  unfold Step5TuplesW.TupStepW.time tupStepBound
  omega

/-! ### The tuple loop (`LoopW`) and the merge (`MergeW`, Lemma 17) -/

/-- **The tuple loop from per-tuple bounds**: `r` iterations from the cursor `t`, each tuple at
most `S`, cost at most `r (S + 70)` plus the merge of the kept cosets. The loop stops at the first
tuple with a nonempty named gluing (`LoopW.loopTime` is not monotone in `r`); the bound charges the
full count. -/
theorem loopTime_le_of_forall (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (Cs : List (CosetF n n')) {S : ℕ} :
    ∀ r t, (∀ i < r, Step5TuplesW.TupStepW.time K w G G' fr Mt (t + i) ≤ S) →
      Step5TuplesW.LoopW.loopTime K w G G' fr Mt Cs r t ≤
        r * (S + 70) + Step5TuplesW.mergeCost K w Cs + 20
  | 0, t, _ => by simp only [Step5TuplesW.LoopW.loopTime]; omega
  | r + 1, t, h => by
    have h₀ := h 0 (Nat.succ_pos r)
    rw [Nat.add_zero] at h₀
    have ih := loopTime_le_of_forall K w G G' fr Mt Cs r (t + 1) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show t + (i + 1) = t + 1 + i by omega] at this
    simp only [Step5TuplesW.LoopW.loopTime]
    rw [Nat.succ_mul]
    split_ifs <;> omega

/-- **The tuple loop from a cursor `t`** (`LoopW.time`) when every tuple of the frame costs at most
`S` and there are at most `T` tuples. -/
theorem loopWTime_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (Cs : List (CosetF n n')) {S T : ℕ} (hT : (Step5TuplesW.jsF G' fr).length ≤ T)
    (hS : ∀ t < (Step5TuplesW.jsF G' fr).length, Step5TuplesW.TupStepW.time K w G G' fr Mt t ≤ S)
    (t : ℕ) :
    Step5TuplesW.LoopW.time K w G G' fr Mt Cs t ≤
      T * (S + 70) + Step5TuplesW.mergeCost K w Cs + 30 := by
  have h := loopTime_le_of_forall K w G G' fr Mt Cs ((Step5TuplesW.jsF G' fr).length - t) t
    (fun i hi => hS (t + i) (by omega))
  have h' : ((Step5TuplesW.jsF G' fr).length - t) * (S + 70) ≤ T * (S + 70) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold Step5TuplesW.LoopW.time
  omega

/-- **The bound of the merge** (Lemma 17, `Step5TuplesW.mergeCost`) of at most `T` cosets with
the bounds `CosetBd d m h` (target dimension `n'`). -/
def mergeBound {MO : MembershipOracle} (MC : MembershipCode MO) (n' d h m T : ℕ) : ℕ :=
  MergeW.time MC n' d h (T * m) T (2 * h) + MergeW.alloc MC n' d h (T * m) T

/-- **The merge at the uniform bounds.** -/
theorem mergeCost_le (K : GlueW.GlueCodes PF MO O) (w : ℕ) {Cs : List (CosetF n n')}
    {d m h T : ℕ} (hlen : Cs.length ≤ T) (hCs : ∀ C ∈ Cs, CosetBd d m h C) :
    Step5TuplesW.mergeCost K w Cs ≤ mergeBound K.MC n' d h m T := by
  have hD : Step5TuplesW.mD Cs.reverse ≤ d := by
    unfold Step5TuplesW.mD
    rcases hh : Cs.reverse.head? with _ | C
    · simp
    · simp only [Option.map_some, Option.getD_some]
      exact (hCs C (List.mem_reverse.1 (List.mem_of_mem_head? hh))).d_le
  have hB : Step5TuplesW.mB Cs.reverse ≤ h := by
    have key : ∀ l : List (CosetF n n'), (∀ C ∈ l, CosetBd d m h C) →
        Step5TuplesW.mB l ≤ h := by
      intro l hl
      induction l with
      | nil => simp [Step5TuplesW.mB]
      | cons C l ih =>
        simp only [Step5TuplesW.mB, List.map_cons, List.foldr_cons] at ih ⊢
        exact max_le (hl C List.mem_cons_self).ht_le
          (ih fun C' hC' => hl C' (List.mem_cons_of_mem _ hC'))
    exact key _ fun C hC => hCs C (List.mem_reverse.1 hC)
  have hG : Step5TuplesW.mG Cs.reverse ≤ T * m := by
    unfold Step5TuplesW.mG
    have h₁ := List.sum_le_length_nsmul (Cs.reverse.map fun C => C.gens.length) m (by
      intro x hx
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
      exact (hCs C (List.mem_reverse.1 hC)).gens_le)
    rw [List.length_map, List.length_reverse, smul_eq_mul] at h₁
    exact h₁.trans (Nat.mul_le_mul_right _ hlen)
  have hN : Cs.reverse.length ≤ T := by rw [List.length_reverse]; exact hlen
  have h₁ := MergeW.time_mono (MC := K.MC) (le_refl n') hD hB hG hN (Nat.mul_le_mul_left 2 hB)
  have h₂ := MergeW.alloc_mono (MC := K.MC) (le_refl n') hD hB hG hN
  unfold Step5TuplesW.mergeCost mergeBound
  omega

/-! ### The coset `C_w` (`CosetW`: product, point filter, rebase) -/

/-- **The bound of the coset `C_w`** (`Step5TuplesW.CosetW.time`): the product of the named gluing
(bounds `d`, `m`) and the answer of the star lattice request (bounds `dL`, `mL`), the target
records, the point filter `PB`, and the rebase to `spanBasis H X` of the filtered coset (height at
most `FH`, at most `mP` generators). -/
def cosetBound (cH n n' A H d m dL mL FH mP PB : ℕ) : ℕ :=
  (ProdW.time d dL m mL + ProdW.alloc d dL (m + mL) + 10) +
    (Step5TuplesW.PivRecsW.time A A + 12 * (A + A) + 8) + (PB + 20) +
    (spanTimeBound cH n A H + RebaseListW.time n n' (d + dL) (FH + H) (2 * FH) (2 * FH) mP + 20 +
      (spanAllocBound cH n A H + RebaseListW.alloc n n' (d + dL) (FH + H) (2 * FH) (2 * FH) mP) +
      10 + 60) + 60 + 20

/-- **The coset `C_w` at the uniform bounds**: for a frame meeting `FrameFacts`, a tuple `ws` of
at most `A` target pivots of height at most `H`, a named gluing with `CosetBd d m h`, an answer
with `CosetBd dL mL hL`, filtered cosets of height at most `FH` with at most `mP` generators, and
the point filter hypothesis. -/
theorem cosetTime_le (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) {fr : Step5CoFrame n n'} {ws : List (Vec n')}
    {Gw : CosetF n n'} {a : Ans n n'} {A H T d m h dL mL hL FH mP PB : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr) (hws : ws.length ≤ A)
    (hwsH : ∀ x ∈ ws, ∀ j, ht (x j) ≤ H) (hGw : CosetBd d m h Gw)
    (hLw : ∀ Lw, a = some Lw → CosetBd dL mL hL Lw)
    (hfilt : ∀ Lw, a = some Lw → ∀ p, PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs)
      (pivotRecordsF fr.X' ws) = some p →
      htCoset ((Gw.prod Lw).withRep p.1 p.2) ≤ FH ∧ p.2.length ≤ mP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    Step5TuplesW.CosetW.time K G G' w fr ws Gw a ≤ cosetBound K.CH.c n n' A H d m dL mL FH mP PB := by
  rcases a with _ | Lw
  · show 20 ≤ _
    unfold cosetBound
    omega
  have hL := hLw Lw rfl
  have p₁ := ProdW.time_mono hGw.d_le hL.d_le hGw.gens_le hL.gens_le
  have p₂ := ProdW.alloc_mono hGw.d_le hL.d_le (Nat.add_le_add hGw.gens_le hL.gens_le)
  have r₁ := Step5TuplesW.PivRecsW.time_mono hf.len_X' hws
  have hPB := hPF.coset Gw Lw fr.X fr.zs fr.X' ws hGw hL hf.len_X hf.len_zs hf.len_X' hws hf.htX
    (fun z hz => hf.htX z (hf.zs_sub z hz)) hf.htX' hwsH
  have s₁ := spanTime_le_bound K.CH hf.len_X hf.htX
  have s₂ := spanAlloc_le_bound K.CH hf.len_X hf.htX
  have hX' := hf.len_X'
  show ShellCoW.prodCost Gw Lw +
      (Step5TuplesW.PivRecsW.time fr.X'.length ws.length + 12 * (fr.X'.length + ws.length) + 8) +
      (K.P.time w G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws) + 20) +
      (match PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws) with
        | none => 20
        | some p => ShellCoW.rebCost K.CH ((Gw.prod Lw).withRep p.1 p.2) fr.X + 60) + 60 + 20 ≤ _
  unfold ShellCoW.prodCost cosetBound
  rcases hrun : PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws) with
    _ | p
  · simp only
    omega
  · obtain ⟨hFH, hmP₀⟩ := hfilt Lw rfl p hrun
    have hmP : ((Gw.prod Lw).withRep p.1 p.2).gens.length ≤ mP := hmP₀
    have hd : ((Gw.prod Lw).withRep p.1 p.2).d ≤ d + dL := Nat.add_le_add hGw.d_le hL.d_le
    have hr : ShellCoW.rebHt O ((Gw.prod Lw).withRep p.1 p.2) fr.X ≤ FH + H :=
      max_le (hFH.trans (Nat.le_add_right _ _)) ((htPts_le_iff.2 hf.htSpan).trans
        (Nat.le_add_left _ _))
    have q₁ := RebaseListW.time_mono (le_refl n) (le_refl n') hd hr (Nat.mul_le_mul_left 2 hFH)
      (Nat.mul_le_mul_left 2 hFH) hmP
    have q₂ := RebaseListW.alloc_mono (le_refl n) (le_refl n') hd hr (Nat.mul_le_mul_left 2 hFH)
      (Nat.mul_le_mul_left 2 hFH) hmP
    simp only
    unfold ShellCoW.rebCost RebaseSpanW.time RebaseSpanW.alloc
    omega


/-! ### Entering and resuming the tuple phase -/

/-- **The bound of entering the tuple phase** (`Step5TuplesW.TopW.enterTime`): the data of the
frame, the table routine (at most `BM`), and the tuple loop from the first tuple (at most `T`
tuples) with no coset kept. -/
def enterBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A T H d m h mP βP PB BM : ℕ) : ℕ :=
  ctxBound cH n n' A T H + BM +
    (T * (tupStepBound cH MC n n' A T H d m h mP βP PB + 70) + mergeBound MC n' d h m T + 30) +
    60

/-- **Entering the tuple phase at the uniform bounds**: for a frame meeting `FrameFacts`, a table
routine costing at most `BM` on `(fr, ans)`, `GlueHts` for the named gluing of every tuple with
the table of `ans`, and the point filter hypothesis. -/
theorem enterTime_le (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (w : ℕ)
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} {A H T d m h mP βP PB dL mL hL BM : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr) (hBM : SM.time w fr ans ≤ BM)
    (hgl : ∀ t < (Step5TuplesW.jsF G' fr).length, GlueHts PF MO O G G'
      (Step5TuplesW.TupStepW.srcP G fr)
      (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.TupStepW.wsT G' fr t))
      (Step5TuplesW.TupStepW.cosP fr (step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' fr ans)
        (Step5TuplesW.TupStepW.wsT G' fr t)) d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    Step5TuplesW.TopW.enterTime (Step5TuplesW.tupSpecOf K G G' SM) w fr ans ≤
      enterBound K.CH.c K.MC n n' A T H d m h mP βP PB BM := by
  have hJ := hf.len_jsF
  have h₁ := ctxTime_le K G G' w hf
  have h₂ := loopWTime_le K w G G' fr (step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' fr ans)
    [] hJ (fun t ht => tupStepTime_le K w G G' hf (by omega) (hgl t ht) hPF) 0
  have h₃ := mergeCost_le K w (Cs := ([] : List (CosetF n n'))) (d := d) (m := m) (h := h) (T := T)
    (Nat.zero_le _) (by simp)
  show Step5TuplesW.CtxW.time K G G' w fr + SM.time w fr ans +
      Step5TuplesW.LoopW.time K w G G' fr (step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' fr ans)
        [] 0 + 60 ≤ _
  unfold enterBound
  omega

/-- Keeping a coset does not shorten the list. -/
theorem step5_length_le_push (o : Option (CosetF n n')) (Cs : List (CosetF n n')) :
    Cs.length ≤ (step5CoPush o Cs).length := by
  cases o <;> simp [step5CoPush]

/-- **The bound of resuming a state of the tuple phase** (`Step5TuplesW.TopW.resumeTime` on a
state `star …`): the coset `C_w`, the copy of the kept cosets (at most `T`), the tuple loop from
the next tuple with the merge, and the cursor arithmetic. -/
def starBound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A T H d m h dL mL FH mP βP PB : ℕ) : ℕ :=
  cosetBound cH n n' A H d m dL mL FH mP PB + Step5TuplesW.CSnocW.time T +
    Step5TuplesW.CSnocW.alloc T +
    (T * (tupStepBound cH MC n n' A T H d m h mP βP PB + 70) + mergeBound MC n' d h m T + 30) +
    T + 80

/-- **Resuming the tuple phase at the uniform bounds**: for a state `star fr Mt Cs ws Gw rest`
with a frame meeting `FrameFacts`, a tuple of at most `A` target pivots of height at most `H`, a
named gluing and answers with uniform bounds, filtered cosets of height at most `FH` with at most
`mP` generators, at most `T` kept cosets (with `C_w`) all with `CosetBd d m h`, and `GlueHts` for
every tuple with the table `Mt`. -/
theorem starResumeTime_le (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (w : ℕ)
    {fr : Step5CoFrame n n'} {Mt : Step5CoTable n n'} {Cs : List (CosetF n n')}
    {ws : List (Vec n')} {Gw : CosetF n n'} {rest : List (List (Vec n'))} {a : Ans n n'}
    {A H T d m h dL mL hL FH mP βP PB : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr) (hws : ws.length ≤ A)
    (hwsH : ∀ x ∈ ws, ∀ j, ht (x j) ≤ H) (hGw : CosetBd d m h Gw)
    (hLw : ∀ Lw, a = some Lw → CosetBd dL mL hL Lw)
    (hfilt : ∀ Lw, a = some Lw → ∀ p, PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs)
      (pivotRecordsF fr.X' ws) = some p →
      htCoset ((Gw.prod Lw).withRep p.1 p.2) ≤ FH ∧ p.2.length ≤ mP)
    (hCs : (step5CoPush (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) Cs).length
      ≤ T)
    (hCsB : ∀ C ∈ step5CoPush (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) Cs,
      CosetBd d m h C)
    (hgl : ∀ t < (Step5TuplesW.jsF G' fr).length, GlueHts PF MO O G G'
      (Step5TuplesW.TupStepW.srcP G fr)
      (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.TupStepW.wsT G' fr t))
      (Step5TuplesW.TupStepW.cosP fr Mt (Step5TuplesW.TupStepW.wsT G' fr t)) d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    Step5TuplesW.TopW.resumeTime (Step5TuplesW.tupSpecOf K G G' SM) w
        (.star fr Mt Cs ws Gw rest) a ≤
      starBound K.CH.c K.MC n n' A T H d m h dL mL FH mP βP PB := by
  have hJ := hf.len_jsF
  have h₁ := cosetTime_le K G G' w hf hws hwsH hGw hLw hfilt hPF
  have hCs₀ := (step5_length_le_push
    (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) Cs).trans hCs
  have h₂ := Step5TuplesW.CSnocW.time_mono hCs₀
  have h₃ := Step5TuplesW.CSnocW.alloc_mono hCs₀
  have h₄ := loopWTime_le K w G G' fr Mt
    (step5CoPush (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) Cs) hJ
    (fun t ht => tupStepTime_le K w G G' hf (by omega) (hgl t ht) hPF)
    ((Step5TuplesW.jsF G' fr).length - rest.length)
  have h₅ := mergeCost_le K w hCs hCsB
  show Step5TuplesW.CosetW.time K G G' w fr ws Gw a + Step5TuplesW.CSnocW.time Cs.length +
      Step5TuplesW.CSnocW.alloc Cs.length +
      Step5TuplesW.LoopW.time K w G G' fr Mt
        (step5CoPush (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) Cs)
        ((Step5TuplesW.jsF G' fr).length - rest.length) + (Step5TuplesW.jsF G' fr).length + 80 ≤ _
  unfold starBound
  omega

/-! ### The Step 5 transitions -/

/-- **The bound of the Step 5 transitions** (`Step5TuplesW.step5Code`): the sum of the bounds of
the start (the frame, the level comparisons, and entering the tuple phase when there is no level
comparison) and of the resumes (entering the tuple phase after the last level comparison, or
resuming a state of the tuple phase). Linear in the point filter bound `PB` and the table bound
`BM` (`step5Bound_eq_add`). -/
def step5Bound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A T H d m h dL mL FH mP βP PB BM : ℕ) : ℕ :=
  (frameBound n n' A H + triplesBound n n' A H + 20 +
      (enterBound cH MC n n' A T H d m h mP βP PB BM + 30) + 30) +
    (enterBound cH MC n n' A T H d m h mP βP PB BM + 70) +
    (starBound cH MC n n' A T H d m h dL mL FH mP βP PB + 30)

/-- The start bound of `step5Code` unfolds to that of the Step 5 transitions. -/
theorem step5Code_startTime (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (w : ℕ)
    (a : Machine.Step5Args n n') :
    (Step5TuplesW.step5Code K G G' SM).startTime w a =
      Step5CoW.FrameW.time G G' a + Step5TriplesW.time G G' w (step5CoFrameOf G a) + 20 +
        Step5CoW.startTail (Step5TuplesW.tupleCodeOf (Step5CoW.compat_coRep G G')
          (Step5TuplesW.tupSpecOf K G G' SM)) w (step5CoFrameOf G a)
          (step5CoTriples G G' (step5CoFrameOf G a)) + 30 :=
  rfl

/-- The resume bound of `step5Code` unfolds to that of the Step 5 transitions. -/
theorem step5Code_resumeTime (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (w : ℕ)
    (s : Step5CoState n n') (a : Ans n n') :
    (Step5TuplesW.step5Code K G G' SM).resumeTime w s a =
      Step5CoW.resumeTime (Step5TuplesW.tupleCodeOf (Step5CoW.compat_coRep G G')
        (Step5TuplesW.tupSpecOf K G G' SM)) w s a :=
  rfl

/-- **The start transition of `step5Code` at the uniform bounds**, on arguments whose frame meets
`FrameFacts`; when there is no level comparison, the table routine on `(fr, [])` costs at most
`BM` and the named gluings with that table meet `GlueHts`. -/
theorem step5Code_startTime_le (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (w : ℕ)
    {a : Machine.Step5Args n n'} {A H T d m h dL mL hL FH mP βP PB BM : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T (step5CoFrameOf G a))
    (hBM : step5CoTriples G G' (step5CoFrameOf G a) = [] →
      SM.time w (step5CoFrameOf G a) [] ≤ BM)
    (hgl : step5CoTriples G G' (step5CoFrameOf G a) = [] →
      ∀ t < (Step5TuplesW.jsF G' (step5CoFrameOf G a)).length, GlueHts PF MO O G G'
        (Step5TuplesW.TupStepW.srcP G (step5CoFrameOf G a))
        (Step5TuplesW.TupStepW.tgtP G' (step5CoFrameOf G a)
          (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G a) t))
        (Step5TuplesW.TupStepW.cosP (step5CoFrameOf G a)
          (step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G a) [])
          (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G a) t)) d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    (Step5TuplesW.step5Code K G G' SM).startTime w a ≤
      step5Bound K.CH.c K.MC n n' A T H d m h dL mL FH mP βP PB BM := by
  rw [step5Code_startTime]
  have h₁ := frameTime_le G G' (a := a) hf.len_X hf.len_X' hf.dataHt_le
  have h₂ := triplesTime_le G G' w hf.len_zs hf.len_X hf.len_X' hf.dataHt_le
  have h₃ : Step5CoW.startTail (Step5TuplesW.tupleCodeOf (Step5CoW.compat_coRep G G')
      (Step5TuplesW.tupSpecOf K G G' SM)) w (step5CoFrameOf G a)
      (step5CoTriples G G' (step5CoFrameOf G a)) ≤
      enterBound K.CH.c K.MC n n' A T H d m h mP βP PB BM + 30 := by
    rcases hq : step5CoTriples G G' (step5CoFrameOf G a) with _ | ⟨q, rest⟩
    · have := enterTime_le K G G' SM w hf (hBM hq) (hgl hq) hPF
      show Step5TuplesW.TopW.enterTime (Step5TuplesW.tupSpecOf K G G' SM) w
        (step5CoFrameOf G a) [] + 30 ≤ _
      omega
    · show 30 ≤ _
      omega
  unfold step5Bound
  omega

/-- **The resume of a level state of `step5Code` at the uniform bounds**: after the last level
comparison (`rest = []`) the tuple phase is entered, with the stored answers
`step5CoEntry G G' fr q a :: ans`. -/
theorem step5Code_resumeTime_level_le (K : GlueW.GlueCodes PF MO O)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (w : ℕ)
    {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'} {q : ℕ × Vec n' × ℚ}
    {rest : List (ℕ × Vec n' × ℚ)} {a : Ans n n'} {A H T d m h dL mL hL FH mP βP PB BM : ℕ}
    (hlast : rest = [] → FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr ∧
      SM.time w fr (step5CoEntry G G' fr q a :: ans) ≤ BM ∧
      ∀ t < (Step5TuplesW.jsF G' fr).length, GlueHts PF MO O G G'
        (Step5TuplesW.TupStepW.srcP G fr)
        (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.TupStepW.wsT G' fr t))
        (Step5TuplesW.TupStepW.cosP fr
          (step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' fr (step5CoEntry G G' fr q a :: ans))
          (Step5TuplesW.TupStepW.wsT G' fr t)) d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    (Step5TuplesW.step5Code K G G' SM).resumeTime w (.level fr ans q rest) a ≤
      step5Bound K.CH.c K.MC n n' A T H d m h dL mL FH mP βP PB BM := by
  rw [step5Code_resumeTime]
  rcases rest with _ | ⟨q', rest'⟩
  · obtain ⟨hf, hBM, hgl⟩ := hlast rfl
    have := enterTime_le K G G' SM w hf hBM hgl hPF
    show Step5TuplesW.TopW.enterTime (Step5TuplesW.tupSpecOf K G G' SM) w fr
      (step5CoEntry G G' fr q a :: ans) + 50 + 20 ≤ _
    unfold step5Bound
    omega
  · show 50 + 20 ≤ _
    unfold step5Bound
    omega

/-- **The resume of a state of the tuple phase of `step5Code` at the uniform bounds**, under the
hypotheses of `starResumeTime_le`. -/
theorem step5Code_resumeTime_star_le (K : GlueW.GlueCodes PF MO O)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (w : ℕ)
    {fr : Step5CoFrame n n'} {Mt : Step5CoTable n n'} {Cs : List (CosetF n n')}
    {ws : List (Vec n')} {Gw : CosetF n n'} {rest : List (List (Vec n'))} {a : Ans n n'}
    {A H T d m h dL mL hL FH mP βP PB BM : ℕ}
    (hf : FrameFacts (LatticeCoW.hermiteOf O) G G' A H T fr) (hws : ws.length ≤ A)
    (hwsH : ∀ x ∈ ws, ∀ j, ht (x j) ≤ H) (hGw : CosetBd d m h Gw)
    (hLw : ∀ Lw, a = some Lw → CosetBd dL mL hL Lw)
    (hfilt : ∀ Lw, a = some Lw → ∀ p, PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs)
      (pivotRecordsF fr.X' ws) = some p →
      htCoset ((Gw.prod Lw).withRep p.1 p.2) ≤ FH ∧ p.2.length ≤ mP)
    (hCs : (step5CoPush (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) Cs).length
      ≤ T)
    (hCsB : ∀ C ∈ step5CoPush (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) Cs,
      CosetBd d m h C)
    (hgl : ∀ t < (Step5TuplesW.jsF G' fr).length, GlueHts PF MO O G G'
      (Step5TuplesW.TupStepW.srcP G fr)
      (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.TupStepW.wsT G' fr t))
      (Step5TuplesW.TupStepW.cosP fr Mt (Step5TuplesW.TupStepW.wsT G' fr t)) d m h mP βP)
    (hPF : Step5PointFilterTimeLe K.P w G G' A H d m h dL mL hL PB) :
    (Step5TuplesW.step5Code K G G' SM).resumeTime w (.star fr Mt Cs ws Gw rest) a ≤
      step5Bound K.CH.c K.MC n n' A T H d m h dL mL FH mP βP PB BM := by
  rw [step5Code_resumeTime]
  have := starResumeTime_le K G G' SM w (rest := rest) hf hws hwsH hGw hLw hfilt hCs hCsB hgl hPF
  show Step5TuplesW.TopW.resumeTime (Step5TuplesW.tupSpecOf K G G' SM) w
    (.star fr Mt Cs ws Gw rest) a + 30 ≤ _
  unfold step5Bound
  omega

/-- **`step5Bound` is linear in the point filter bound `PB` and the table bound `BM`.** -/
theorem step5Bound_eq_add (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A T H d m h dL mL FH mP βP PB BM : ℕ) :
    step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM =
      step5Bound cH MC n n' A T H d m h dL mL FH mP βP 0 0 +
        (6 * (T * A) + 1) * PB + 2 * BM := by
  unfold step5Bound enterBound starBound cosetBound tupStepBound glueFoldBound glueStepBound
    glueStepAllocBound glue2Bound glue2AllocBound
  ring

end SingleExponentialLIP.WordRAM.Step5Bounds
