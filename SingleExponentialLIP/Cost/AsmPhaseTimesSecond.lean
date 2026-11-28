import SingleExponentialLIP.Cost.AsmPhaseTimesFirst

/-!
# The phases of Lemma 18's assembly: the second calls

After the table loop of a transversal element, the assembly of indexed point sets (Lemma 18 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2)
prepares the second recursive call (`AsmPhaseW.secondCodeOf`, `SecondW.time`): for every new label
`a ∈ π₁ Y` (resp. `π₁ Z`) the translated slice `X_a = ⨆_{c} P_{a + c}` over the labels `c` of the
slice (`SliceW`: the key slice, the translations by `VecAddW`, the piece lookups through the
pending maps `GetPW`/`GetPpW`, a concatenation), then the table of first-call answers. This file
bounds its time on bounded data and puts the bound in the form of the phase hypothesis of the final
theorem. The translated labels `a + c` have height at most `sliceHt n W H` (projections,
`ht_projF_le_projHt`), and the pending maps then act as in the points phase. No numbered statement
of the paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `sliceHt`, `sliceBound`, **`sliceTime_le`** (one slice), `secondBound`, **`secondTime_le`**,
  `secondBound_polyB`.
* **`second_le_asmBdSize`**: the phase bound of the final theorem.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm WordRAM.AsmBounds

variable {n n' : ℕ}

/-- **The height bound of a translated label** `a + c` of a slice (two projections, and at least
the height `H` of the data). -/
def sliceHt (n W H : ℕ) : ℕ :=
  2 * projHt n W H + H + 1

/-- `sliceHt` is monotone. -/
@[gcongr] theorem sliceHt_mono {n₁ n₂ W W' H H' : ℕ} (hn : n₁ ≤ n₂) (hW : W ≤ W') (hH : H ≤ H') :
    sliceHt n₁ W H ≤ sliceHt n₂ W' H' := by
  unfold sliceHt; gcongr

/-- `sliceHt` is polynomial. -/
@[fun_prop]
theorem sliceHt_polyB {α : Type*} {sz : SizeFun α} {n W H : α → ℕ} (hn : PolyB sz n)
    (hW : PolyB sz W) (hH : PolyB sz H) : PolyB sz (fun x => sliceHt (n x) (W x) (H x)) := by
  unfold sliceHt; fun_prop

/-- **The uniform bound of one translated slice** (`SliceW.time`, for either piece lookup):
dimensions `n`, `n'`, label dimensions and child bases of at most `W` vectors, at most `A` labels
and points per piece, at most `K` pending maps, heights at most `H`, heights after the pending maps
at most `X`. -/
def sliceBound (n n' W A K H X : ℕ) : ℕ :=
  keySliceBound n A (projHt n W H) +
    (A * (A * (vecAddBound n (projHt n W H) + 10) + 50) + 40) +
    (A * (A * (keysTimeBound n W K X + pieceGetBound n A X + tgtBound n n' W A X + 60) + 50) + 40) +
    AsmPhaseW.ConcatW.time A (A * A) + 80

/-- `sliceBound` is monotone. -/
@[gcongr] theorem sliceBound_mono {n₁ n₂ m₁ m₂ W W' A A' K K' H H' X X' : ℕ} (hn : n₁ ≤ n₂)
    (hm : m₁ ≤ m₂) (hW : W ≤ W') (hA : A ≤ A') (hK : K ≤ K') (hH : H ≤ H') (hX : X ≤ X') :
    sliceBound n₁ m₁ W A K H X ≤ sliceBound n₂ m₂ W' A' K' H' X' := by
  unfold sliceBound; gcongr

/-- The entries of a key filter are entries of the list. -/
theorem mem_of_mem_keyFilter {α β : Type*} [DecidableEq β] {X : List α} {K : List β} {v : β}
    {c : α} (hc : c ∈ Step4CoW.keyFilter X K v) : c ∈ X := by
  unfold Step4CoW.keyFilter at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
  exact (List.of_mem_zip (List.mem_filter.1 hp).1).1

/-- A key filter has at most as many entries as the list. -/
theorem length_keyFilter_le {α β : Type*} [DecidableEq β] (X : List α) (K : List β) (v : β) :
    (Step4CoW.keyFilter X K v).length ≤ X.length := by
  unfold Step4CoW.keyFilter
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_left _ _)

/-- `filterMap` of a total function is `map`. -/
private theorem filterMap_some_eq_map {α β : Type*} (f : α → β) (l : List α) :
    l.filterMap (fun x => some (f x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- **One translated slice at the uniform bound**: for a bounded instance `AsmTabB B T`, values
`X` and keys `K` (at most `B.A`, of height at most `projHt n B.W H`), a query `a` of height at most
`projHt n B.W H`, `B.H ≤ H`, every word size `w ≥ 2` and a piece lookup `CG` whose cost on labels
of height at most `sliceHt n B.W H` is at most `M` and whose pieces have at most `B.A` vectors,
`SliceW.time CG w X K T a ≤` the slice terms with `M`. -/
theorem sliceTime_le' {w : ℕ} (hw : 2 ≤ w) {B : AsmBd} {T : AsmTab n n'} {DG : AsmPhaseW.ElemData}
    {k : ℕ} {get : AsmTab n n' → Vec n → List (Vec k)}
    (CG : AsmPhaseW.ElemCode DG (AsmPhaseW.tabDimRep n n' k) (AsmPhaseW.vecRep n)
      (AsmPhaseW.pieceOutRep k k) (fun T y => some (get T y)))
    {X K : List (Vec n)} {a : Vec n} {H M : ℕ} (hX : X.length ≤ B.A)
    (hXh : ∀ x ∈ X, ∀ i, ht (x i) ≤ projHt n B.W H) (hKh : ∀ x ∈ K, ∀ i, ht (x i) ≤ projHt n B.W H)
    (ha : ∀ i, ht (a i) ≤ projHt n B.W H)
    (hM : ∀ y : Vec n, (∀ i, ht (y i) ≤ sliceHt n B.W H) → CG.time w T y ≤ M)
    (hget : ∀ y, (get T y).length ≤ B.A) :
    AsmPhaseW.SliceW.time CG w X K T a ≤
      keySliceBound n B.A (projHt n B.W H) +
        (B.A * (B.A * (vecAddBound n (projHt n B.W H) + 10) + 50) + 40) +
        (B.A * (B.A * M + 50) + 40) + AsmPhaseW.ConcatW.time B.A (B.A * B.A) + 80 := by
  have hkf : (Step4CoW.keyFilter X K a).length ≤ B.A := (length_keyFilter_le X K a).trans hX
  have h₁ := keySliceTime_le hw hX hKh ha
  have h₂ := mapTime_le (AsmPhaseW.addCode n) w a hkf (M := vecAddBound n (projHt n B.W H) + 10)
    fun c hc => by
      show AsmPhaseW.VecAddW.time a c + 10 ≤ _
      have := vecAddTime_le ha (hXh c (mem_of_mem_keyFilter hc))
      omega
  have htr : AsmPhaseW.SliceW.trans X K a = (Step4CoW.keyFilter X K a).map (a + ·) := by
    unfold AsmPhaseW.SliceW.trans
    exact filterMap_some_eq_map _ _
  have hpc : AsmPhaseW.SliceW.pieces get X K T a = (AsmPhaseW.SliceW.trans X K a).map (get T) := by
    unfold AsmPhaseW.SliceW.pieces
    exact filterMap_some_eq_map _ _
  have htrl : (AsmPhaseW.SliceW.trans X K a).length ≤ B.A := by
    rw [htr, List.length_map]; exact hkf
  have h₃ := mapTime_le CG w T htrl (M := M) fun y hy => by
    rw [htr] at hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    refine hM _ fun i => ?_
    have := ht_vecAdd_le ha (hXh c (mem_of_mem_keyFilter hc)) i
    unfold sliceHt
    omega
  have hp₁ : (AsmPhaseW.SliceW.pieces get X K T a).length ≤ B.A := by
    rw [hpc, List.length_map]; exact htrl
  have hp₂ : (AsmPhaseW.SliceW.pieces get X K T a).flatten.length ≤ B.A * B.A := by
    rw [hpc]
    exact length_flatten_map_le htrl fun y _ => hget y
  have h₄ := AsmPhaseW.ConcatW.time_mono hp₁ hp₂
  unfold AsmPhaseW.SliceW.time
  omega

/-- **The uniform bound of a second call** (`SecondW.time`): two maps of translated slices over at
most `A` new labels, and the table array of at most `A²` rows. -/
def secondBound (n n' W A K H X : ℕ) : ℕ :=
  2 * (A * (A * sliceBound n n' W A K H X + 50) + 40) + AsmPhaseW.TblArrW.time (A * A) + 200

/-- `secondBound` is monotone. -/
@[gcongr] theorem secondBound_mono {n₁ n₂ m₁ m₂ W W' A A' K K' H H' X X' : ℕ} (hn : n₁ ≤ n₂)
    (hm : m₁ ≤ m₂) (hW : W ≤ W') (hA : A ≤ A') (hK : K ≤ K') (hH : H ≤ H') (hX : X ≤ X') :
    secondBound n₁ m₁ W A K H X ≤ secondBound n₂ m₂ W' A' K' H' X' := by
  unfold secondBound; gcongr

/-- **A second call at the uniform bound**: for a bounded frame `AsmFrameB B HO fr`, a bounded
relabeled node `AsmTabB B T'`, a bounded table `PairRowsB B tbl`, entries of `G` of height at most
`b₀`, and every word size `w ≥ 2`, with `H = max B.H b₀`:
`SecondW.time w G fr T' tbl ≤ secondBound n n' B.W B.A B.K H (keysHt B.W (sliceHt n B.W H) B.K)`. -/
theorem secondTime_le {w : ℕ} (hw : 2 ≤ w) {B : AsmBd} {HO : HermiteOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {b₀ : ℕ} (hG : ∀ i j, ht (G i j) ≤ b₀) {fr : AsmCoFrame n n'}
    {T' : AsmTab n n'} {tbl : AsmCoTable n n'} (hfr : AsmFrameB B HO fr) (hT : AsmTabB B T')
    (htbl : PairRowsB B tbl) :
    AsmPhaseW.SecondW.time w G fr T' tbl ≤
      secondBound n n' B.W B.A B.K (max B.H b₀)
        (keysHt B.W (sliceHt n B.W (max B.H b₀)) B.K) := by
  set H' := max B.H b₀
  have hHu : B.H ≤ sliceHt n B.W H' := by
    have : B.H ≤ H' := le_max_left _ _
    unfold sliceHt
    omega
  have hG' : ∀ i j, ht (G i j) ≤ H' := fun i j => (hG i j).trans (le_max_right _ _)
  have hP : ∀ (V : List (Vec n)), V.length ≤ B.W → (∀ v ∈ V, ∀ j, ht (v j) ≤ B.H) →
      ∀ (L : List (Vec n)), (∀ y ∈ L, ∀ j, ht (y j) ≤ B.H) →
      ∀ x ∈ L.map (projF G V), ∀ j, ht (x j) ≤ projHt n B.W H' := by
    intro V hV hVh L hL x hx j
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ht_projF_le_projHt hV hG' (fun v hv j => (hVh v hv j).trans (le_max_left _ _))
      (fun j => (hL y hy j).trans (le_max_left _ _)) j
  have hP₁ := hP fr.B₁ hfr.B₁_len hfr.B₁
  have hP₂ := hP fr.B₂ hfr.B₂_len hfr.B₂
  -- the slices of the source labels
  have hS : ∀ a ∈ AsmCoW.labsY G fr T',
      (AsmPhaseW.SecondW.srcCode G fr T').time w () a ≤ sliceBound n n' B.W B.A B.K H'
        (keysHt B.W (sliceHt n B.W H') B.K) := by
    intro a ha
    have ha' : a ∈ T'.Y.map (projF G fr.B₁) := List.mem_dedup.1 ha
    show AsmPhaseW.SliceW.time (AsmPhaseW.getPCode n n' n) w (T'.Y.map (projF G fr.B₂))
      (T'.Y.map (projF G fr.B₁)) T' a ≤ _
    refine (sliceTime_le' hw (AsmPhaseW.getPCode n n' n) (B := B) (T := T') (H := H')
      (M := keysTimeBound n B.W B.K (keysHt B.W (sliceHt n B.W H') B.K) +
        pieceGetBound n B.A (keysHt B.W (sliceHt n B.W H') B.K) +
        tgtBound n n' B.W B.A (keysHt B.W (sliceHt n B.W H') B.K) + 60)
      (by rw [List.length_map]; exact hT.Y_len) (hP₂ T'.Y hT.Y) (hP₁ T'.Y hT.Y) (hP₁ T'.Y hT.Y a ha')
      (fun y hy => ?_) (fun y => length_getP_le hT y)).trans ?_
    · show AsmPhaseW.GetPW.time w T' y ≤ _
      have := getPTime_le hw hT hHu hy
      omega
    · unfold sliceBound
      omega
  -- the slices of the target labels
  have hZ : ∀ a ∈ AsmCoW.labsZ G fr T',
      (AsmPhaseW.SecondW.tgtCode G fr T').time w () a ≤ sliceBound n n' B.W B.A B.K H'
        (keysHt B.W (sliceHt n B.W H') B.K) := by
    intro a ha
    have ha' : a ∈ T'.Z.map (projF G fr.B₁) := List.mem_dedup.1 ha
    show AsmPhaseW.SliceW.time (AsmPhaseW.getPpCode n n' n') w (T'.Z.map (projF G fr.B₂))
      (T'.Z.map (projF G fr.B₁)) T' a ≤ _
    refine (sliceTime_le' hw (AsmPhaseW.getPpCode n n' n') (B := B) (T := T') (H := H')
      (M := keysTimeBound n B.W B.K (keysHt B.W (sliceHt n B.W H') B.K) +
        pieceGetBound n B.A (keysHt B.W (sliceHt n B.W H') B.K) +
        tgtBound n n' B.W B.A (keysHt B.W (sliceHt n B.W H') B.K) + 60)
      (by rw [List.length_map]; exact hT.Z_len) (hP₂ T'.Z hT.Z) (hP₁ T'.Z hT.Z) (hP₁ T'.Z hT.Z a ha')
      (fun y hy => ?_) (fun y => length_getP'_le hT y)).trans ?_
    · show AsmPhaseW.GetPpW.time w T' y ≤ _
      have := getPpTime_le hw hT hHu hy
      omega
    · unfold sliceBound
      omega
  have hlY : (AsmCoW.labsY G fr T').length ≤ B.A :=
    ((List.dedup_sublist _).length_le.trans (by rw [List.length_map])).trans hT.Y_len
  have hlZ : (AsmCoW.labsZ G fr T').length ≤ B.A :=
    ((List.dedup_sublist _).length_le.trans (by rw [List.length_map])).trans hT.Z_len
  have m₁ := mapTime_le (AsmPhaseW.SecondW.srcCode G fr T') w () hlY hS
  have m₂ := mapTime_le (AsmPhaseW.SecondW.tgtCode G fr T') w () hlZ hZ
  have t₁ := AsmPhaseW.TblArrW.time_mono htbl.1
  unfold AsmPhaseW.SecondW.time secondBound
  omega

/-- `secondBound` is polynomial in the size of its arguments (at `H := max H b₀`). -/
theorem secondBound_polyB :
    PolyB AsmArgs.size (fun a : AsmArgs => secondBound a.n a.n' a.W a.A a.K (max a.H a.b₀) a.X) := by
  have hn := logB_n.polyB
  have hn' := logB_n'.polyB
  have hW := logB_W.polyB
  have hA := polyB_A
  have hK := polyB_K
  have hH := polyB_H
  have hb := polyB_b₀
  have hX := polyB_X
  unfold secondBound sliceBound
  fun_prop

/-- `sliceHt n n (max H b₀) + 1 ≤ 2050 (asmBdSize n n' b₀ B + 1)^9` for `W = n`. -/
theorem sliceHt_add_one_le_asmBdSize {n n' b₀ : ℕ} {B : AsmBd} (hW : B.W = n) :
    sliceHt n B.W (max B.H b₀) + 1 ≤
      2050 * (SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B + 1) ^ 9 := by
  set S := SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B + 1 with hSdef
  have hn : n ≤ S := (n_le_asmBdSize n n' b₀ B).trans (Nat.le_succ _)
  have hH : max B.H b₀ + 1 ≤ S := by
    have := H_le_asmBdSize n n' b₀ B
    have := b₀_le_asmBdSize n n' b₀ B
    omega
  have hS : 1 ≤ S := by omega
  rw [hW]
  unfold sliceHt projHt
  have h₁ : n * n + n * n ≤ 2 * (S * S) := by nlinarith
  have h₂ : (n * n + n * n) ^ 4 ≤ (2 * (S * S)) ^ 4 := Nat.pow_le_pow_left h₁ 4
  have h₃ : (2 * (S * S)) ^ 4 = 16 * S ^ 8 := by ring
  have h₄ : 32 * (n * n + n * n) ^ 4 * (max B.H b₀ + 1) ≤ 32 * (16 * S ^ 8) * S := by
    rw [← h₃]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) hH
  have h₅ : S ≤ S ^ 9 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 9 := Nat.pow_le_pow_right hS (by norm_num)
  have h₆ : 32 * (16 * S ^ 8) * S = 512 * S ^ 9 := by ring
  have h₇ : max B.H b₀ ≤ S := by omega
  omega

/-- **The second calls in the form of the final theorem**: there are `A`, `e` such that at the
uniform bounds `B = FinalCompose.asmBdOf h cS a` of every instance `a`, every word size `w ≥ 2` and
all bounded data, `(h.phases SC).second.time w a.G fr T' tbl ≤ A (asmBdSize … + 1)^e`. -/
theorem second_le_asmBdSize (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (cS : ℕ) :
    ∃ A e : ℕ, ∀ (a : Instance) (w : ℕ), 2 ≤ w →
      ∀ (fr : AsmCoFrame a.n a.n') (T' : AsmTab a.n a.n') (tbl : AsmCoTable a.n a.n'),
        AsmFrameB (FinalCompose.asmBdOf h cS a) (LatticeCoW.hermiteOf h.O) fr →
        AsmTabB (FinalCompose.asmBdOf h cS a) T' → PairRowsB (FinalCompose.asmBdOf h cS a) tbl →
        (h.phases SC).second.time w a.G fr T' tbl ≤
          A * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt
            (FinalCompose.asmBdOf h cS a) + 1) ^ e := by
  obtain ⟨E, hE⟩ := keysHt_asmBd_le_size
  obtain ⟨A, e, hAe⟩ := le_asmBdSize_of_polyB secondBound_polyB 2050 (E + 9)
  refine ⟨A, e, fun a w hw fr T' tbl hfr hT htbl => ?_⟩
  set B := FinalCompose.asmBdOf h cS a with hB
  have h₁ : (h.phases SC).second.time w a.G fr T' tbl =
      AsmPhaseW.SecondW.time w a.G fr T' tbl := rfl
  have h₂ := secondTime_le hw a.ht_G_le_entryHt hfr hT htbl
  have hu := sliceHt_add_one_le_asmBdSize (n' := a.n') (b₀ := a.entryHt) (B := B) rfl
  have hX := hE cS h.BS.c a.n _ a.n' a.entryHt _ 2050 9 hu
  have h₃ := hAe a.n a.n' a.entryHt B _ hX
  rw [h₁]
  exact h₂.trans h₃

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
