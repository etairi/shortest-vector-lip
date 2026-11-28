import SingleExponentialLIP.Cost.AsmPhaseTimesSecond
import SingleExponentialLIP.Cost.ShellStepBounds2
import SingleExponentialLIP.Cost.Step5Bounds

/-!
# The phases of Lemma 18's assembly: the leaf, up to the gluing and the merge

At a leaf (`w ≤ 1`) the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) glues, for the identity and
each generator `g` of the label group, the pieces `(P_y, P'_{g y}, C_{y, g y})` over the source
labels (Lemma 5, `GlueW.GlueFoldW`) and merges the candidates (`AsmPhaseW.leafCodeOf`,
`LeafW.time`, with the candidate cost `CandW.time`). This file bounds everything except the gluing
(`GlueW.GlueFoldW.time`, `alloc`) and the merge (`MergeCoreW.time`): the preparation (`LeafPrepW`),
the label test (`LeafEqW`: the images of the labels and two membership tests), the piece and pair
lookups of the candidates (through the pending maps) and the integral basis of the points
(`SpanBasisW`, the [KB79] code's cited bound); it also bounds the data of the candidate gluings
(the pieces and the pair cosets). No numbered statement of the paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `leafHt`, `leafPrepTime_le`, `leafEqBound`, **`leafEqTime_le`**, `candPartBound`,
  **`candTime_le`** (the candidate of a label map, plus its gluing).
* The candidate pieces: `length_candP_le`, `ht_candP_le`, `length_candP'_le`, `ht_candP'_le`,
  **`candC_cosetBd`** (`Step5Bounds.CosetBd B.CD B.CG B.H`).
* **`leafTime_le`**: the leaf at the uniform bounds, with the candidates at most `M` and the merge
  term `MergeCoreW.time` kept.
* `ht_one_le`: the identity of `GL_d(ℤ)` has entries of height at most `2`.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm WordRAM.AsmBounds

variable {n n' : ℕ}

/-! ### Preparation and the label test -/

section Prep

variable {B : AsmBd} {T : AsmTab n n'}

/-- **The preparation of the leaf** (`LeafPrepW`: the identity matrix and the list `1 :: gens`). -/
theorem leafPrepTime_le (hT : AsmTabB B T) :
    AsmPhaseW.LeafPrepW.time T ≤
      GLOneW.time B.W + GLOneW.alloc B.W + AsmPhaseW.ConsW.time B.NG + 30 := by
  have h₁ := GLOneW.time_mono hT.w_le
  have h₂ := GLOneW.alloc_mono hT.w_le
  have h₃ := AsmPhaseW.ConsW.time_mono hT.gens_len
  unfold AsmPhaseW.LeafPrepW.time
  omega

/-- The identity of `GL_d(ℤ)` has entries of height at most `2`. -/
theorem ht_one_le {d : ℕ} (i j : Fin d) : ht (((1 : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i j : ℚ) ≤ 2 := by
  rw [Units.val_one, Matrix.one_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    have : ht ((1 : ℤ) : ℚ) = 2 := by
      rw [ht_intCast]
      decide
    omega
  · rw [ite_eq_right hij]
    simp [ht_zero]

/-- **The heights of the labels and of their images** under a label map of rank at most `W`, all
data of height at most `H`. -/
def leafHt (W H : ℕ) : ℕ :=
  max H (AsmBounds.asmActHt W H H)

/-- `leafHt` is monotone. -/
@[gcongr] theorem leafHt_mono {W W' H H' : ℕ} (hW : W ≤ W') (hH : H ≤ H') :
    leafHt W H ≤ leafHt W' H' := by
  unfold leafHt; gcongr

/-- `leafHt` is polynomial. -/
@[fun_prop]
theorem leafHt_polyB {α : Type*} {sz : SizeFun α} {W H : α → ℕ} (hW : PolyB sz W)
    (hH : PolyB sz H) : PolyB sz (fun x => leafHt (W x) (H x)) := by
  unfold leafHt; fun_prop

/-- The image of a label of a bounded instance under a label map of height at most `H ≥ B.H`. -/
theorem ht_actF_label_le (hT : AsmTabB B T) {g : GL (Fin T.w) ℤ} {H : ℕ} (hH : B.H ≤ H)
    (hg : ∀ i j, ht (g.1 i j : ℚ) ≤ H) {y : Vec n} (hy : ∀ i, ht (y i) ≤ H) (i : Fin n) :
    ht (AsmPhaseW.actF T.basis g y i) ≤ leafHt B.W H :=
  ((ht_actF_le hT.w_le (fun i k => (hT.basis i k).trans hH) hg hy i).trans
    (AsmBounds.asmActHt_mono le_rfl (max_le le_rfl le_rfl) le_rfl)).trans (le_max_right _ _)

/-- **The uniform bound of the label test of a candidate** (`LeafEqW`): the images of at most `A`
labels and two membership tests between at most `A` labels. -/
def leafEqBound (n W A H : ℕ) : ℕ :=
  actListBound n W A H H + 2 * (A * (A * (keySliceBound n A (leafHt W H) + 20) + 50) + 40) + 80

/-- `leafEqBound` is monotone. -/
@[gcongr] theorem leafEqBound_mono {n₁ n₂ W W' A A' H H' : ℕ} (hn : n₁ ≤ n₂) (hW : W ≤ W')
    (hA : A ≤ A') (hH : H ≤ H') : leafEqBound n₁ W A H ≤ leafEqBound n₂ W' A' H' := by
  unfold leafEqBound; gcongr

/-- **The label test of a candidate at the uniform bound**: for a bounded instance, a label map of
height at most `H ≥ B.H` and every word size `w ≥ 2`, `LeafEqW.time w T g ≤ leafEqBound n B.W B.A H`. -/
theorem leafEqTime_le {w : ℕ} (hw : 2 ≤ w) (hT : AsmTabB B T) {g : GL (Fin T.w) ℤ} {H : ℕ}
    (hH : B.H ≤ H) (hg : ∀ i j, ht (g.1 i j : ℚ) ≤ H) :
    AsmPhaseW.LeafEqW.time w T g ≤ leafEqBound n B.W B.A H := by
  have hY : ∀ y ∈ T.Y, ∀ i, ht (y i) ≤ H := fun y hy i => (hT.Y y hy i).trans hH
  have hZ : ∀ z ∈ T.Z, ∀ i, ht (z i) ≤ leafHt B.W H := fun z hz i =>
    ((hT.Z z hz i).trans hH).trans (le_max_left _ _)
  have hI : ∀ x ∈ T.Y.map (AsmPhaseW.actF T.basis g), ∀ i, ht (x i) ≤ leafHt B.W H := by
    intro x hx i
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ht_actF_label_le hT hH hg (hY y hy) i
  have hlI : (T.Y.map (AsmPhaseW.actF T.basis g)).length ≤ B.A := by
    rw [List.length_map]; exact hT.Y_len
  have h₁ := actListTime_le hT.w_le (fun i k => (hT.basis i k).trans hH) hg hT.Y_len hY
  have h₂ := mapTime_le (AsmPhaseW.notMemCode n) w T.Z hlI (M := keySliceBound n B.A (leafHt B.W H) + 20)
    fun a ha => notMemTime_le hw hT.Z_len hZ (hI a ha)
  have h₃ := mapTime_le (AsmPhaseW.notMemCode n) w (T.Y.map (AsmPhaseW.actF T.basis g)) hT.Z_len
    (M := keySliceBound n B.A (leafHt B.W H) + 20) fun a ha => notMemTime_le hw hlI hI (hZ a ha)
  unfold AsmPhaseW.LeafEqW.time leafEqBound
  omega

end Prep

/-! ### The candidate of a label map -/

section Cand

variable {B : AsmBd} {T : AsmTab n n'}

/-- **The uniform bound of a candidate besides its gluing** (`CandW.time` without
`GlueFoldW.time`, `GlueFoldW.alloc`): the label test, the piece lookups at the labels and at their
images, the pairs and the pair-coset lookups. -/
def candPartBound (n n' W A K H X : ℕ) : ℕ :=
  leafEqBound n W A H + (A * (A * (keysTimeBound n W K X + pieceGetBound n A X + 40) + 50) + 40) +
    (A * (A * (keysTimeBound n W K X + tgtBound n n' W A X + 60) + 50) + 40) +
    AsmPhaseW.ZipW.time A +
    (A * (A * (2 * keysTimeBound n W K X + pairTabBound n n' W (A * A) X + 80) + 50) + 40) + 150

/-- `candPartBound` is monotone. -/
@[gcongr] theorem candPartBound_mono {n₁ n₂ m₁ m₂ W W' A A' K K' H H' X X' : ℕ} (hn : n₁ ≤ n₂)
    (hm : m₁ ≤ m₂) (hW : W ≤ W') (hA : A ≤ A') (hK : K ≤ K') (hH : H ≤ H') (hX : X ≤ X') :
    candPartBound n₁ m₁ W A K H X ≤ candPartBound n₂ m₂ W' A' K' H' X' := by
  unfold candPartBound; gcongr

/-- `candPartBound` is polynomial. -/
@[fun_prop]
theorem candPartBound_polyB {α : Type*} {sz : SizeFun α} {n n' W A K H X : α → ℕ}
    (hn : PolyB sz n) (hn' : PolyB sz n') (hW : PolyB sz W) (hA : PolyB sz A) (hK : PolyB sz K)
    (hH : PolyB sz H) (hX : PolyB sz X) :
    PolyB sz (fun x => candPartBound (n x) (n' x) (W x) (A x) (K x) (H x) (X x)) := by
  unfold candPartBound leafEqBound; fun_prop

/-- **The candidate of a label map at the uniform bound, besides its gluing**: for a bounded
instance, a label map `g` of height at most `H ≥ B.H` and every word size `w ≥ 2`,
`CandW.time K (getCCode n n' n) w G G' T g ≤ candPartBound n n' B.W B.A B.K H X + GlueFoldW.time … +
GlueFoldW.alloc …` with `X = keysHt B.W (leafHt B.W H) B.K`. -/
theorem candTime_le {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (hT : AsmTabB B T)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {g : GL (Fin T.w) ℤ} {H : ℕ}
    (hH : B.H ≤ H) (hg : ∀ i j, ht (g.1 i j : ℚ) ≤ H) :
    AsmPhaseW.CandW.time K (AsmPhaseW.getCCode n n' n) w G G' T g ≤
      candPartBound n n' B.W B.A B.K H (keysHt B.W (leafHt B.W H) B.K) +
        GlueW.GlueFoldW.time K w G G' (AsmPhaseW.candP T) (AsmPhaseW.candP' T g)
          (AsmPhaseW.candC T g) +
        GlueW.GlueFoldW.alloc K w G G' (AsmPhaseW.candP T) (AsmPhaseW.candP' T g)
          (AsmPhaseW.candC T g) := by
  have hHL : B.H ≤ leafHt B.W H := hH.trans (le_max_left _ _)
  have hYL : ∀ y ∈ T.Y, ∀ i, ht (y i) ≤ leafHt B.W H := fun y hy i =>
    ((hT.Y y hy i).trans hH).trans (le_max_left _ _)
  have hI : ∀ x ∈ T.Y.map (AsmPhaseW.actF T.basis g), ∀ i, ht (x i) ≤ leafHt B.W H := by
    intro x hx i
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ht_actF_label_le hT hH hg (fun i => (hT.Y y hy i).trans hH) i
  have hlI : (T.Y.map (AsmPhaseW.actF T.basis g)).length ≤ B.A := by
    rw [List.length_map]; exact hT.Y_len
  have hX₁ : keysHt B.W B.H B.K ≤ keysHt B.W (leafHt B.W H) B.K :=
    keysHt_mono le_rfl hHL B.K
  have h₀ := leafEqTime_le hw hT hH hg
  have h₁ := mapTime_le (AsmPhaseW.getPCode n n' n) w T hT.Y_len
    (M := keysTimeBound n B.W B.K (keysHt B.W (leafHt B.W H) B.K) +
      pieceGetBound n B.A (keysHt B.W (leafHt B.W H) B.K) + 40)
    fun y hy => (getPTime_le hw hT hHL (hYL y hy)).trans le_rfl
  have h₂ := mapTime_le (AsmPhaseW.getPpCode n n' n') w T hlI
    (M := keysTimeBound n B.W B.K (keysHt B.W (leafHt B.W H) B.K) +
      tgtBound n n' B.W B.A (keysHt B.W (leafHt B.W H) B.K) + 60)
    fun z hz => getPpTime_le hw hT hHL (hI z hz)
  have hzl : (T.Y.zip (T.Y.map (AsmPhaseW.actF T.basis g))).length ≤ B.A := by
    rw [List.length_zip]; exact (min_le_left _ _).trans hT.Y_len
  have h₃ := mapTime_le (AsmPhaseW.getCCode n n' n) w T hzl
    (M := 2 * keysTimeBound n B.W B.K (keysHt B.W (leafHt B.W H) B.K) +
      pairTabBound n n' B.W (B.A * B.A) (keysHt B.W (leafHt B.W H) B.K) + 80)
    fun yz hyz => getCTime_le hw hT hHL (hYL _ (List.of_mem_zip hyz).1)
      (hI _ (List.of_mem_zip hyz).2)
  have h₄ := AsmPhaseW.ZipW.time_mono hT.Y_len
  unfold AsmPhaseW.CandW.time candPartBound
  omega

/-- The source pieces of the candidates have at most `B.A` vectors. -/
theorem length_candP_le (hT : AsmTabB B T) (i : Fin T.Y.length) :
    (AsmPhaseW.candP T i).length ≤ B.A :=
  length_getP_le hT _

/-- The vectors of the source pieces of the candidates have height at most `B.H`. -/
theorem ht_candP_le (hT : AsmTabB B T) (i : Fin T.Y.length) :
    ∀ x ∈ AsmPhaseW.candP T i, ∀ j, ht (x j) ≤ B.H :=
  ht_getP_le hT _

/-- The target pieces of the candidates have at most `B.A` vectors. -/
theorem length_candP'_le (hT : AsmTabB B T) (g : GL (Fin T.w) ℤ) (i : Fin T.Y.length) :
    (AsmPhaseW.candP' T g i).length ≤ B.A :=
  length_getP'_le hT _

/-- The vectors of the target pieces of the candidates have height at most `B.H`. -/
theorem ht_candP'_le (hT : AsmTabB B T) (g : GL (Fin T.w) ℤ) (i : Fin T.Y.length) :
    ∀ x ∈ AsmPhaseW.candP' T g i, ∀ j, ht (x j) ≤ B.H :=
  ht_getP'_le hT _

/-- A value found by `List.lookup` is the value of an entry of the list. -/
private theorem exists_mem_of_lookup_eq_some' {α β : Type*} [BEq α] :
    ∀ {t : List (α × β)} {a : α} {b : β}, t.lookup a = some b → ∃ e ∈ t, e.2 = b
  | [], _, _, h => by simp at h
  | (x, y) :: t, a, b, h => by
    rw [List.lookup_cons] at h
    cases hax : (a == x) with
    | true =>
      rw [hax] at h
      exact ⟨(x, y), List.mem_cons_self, Option.some.inj h⟩
    | false =>
      rw [hax] at h
      obtain ⟨e, he, rfl⟩ := exists_mem_of_lookup_eq_some' h
      exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩

/-- **The pair cosets of a bounded instance** are bounded: `T.getC y z = some c` gives
`CosetBd B.CD B.CG B.H c`. -/
theorem getC_cosetBd (hT : AsmTabB B T) {y z : Vec n} {c : CosetF n n'}
    (hc : T.getC y z = some c) : Step5Bounds.CosetBd B.CD B.CG B.H c := by
  unfold AsmTab.getC at hc
  have h := hT.C
  generalize T.C = tb at h hc
  have key : ∀ {k : ℕ} {t : List ((Vec n × Vec k) × Option (CosetF n n'))}, PairRowsB B t →
      (∃ e ∈ t, e.2 = some c) → Step5Bounds.CosetBd B.CD B.CG B.H c := by
    intro k t ht ⟨e, he, hec⟩
    obtain ⟨h₁, h₂, h₃⟩ := (ht.2 e he).2.2 c hec
    exact ⟨h₁, h₂, h₃⟩
  cases tb with
  | src t =>
    refine key h ?_
    change ((t.find? fun e => e.1 = (asmKeys T.keysY y, asmKeys T.keysZ z)).bind Prod.snd) =
      some c at hc
    obtain ⟨e, he, hec⟩ := Option.bind_eq_some_iff.1 hc
    exact ⟨e, List.mem_of_find?_eq_some he, hec⟩
  | tgt d s r t =>
    refine key h.2.2.2 ?_
    change (t.lookup (asmKeys T.keysY y, (linApplyF s r (asmKeys T.keysZ z)).getD 0)).getD none =
      some c at hc
    rcases hl : t.lookup (asmKeys T.keysY y, (linApplyF s r (asmKeys T.keysZ z)).getD 0) with
      _ | o
    · rw [hl] at hc
      simp at hc
    · rw [hl, Option.getD_some] at hc
      obtain ⟨e, he, rfl⟩ := exists_mem_of_lookup_eq_some' hl
      exact ⟨e, he, hc⟩

/-- **The pair cosets of the candidates are bounded** (`Step5Bounds.CosetBd B.CD B.CG B.H`). -/
theorem candC_cosetBd (hT : AsmTabB B T) (g : GL (Fin T.w) ℤ) (i : Fin T.Y.length)
    {c : CosetF n n'} (hc : AsmPhaseW.candC T g i = some c) :
    Step5Bounds.CosetBd B.CD B.CG B.H c :=
  getC_cosetBd hT hc

end Cand

/-! ### The leaf -/

section Leaf

variable {B : AsmBd} {T : AsmTab n n'}

/-- **The leaf at the uniform bounds, up to the merge**: for a bounded instance, candidate costs
at most `M` for the label maps `1 :: T.gens`, and every word size `w ≥ 2`, `LeafW.time` is at most
the preparation, `(B.NG + 1) ((B.NG + 1) M + 50) + 40` for the candidates, the integral basis of the
points (`spanTimeBound`, `spanAllocBound` at `B.A²` points of height `B.H`) and the merge term
`MergeCoreW.time`. -/
theorem leafTime_le {O : SquareHNFOracle} {MO : MembershipOracle} (CH : SquareHNFCode O)
    (MC : MembershipCode MO) (PF : PointFilter) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (hT : AsmTabB B T) {ct : GL (Fin T.w) ℤ → ℕ} {M : ℕ}
    (hct : ∀ g ∈ (1 :: T.gens), ct g ≤ M) :
    AsmPhaseW.LeafW.time CH MC PF w G G' T ct ≤
      (GLOneW.time B.W + GLOneW.alloc B.W + AsmPhaseW.ConsW.time B.NG + 30) +
        ((B.NG + 1) * ((B.NG + 1) * M + 50) + 40) +
        ShellStepBounds.spanTimeBound CH.c n (B.A * B.A) B.H +
        ShellStepBounds.spanAllocBound CH.c n (B.A * B.A) B.H +
        AsmPhaseW.MergeCoreW.time MC w (spanBasis (LatticeCoW.hermiteOf O) T.pts)
          ((1 :: T.gens).map (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T)) + 40 := by
  have h₀ := leafPrepTime_le hT
  have hl : (1 :: T.gens).length ≤ B.NG + 1 := by
    rw [List.length_cons]; exact Nat.succ_le_succ hT.gens_len
  have h₁ : AsmPhaseW.LeafW.mapTime ct (1 :: T.gens) ≤ (B.NG + 1) * ((B.NG + 1) * M + 50) + 40 := by
    unfold AsmPhaseW.LeafW.mapTime
    have hs : ((1 :: T.gens).map ct).sum ≤ (B.NG + 1) * M := by
      calc ((1 :: T.gens).map ct).sum ≤ ((1 :: T.gens).map fun _ => M).sum :=
            List.sum_le_sum fun g hg => hct g hg
        _ = (1 :: T.gens).length * M := by rw [List.map_const', List.sum_replicate, smul_eq_mul]
        _ ≤ (B.NG + 1) * M := Nat.mul_le_mul_right _ hl
    have := Nat.mul_le_mul hl (Nat.add_le_add_right hs 50)
    omega
  have hp : T.pts.length ≤ B.A * B.A :=
    length_flatMap_le hT.Y_len fun y _ => length_getP_le hT y
  have hph : ∀ x ∈ T.pts, ∀ j, ht (x j) ≤ B.H := fun x hx j => by
    obtain ⟨y, -, hxy⟩ := List.mem_flatMap.1 hx
    exact ht_getP_le hT y x hxy j
  have h₂ := ShellStepBounds.spanTime_le_bound CH hp hph
  have h₃ := ShellStepBounds.spanAlloc_le_bound CH hp hph
  unfold AsmPhaseW.LeafW.time
  omega

end Leaf

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
