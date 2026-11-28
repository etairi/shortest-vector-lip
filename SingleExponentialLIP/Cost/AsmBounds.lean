import SingleExponentialLIP.WordRAM.Machine.AsmCoW8
import SingleExponentialLIP.Cost.BlockHeights

/-!
# Lemma 18 on the word RAM: the phase hypotheses and the cost of one transition

`WordRAM/Machine/AsmCoW8.lean` builds the word-RAM code of the first-order assembly of indexed
point sets (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*, §5.2) from seven phase routines `Φ : AsmCoW.Phases BS PF MO HO`, and bounds its
time by `2 · asmCoNodes … · (B + 34) + fuel + 50` given a bound `B` on every executed transition
(`assemblyCodeOfPhases_time_le`). The transitions (`AsmCoW.startTime`, `AsmCoW.resumeTime`) charge
the phases at the data of the coroutine `asmCo`: the instances, the frames, the relabeled nodes,
the first calls, the completed tables of first-call answers and the second-call answers.

This module states the hypotheses on the seven phase times at data of bounded size and height, and
bounds every transition of an executed node by an explicit `asmStepBound`. No statement of the
paper is proved here; the bounds of the data that occur are the subject of `Cost/AsmBounds2.lean`
and its continuations.

## Main definitions (namespace `WordRAM.AsmBounds`)

* `AsmBd`: uniform bounds (label dimension `W`, counts `A`, pending maps `K`, generators `NG`,
  transversal `NR`, heights `H`, coset ranks `CD` and generators `CG`).
* The bounded data: `VecB`, `GLB`, `CosetB`, `AnsB`, `PieceTabB`, `PairRowsB`, `TgtTabB`,
  `PairTabB`, `KeyB`, `KeysB`, **`AsmTabB`** (an instance `AsmTab` with all its tables and pending
  maps bounded), **`AsmFrameB`** (a frame `AsmCoFrame`: the node, Lemma 16's transversal and the
  inverses of its elements, the child bases, the restricted generators, `spanBasis HO X`).
* **`AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM`**: the seven phase times at bounded data.
* **`AsmNodeB G HO B fr f`**: the bounded data of one split node with frame `fr` whose requests
  are answered by `f`: the frame, the relabeled nodes, the label pairs and first calls, the
  completed tables, the second-call answers.
* `pairBd`, `advBd`, `nextBd`, `startBd`, `resumeBd`, **`asmStepBound B BP BL BF BN B1 B2 BM`**.

## Main results

* `advTime_le` (the table loop over at most `A²` label pairs), `nextTime_le` (the transversal
  loop).
* **`startTime_le_of_node`**: the first transition on a bounded instance is at most `startBd`.
* **`resumeTime_le_of_node`**: every resumption in the run of a node meeting `AsmNodeB` is at most
  `resumeBd`, by induction over the run of the coroutine (the rows stored so far are those of the
  completed table, the answers stored so far those of the earlier transversal elements).
-/

namespace SingleExponentialLIP.WordRAM.AsmBounds

open Algorithm AsmCoW

variable {n n' : ℕ}

/-! ### Uniform bounds on the data of the assembly -/

/-- **Uniform bounds on the data of the assembly** (Lemma 18). -/
structure AsmBd where
  /-- Label dimensions, lengths of the child bases and of `spanBasis X`, ranks of label cosets. -/
  W : ℕ
  /-- Labels, entries of the piece tables, points per piece; `A²` rows per pair table. -/
  A : ℕ
  /-- Lengths of the lists of pending maps. -/
  K : ℕ
  /-- Generators of a label group. -/
  NG : ℕ
  /-- Elements of Lemma 16's transversal (and second-call answers of a node). -/
  NR : ℕ
  /-- Heights of all rational entries. -/
  H : ℕ
  /-- Ranks of the pair cosets and of the answers. -/
  CD : ℕ
  /-- Generators of the pair cosets and of the answers. -/
  CG : ℕ

/-- A vector with entries of height at most `B.H`. -/
def VecB (B : AsmBd) {k : ℕ} (v : Vec k) : Prop :=
  ∀ i, ht (v i) ≤ B.H

/-- An integer matrix with entries of height at most `B.H`. -/
def GLB (B : AsmBd) {d : ℕ} (g : GL (Fin d) ℤ) : Prop :=
  ∀ i j, ht (g.1 i j : ℚ) ≤ B.H

/-- A compact coset of rank at most `B.CD`, with at most `B.CG` generators and height at most
`B.H`. -/
def CosetB (B : AsmBd) (C : CosetF n n') : Prop :=
  C.d ≤ B.CD ∧ C.gens.length ≤ B.CG ∧ htCoset C ≤ B.H

/-- An answer (an optional compact coset): `none` or a coset meeting `CosetB`. -/
def AnsB (B : AsmBd) (a : Option (CosetF n n')) : Prop :=
  ∀ C, a = some C → CosetB B C

/-- A table of pieces: at most `A` entries, bounded keys, at most `A` bounded points per piece. -/
def PieceTabB (B : AsmBd) {k l : ℕ} (t : List (Vec k × List (Vec l))) : Prop :=
  t.length ≤ B.A ∧ ∀ e ∈ t, VecB B e.1 ∧ e.2.length ≤ B.A ∧ ∀ x ∈ e.2, VecB B x

/-- A table of pair cosets: at most `A²` rows, bounded keys and bounded answers. -/
def PairRowsB (B : AsmBd) {k l : ℕ} (t : List ((Vec k × Vec l) × Option (CosetF n n'))) :
    Prop :=
  t.length ≤ B.A * B.A ∧ ∀ e ∈ t, VecB B e.1.1 ∧ VecB B e.1.2 ∧ AnsB B e.2

/-- The target pieces (`AsmTgtTab`): a bounded piece table, and for `tgt d s r t` also `d ≤ W` and
bounded bases `s`, `r`. -/
def TgtTabB (B : AsmBd) : AsmTgtTab n n' → Prop
  | .src t => PieceTabB B t
  | .tgt d s r t => d ≤ B.W ∧ (∀ i, VecB B (s i)) ∧ (∀ i, VecB B (r i)) ∧ PieceTabB B t

/-- The pair cosets (`AsmPairTab`): a bounded pair table, and for `tgt d s r t` also `d ≤ W` and
bounded bases `s`, `r`. -/
def PairTabB (B : AsmBd) : AsmPairTab n n' → Prop
  | .src t => PairRowsB B t
  | .tgt d s r t => d ≤ B.W ∧ (∀ i, VecB B (s i)) ∧ (∀ i, VecB B (r i)) ∧ PairRowsB B t

/-- A pending map: a bounded translation, or a label map with `d ≤ W`, a bounded basis and a
bounded matrix. -/
def KeyB (B : AsmBd) : AsmKey n → Prop
  | .shift a => VecB B a
  | .act d basis g => d ≤ B.W ∧ (∀ i, VecB B (basis i)) ∧ GLB B g

/-- A list of at most `K` bounded pending maps. -/
def KeysB (B : AsmBd) (ks : List (AsmKey n)) : Prop :=
  ks.length ≤ B.K ∧ ∀ k ∈ ks, KeyB B k

/-- **A bounded instance of Lemma 18** (`AsmTab`): label dimension, label basis, generators, labels,
the three tables and the pending maps all within the bounds `B`. -/
structure AsmTabB (B : AsmBd) (T : AsmTab n n') : Prop where
  /-- The label dimension. -/
  w_le : T.w ≤ B.W
  /-- The label basis. -/
  basis : ∀ i, VecB B (T.basis i)
  /-- The number of generators. -/
  gens_len : T.gens.length ≤ B.NG
  /-- The generators. -/
  gens : ∀ g ∈ T.gens, GLB B g
  /-- The number of source labels. -/
  Y_len : T.Y.length ≤ B.A
  /-- The source labels. -/
  Y : ∀ y ∈ T.Y, VecB B y
  /-- The number of target labels. -/
  Z_len : T.Z.length ≤ B.A
  /-- The target labels. -/
  Z : ∀ z ∈ T.Z, VecB B z
  /-- The source pieces. -/
  P : PieceTabB B T.P
  /-- The target pieces. -/
  P' : TgtTabB B T.P'
  /-- The pair cosets. -/
  C : PairTabB B T.C
  /-- The pending maps of the source labels. -/
  keysY : KeysB B T.keysY
  /-- The pending maps of the target labels. -/
  keysZ : KeysB B T.keysZ

/-- **A bounded frame of a split node** (`AsmCoFrame`): the node, Lemma 16's transversal and the
inverses of its elements, the child bases, the restricted generators and the integral basis
`spanBasis HO X` of the points (the target of the rebase of the merge) within the bounds `B`. -/
structure AsmFrameB (B : AsmBd) (HO : HermiteOracle) (fr : AsmCoFrame n n') : Prop where
  /-- The node. -/
  node : AsmTabB B fr.node
  /-- The number of transversal elements. -/
  R_len : fr.R.length ≤ B.NR
  /-- The transversal elements and their inverses. -/
  R : ∀ t ∈ fr.R, GLB B t ∧ GLB B t⁻¹
  /-- The length of the basis of `M ∩ E₁`. -/
  B₁_len : fr.B₁.length ≤ B.W
  /-- The basis of `M ∩ E₁`. -/
  B₁ : ∀ v ∈ fr.B₁, VecB B v
  /-- The length of the basis of `M ∩ E₂`. -/
  B₂_len : fr.B₂.length ≤ B.W
  /-- The basis of `M ∩ E₂`. -/
  B₂ : ∀ v ∈ fr.B₂, VecB B v
  /-- The number of restricted generators on `E₁`. -/
  gens₁_len : fr.gens₁.length ≤ B.NG
  /-- The restricted generators on `E₁`. -/
  gens₁ : ∀ g ∈ fr.gens₁, GLB B g
  /-- The number of restricted generators on `E₂`. -/
  gens₂_len : fr.gens₂.length ≤ B.NG
  /-- The restricted generators on `E₂`. -/
  gens₂ : ∀ g ∈ fr.gens₂, GLB B g
  /-- The length of `spanBasis HO X`. -/
  span_len : (spanBasis HO fr.node.pts).length ≤ B.W
  /-- The vectors of `spanBasis HO X`. -/
  span : ∀ v ∈ spanBasis HO fr.node.pts, VecB B v

/-! ### The hypotheses on the phases -/

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

/-- **The phase times at bounded data** (the hypotheses discharged by the implementations of the
seven phases of `AsmCoW.Phases`): the points and counts of a bounded instance cost at most `BP`;
the leaf (`w ≤ 1`) at most `BL`; the frame (`w ≥ 2`, through Lemma 16) at most `BF`; the relabeled
node at most `BN`; a first call at most `B1`; a second call at most `B2`; the merge of a bounded
list of at most `NR` answers at most `BM`. -/
structure AsmPhaseTimeLe (Φ : Phases BS PF MO HO) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (B : AsmBd) (BP BL BF BN B1 B2 BM : ℕ) : Prop where
  /-- The points and their counts. -/
  pts : ∀ T : AsmTab n n', AsmTabB B T → Φ.pts.time w T ≤ BP
  /-- The leaf. -/
  leaf : ∀ T : AsmTab n n', AsmTabB B T → T.w ≤ 1 → Φ.leaf.time w G G' T ≤ BL
  /-- The frame of a split node. -/
  frame : ∀ T : AsmTab n n', AsmTabB B T → 2 ≤ T.w → Φ.frame.time w G T ≤ BF
  /-- The relabeled node and its pair data. -/
  node : ∀ (fr : AsmCoFrame n n') (t : GL (Fin fr.node.w) ℤ), AsmFrameB B HO fr → t ∈ fr.R →
    Φ.node.time w G fr t ≤ BN
  /-- A first call at a bounded label pair. -/
  first : ∀ (fr : AsmCoFrame n n') (T' : AsmTab n n') (q : Vec n × Vec n), AsmFrameB B HO fr →
    AsmTabB B T' → VecB B q.1 → VecB B q.2 → Φ.first.time w G fr T' q ≤ B1
  /-- A second call on a bounded table. -/
  second : ∀ (fr : AsmCoFrame n n') (T' : AsmTab n n') (tbl : AsmCoTable n n'),
    AsmFrameB B HO fr → AsmTabB B T' → PairRowsB B tbl → Φ.second.time w G fr T' tbl ≤ B2
  /-- The merge of at most `NR` bounded answers. -/
  merge : ∀ (S : List (Vec n)) (cands : List (Option (CosetF n n'))), S.length ≤ B.W →
    (∀ v ∈ S, VecB B v) → cands.length ≤ B.NR → (∀ a ∈ cands, AnsB B a) →
    Φ.merge.time w S cands ≤ BM

/-- **The bounded data of a split node** with frame `fr` whose requests are answered by `f`: the
frame; for every transversal element `t`, the relabeled node, the label pairs and their first
calls, the completed table of first-call answers, and the answer of the second call. -/
structure AsmNodeB (G : Matrix (Fin n) (Fin n) ℚ) (HO : HermiteOracle) (B : AsmBd)
    (fr : AsmCoFrame n n') (f : AsmTab n n' → Option (CosetF n n')) : Prop where
  /-- The frame. -/
  frame : AsmFrameB B HO fr
  /-- The relabeled nodes. -/
  relabel : ∀ t ∈ fr.R, AsmTabB B (fr.node.relabel t)
  /-- The label pairs and their first calls. -/
  first : ∀ t ∈ fr.R, ∀ q ∈ asmCoPairs G fr (fr.node.relabel t),
    VecB B q.1 ∧ VecB B q.2 ∧ AsmTabB B (asmCoFirstReq G fr (fr.node.relabel t) q)
  /-- The completed tables of first-call answers. -/
  table : ∀ t ∈ fr.R, PairRowsB B ((asmCoPairs G fr (fr.node.relabel t)).map fun p =>
    (p, asmTabFirst f (asmCoFirstReq G fr (fr.node.relabel t) p)))
  /-- The answers of the second calls. -/
  second : ∀ t ∈ fr.R, AnsB B (f (asmCoSecondOf G fr f t))

/-! ### The bounds of the transitions -/

/-- The bound of one label pair: the first call and the count of its points. -/
def pairBd (BP B1 : ℕ) : ℕ :=
  B1 + BP + 60

/-- The bound of the table loop of one transversal element (at most `A²` label pairs, then the
second call). -/
def advBd (A BP B1 B2 : ℕ) : ℕ :=
  A * A * (pairBd BP B1 + 60) + (B2 + A * A + 80)

/-- The bound of the transversal loop: the merge, or the next relabeled node and its table loop. -/
def nextBd (A BP BN B1 B2 BM : ℕ) : ℕ :=
  (BM + 60) + (BN + 80 + advBd A BP B1 B2)

/-- The bound of the first transition: the points, then the zero coset, the leaf, or the frame and
the transversal loop. -/
def startBd (A BP BL BF BN B1 B2 BM : ℕ) : ℕ :=
  BP + 100 + (60 + (BL + 40) + (BF + 40 + nextBd A BP BN B1 B2 BM))

/-- The bound of a resumption: after a first call the table loop, after a second call the
transversal loop. -/
def resumeBd (A NR BP BN B1 B2 BM : ℕ) : ℕ :=
  (100 + advBd A BP B1 B2) + (100 + NR + nextBd A BP BN B1 B2 BM)

/-- **The bound of every transition of the assembly** at the uniform bounds `B` and the phase
bounds `BP BL BF BN B1 B2 BM`. -/
def asmStepBound (B : AsmBd) (BP BL BF BN B1 B2 BM : ℕ) : ℕ :=
  startBd B.A BP BL BF BN B1 B2 BM + resumeBd B.A B.NR BP BN B1 B2 BM

/-- The row of the completed table at a label pair. -/
abbrev rowOf (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n')
    (f : AsmTab n n' → Option (CosetF n n')) (p : Vec n × Vec n) :
    (Vec n × Vec n) × Option (CosetF n n') :=
  (p, asmTabFirst f (asmCoFirstReq G fr T' p))

section Loops

variable (Φ : Phases BS PF MO HO) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)

/-- **The table loop** (`AsmCoW.advTime`), by induction over the remaining label pairs: if the rows
`tbl` stored so far are those of the completed table on the pairs before `rest`, every pair costs
at most `PC` and the second call on the completed table at most `Q2`, the loop costs at most
`|rest| (PC + 60) + (Q2 + |pairs| + 80)`. -/
theorem advTime_le (fr : AsmCoFrame n n') (T' : AsmTab n n')
    (f : AsmTab n n' → Option (CosetF n n')) {PC Q2 : ℕ}
    (hPC : ∀ q ∈ asmCoPairs G fr T', pairCost Φ w G fr T' q ≤ PC)
    (hQ2 : Φ.second.time w G fr T' ((asmCoPairs G fr T').map (rowOf G fr T' f)) ≤ Q2) :
    ∀ (rest pre : List (Vec n × Vec n)) (tbl : AsmCoTable n n'),
      asmCoPairs G fr T' = pre ++ rest → tbl.reverse = pre.map (rowOf G fr T' f) →
      advTime Φ w G fr T' tbl rest ≤
        rest.length * (PC + 60) + (Q2 + (asmCoPairs G fr T').length + 80)
  | [], pre, tbl, hp, ht => by
    rw [advTime_nil]
    rw [List.append_nil] at hp
    have e : tbl.reverse = (asmCoPairs G fr T').map (rowOf G fr T' f) := by rw [ht, hp]
    rw [e] at ⊢
    have hlen : tbl.length = (asmCoPairs G fr T').length := by
      have := congrArg List.length e
      rwa [List.length_reverse, List.length_map] at this
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    omega
  | q :: rest, pre, tbl, hp, ht => by
    rw [advTime_cons]
    have hqmem : q ∈ asmCoPairs G fr T' := by
      rw [hp]
      exact List.mem_append_right _ List.mem_cons_self
    have h₁ := hPC q hqmem
    have hlen : tbl.length ≤ (asmCoPairs G fr T').length := by
      have := congrArg List.length ht
      rw [List.length_reverse, List.length_map] at this
      rw [hp, List.length_append]
      omega
    have e : (q :: rest).length * (PC + 60) = rest.length * (PC + 60) + (PC + 60) := by
      rw [List.length_cons]
      ring
    rw [e]
    by_cases hq : asmCoTest G fr T' q = true
    · rw [ite_eq_left hq]
      omega
    · rw [ite_eq_right hq]
      have hq' : asmCoTest G fr T' q = false := by simpa using hq
      have ih := advTime_le fr T' f hPC hQ2 rest (pre ++ [q]) ((q, none) :: tbl)
        (by rw [hp, List.append_assoc]; rfl)
        (by rw [List.reverse_cons, ht, List.map_append, List.map_singleton, rowOf,
          asmTabFirst_of_asmCoTest_false G f fr T' hq'])
      omega

variable {G}

/-- The label pairs of a bounded completed table are at most `A²`. -/
theorem length_pairs_le_of_table {B : AsmBd} {fr : AsmCoFrame n n'} {T' : AsmTab n n'}
    {f : AsmTab n n' → Option (CosetF n n')}
    (h : PairRowsB B ((asmCoPairs G fr T').map (rowOf G fr T' f))) :
    (asmCoPairs G fr T').length ≤ B.A * B.A := by
  have := h.1
  rwa [List.length_map] at this

/-- **The table loop of a transversal element of a bounded node**, from any stored prefix: at most
`advBd A BP B1 B2`. -/
theorem advTime_le_advBd {G' : Matrix (Fin n') (Fin n') ℚ} {B : AsmBd}
    {BP BL BF BN B1 B2 BM : ℕ} (hΦ : AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM)
    {fr : AsmCoFrame n n'} {f : AsmTab n n' → Option (CosetF n n')} (hN : AsmNodeB G HO B fr f)
    {t : GL (Fin fr.node.w) ℤ} (ht : t ∈ fr.R) (rest pre : List (Vec n × Vec n))
    (tbl : AsmCoTable n n') (hp : asmCoPairs G fr (fr.node.relabel t) = pre ++ rest)
    (htbl : tbl.reverse = pre.map (rowOf G fr (fr.node.relabel t) f)) :
    advTime Φ w G fr (fr.node.relabel t) tbl rest ≤ advBd B.A BP B1 B2 := by
  have hPC : ∀ q ∈ asmCoPairs G fr (fr.node.relabel t),
      pairCost Φ w G fr (fr.node.relabel t) q ≤ pairBd BP B1 := by
    intro q hq
    obtain ⟨hq₁, hq₂, hreq⟩ := hN.first t ht q hq
    have h₁ := hΦ.first fr (fr.node.relabel t) q hN.frame (hN.relabel t ht) hq₁ hq₂
    have h₂ := hΦ.pts _ hreq
    unfold pairCost pairBd
    omega
  have hQ2 := hΦ.second fr (fr.node.relabel t) _ hN.frame (hN.relabel t ht) (hN.table t ht)
  have h := advTime_le Φ w G fr (fr.node.relabel t) f hPC hQ2 rest pre tbl hp htbl
  have hpairs := length_pairs_le_of_table (hN.table t ht)
  have hrest : rest.length ≤ B.A * B.A := by
    have := congrArg List.length hp
    rw [List.length_append] at this
    omega
  have h₃ : rest.length * (pairBd BP B1 + 60) ≤ B.A * B.A * (pairBd BP B1 + 60) :=
    Nat.mul_le_mul_right _ hrest
  unfold advBd
  omega

/-- **The transversal loop of a bounded node** (`AsmCoW.nextTime`): if the stored answers are those
of the second calls of the transversal elements before `ts`, the loop costs at most `nextBd`. -/
theorem nextTime_le {G' : Matrix (Fin n') (Fin n') ℚ} {B : AsmBd}
    {BP BL BF BN B1 B2 BM : ℕ} (hΦ : AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM)
    {fr : AsmCoFrame n n'} {f : AsmTab n n' → Option (CosetF n n')} (hN : AsmNodeB G HO B fr f)
    (ts : List (GL (Fin fr.node.w) ℤ)) (cands : List (Option (CosetF n n')))
    (h : ∃ pre, fr.R = pre ++ ts ∧ cands.reverse = pre.map fun t => f (asmCoSecondOf G fr f t)) :
    nextTime Φ w G fr ts cands ≤ nextBd B.A BP BN B1 B2 BM := by
  obtain ⟨pre, hR, hc⟩ := h
  cases ts with
  | nil =>
    show Φ.merge.time w (spanBasis HO fr.node.pts) cands.reverse + 60 ≤ _
    rw [List.append_nil] at hR
    have hlen : cands.reverse.length ≤ B.NR := by
      rw [hc, List.length_map, ← hR]
      exact hN.frame.R_len
    have hans : ∀ a ∈ cands.reverse, AnsB B a := by
      intro a ha
      rw [hc] at ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      exact hN.second t (hR ▸ ht)
    have := hΦ.merge _ _ hN.frame.span_len hN.frame.span hlen hans
    unfold nextBd
    omega
  | cons t ts =>
    show Φ.node.time w G fr t + 80 +
      advTime Φ w G fr (fr.node.relabel t) [] (asmCoPairs G fr (fr.node.relabel t)) ≤ _
    have ht : t ∈ fr.R := by
      rw [hR]
      exact List.mem_append_right _ List.mem_cons_self
    have h₁ := hΦ.node fr t hN.frame ht
    have h₂ := advTime_le_advBd Φ w hΦ hN ht (asmCoPairs G fr (fr.node.relabel t)) [] []
      rfl rfl
    unfold nextBd
    omega

end Loops

/-! ### The first transition -/

section Start

variable (Φ : Phases BS PF MO HO) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The first transition on a bounded instance** (`AsmCoW.startTime`): for a bounded instance
`T` whose frame meets `AsmNodeB` when `T` is a split node, at most `startBd`. -/
theorem startTime_le_of_node {B : AsmBd} {BP BL BF BN B1 B2 BM : ℕ}
    (hΦ : AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM) {T : AsmTab n n'}
    (hT : AsmTabB B T) {f : AsmTab n n' → Option (CosetF n n')}
    (hN : T.pts.dedup.length = T.pts'.dedup.length → T.pts.dedup.length ≠ 0 → 2 ≤ T.w →
      AsmNodeB G HO B (asmCoFrameOf BS HO G T) f) :
    startTime Φ w G G' T ≤ startBd B.A BP BL BF BN B1 B2 BM := by
  have hP := hΦ.pts T hT
  unfold startTime startBd
  by_cases h₁ : T.pts.dedup.length ≠ T.pts'.dedup.length
  · rw [ite_eq_left h₁]
    omega
  rw [ite_eq_right h₁]
  by_cases h₂ : T.pts.dedup.length = 0
  · rw [ite_eq_left h₂]
    omega
  rw [ite_eq_right h₂]
  by_cases h₃ : T.w ≤ 1
  · rw [ite_eq_left h₃]
    have := hΦ.leaf T hT h₃
    omega
  rw [ite_eq_right h₃]
  have hw : 2 ≤ T.w := by omega
  have hF := hΦ.frame T hT hw
  have hN' := hN (not_not.1 h₁) h₂ hw
  have hX := nextTime_le Φ w hΦ hN' (asmCoFrameOf BS HO G T).R [] ⟨[], rfl, rfl⟩
  omega

end Start

/-! ### The resumptions -/

section Resume

variable (Φ : Phases BS PF MO HO) (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The invariant of the table loop in the run of a node: the transversal elements before `t`
have stored their second-call answers, `T'` is the node relabeled by `t`, and the stored rows are
those of the completed table on the pairs before `rest`. -/
def AdvInv (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n')
    (f : AsmTab n n' → Option (CosetF n n')) (ts : List (GL (Fin fr.node.w) ℤ))
    (T' : AsmTab n n') (cands : List (Option (CosetF n n'))) (tbl : AsmCoTable n n')
    (rest : List (Vec n × Vec n)) : Prop :=
  ∃ (t : GL (Fin fr.node.w) ℤ) (preR : List (GL (Fin fr.node.w) ℤ)) (pre : List (Vec n × Vec n)),
    fr.R = preR ++ t :: ts ∧ T' = fr.node.relabel t ∧
      cands.reverse = preR.map (fun t => f (asmCoSecondOf G fr f t)) ∧
      asmCoPairs G fr T' = pre ++ rest ∧ tbl.reverse = pre.map (rowOf G fr T' f)

/-- The invariant of the transversal loop in the run of a node: the stored answers are those of the
second calls of the transversal elements before `ts`. -/
def NextInv (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n')
    (f : AsmTab n n' → Option (CosetF n n')) (ts : List (GL (Fin fr.node.w) ℤ))
    (cands : List (Option (CosetF n n'))) : Prop :=
  ∃ preR, fr.R = preR ++ ts ∧ cands.reverse = preR.map fun t => f (asmCoSecondOf G fr f t)

/-- **The resumptions in the run of a bounded node**, by induction over the run of the coroutine:
every suspension `(r, s)` met in the run of the table loop or of the transversal loop (under their
invariants) is resumed within `resumeBd` instructions. -/
theorem resume_le_aux {B : AsmBd} {BP BL BF BN B1 B2 BM : ℕ}
    (hΦ : AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM) {fr : AsmCoFrame n n'}
    {f : AsmTab n n' → Option (CosetF n n')} (hN : AsmNodeB G HO B fr f) :
    ∀ k : ℕ,
      (∀ (ts : List (GL (Fin fr.node.w) ℤ)) (T' : AsmTab n n')
        (cands : List (Option (CosetF n n'))) (tbl : AsmCoTable n n')
        (rest : List (Vec n × Vec n)), AdvInv G fr f ts T' cands tbl rest →
        ∀ p ∈ GYield.suspensions (asmCoResume MO HO G) f k (asmCoAdvance G fr ts T' cands tbl rest),
          resumeTime Φ w G p.2 (f p.1) ≤ resumeBd B.A B.NR BP BN B1 B2 BM) ∧
      (∀ (ts : List (GL (Fin fr.node.w) ℤ)) (cands : List (Option (CosetF n n'))),
        NextInv G fr f ts cands →
        ∀ p ∈ GYield.suspensions (asmCoResume MO HO G) f k (asmCoNext MO HO G fr ts cands),
          resumeTime Φ w G p.2 (f p.1) ≤ resumeBd B.A B.NR BP BN B1 B2 BM)
  | 0 => by
    have hz : ∀ y : GYield (AsmCoState n n') (AsmTab n n') (Option (CosetF n n')),
        GYield.suspensions (asmCoResume MO HO G) f 0 y = [] := by
      intro y
      cases y <;> rfl
    refine ⟨fun _ _ _ _ _ _ p hp => ?_, fun _ _ _ p hp => ?_⟩
    · rw [hz] at hp
      exact absurd hp List.not_mem_nil
    · rw [hz] at hp
      exact absurd hp List.not_mem_nil
  | k + 1 => by
    obtain ⟨ihA, ihN⟩ := resume_le_aux hΦ hN k
    -- the table loop at fuel `k + 1`, by induction over the remaining pairs
    have hA : ∀ (rest : List (Vec n × Vec n)) (ts : List (GL (Fin fr.node.w) ℤ))
        (T' : AsmTab n n') (cands : List (Option (CosetF n n'))) (tbl : AsmCoTable n n'),
        AdvInv G fr f ts T' cands tbl rest →
        ∀ p ∈ GYield.suspensions (asmCoResume MO HO G) f (k + 1)
          (asmCoAdvance G fr ts T' cands tbl rest),
          resumeTime Φ w G p.2 (f p.1) ≤ resumeBd B.A B.NR BP BN B1 B2 BM := by
      intro rest
      induction rest with
      | nil =>
        intro ts T' cands tbl hinv p hp
        obtain ⟨t, preR, pre, hR, hT', hc, hpairs, htbl⟩ := hinv
        subst hT'
        rw [List.append_nil] at hpairs
        have htbl' : tbl.reverse = (asmCoPairs G fr (fr.node.relabel t)).map
            (rowOf G fr (fr.node.relabel t) f) := by rw [htbl, hpairs]
        have hsec : asmCoSecondReq G fr (fr.node.relabel t) tbl.reverse =
            asmCoSecondOf G fr f t := by
          rw [htbl']
          rfl
        rw [asmCoAdvance_nil, GYield.suspensions_succ_call, List.mem_cons] at hp
        have hnext : NextInv G fr f ts (f (asmCoSecondReq G fr (fr.node.relabel t)
            tbl.reverse) :: cands) := by
          refine ⟨preR ++ [t], by rw [hR, List.append_assoc]; rfl, ?_⟩
          rw [List.reverse_cons, hc, List.map_append, List.map_singleton, hsec]
        rcases hp with rfl | hp
        · -- the resumption of the second call: the transversal loop
          show 100 + cands.length + nextTime Φ w G fr ts
            (f (asmCoSecondReq G fr (fr.node.relabel t) tbl.reverse) :: cands) ≤ _
          have h₁ := nextTime_le Φ w hΦ hN ts _ hnext
          have h₂ : cands.length ≤ B.NR := by
            have e := congrArg List.length hc
            rw [List.length_reverse, List.length_map] at e
            have hRl := hN.frame.R_len
            rw [hR, List.length_append] at hRl
            omega
          unfold resumeBd
          omega
        · exact ihN ts _ hnext p hp
      | cons q rest ih =>
        intro ts T' cands tbl hinv p hp
        obtain ⟨t, preR, pre, hR, hT', hc, hpairs, htbl⟩ := hinv
        subst hT'
        have htR : t ∈ fr.R := by
          rw [hR]
          exact List.mem_append_right _ List.mem_cons_self
        by_cases hq : asmCoTest G fr (fr.node.relabel t) q = true
        · rw [asmCoAdvance_cons_of_true G fr ts (fr.node.relabel t) cands tbl rest hq,
            GYield.suspensions_succ_call, List.mem_cons] at hp
          have htbl' : ((q, f (asmCoFirstReq G fr (fr.node.relabel t) q)) :: tbl).reverse =
              (pre ++ [q]).map (rowOf G fr (fr.node.relabel t) f) := by
            rw [List.reverse_cons, htbl, List.map_append, List.map_singleton, rowOf,
              asmTabFirst_of_asmCoTest_true G f fr (fr.node.relabel t) hq]
          have hpairs' : asmCoPairs G fr (fr.node.relabel t) = (pre ++ [q]) ++ rest := by
            rw [hpairs, List.append_assoc]
            rfl
          rcases hp with rfl | hp
          · -- the resumption of a first call: the table loop
            show 100 + advTime Φ w G fr (fr.node.relabel t)
              ((q, f (asmCoFirstReq G fr (fr.node.relabel t) q)) :: tbl) rest ≤ _
            have h₁ := advTime_le_advBd Φ w hΦ hN htR rest (pre ++ [q]) _ hpairs' htbl'
            unfold resumeBd
            omega
          · exact ihA ts (fr.node.relabel t) cands _ rest
              ⟨t, preR, pre ++ [q], hR, rfl, hc, hpairs', htbl'⟩ p hp
        · have hq' : asmCoTest G fr (fr.node.relabel t) q = false := by simpa using hq
          rw [asmCoAdvance_cons_of_false G fr ts (fr.node.relabel t) cands tbl rest hq'] at hp
          refine ih ts (fr.node.relabel t) cands ((q, none) :: tbl)
            ⟨t, preR, pre ++ [q], hR, rfl, hc, by rw [hpairs, List.append_assoc]; rfl, ?_⟩ p hp
          rw [List.reverse_cons, htbl, List.map_append, List.map_singleton, rowOf,
            asmTabFirst_of_asmCoTest_false G f fr (fr.node.relabel t) hq']
    refine ⟨fun ts T' cands tbl rest hinv => hA rest ts T' cands tbl hinv, ?_⟩
    intro ts cands hinv p hp
    obtain ⟨preR, hR, hc⟩ := hinv
    cases ts with
    | nil =>
      rw [asmCoNext_nil, GYield.suspensions_done] at hp
      exact absurd hp List.not_mem_nil
    | cons t ts =>
      rw [asmCoNext_cons] at hp
      exact hA _ ts _ cands [] ⟨t, preR, [], hR, rfl, hc, rfl, rfl⟩ p hp

/-- **The resumptions of a bounded node** (`AsmCoW.resumeTime`): for an instance `T` whose frame
meets `AsmNodeB` (requests answered by `f`) when `T` is a split node, every suspension `(r, s)` of
the run of `asmCo` on `T` is resumed with the answer `f r` within `resumeBd` instructions. -/
theorem resumeTime_le_of_node {B : AsmBd} {BP BL BF BN B1 B2 BM : ℕ}
    (hΦ : AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM) {T : AsmTab n n'}
    {f : AsmTab n n' → Option (CosetF n n')}
    (hN : T.pts.dedup.length = T.pts'.dedup.length → T.pts.dedup.length ≠ 0 → 2 ≤ T.w →
      AsmNodeB G HO B (asmCoFrameOf BS HO G T) f) (k : ℕ) :
    ∀ p ∈ GYield.suspensions (asmCoResume MO HO G) f k (asmCoStart BS PF MO HO G G' T),
      resumeTime Φ w G p.2 (f p.1) ≤ resumeBd B.A B.NR BP BN B1 B2 BM := by
  intro p hp
  unfold asmCoStart at hp
  by_cases h₁ : T.pts.dedup.length ≠ T.pts'.dedup.length
  · rw [ite_eq_left h₁, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  rw [ite_eq_right h₁] at hp
  by_cases h₂ : T.pts.dedup.length = 0
  · rw [ite_eq_left h₂, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  rw [ite_eq_right h₂] at hp
  by_cases h₃ : T.w ≤ 1
  · rw [ite_eq_left h₃, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil
  rw [ite_eq_right h₃] at hp
  have hN' := hN (not_not.1 h₁) h₂ (by omega)
  exact (resume_le_aux Φ w hΦ hN' k).2 _ [] ⟨[], by rw [List.nil_append], rfl⟩ p hp

end Resume

/-- The first transition is within `asmStepBound`. -/
theorem startBd_le_asmStepBound (B : AsmBd) (BP BL BF BN B1 B2 BM : ℕ) :
    startBd B.A BP BL BF BN B1 B2 BM ≤ asmStepBound B BP BL BF BN B1 B2 BM :=
  Nat.le_add_right _ _

/-- The resumptions are within `asmStepBound`. -/
theorem resumeBd_le_asmStepBound (B : AsmBd) (BP BL BF BN B1 B2 BM : ℕ) :
    resumeBd B.A B.NR BP BN B1 B2 BM ≤ asmStepBound B BP BL BF BN B1 B2 BM :=
  Nat.le_add_left _ _

end SingleExponentialLIP.WordRAM.AsmBounds
