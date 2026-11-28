import SingleExponentialLIP.WordRAM.Machine.AsmCoW2

/-!
# Lemma 18 on the word RAM: bounds, invariants and the rows of the table loop

Continuation of `AsmCoW2.lean` (the transitions of the coroutine `asmCo BS PF MO HO G G'` of
`Algorithm/AssemblyCo.lean` on the word RAM, Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*); no numbered statement of the paper
is proved here.

* **Bounds** (Level F, by the recursions of the coroutine): `pairCost` (a first call and its test),
  `advTime` (the table loop `asmCoAdvance`), `nextTime` (the transversal loop `asmCoNext`),
  `startTime` (`asmCoStart`), `resumeTime` (`asmCoResume`). The bounds count instructions and
  cells (every written cell costs an instruction).
* **Invariants**: `CtxAt` (the registers valid along a whole transition: constants, the Gram
  matrices, the dimensions, a record of the empty coset), `LoopAt` (the registers of the table loop:
  the frame, the relabeled node and its pair data, the answers and the rows), `IdxAt` (the label
  pairs left, by index), with their transfer lemmas.
* **A row** (`rowStep`, `rowStep_exec`): the row `((π₁Y[i], π₁Z[j]), e)` of the current pair with
  the answer `e` at `pans`, pushed onto the chain of rows, and the next index pair; `skipStep`: the
  row `none` of a pair failing the test.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmCoW

variable {n n' : ℕ}

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

/-! ### Bounds -/

section Bounds

variable (Φ : Phases BS PF MO HO) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)

/-- **The bound of one label pair** before its request or row: the first call and its test. -/
def pairCost (fr : AsmCoFrame n n') (T' : AsmTab n n') (q : Vec n × Vec n) : ℕ :=
  Φ.first.time w G fr T' q + Φ.pts.time w (asmCoFirstReq G fr T' q) + 60

/-- **The bound of the table loop** from the rows `tbl` (most recent first) and the label pairs
`rest` still to visit, following `asmCoAdvance`: per pair its first call and the test, then either
its request (where the loop stops) or its row `none`; with no pair left, the second call. -/
def advTime (fr : AsmCoFrame n n') (T' : AsmTab n n') :
    AsmCoTable n n' → List (Vec n × Vec n) → ℕ
  | tbl, [] => Φ.second.time w G fr T' tbl.reverse + tbl.length + 80
  | tbl, q :: rest => pairCost Φ w G fr T' q +
      if asmCoTest G fr T' q then 60 + tbl.length
      else 60 + advTime fr T' ((q, none) :: tbl) rest

/-- **The bound of the transversal loop** on the elements `ts` still to visit with the answers
`cands` (most recent first), following `asmCoNext`: the merge with no element left; otherwise the
relabeled node of the next element and the table loop from its first label pair. -/
def nextTime (fr : AsmCoFrame n n') :
    List (GL (Fin fr.node.w) ℤ) → List (Option (CosetF n n')) → ℕ
  | [], cands => Φ.merge.time w (spanBasis HO fr.node.pts) cands.reverse + 60
  | t :: _, _ => Φ.node.time w G fr t + 80 +
      advTime Φ w G fr (fr.node.relabel t) [] (asmCoPairs G fr (fr.node.relabel t))

/-- **The bound of the first transition** on the instance `T` (`asmCoStart`): the points and their
counts, then the record of `none`, the zero coset, the leaf, or the frame and the transversal loop
from its first element. -/
def startTime (G' : Matrix (Fin n') (Fin n') ℚ) (T : AsmTab n n') : ℕ :=
  Φ.pts.time w T + 100 +
    if T.pts.dedup.length ≠ T.pts'.dedup.length then 0
    else if T.pts.dedup.length = 0 then 60
    else if T.w ≤ 1 then Φ.leaf.time w G G' T + 40
    else Φ.frame.time w G T + 40 +
      nextTime Φ w G (asmCoFrameOf BS HO G T) (asmCoFrameOf BS HO G T).R []

/-- **The bound of a resumption** (`asmCoResume`) with the answer `a`: after a first call, the row
and the table loop from the next pair; after a second call, the answer pushed and the transversal
loop. -/
def resumeTime : AsmCoState n n' → Option (CosetF n n') → ℕ
  | .first fr _ T' _ tbl q rest, a => 100 + advTime Φ w G fr T' ((q, a) :: tbl) rest
  | .second fr ts cands, a => 100 + cands.length + nextTime Φ w G fr ts (a :: cands)

theorem advTime_nil (fr : AsmCoFrame n n') (T' : AsmTab n n') (tbl : AsmCoTable n n') :
    advTime Φ w G fr T' tbl [] = Φ.second.time w G fr T' tbl.reverse + tbl.length + 80 := rfl

theorem advTime_cons (fr : AsmCoFrame n n') (T' : AsmTab n n') (tbl : AsmCoTable n n')
    (q : Vec n × Vec n) (rest : List (Vec n × Vec n)) :
    advTime Φ w G fr T' tbl (q :: rest) = pairCost Φ w G fr T' q +
      if asmCoTest G fr T' q then 60 + tbl.length
      else 60 + advTime Φ w G fr T' ((q, none) :: tbl) rest := rfl

/-- The table loop is charged at least the number of rows already stored (the bound of the count
of rows on the word RAM). -/
theorem length_le_advTime (fr : AsmCoFrame n n') (T' : AsmTab n n') :
    ∀ (rest : List (Vec n × Vec n)) (tbl : AsmCoTable n n'),
      tbl.length ≤ advTime Φ w G fr T' tbl rest
  | [], tbl => by
    rw [advTime_nil]
    omega
  | q :: rest, tbl => by
    rw [advTime_cons]
    by_cases ht : asmCoTest G fr T' q
    · rw [ite_eq_left ht]; omega
    · rw [ite_eq_right ht]
      have := length_le_advTime fr T' rest ((q, none) :: tbl)
      rw [List.length_cons] at this
      omega

end Bounds

/-! ### Invariants -/

section Invariants

/-- **The registers valid along a whole transition**: `radix w`, `w / 2`, the constants `0`, `1`,
`2`, pointers to the positive definite Gram matrices `G`, `G'`, the dimensions `n`, `n'`, and a
record of the empty coset, all below the frontier. -/
structure CtxAt (Φ : Phases BS PF MO HO) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (x : Data (zone Φ + 48)) : Prop where
  hbeta : x.regs beta = radix w
  hhalf : x.regs half = w / 2
  h0 : x.regs cZero = 0
  h1 : x.regs cOne = 1
  h2 : x.regs cTwo = 2
  hG : G.PosDef
  hG' : G'.PosDef
  hpg1 : MatAt w x.mem (x.regs pg1) G (x.regs frontier)
  hpg2 : MatAt w x.mem (x.regs pg2) G' (x.regs frontier)
  hnn1 : x.regs nn1 = n
  hnn2 : x.regs nn2 = n'
  hnone : OptCosetAt w x.mem (x.regs pnone) (none : Option (CosetF n n')) (x.regs frontier)

/-- The registers of `CtxAt`. -/
abbrev ctxRegs (Φ : Phases BS PF MO HO) : List (Fin (zone Φ + 48)) :=
  [beta, half, cZero, cOne, cTwo, pg1, pg2, nn1, nn2, pnone]

/-- **Moving the context**: kept registers, memory unchanged below the old frontier and a larger
frontier keep `CtxAt`. -/
theorem CtxAt.transfer {Φ : Phases BS PF MO HO} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} {x y : Data (zone Φ + 48)} (h : CtxAt Φ G G' w x)
    (hr : ∀ j ∈ ctxRegs Φ, y.regs j = x.regs j)
    (hm : ∀ c < x.regs frontier, y.mem c = x.mem c) (hf : x.regs frontier ≤ y.regs frontier) :
    CtxAt Φ G G' w y where
  hbeta := by rw [hr beta (by simp)]; exact h.hbeta
  hhalf := by rw [hr half (by simp)]; exact h.hhalf
  h0 := by rw [hr cZero (by simp)]; exact h.h0
  h1 := by rw [hr cOne (by simp)]; exact h.h1
  h2 := by rw [hr cTwo (by simp)]; exact h.h2
  hG := h.hG
  hG' := h.hG'
  hpg1 := by rw [hr pg1 (by simp)]; exact RatVec.matAt_mono (h.hpg1.mono_mem hm) hf
  hpg2 := by rw [hr pg2 (by simp)]; exact RatVec.matAt_mono (h.hpg2.mono_mem hm) hf
  hnn1 := by rw [hr nn1 (by simp)]; exact h.hnn1
  hnn2 := by rw [hr nn2 (by simp)]; exact h.hnn2
  hnone := by rw [hr pnone (by simp)]; exact (h.hnone.mono_mem hm).mono hf

/-- **The registers of the table loop**: the context, the frame (`ts = R.drop k` with `k` in
`kk`), the relabeled node and its pair data, the numbers of new labels and pointers to them, the
answers so far (a chain at `pcn`, their number in `ncn`) and the rows so far (a chain at `ptb`,
their number in `ntb`), all below the frontier. -/
structure LoopAt (Φ : Phases BS PF MO HO) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (fr : AsmCoFrame n n')
    (ts : List (GL (Fin fr.node.w) ℤ)) (T' : AsmTab n n') (cands : List (Option (CosetF n n')))
    (tbl : AsmCoTable n n') (x : Data (zone Φ + 48)) : Prop where
  ctx : CtxAt Φ G G' w x
  hpfr : FrameAt HO w x.mem (x.regs pfr) fr (x.regs frontier)
  hkk : ts = fr.R.drop (x.regs kk)
  hpT : Step4CoW.AsmTabAt w x.mem (x.regs pT) T' (x.regs frontier)
  hppd : PairDataAt G w x.mem (x.regs ppd) fr T' (x.regs frontier)
  hpcn : CandsAt w x.mem (x.regs pcn) cands (x.regs frontier)
  hncn : x.regs ncn = cands.length
  hptb : TblAt w x.mem (x.regs ptb) tbl (x.regs frontier)
  hntb : x.regs ntb = tbl.length
  hlenA : x.regs lenA = (labsY G fr T').length
  hlenB : x.regs lenB = (labsZ G fr T').length
  hpyl : VecListAt w x.mem (x.regs pyl) (labsY G fr T').get (x.regs frontier)
  hpzl : VecListAt w x.mem (x.regs pzl) (labsZ G fr T').get (x.regs frontier)

/-- The registers kept by the steps of the table loop (those of `LoopAt` other than the rows, and
the roles). -/
abbrev loopRegs (Φ : Phases BS PF MO HO) : List (Fin (zone Φ + 48)) :=
  [pa, pb, env, beta, half, cZero, cOne, cTwo, pg1, pg2, nn1, nn2, pnone, pfr, kk, pT, ppd, pcn,
    ncn, lenA, lenB, pyl, pzl]

/-- The registers the steps of the table loop write. -/
abbrev loopW (Φ : Phases BS PF MO HO) : List (Fin (zone Φ + 48)) :=
  [ta, tb, tc, td, pent, ptb, ntb, ii, jj, frontier, pans, pJ, pti, ppts, ao, ao2, d1, d2, pst,
    res, go]

/-- The kept registers of the table loop lie in the zone of the transitions and are not written
by its steps. -/
theorem loopRegs_ne (Φ : Phases BS PF MO HO) :
    ∀ j ∈ loopRegs Φ, zone Φ ≤ (j : ℕ) ∧ ∀ r ∈ loopW Φ, j ≠ r := by
  intro j hj
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loopW]

/-- The registers of the context are kept by the table loop. -/
theorem mem_loopRegs_of_ctxRegs (Φ : Phases BS PF MO HO) :
    ∀ j ∈ ctxRegs Φ, j ∈ loopRegs Φ := by
  intro j hj
  simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Moving the loop registers**: kept registers, memory unchanged below the old frontier and a
larger frontier keep `LoopAt`, for the rows given at the new state. -/
theorem LoopAt.transfer {Φ : Phases BS PF MO HO} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))}
    {tbl tbl' : AsmCoTable n n'} {x y : Data (zone Φ + 48)}
    (h : LoopAt Φ G G' w fr ts T' cands tbl x) (hr : ∀ j ∈ loopRegs Φ, y.regs j = x.regs j)
    (hm : ∀ c < x.regs frontier, y.mem c = x.mem c) (hf : x.regs frontier ≤ y.regs frontier)
    (htb : TblAt w y.mem (y.regs ptb) tbl' (y.regs frontier)) (hn : y.regs ntb = tbl'.length) :
    LoopAt Φ G G' w fr ts T' cands tbl' y where
  ctx := h.ctx.transfer (fun j hj => hr j (mem_loopRegs_of_ctxRegs Φ j hj)) hm hf
  hpfr := by rw [hr pfr (by simp)]; exact (h.hpfr.mono_mem hm).mono hf
  hkk := by rw [hr kk (by simp)]; exact h.hkk
  hpT := by rw [hr pT (by simp)]; exact (h.hpT.mono_mem hm).mono hf
  hppd := by rw [hr ppd (by simp)]; exact (h.hppd.mono_mem hm).mono hf
  hpcn := by rw [hr pcn (by simp)]; exact CandsAt.mono hf (CandsAt.mono_mem hm h.hpcn)
  hncn := by rw [hr ncn (by simp)]; exact h.hncn
  hptb := htb
  hntb := hn
  hlenA := by rw [hr lenA (by simp)]; exact h.hlenA
  hlenB := by rw [hr lenB (by simp)]; exact h.hlenB
  hpyl := by rw [hr pyl (by simp)]; exact Proj.vecListAt_mono (h.hpyl.mono_mem hm) hf
  hpzl := by rw [hr pzl (by simp)]; exact Proj.vecListAt_mono (h.hpzl.mono_mem hm) hf

/-- `LoopAt.transfer` with the rows kept. -/
theorem LoopAt.transfer_same {Φ : Phases BS PF MO HO} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))}
    {tbl : AsmCoTable n n'} {x y : Data (zone Φ + 48)}
    (h : LoopAt Φ G G' w fr ts T' cands tbl x) (hr : ∀ j ∈ loopRegs Φ, y.regs j = x.regs j)
    (htb : y.regs ptb = x.regs ptb) (hn : y.regs ntb = x.regs ntb)
    (hm : ∀ c < x.regs frontier, y.mem c = x.mem c) (hf : x.regs frontier ≤ y.regs frontier) :
    LoopAt Φ G G' w fr ts T' cands tbl y :=
  h.transfer hr hm hf (by rw [htb]; exact TblAt.mono hf (TblAt.mono_mem hm h.hptb))
    (by rw [hn]; exact h.hntb)

/-- **The index invariant of the table loop** at `(i, j)`: `rest` is the suffix of the label
pairs from the index `i |π₁Z| + j`, with `i ≤ |π₁Y|`, `j < |π₁Z|` or `j = 0`, and `j = 0` once
`i = |π₁Y|`. -/
def IdxAt (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n')
    (rest : List (Vec n × Vec n)) (i j : ℕ) : Prop :=
  i ≤ (labsY G fr T').length ∧ (j < (labsZ G fr T').length ∨ j = 0) ∧
    (i = (labsY G fr T').length → j = 0) ∧
    rest = (asmCoPairs G fr T').drop (i * (labsZ G fr T').length + j)

section Idx

variable {G : Matrix (Fin n) (Fin n) ℚ} {fr : AsmCoFrame n n'} {T' : AsmTab n n'}

/-- Inside the index range, the pair at the index is `(π₁Y[i], π₁Z[j])`. -/
theorem IdxAt.cons {rest : List (Vec n × Vec n)} {i j : ℕ} (h : IdxAt G fr T' rest i j)
    (hi : i < (labsY G fr T').length) (hj : j < (labsZ G fr T').length) :
    rest = ((labsY G fr T')[i], (labsZ G fr T')[j]) ::
      (asmCoPairs G fr T').drop (i * (labsZ G fr T').length + j + 1) := by
  rw [h.2.2.2, asmCoPairs_eq]
  exact Step4CoW.drop_pairsOf _ _ hi hj

/-- Outside the index range, no pair is left. -/
theorem IdxAt.nil {rest : List (Vec n × Vec n)} {i j : ℕ} (h : IdxAt G fr T' rest i j)
    (hc : ¬ (i < (labsY G fr T').length ∧ j < (labsZ G fr T').length)) : rest = [] := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [h₄, asmCoPairs_eq]
  apply Step4CoW.drop_pairsOf_eq_nil
  by_cases hi : i < (labsY G fr T').length
  · have hj : ¬ j < (labsZ G fr T').length := fun hj => hc ⟨hi, hj⟩
    have hj0 : j = 0 := h₂.resolve_left hj
    have hl : (labsZ G fr T').length = 0 := by omega
    rw [hl, Nat.mul_zero]
    exact Nat.zero_le _
  · have hi' : i = (labsY G fr T').length := by omega
    rw [← hi']
    exact Nat.le_add_right _ _

/-- **The next index pair**: `(i, j + 1)`, or `(i + 1, 0)` at the end of a row of pairs. -/
theorem idxAt_next {i j : ℕ} (hi : i < (labsY G fr T').length)
    (hj : j < (labsZ G fr T').length) :
    IdxAt G fr T' ((asmCoPairs G fr T').drop (i * (labsZ G fr T').length + j + 1))
      (if j + 1 < (labsZ G fr T').length then i else i + 1)
      (if j + 1 < (labsZ G fr T').length then j + 1 else 0) := by
  by_cases h : j + 1 < (labsZ G fr T').length
  · rw [ite_eq_left h, ite_eq_left h]
    exact ⟨by omega, Or.inl h, fun e => by omega, by rw [Nat.add_assoc]⟩
  · rw [ite_eq_right h, ite_eq_right h]
    have hl : (labsZ G fr T').length = j + 1 := by omega
    refine ⟨by omega, Or.inr rfl, fun _ => rfl, ?_⟩
    rw [hl]
    congr 1
    ring

/-- The first index pair. -/
theorem idxAt_zero : IdxAt G fr T' (asmCoPairs G fr T') 0 0 := by
  refine ⟨Nat.zero_le _, ?_, fun _ => rfl, by simp⟩
  rcases Nat.eq_zero_or_pos (labsZ G fr T').length with h | h
  · exact Or.inr rfl
  · exact Or.inl h

end Idx

/-- **A new row from its cells**: at `F` the row `[→y, →z, →C]` (pointers `P₁`, `P₂`, `P₃`), at
`F + 3` the node `[→row, →rest]` over the chain `H` of the earlier rows. -/
theorem tblAt_cons_of_cells {w : ℕ} {m m₀ : ℕ → ℕ} {F P₁ P₂ P₃ H : ℕ}
    {e : (Vec n × Vec n) × Option (CosetF n n')} {tbl : AsmCoTable n n'}
    (hm : ∀ c < F, m c = m₀ c) (e₀ : m F = P₁) (e₁ : m (F + 1) = P₂) (e₂ : m (F + 2) = P₃)
    (e₃ : m (F + 3) = F) (e₄ : m (F + 4) = H) (hy : VecAt w m₀ P₁ e.1.1 F)
    (hy' : VecAt w m₀ P₂ e.1.2 F) (hE : OptCosetAt w m₀ P₃ e.2 F) (htb : TblAt w m₀ H tbl F) :
    TblAt w m (F + 3) (e :: tbl) (F + 5) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [e₃]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [e₀]; exact RatVec.vecAt_mono (hy.mono_mem hm) (by omega)
    · rw [e₁]; exact RatVec.vecAt_mono (hy'.mono_mem hm) (by omega)
    · rw [e₂]; exact (hE.mono_mem hm).mono (by omega)
  · rw [show F + 3 + 1 = F + 4 by omega, e₄]
    exact TblAt.mono (by omega) (TblAt.mono_mem hm htb)

end Invariants

/-! ### A row of the table -/

section Row

variable (Φ : Phases BS PF MO HO)

/-- **One row**: the pointers to the labels `π₁Y[i]`, `π₁Z[j]` (from `pyl`, `pzl`) and the answer
at `pans` as a row at the frontier, the node `[→row, →ptb]` after it (the new `ptb`), one more row
in `ntb`, and the next index pair (`j + 1`, or `(i + 1, 0)` at the end of a row of pairs). -/
def rowStep : Code .standard (zone Φ + 48) := ram[
  ta ← pyl + cTwo; ta ← ta + ii; tb ← *ta;
  ta ← pzl + cTwo; ta ← ta + jj; tc ← *ta;
  pent ← frontier; *pent ← tb; ta ← pent + cOne; *ta ← tc; ta ← ta + cOne; *ta ← pans;
  ta ← ta + cOne; *ta ← pent; tb ← ta + cOne; *tb ← ptb; ptb ← ta; frontier ← tb + cOne;
  ntb ← ntb + cOne; jj ← jj + cOne;
  if jj < lenB then [ ta ← ta ] else [ jj ← cZero; ii ← ii + cOne ] ]

set_option maxHeartbeats 4000000 in
/-- **One row on the word RAM**: `rowStep` stores the row `((π₁Y[i], π₁Z[j]), e)` for the optional
coset `e` at `pans`, within `30` instructions and `5` cells, and moves to the next index pair. -/
theorem rowStep_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data (zone Φ + 48)) {fr : AsmCoFrame n n'} {ts : List (GL (Fin fr.node.w) ℤ)}
    {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))} {tbl : AsmCoTable n n'}
    {e : Option (CosetF n n')} {i j : ℕ} (hx : LoopAt Φ G G' w fr ts T' cands tbl x)
    (hi : x.regs ii = i) (hj : x.regs jj = j) (hiY : i < (labsY G fr T').length)
    (hjZ : j < (labsZ G fr T').length)
    (he : OptCosetAt w x.mem (x.regs pans) e (x.regs frontier))
    (hfit : Fits w (x.regs frontier + 5)) (hfit' : Fits w (tbl.length + 1)) :
    ∃ y, ExecWithin w (rowStep Φ) x y 30 ∧
      LoopAt Φ G G' w fr ts T' cands
        ((((labsY G fr T')[i], (labsZ G fr T')[j]), e) :: tbl) y ∧
      IdxAt G fr T' ((asmCoPairs G fr T').drop (i * (labsZ G fr T').length + j + 1))
        (y.regs ii) (y.regs jj) ∧
      y.regs frontier = x.regs frontier + 5 ∧ (∀ c < x.regs frontier, y.mem c = x.mem c) ∧
      ∀ k : Fin (zone Φ + 48), k ≠ ta → k ≠ tb → k ≠ tc → k ≠ pent → k ≠ ptb → k ≠ frontier →
        k ≠ ntb → k ≠ jj → k ≠ ii → y.regs k = x.regs k := by
  set Y := labsY G fr T' with hYdef
  set Z := labsZ G fr T' with hZdef
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, x.regs pyl = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pzl = p := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pans = p := ⟨_, rfl⟩
  have hY₀ := hx.hpyl
  have hZ₀ := hx.hpzl
  rw [hPY, hF] at hY₀
  rw [hPZ, hF] at hZ₀
  rw [hPE, hF] at he
  have htb := hx.hptb
  rw [hH, hF] at htb
  have hl2 : x.regs lenB = Z.length := hx.hlenB
  have c₁ : x.regs cOne = 1 := hx.ctx.h1
  have c₂ : x.regs cTwo = 2 := hx.ctx.h2
  have c₀ : x.regs cZero = 0 := hx.ctx.h0
  have hcnt : x.regs ntb = tbl.length := hx.hntb
  rw [hF] at hfit
  obtain ⟨hYb, -, -, hYv⟩ := hY₀
  obtain ⟨hZb, -, -, hZv⟩ := hZ₀
  have vY : VecAt w x.mem (x.mem (PY + 2 + i)) Y[i] F := hYv ⟨i, hiY⟩
  have vZ : VecAt w x.mem (x.mem (PZ + 2 + j)) Z[j] F := hZv ⟨j, hjZ⟩
  have f₁ : Fits w (PY + 2) := hfit.of_le (by omega)
  have f₂ : Fits w (PY + 2 + i) := hfit.of_le (by omega)
  have f₃ : Fits w (PZ + 2) := hfit.of_le (by omega)
  have f₄ : Fits w (PZ + 2 + j) := hfit.of_le (by omega)
  have g₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have g₂ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have g₃ : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₄ : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have g₅ : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have fj : Fits w (j + 1) := hfit.of_le (by omega)
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  have hnx := idxAt_next (G := G) (fr := fr) (T' := T') hiY hjZ
  have hkeep : ∀ k ∈ loopRegs Φ, k ≠ ta ∧ k ≠ tb ∧ k ≠ tc ∧ k ≠ pent ∧ k ≠ ptb ∧ k ≠ frontier ∧
      k ≠ ntb ∧ k ≠ jj ∧ k ≠ ii := fun k hk => by
    obtain ⟨-, h⟩ := loopRegs_ne Φ k hk
    exact ⟨h ta (by simp), h tb (by simp), h tc (by simp), h pent (by simp), h ptb (by simp),
      h frontier (by simp), h ntb (by simp), h jj (by simp), h ii (by simp)⟩
  unfold rowStep
  by_cases hj1 : j + 1 < Z.length
  · rw [ite_eq_left hj1, ite_eq_left hj1] at hnx
    wram_exec [hPY, hPZ, hi, hj, hF, hH, hPE, c₁, c₂, hcnt, hl2, hj1]
    refine ⟨LoopAt.transfer hx (fun k hk => ?_) (fun c hc => ?_) ?_ ?_ ?_, ?_, ?_,
      fun c hc => ?_, fun k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => by wram_simp⟩
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := hkeep k hk
      wram_simp
    · rw [hF] at hc; wram_simp
    · wram_simp; omega
    · wram_simp
      exact tblAt_cons_of_cells (m₀ := x.mem) (fun c hc => by
          simp (disch := omega) only [Function.update_of_ne]) (by asm_cell_tac) (by asm_cell_tac)
        (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac) vY vZ he htb
    · wram_simp; rfl
    · wram_simp; rw [hi]; exact hnx
    · wram_simp; exact hF.symm
    · rw [hF] at hc; wram_simp
  · rw [ite_eq_right hj1, ite_eq_right hj1] at hnx
    wram_exec [hPY, hPZ, hi, hj, hF, hH, hPE, c₁, c₂, c₀, hcnt, hl2, hj1]
    refine ⟨LoopAt.transfer hx (fun k hk => ?_) (fun c hc => ?_) ?_ ?_ ?_, ?_, ?_,
      fun c hc => ?_, fun k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => by wram_simp⟩
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := hkeep k hk
      wram_simp
    · rw [hF] at hc; wram_simp
    · wram_simp; omega
    · wram_simp
      exact tblAt_cons_of_cells (m₀ := x.mem) (fun c hc => by
          simp (disch := omega) only [Function.update_of_ne]) (by asm_cell_tac) (by asm_cell_tac)
        (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac) vY vZ he htb
    · wram_simp; rfl
    · wram_simp; exact hnx
    · wram_simp; exact hF.symm
    · rw [hF] at hc; wram_simp

/-- **An empty row**: `pans ← pnone`, then `rowStep`. -/
def skipStep : Code .standard (zone Φ + 48) := ram[ pans ← pnone; ⟪rowStep Φ⟫ ]

/-- `skipStep` stores the row `((π₁Y[i], π₁Z[j]), none)`, within `31` instructions and `5`
cells. -/
theorem skipStep_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data (zone Φ + 48)) {fr : AsmCoFrame n n'} {ts : List (GL (Fin fr.node.w) ℤ)}
    {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))} {tbl : AsmCoTable n n'} {i j : ℕ}
    (hx : LoopAt Φ G G' w fr ts T' cands tbl x) (hi : x.regs ii = i) (hj : x.regs jj = j)
    (hiY : i < (labsY G fr T').length) (hjZ : j < (labsZ G fr T').length)
    (hfit : Fits w (x.regs frontier + 5)) (hfit' : Fits w (tbl.length + 1)) :
    ∃ y, ExecWithin w (skipStep Φ) x y 31 ∧
      LoopAt Φ G G' w fr ts T' cands
        ((((labsY G fr T')[i], (labsZ G fr T')[j]), none) :: tbl) y ∧
      IdxAt G fr T' ((asmCoPairs G fr T').drop (i * (labsZ G fr T').length + j + 1))
        (y.regs ii) (y.regs jj) ∧
      y.regs frontier = x.regs frontier + 5 ∧ (∀ c < x.regs frontier, y.mem c = x.mem c) ∧
      ∀ k : Fin (zone Φ + 48), k ≠ pans → k ≠ ta → k ≠ tb → k ≠ tc → k ≠ pent → k ≠ ptb →
        k ≠ frontier → k ≠ ntb → k ≠ jj → k ≠ ii → y.regs k = x.regs k := by
  unfold skipStep
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ k : Fin (zone Φ + 48), k ≠ pans → x₁.regs k = x.regs k := by
    intro k a₁; subst hx₁; wram_simp
  have hx₁' : LoopAt Φ G G' w fr ts T' cands tbl x₁ :=
    hx.transfer_same (fun k hk => e₁ k ((loopRegs_ne Φ k hk).2 pans (by simp)))
      (e₁ ptb (by simp)) (e₁ ntb (by simp)) (fun c _ => by rw [em₁])
      (by rw [e₁ frontier (by simp)])
  have hF₁ : x₁.regs frontier = x.regs frontier := e₁ frontier (by simp)
  have he : OptCosetAt w x₁.mem (x₁.regs pans) (none : Option (CosetF n n'))
      (x₁.regs frontier) := by
    have hn := hx.ctx.hnone
    have hp : x₁.regs pans = x.regs pnone := by subst hx₁; wram_simp
    rw [hp, em₁, hF₁]; exact hn
  have hi₁ : x₁.regs ii = i := by rw [e₁ ii (by simp)]; exact hi
  have hj₁ : x₁.regs jj = j := by rw [e₁ jj (by simp)]; exact hj
  have hfit₁ : Fits w (x₁.regs frontier + 5) := by rw [hF₁]; exact hfit
  wram_call (rowStep_exec Φ x₁ hx₁' hi₁ hj₁ hiY hjZ he hfit₁ hfit') with y ⟨hL, hI, hFy, hmy, hky⟩
  rw [hF₁] at hFy hmy
  refine ⟨by omega, hL, hI, hFy, fun c hc => by rw [hmy c hc, em₁],
    fun k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ => by rw [hky k a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀, e₁ k a₁]⟩

end Row

end AsmCoW

end SingleExponentialLIP.WordRAM
