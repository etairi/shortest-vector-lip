import SingleExponentialLIP.WordRAM.Machine.Step4Co3

/-!
# Step 4 of `Shell_D` on the word RAM: the table loop

Continuation of `Step4Co3.lean`: the steps of the table loop of the coroutine `step4Co` and the loop
itself, refining `step4CoAdvance` exactly; no numbered statement of the paper is proved here.

* `loadFr` (the fields of the frame), `pairLoads` (the fibers of a label pair from the piece
  tables), `skipStep` (an empty row), `reqStep` (the squared radii read off the first centered
  points, `headRho2F_centeredF`, and the records of the request `step4CoShellReq`, the suspended
  state `fiber` and the outcome), `finStep` (the last phase).
* `pairStep` (`rdpre1`, then `reqStep` or `skipStep`), `advBody`, and **`adv`** (`adv_exec`): the
  native loop with the proof state `LoopInv` and the potential `loopμ` (`advTime`), by
  `ExecWithin.loop_potential_state`; it writes `step4CoAdvance … tbl rest` within
  `advTime … tbl rest + 3` instructions.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

namespace Step4CoW

open Algorithm

variable {n n' : ℕ}

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-! ### The table loop: the steps -/

/-- The registers the steps of the loop write (other than those of `loopRegs`). -/
abbrev loopW (K : Codes BS PF MO O) : List (Fin (zone K + 64)) :=
  [ta, tb, tc, pF1, pF2, flag, po1, po2, pc1, pc2, pfin, pent, hd, cnt, ii, jj, frontier, ag, ab,
    aw, ao, pr1, pr2, preq, pst, res, go, pans, pfo]

/-- The kept registers of the loop are not written by its steps. -/
theorem loopRegs_ne' (K : Codes BS PF MO O) : ∀ j ∈ loopRegs K, ∀ r ∈ loopW K, j ≠ r := by
  intro j hj
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [loopW]

/-- The registers the resumption writes (other than those of `keepF`). -/
abbrev keepW (K : Codes BS PF MO O) : List (Fin (zone K + 64)) :=
  [pg1, pg2, pfr, dd, py1, py2, pt1, pt2, len1, len2, pc, ta, tb, tc, hd, cnt, ii, jj, po1, po2,
    pans, ao, pfin, pent, frontier, ab, aw, pfo, res, go, pr1, pr2, preq, pst, pF1, pF2, flag, pc1,
    pc2, ag, l1, ps1]

/-- The registers of `keepF` are not written by the resumption. -/
theorem keepF_ne' (K : Codes BS PF MO O) : ∀ j ∈ keepF K, ∀ r ∈ keepW K, j ≠ r := by
  intro j hj
  simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [keepW]

/-- The kept registers of the loop lie in the zone of Step 4. -/
theorem zone_le_of_loopRegs (K : Codes BS PF MO O) : ∀ j ∈ loopRegs K, zone K ≤ (j : ℕ) :=
  fun j hj => (loopRegs_ne K j hj).1

/-- The first entry of a nonempty list is its head. -/
theorem headD_eq_getElem_zero {α : Type*} {L : List α} {d : α} (h : 0 < L.length) :
    L.headD d = L[0] := by
  cases L with
  | nil => exact absurd h (by simp)
  | cons a l => rfl

section Steps

variable (K : Codes BS PF MO O)

/-- **The fields of the frame** at `pfr`: the block `D` in `dd`, the label lists in `py1`, `py2`,
the piece tables in `pt1`, `pt2` and the numbers of labels in `len1`, `len2`. -/
def loadFr : Code .standard (zone K + 64) := ram[
  dd ← *pfr; ta ← pfr + cOne; py1 ← *ta; ta ← ta + cOne; py2 ← *ta; ta ← ta + cOne;
  pt1 ← *ta; ta ← ta + cOne; pt2 ← *ta; len1 ← *py1; len2 ← *py2 ]

/-- `loadFr` reads the frame at `pfr`, within `11` instructions. -/
theorem loadFr_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data (zone K + 64)) {fr : Step4CoFrame n n'} {f : ℕ}
    (hfr : FrameAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pfr) fr f)
    (c₁ : x.regs cOne = 1) (hfit : Fits w f) :
    ∃ y, ExecWithin w (loadFr K) x y 11 ∧ y.mem = x.mem ∧ y.regs dd = fr.D ∧
      VecListAt w y.mem (y.regs py1) (labelsF G fr.Eb fr.X).get f ∧
      VecListAt w y.mem (y.regs py2) (labelsF G' fr.Eb' fr.X').get f ∧
      PieceTabAt w y.mem (y.regs pt1) (pieceTab G fr.Eb fr.X) f ∧
      PieceTabAt w y.mem (y.regs pt2) (pieceTab G' fr.Eb' fr.X') f ∧
      y.regs len1 = (labelsF G fr.Eb fr.X).length ∧
      y.regs len2 = (labelsF G' fr.Eb' fr.X').length ∧
      ∀ k : Fin (zone K + 64), k ≠ ta → k ≠ dd → k ≠ py1 → k ≠ py2 → k ≠ pt1 → k ≠ pt2 →
        k ≠ len1 → k ≠ len2 → y.regs k = x.regs k := by
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  rw [hPF] at hfr
  obtain ⟨hp, hD, hY, hY', hP, hP', -⟩ := hfr
  have hY₁ : VecListAt w x.mem (x.mem (PF + 1)) (labelsF G fr.Eb fr.X).get f := hY
  have hY₂ : VecListAt w x.mem (x.mem (PF + 1 + 1)) (labelsF G' fr.Eb' fr.X').get f := hY'
  have hP₁ : PieceTabAt w x.mem (x.mem (PF + 1 + 1 + 1)) (pieceTab G fr.Eb fr.X) f := hP
  have hP₂ : PieceTabAt w x.mem (x.mem (PF + 1 + 1 + 1 + 1)) (pieceTab G' fr.Eb' fr.X') f := hP'
  have hYl : x.mem (x.mem (PF + 1)) = (labelsF G fr.Eb fr.X).length := hY₁.2.1
  have hYl' : x.mem (x.mem (PF + 1 + 1)) = (labelsF G' fr.Eb' fr.X').length := hY₂.2.1
  have p1 : Fits w (PF + 1) := hfit.of_le (by omega)
  have p2 : Fits w (PF + 1 + 1) := hfit.of_le (by omega)
  have p3 : Fits w (PF + 1 + 1 + 1) := hfit.of_le (by omega)
  have p4 : Fits w (PF + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold loadFr
  wram_exec [hPF, c₁, hYl, hYl']
  refine ⟨by wram_simp, by wram_simp; exact hD, by wram_simp; exact hY₁, by wram_simp; exact hY₂,
    by wram_simp; exact hP₁, by wram_simp; exact hP₂, by wram_simp, by wram_simp,
    fun k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => by wram_simp⟩

/-- **The fibers of a label pair**: from the piece tables, the fibers of `Y[i]` and `Y'[j]` in
`pF1`, `pF2`. -/
def pairLoads : Code .standard (zone K + 64) := ram[
  ta ← pt1 + cOne; ta ← ta + ii; ta ← *ta; ta ← ta + cOne; pF1 ← *ta;
  ta ← pt2 + cOne; ta ← ta + jj; ta ← *ta; ta ← ta + cOne; pF2 ← *ta ]

/-- `pairLoads` reads the fibers of `(Y[i], Y'[j])`, within `10` instructions. -/
theorem pairLoads_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data (zone K + 64)) {fr : Step4CoFrame n n'} {C : CosetF n n'} {tbl : Step4CoTable n n'}
    {i j : ℕ} (hx : LoopAt K G G' w fr C tbl x) (hi : x.regs ii = i) (hj : x.regs jj = j)
    (hiY : i < (labelsF G fr.Eb fr.X).length) (hjY : j < (labelsF G' fr.Eb' fr.X').length)
    (hfit : Fits w (x.regs frontier)) :
    ∃ y, ExecWithin w (pairLoads K) x y 10 ∧
      VecListAt w y.mem (y.regs pF1) (fiberF G fr.Eb fr.X (labelsF G fr.Eb fr.X)[i]).get
        (x.regs frontier) ∧
      VecListAt w y.mem (y.regs pF2) (fiberF G' fr.Eb' fr.X' (labelsF G' fr.Eb' fr.X')[j]).get
        (x.regs frontier) ∧
      y.mem = x.mem ∧ ∀ k : Fin (zone K + 64), k ≠ ta → k ≠ pF1 → k ≠ pF2 → y.regs k = x.regs k := by
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt1 = p := ⟨_, rfl⟩
  obtain ⟨PT', hPT'⟩ : ∃ p, x.regs pt2 = p := ⟨_, rfl⟩
  have hP := hx.hpt1
  have hP' := hx.hpt2
  rw [hPT, hF] at hP
  rw [hPT', hF] at hP'
  rw [hF] at hfit ⊢
  have c₁ : x.regs cOne = 1 := hx.h1
  obtain ⟨hPb, -, hPe⟩ := hP
  obtain ⟨hPb', -, hPe'⟩ := hP'
  have hl : (pieceTab G fr.Eb fr.X).length = (labelsF G fr.Eb fr.X).length := List.length_map _
  have hl' : (pieceTab G' fr.Eb' fr.X').length = (labelsF G' fr.Eb' fr.X').length :=
    List.length_map _
  have q₁ := hPe i (by rw [hl]; exact hiY)
  have q₂ := hPe' j (by rw [hl']; exact hjY)
  rw [List.getElem_map] at q₁ q₂
  obtain ⟨hE₁, -, hV₁⟩ := q₁
  obtain ⟨hE₂, -, hV₂⟩ := q₂
  have hV₁' : VecListAt w x.mem (x.mem (x.mem (PT + 1 + i) + 1))
      (fiberF G fr.Eb fr.X (labelsF G fr.Eb fr.X)[i]).get F := hV₁
  have hV₂' : VecListAt w x.mem (x.mem (x.mem (PT' + 1 + j) + 1))
      (fiberF G' fr.Eb' fr.X' (labelsF G' fr.Eb' fr.X')[j]).get F := hV₂
  have f₁ : Fits w (PT + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (PT + 1 + i) := hfit.of_le (by omega)
  have f₃ : Fits w (x.mem (PT + 1 + i) + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (PT' + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (PT' + 1 + j) := hfit.of_le (by omega)
  have f₆ : Fits w (x.mem (PT' + 1 + j) + 1) := hfit.of_le (by omega)
  unfold pairLoads
  wram_exec [hPT, hPT', hi, hj, c₁]
  exact ⟨by wram_simp; exact hV₁', by wram_simp; exact hV₂', by wram_simp,
    fun k a₁ a₂ a₃ => by wram_simp⟩

/-- **An empty row**: the record `[0, _]` of `none` at the frontier in `pfin`, then `rowStep`. -/
def skipStep : Code .standard (zone K + 64) := ram[
  pfin ← frontier; *pfin ← cZero; frontier ← pfin + cTwo; ⟪rowStep K⟫ ]

/-- `skipStep` stores the row `((Y[i], Y'[j]), none)`, within `33` instructions and `7` cells. -/
theorem skipStep_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data (zone K + 64)) {fr : Step4CoFrame n n'} {C : CosetF n n'} {tbl : Step4CoTable n n'}
    {i j : ℕ} (hx : LoopAt K G G' w fr C tbl x) (hi : x.regs ii = i) (hj : x.regs jj = j)
    (hiY : i < (labelsF G fr.Eb fr.X).length) (hjY : j < (labelsF G' fr.Eb' fr.X').length)
    (hfit : Fits w (x.regs frontier + 7)) (hfit' : Fits w (tbl.length + 1)) :
    ∃ y, ExecWithin w (skipStep K) x y 33 ∧
      LoopAt K G G' w fr C
        ((((labelsF G fr.Eb fr.X)[i], (labelsF G' fr.Eb' fr.X')[j]), none) :: tbl) y ∧
      IdxAt G G' fr ((step4CoPairs G G' fr).drop (i * (labelsF G' fr.Eb' fr.X').length + j + 1))
        (y.regs ii) (y.regs jj) ∧
      y.regs frontier = x.regs frontier + 7 ∧ (∀ c < x.regs frontier, y.mem c = x.mem c) ∧
      ∀ k : Fin (zone K + 64), k ≠ pfin → k ≠ ta → k ≠ tb → k ≠ tc → k ≠ pent → k ≠ hd →
        k ≠ frontier → k ≠ cnt → k ≠ jj → k ≠ ii → y.regs k = x.regs k := by
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  have c₀ : x.regs cZero = 0 := hx.h0
  have c₂ : x.regs cTwo = 2 := hx.h2
  rw [hF] at hfit ⊢
  have g₂ : Fits w (F + 2) := hfit.of_le (by omega)
  unfold skipStep
  wram_exec [hF, c₀, c₂]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : ∀ c < F, x₁.mem c = x.mem c := fun c hc => by subst hx₁; wram_simp
  have hF₁ : x₁.regs frontier = F + 2 := by subst hx₁; wram_simp
  have hpf : x₁.regs pfin = F := by subst hx₁; wram_simp
  have hcell : x₁.mem F = 0 := by subst hx₁; wram_simp
  have e₁ : ∀ k : Fin (zone K + 64), k ≠ pfin → k ≠ frontier → x₁.regs k = x.regs k := by
    intro k a₁ a₂; subst hx₁; wram_simp
  have hx₁ : LoopAt K G G' w fr C tbl x₁ :=
    hx.transfer_same (fun k hk => e₁ k (loopRegs_ne' K k hk pfin (by simp))
        (loopRegs_ne' K k hk frontier (by simp))) (e₁ hd (by simp) (by simp))
      (e₁ cnt (by simp) (by simp)) (by rw [hF]; exact hm₁) (by rw [hF, hF₁]; omega)
  have he : OptCosetAt w x₁.mem (x₁.regs pfin) (none : Option (CosetF n n')) (x₁.regs frontier) := by
    rw [hpf, hF₁]; exact ⟨le_refl _, hcell⟩
  have hi₁ : x₁.regs ii = i := by rw [e₁ ii (by simp) (by simp)]; exact hi
  have hj₁ : x₁.regs jj = j := by rw [e₁ jj (by simp) (by simp)]; exact hj
  have hfit₁ : Fits w (x₁.regs frontier + 5) := by rw [hF₁]; exact hfit.of_le (by omega)
  wram_call (rowStep_exec K x₁ hx₁ hi₁ hj₁ hiY hjY he hfit₁ hfit') with y ⟨hL, hI, hFy, hmy, hky⟩
  rw [hF₁] at hFy hmy
  refine ⟨by omega, hL, hI, by rw [hFy], fun c hc => by rw [hmy c (by omega), hm₁ c hc],
    fun k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ => by rw [hky k a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀, e₁ k a₁ a₇]⟩

end Steps

/-- The bound of `reqStep` at a label pair: the two squared radii and the records. -/
abbrev reqTime (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (p : Vec n × Vec n') : ℕ :=
  formCost G ((centeredF G (fiberF G fr.Eb fr.X p.1)).headD 0) +
    formCost G' ((centeredF G' (fiberF G' fr.Eb' fr.X' p.2)).headD 0) + 50

section Req

variable (K : Codes BS PF MO O)

/-- **The shell request of a label pair** (after `rdpre1` with the tests passed): the squared
radii `form G u u`, `form G' u' u'` at the first centered points (`form1`), then the request
`[1, D, →Y, →ρ, →Y', →ρ']`, the state `[1, →fr, →C, →tbl, |tbl|, i, j, →o, →o']` and the outcome
`[0, →req, →st]`; `go ← 0` ends the loop. -/
def reqStep : Code .standard (zone K + 64) := ram[
  ag ← pg1; ta ← pc1 + cTwo; ab ← *ta; ⟪form1 K⟫; pr1 ← ao;
  ag ← pg2; ta ← pc2 + cTwo; ab ← *ta; ⟪form1 K⟫; pr2 ← ao;
  preq ← frontier; *preq ← cOne; ta ← preq + cOne; *ta ← dd; ta ← ta + cOne; *ta ← pc1;
  ta ← ta + cOne; *ta ← pr1; ta ← ta + cOne; *ta ← pc2; ta ← ta + cOne; *ta ← pr2;
  pst ← ta + cOne; *pst ← cOne; ta ← pst + cOne; *ta ← pfr; ta ← ta + cOne; *ta ← pc;
  ta ← ta + cOne; *ta ← hd; ta ← ta + cOne; *ta ← cnt; ta ← ta + cOne; *ta ← ii;
  ta ← ta + cOne; *ta ← jj; ta ← ta + cOne; *ta ← po1; ta ← ta + cOne; *ta ← po2;
  res ← ta + cOne; *res ← cZero; ta ← res + cOne; *ta ← preq; ta ← ta + cOne; *ta ← pst;
  frontier ← ta + cOne; go ← cZero ]

set_option maxHeartbeats 8000000 in
/-- **The shell request on the word RAM**: from the centers at `po1`, `po2` and the centered
fibers at `pc1`, `pc2` of the pair `q = (Y[i], Y'[j])`, `reqStep` writes the outcome
`call (step4CoShellReq G G' fr q) (fiber fr C tbl q rest)`, within `reqTime` instructions and
cells. -/
theorem reqStep_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 64)) {fr : Step4CoFrame n n'} {C : CosetF n n'} {tbl : Step4CoTable n n'}
    {q : Vec n × Vec n'} {rest : List (Vec n × Vec n')} {i j : ℕ}
    (hx : LoopAt K G G' w fr C tbl x) (hi : x.regs ii = i) (hj : x.regs jj = j)
    (hiY : i < (labelsF G fr.Eb fr.X).length) (hjY : j < (labelsF G' fr.Eb' fr.X').length)
    (hq : q = ((labelsF G fr.Eb fr.X)[i], (labelsF G' fr.Eb' fr.X')[j]))
    (hrest : q :: rest = (step4CoPairs G G' fr).drop (i * (labelsF G' fr.Eb' fr.X').length + j))
    (ho : VecAt w x.mem (x.regs po1) (centerF G (fiberF G fr.Eb fr.X q.1)) (x.regs frontier))
    (ho' : VecAt w x.mem (x.regs po2) (centerF G' (fiberF G' fr.Eb' fr.X' q.2))
      (x.regs frontier))
    (hc : VecListAt w x.mem (x.regs pc1) (centeredF G (fiberF G fr.Eb fr.X q.1)).get
      (x.regs frontier))
    (hc' : VecListAt w x.mem (x.regs pc2) (centeredF G' (fiberF G' fr.Eb' fr.X' q.2)).get
      (x.regs frontier))
    (hfit : Fits w (x.regs frontier + reqTime G G' fr q)) :
    ∃ y, ExecWithin w (reqStep K) x y (reqTime G G' fr q) ∧
      YieldAt R (stateRep (LatticeCoW.hermiteOf O) G G') w y.mem (y.regs res)
        (.call (step4CoShellReq G G' fr q) (.fiber fr C tbl q rest)) (y.regs frontier) ∧
      y.regs go = 0 ∧ x.regs frontier ≤ y.regs frontier ∧
      y.regs frontier ≤ x.regs frontier + reqTime G G' fr q ∧
      (∀ c < x.regs frontier, y.mem c = x.mem c) ∧ ∀ k ∈ keepF K, y.regs k = x.regs k := by
  set L₁ := centeredF G (fiberF G fr.Eb fr.X q.1) with hL₁
  set L₂ := centeredF G' (fiberF G' fr.Eb' fr.X' q.2) with hL₂
  have hq1 : q.1 ∈ labelsF G fr.Eb fr.X := by rw [hq]; exact List.getElem_mem hiY
  have hq2 : q.2 ∈ labelsF G' fr.Eb' fr.X' := by rw [hq]; exact List.getElem_mem hjY
  obtain ⟨hl₁, hρ₁⟩ := headRho2F_centeredF (G := G) (fiberF_ne_nil hq1)
  obtain ⟨hl₂, hρ₂⟩ := headRho2F_centeredF (G := G') (fiberF_ne_nil hq2)
  have hl₁' : 0 < L₁.length := hl₁
  have hl₂' : 0 < L₂.length := hl₂
  have hT : reqTime G G' fr q = formCost G L₁[0] + formCost G' L₂[0] + 50 := by
    show formCost G (L₁.headD 0) + formCost G' (L₂.headD 0) + 50 = _
    rw [headD_eq_getElem_zero hl₁, headD_eq_getElem_zero hl₂]
  rw [hT] at hfit ⊢
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PC1, hPC1⟩ : ∃ p, x.regs pc1 = p := ⟨_, rfl⟩
  obtain ⟨PC2, hPC2⟩ : ∃ p, x.regs pc2 = p := ⟨_, rfl⟩
  obtain ⟨PG1, hPG1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  rw [hPC1, hF] at hc
  rw [hPC2, hF] at hc'
  rw [hF] at ho ho' hfit ⊢
  have hpg1 := hx.hpg1
  have hpg2 := hx.hpg2
  rw [hPG1, hF] at hpg1
  rw [hPG2, hF] at hpg2
  have hc₀ := hc
  have hc₀' := hc'
  obtain ⟨hcb, -, -, hcv⟩ := hc
  obtain ⟨hcb', -, -, hcv'⟩ := hc'
  have hv₁ : VecAt w x.mem (x.mem (PC1 + 2)) L₁[0] F := hcv ⟨0, hl₁⟩
  have hv₂ : VecAt w x.mem (x.mem (PC2 + 2)) L₂[0] F := hcv' ⟨0, hl₂⟩
  have c₂ : x.regs cTwo = 2 := hx.h2
  have f₁ : Fits w (PC1 + 2) := hfit.of_le (by omega)
  have f₂ : Fits w (PC2 + 2) := hfit.of_le (by omega)
  unfold reqStep
  -- 1. the squared radius on the source side
  wram_exec [hPG1, hPC1, c₂]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ k : Fin (zone K + 64), k ≠ ag → k ≠ ta → k ≠ ab → x₁.regs k = x.regs k := by
    intro k a₁ a₂ a₃; subst hx₁; wram_simp
  have v₁ : x₁.regs ag = PG1 := by subst hx₁; wram_simp [hPG1]
  have v₂ : x₁.regs ab = x.mem (PC1 + 2) := by subst hx₁; wram_simp [hPC1, c₂]
  have a₁ : x₁.regs beta = radix w := by
    rw [e₁ beta (by simp) (by simp) (by simp)]; exact hx.hbeta
  have a₂ : x₁.regs half = w / 2 := by
    rw [e₁ half (by simp) (by simp) (by simp)]; exact hx.hhalf
  have a₃ : x₁.regs frontier = F := by rw [e₁ frontier (by simp) (by simp) (by simp)]; exact hF
  have a₄ : MatAt w x₁.mem (x₁.regs ag) G F := by rw [v₁, em₁]; exact hpg1
  have a₅ : VecAt w x₁.mem (x₁.regs ab) L₁[0] F := by rw [v₂, em₁]; exact hv₁
  have a₆ : Fits w (F + formCost G L₁[0]) := hfit.of_le (by omega)
  wram_call (form1_exec K hw x₁ a₁ a₂ a₃ a₄ a₅ a₆) with y₁ ⟨hR₁, hlo₁, hhi₁, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hR₁ hlo₁ hhi₁
  obtain ⟨PR1, hPR1⟩ : ∃ p, y₁.regs ao = p := ⟨_, rfl⟩
  rw [hPR1] at hR₁
  have k₁ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ ao → k ≠ frontier →
      y₁.regs k = x₁.regs k := hk₁
  have P₁ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ ao → k ≠ frontier → k ≠ ag →
      k ≠ ta → k ≠ ab → y₁.regs k = x.regs k := fun k hk b₁ b₂ b₃ b₄ b₅ => by
    rw [k₁ k hk b₁ b₂, e₁ k b₃ b₄ b₅]
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have y₁pg2 : y₁.regs pg2 = PG2 := by
    rw [P₁ pg2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hPG2]
  have y₁pc2 : y₁.regs pc2 = PC2 := by
    rw [P₁ pc2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hPC2]
  have y₁two : y₁.regs cTwo = 2 := by
    rw [P₁ cTwo (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), c₂]
  -- 2. the squared radius on the target side
  wram_exec [hPR1, y₁pg2, y₁pc2, y₁two]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₂ : ∀ k : Fin (zone K + 64), k ≠ pr1 → k ≠ ag → k ≠ ta → k ≠ ab →
      x₂.regs k = y₁.regs k := by
    intro k b₁ b₂ b₃ b₄; subst hx₂; wram_simp
  have v₃ : x₂.regs ag = PG2 := by subst hx₂; wram_simp [y₁pg2]
  have v₄ : x₂.regs ab = y₁.mem (PC2 + 2) := by subst hx₂; wram_simp [y₁pc2, y₁two]
  have v₅ : x₂.regs pr1 = PR1 := by subst hx₂; wram_simp [hPR1]
  have b₁ : x₂.regs beta = radix w := by
    rw [e₂ beta (by simp) (by simp) (by simp) (by simp)]; rw [P₁ beta (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]; exact hx.hbeta
  have b₂ : x₂.regs half = w / 2 := by
    rw [e₂ half (by simp) (by simp) (by simp) (by simp)]; rw [P₁ half (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]; exact hx.hhalf
  have b₃ : x₂.regs frontier = F₁ := by
    rw [e₂ frontier (by simp) (by simp) (by simp) (by simp)]; exact hF₁
  have b₄ : MatAt w x₂.mem (x₂.regs ag) G' F₁ := by
    rw [v₃, em₂]; exact RatVec.matAt_mono (hpg2.mono_mem m₁) hlo₁
  have b₅ : VecAt w x₂.mem (x₂.regs ab) L₂[0] F₁ := by
    rw [v₄, em₂, m₁ (PC2 + 2) (by omega)]
    exact RatVec.vecAt_mono (hv₂.mono_mem m₁) hlo₁
  have b₆ : Fits w (F₁ + formCost G' L₂[0]) := hfit.of_le (by omega)
  wram_call (form1_exec K hw x₂ b₁ b₂ b₃ b₄ b₅ b₆) with y₂ ⟨hR₂, hlo₂, hhi₂, hm₂, hk₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hR₂ hlo₂ hhi₂
  obtain ⟨PR2, hPR2⟩ : ∃ p, y₂.regs ao = p := ⟨_, rfl⟩
  rw [hPR2] at hR₂
  have k₂ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ ao → k ≠ frontier →
      y₂.regs k = x₂.regs k := hk₂
  have P : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ ao → k ≠ frontier → k ≠ pr1 →
      k ≠ ag → k ≠ ta → k ≠ ab → y₂.regs k = x.regs k := fun k hk d₁ d₂ d₃ d₄ d₅ d₆ => by
    rw [k₂ k hk d₁ d₂, e₂ k d₃ d₄ d₅ d₆, P₁ k hk d₁ d₂ d₄ d₅ d₆]
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  have mx : ∀ c < F, y₂.mem c = x.mem c := fun c hc => by rw [m₂ c (by omega), m₁ c hc]
  have z₀ : y₂.regs cZero = 0 := by
    rw [P cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hx.h0
  have z₁ : y₂.regs cOne = 1 := by
    rw [P cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hx.h1
  have zdd : y₂.regs dd = fr.D := by
    rw [P dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hx.hdd
  have zpc1 : y₂.regs pc1 = PC1 := by
    rw [P pc1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hPC1
  have zpc2 : y₂.regs pc2 = PC2 := by
    rw [P pc2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hPC2
  have zpr1 : y₂.regs pr1 = PR1 := by rw [k₂ pr1 (by simp) (by simp) (by simp)]; exact v₅
  have zcnt : y₂.regs cnt = tbl.length := by
    rw [P cnt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hx.hcnt
  have zii : y₂.regs ii = i := by
    rw [P ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hi
  have zjj : y₂.regs jj = j := by
    rw [P jj (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hj
  obtain ⟨PFR, hPFR⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨PCC, hPCC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ p, x.regs hd = p := ⟨_, rfl⟩
  obtain ⟨PO1, hPO1⟩ : ∃ p, x.regs po1 = p := ⟨_, rfl⟩
  obtain ⟨PO2, hPO2⟩ : ∃ p, x.regs po2 = p := ⟨_, rfl⟩
  have zpfr : y₂.regs pfr = PFR := by
    rw [P pfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hPFR
  have zpc : y₂.regs pc = PCC := by
    rw [P pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hPCC
  have zhd : y₂.regs hd = H := by
    rw [P hd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hH
  have zpo1 : y₂.regs po1 = PO1 := by
    rw [P po1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hPO1
  have zpo2 : y₂.regs po2 = PO2 := by
    rw [P po2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hPO2
  -- the data below `F₂` for the records
  have hfr := hx.hpfr
  have hC := hx.hpc
  have htb := hx.hhd
  rw [hPFR, hF] at hfr
  rw [hPCC, hF] at hC
  rw [hH, hF] at htb
  rw [hPO1] at ho
  rw [hPO2] at ho'
  have hF₁₂ : F ≤ F₂ := by omega
  have r₁ : VecListAt w y₂.mem PC1 L₁.get F₂ := Proj.vecListAt_mono (hc₀.mono_mem mx) hF₁₂
  have r₂ : VecListAt w y₂.mem PC2 L₂.get F₂ := Proj.vecListAt_mono (hc₀'.mono_mem mx) hF₁₂
  have r₃ : RatAt w y₂.mem PR1 (headRho2F G L₁) F₂ := by
    rw [hρ₁]; exact (hR₁.mono_mem m₂).mono hlo₂
  have r₄ : RatAt w y₂.mem PR2 (headRho2F G' L₂) F₂ := by rw [hρ₂]; exact hR₂
  have r₅ : FrameAt (LatticeCoW.hermiteOf O) G G' w y₂.mem PFR fr F₂ :=
    (hfr.mono_mem mx).mono hF₁₂
  have r₆ : CosetAt w y₂.mem PCC C F₂ := (hC.mono_mem mx).mono hF₁₂
  have r₇ : TblAt w y₂.mem H tbl F₂ := TblAt.mono hF₁₂ (TblAt.mono_mem mx htb)
  have r₈ : VecAt w y₂.mem PO1 (centerF G (fiberF G fr.Eb fr.X q.1)) F₂ :=
    RatVec.vecAt_mono (ho.mono_mem mx) hF₁₂
  have r₉ : VecAt w y₂.mem PO2 (centerF G' (fiberF G' fr.Eb' fr.X' q.2)) F₂ :=
    RatVec.vecAt_mono (ho'.mono_mem mx) hF₁₂
  have fz : ∀ c, c ≤ 18 → Fits w (F₂ + c) := fun c hc => hfit.of_le (by omega)
  have g1 : Fits w (F₂ + 1) := fz 1 (by omega)
  have g2 : Fits w (F₂ + 1 + 1) := fz 2 (by omega)
  have g3 : Fits w (F₂ + 1 + 1 + 1) := fz 3 (by omega)
  have g4 : Fits w (F₂ + 1 + 1 + 1 + 1) := fz 4 (by omega)
  have g5 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1) := fz 5 (by omega)
  have g6 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1) := fz 6 (by omega)
  have g7 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 7 (by omega)
  have g8 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 8 (by omega)
  have g9 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 9 (by omega)
  have g10 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 10 (by omega)
  have g11 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 11 (by omega)
  have g12 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 12 (by omega)
  have g13 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 13 (by omega)
  have g14 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 14 (by omega)
  have g15 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 15 (by omega)
  have g16 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 16 (by omega)
  have g17 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 17 (by omega)
  have g18 : Fits w
      (F₂ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 18 (by omega)
  -- 3. the records
  wram_exec [hF₂, hPR2, z₀, z₁, zdd, zpc1, zpc2, zpr1, zcnt, zii, zjj, zpfr, zpc, zhd, zpo1, zpo2]
  refine ⟨?_, by wram_simp, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    fun k hk => ?_⟩
  · wram_simp
    exact yieldAt_reqRec hR (m₀ := y₂.mem) (fun c hc => by
        simp (disch := omega) only [Function.update_of_ne]) (by cell_tac) (by cell_tac)
      (by cell_tac) (by cell_tac) (by cell_tac) (by cell_tac) (by cell_tac) (by cell_tac)
      (by cell_tac) (by cell_tac) (by cell_tac) (by cell_tac) (by cell_tac) (by cell_tac)
      (by cell_tac) (by cell_tac) (by cell_tac) (by cell_tac) r₁ r₃ r₂ r₄ r₅ r₆ r₇ hiY hjY hrest
      r₈ r₉
  · wram_simp; exact mx c hc
  · have a := keepF_ne' K k hk
    have hz : zone K ≤ (k : ℕ) := zone_le_of_loopRegs K k (mem_loopRegs_of_keepF K k hk)
    have n₁ := a preq (by simp)
    have n₂ := a ta (by simp)
    have n₃ := a pst (by simp)
    have n₄ := a res (by simp)
    have n₅ := a frontier (by simp)
    have n₆ := a go (by simp)
    have n₇ := a pr2 (by simp)
    wram_simp
    exact P k hz (a ao (by simp)) n₅ (a pr1 (by simp)) (a ag (by simp)) n₂ (a ab (by simp))

/-- **The last phase in the loop**: `fin`, then `go ← 0` ends the loop. -/
def finStep : Code .standard (zone K + 64) := ram[ ⟪fin K⟫; go ← cZero ]

/-- `finStep` writes `done (step4CoFinish …)` for the rows `tbl.reverse`, within `finTime + 1`
instructions and `finTime` cells. -/
theorem finStep_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 64)) {fr : Step4CoFrame n n'} {C : CosetF n n'} {tbl : Step4CoTable n n'}
    (hx : LoopAt K G G' w fr C tbl x)
    (hfit : Fits w (x.regs frontier + finTime K w G G' fr C tbl.reverse)) :
    ∃ y, ExecWithin w (finStep K) x y (finTime K w G G' fr C tbl.reverse + 1) ∧
      YieldAt R (stateRep (LatticeCoW.hermiteOf O) G G') w y.mem (y.regs res)
        (.done (step4CoFinish BS PF MO (LatticeCoW.hermiteOf O) G G' fr C tbl.reverse))
        (y.regs frontier) ∧
      y.regs go = 0 ∧ x.regs frontier ≤ y.regs frontier ∧
      y.regs frontier ≤ x.regs frontier + finTime K w G G' fr C tbl.reverse ∧
      (∀ c < x.regs frontier, y.mem c = x.mem c) ∧ ∀ k ∈ keepF K, y.regs k = x.regs k := by
  have h₀ := hx.h0
  unfold finStep
  wram_exec
  wram_call (fin_exec K hR (stateRep (LatticeCoW.hermiteOf O) G G') hw x hx.hG hx.hG' hx.hbeta
    hx.hhalf rfl hx.h0 hx.h1 hx.hpg1 hx.hpg2 hx.hpfr hx.hpc hx.hhd hx.hcnt hfit)
    with y₁ ⟨hY₁, hlo₁, hhi₁, hm₁, hk₁⟩
  have z₀ : y₁.regs cZero = 0 := by rw [hk₁ cZero (by simp), h₀]
  wram_exec [z₀]
  refine ⟨by wram_simp; exact hY₁, by wram_simp, by wram_simp; exact hlo₁,
    by wram_simp; exact hhi₁, fun c hc => by wram_simp; exact hm₁ c hc, fun k hk => ?_⟩
  have n₁ := keepF_ne' K k hk go (by simp)
  wram_simp
  exact hk₁ k hk

end Req

/-! ### The table loop -/

/-- **The invariant of the table loop**, at the proof state `some (tbl, rest)` while it runs:
`LoopAt` with the rows `tbl`, the index invariant `IdxAt` of the pairs `rest`, the outcome
`target` of `step4CoAdvance` from there, `go = 1` and the budget `advTime` below `Fend`; at `none`
once it has written the outcome `target` (with `go = 0`). Both keep the registers of `keepF` and
the memory below `f` of `x₀`. -/
def LoopInv (K : Codes BS PF MO O) (R : CoRep n n') (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (x₀ : Data (zone K + 64)) (f Fend : ℕ)
    (fr : Step4CoFrame n n') (C : CosetF n n') (target : Yield (Step4CoState n n') n n') :
    Option (Step4CoTable n n' × List (Vec n × Vec n')) → Data (zone K + 64) → Prop
  | some (tbl, rest), x => LoopAt K G G' w fr C tbl x ∧
      IdxAt G G' fr rest (x.regs ii) (x.regs jj) ∧
      step4CoAdvance BS PF MO (LatticeCoW.hermiteOf O) G G' fr C tbl rest = target ∧
      x.regs go = 1 ∧ (∀ j ∈ keepF K, x.regs j = x₀.regs j) ∧ (∀ c < f, x.mem c = x₀.mem c) ∧
      f ≤ x.regs frontier ∧ x.regs frontier + advTime K w G G' fr C tbl rest ≤ Fend
  | none, x => YieldAt R (stateRep (LatticeCoW.hermiteOf O) G G') w x.mem (x.regs res) target
      (x.regs frontier) ∧ x.regs go = 0 ∧ x.regs cOne = 1 ∧
      (∀ j ∈ keepF K, x.regs j = x₀.regs j) ∧ (∀ c < f, x.mem c = x₀.mem c) ∧
      f ≤ x.regs frontier ∧ x.regs frontier ≤ Fend

/-- The potential of the table loop: `advTime` while it runs, `0` once it is done. -/
def loopμ (K : Codes BS PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step4CoFrame n n') (C : CosetF n n') :
    Option (Step4CoTable n n' × List (Vec n × Vec n')) → ℕ
  | some (tbl, rest) => advTime K w G G' fr C tbl rest
  | none => 0

section Loop

variable (K : Codes BS PF MO O)

/-- **One label pair**: its fibers, the tests of `R_D` (`rdpre1`), then the shell request
(`reqStep`) if they pass and the empty row (`skipStep`) otherwise. -/
def pairStep : Code .standard (zone K + 64) :=
  .seq (pairLoads K) (.seq (rdpre1 K) (.branch (.eq flag cOne) (reqStep K) (skipStep K)))

/-- **The body of the table loop**: a label pair while one is left, the last phase otherwise. -/
def advBody : Code .standard (zone K + 64) :=
  .branch (.lt ii len1) (.branch (.lt jj len2) (pairStep K) (finStep K)) (finStep K)

/-- **The table loop** (`step4CoAdvance`): `go ← 1`, then the body while `go = 1`. -/
def adv : Code .standard (zone K + 64) :=
  .seq (.op (.copy go cOne)) (.loop (.eq go cOne) (advBody K))

set_option maxHeartbeats 8000000 in
/-- **One label pair on the word RAM**, paid by the potential of the loop. -/
theorem pairStep_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x₀ x : Data (zone K + 64)) {f Fend : ℕ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {target : Yield (Step4CoState n n') n n'} {tbl : Step4CoTable n n'}
    {rest : List (Vec n × Vec n')}
    (hs : LoopInv K R G G' w x₀ f Fend fr C target (some (tbl, rest)) x) (hfit : Fits w Fend)
    (hc₁ : x.regs ii < x.regs len1) (hc₂ : x.regs jj < x.regs len2) :
    ∃ s' y t, ExecWithin w (pairStep K) x y t ∧ LoopInv K R G G' w x₀ f Fend fr C target s' y ∧
      t + 4 + loopμ K w G G' fr C s' ≤ advTime K w G G' fr C tbl rest := by
  obtain ⟨hx, hidx, hadv, hgo, hkeep, hmem, hlo, hhi⟩ := hs
  obtain ⟨i, hi⟩ : ∃ i, x.regs ii = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, x.regs jj = j := ⟨_, rfl⟩
  have hiY : i < (labelsF G fr.Eb fr.X).length := by rw [← hi, ← hx.hlen1]; exact hc₁
  have hjY : j < (labelsF G' fr.Eb' fr.X').length := by rw [← hj, ← hx.hlen2]; exact hc₂
  rw [hi, hj] at hidx
  have hrest₀ := hidx.2.2.2
  have hrest := hidx.cons hiY hjY
  set q : Vec n × Vec n' := ((labelsF G fr.Eb fr.X)[i], (labelsF G' fr.Eb' fr.X')[j]) with hq
  set rest' := (step4CoPairs G G' fr).drop (i * (labelsF G' fr.Eb' fr.X').length + j + 1)
    with hrest'
  subst hrest
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi
  have hT := advTime_cons K w G G' fr C tbl q rest'
  set Fb := fiberF G fr.Eb fr.X q.1 with hFb
  set Fb' := fiberF G' fr.Eb' fr.X' q.2 with hFb'
  have hpc : pairCost G G' fr q = rdCost G G' Fb Fb' + 30 := rfl
  -- 1. the fibers
  obtain ⟨x₁, e₁, hV₁, hV₂, hm₁, hk₁⟩ :=
    pairLoads_exec K x hx hi hj hiY hjY (by rw [hF]; exact hfit.of_le (by omega))
  rw [hF] at hV₁ hV₂
  have r₁ : ∀ k ∈ loopRegs K, x₁.regs k = x.regs k := fun k hk =>
    hk₁ k (loopRegs_ne' K k hk ta (by simp)) (loopRegs_ne' K k hk pF1 (by simp))
      (loopRegs_ne' K k hk pF2 (by simp))
  have hF₁ : x₁.regs frontier = F := by rw [hk₁ frontier (by simp) (by simp) (by simp), hF]
  have hx₁ : LoopAt K G G' w fr C tbl x₁ :=
    hx.transfer_same r₁ (hk₁ hd (by simp) (by simp) (by simp))
      (hk₁ cnt (by simp) (by simp) (by simp)) (fun c _ => by rw [hm₁])
      (by rw [hk₁ frontier (by simp) (by simp) (by simp)])
  -- 2. the tests of `R_D`
  have a₁ : MatAt w x₁.mem (x₁.regs pg1) G F := hF₁ ▸ hx₁.hpg1
  have a₂ : MatAt w x₁.mem (x₁.regs pg2) G' F := hF₁ ▸ hx₁.hpg2
  have a₃ : VecListAt w x₁.mem (x₁.regs pF1) Fb.get F := hV₁
  have a₄ : VecListAt w x₁.mem (x₁.regs pF2) Fb'.get F := hV₂
  have a₅ : Fits w (F + rdCost G G' Fb Fb') := hfit.of_le (by omega)
  obtain ⟨x₂, e₂, hfl, hres, hlo₂, hhi₂, hm₂, hk₂⟩ :=
    rdpre1_exec K hw x₁ hx₁.hbeta hx₁.hhalf hF₁ a₁ a₂ a₃ a₄ a₅
  have hm₂' : ∀ c < F, x₂.mem c = x.mem c := fun c hc => by rw [hm₂ c hc, hm₁]
  have r₂ : ∀ k ∈ loopRegs K, x₂.regs k = x.regs k := fun k hk => by
    rw [hk₂ k (zone_le_of_loopRegs K k hk) (loopRegs_ne' K k hk flag (by simp))
      (loopRegs_ne' K k hk po1 (by simp)) (loopRegs_ne' K k hk po2 (by simp))
      (loopRegs_ne' K k hk pc1 (by simp)) (loopRegs_ne' K k hk pc2 (by simp))
      (loopRegs_ne' K k hk frontier (by simp)), r₁ k hk]
  have s₂ : ∀ k : Fin (zone K + 64), zone K ≤ (k : ℕ) → k ≠ flag → k ≠ po1 → k ≠ po2 →
      k ≠ pc1 → k ≠ pc2 → k ≠ frontier → k ≠ ta → k ≠ pF1 → k ≠ pF2 →
      x₂.regs k = x.regs k := fun k hk d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ => by
    rw [hk₂ k hk d₁ d₂ d₃ d₄ d₅ d₆, hk₁ k d₇ d₈ d₉]
  have hx₂ : LoopAt K G G' w fr C tbl x₂ :=
    hx.transfer_same r₂
      (s₂ hd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp))
      (s₂ cnt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)) (by rw [hF]; exact hm₂') (by rw [hF]; exact hlo₂)
  have hi₂ : x₂.regs ii = i := by
    rw [s₂ ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]; exact hi
  have hj₂ : x₂.regs jj = j := by
    rw [s₂ jj (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]; exact hj
  have hgo₂ : x₂.regs go = 1 := by
    rw [s₂ go (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)]; exact hgo
  have hone₂ : x₂.regs cOne = 1 := hx₂.h1
  have htest : BaseCosetsW.rDTest G G' Fb Fb' = step4CoTest G G' fr q :=
    (step4CoTest_eq_rDTest G G' fr q).symm
  by_cases ht : step4CoTest G G' fr q = true
  · -- the shell request
    have hfl1 : x₂.regs flag = 1 := by rw [hfl, htest, ht]; rfl
    obtain ⟨ho, ho', hc, hc'⟩ := hres (by rw [htest]; exact ht)
    have hTq : advTime K w G G' fr C tbl (q :: rest') =
        pairCost G G' fr q + (reqCost G G' fr q + tbl.length) := by rw [hT, ite_eq_left ht]
    have hrq : reqCost G G' fr q = reqTime G G' fr q + 30 := rfl
    have a₆ : Fits w (x₂.regs frontier + reqTime G G' fr q) := hfit.of_le (by omega)
    obtain ⟨y, e₃, hY, hgo₃, hlo₃, hhi₃, hm₃, hk₃⟩ :=
      reqStep_exec K hR hw x₂ hx₂ hi₂ hj₂ hiY hjY rfl hrest₀ ho ho' hc hc' a₆
    have hhi₃' : y.regs frontier ≤ x₂.regs frontier + reqTime G G' fr q := hhi₃
    refine ⟨none, y, 10 + (rdCost G G' Fb Fb' + (reqTime G G' fr q + 1)),
      e₁.seq (e₂.seq (ExecWithin.branch_pos (Cond.holds_eq.2 (by rw [hfl1, hone₂])) e₃)),
      ⟨?_, hgo₃, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← hadv, step4CoAdvance_cons, ite_eq_left ht]; exact hY
    · rw [hk₃ cOne (by simp)]; exact hone₂
    · intro k hk; rw [hk₃ k hk, r₂ k (mem_loopRegs_of_keepF K k hk), hkeep k hk]
    · intro c hc; rw [hm₃ c (by omega), hm₂' c (by omega), hmem c hc]
    · omega
    · omega
    · show _ + 4 + 0 ≤ _
      omega
  · -- the empty row
    have hf' : step4CoTest G G' fr q = false := by simpa using ht
    have hfl0 : x₂.regs flag = 0 := by rw [hfl, htest, hf']; rfl
    have hTq : advTime K w G G' fr C tbl (q :: rest') =
        pairCost G G' fr q + (60 + advTime K w G G' fr C ((q, none) :: tbl) rest') := by
      rw [hT, ite_eq_right ht]
    have hlen := length_le_advTime K w G G' fr C rest' ((q, none) :: tbl)
    rw [List.length_cons] at hlen
    have a₆ : Fits w (x₂.regs frontier + 7) := hfit.of_le (by omega)
    have a₇ : Fits w (tbl.length + 1) := hfit.of_le (by omega)
    obtain ⟨y, e₃, hL, hI, hFy, hmy, hky⟩ := skipStep_exec K x₂ hx₂ hi₂ hj₂ hiY hjY a₆ a₇
    refine ⟨some ((q, none) :: tbl, rest'), y, 10 + (rdCost G G' Fb Fb' + (33 + 2)),
      e₁.seq (e₂.seq (ExecWithin.branch_neg (fun h => by
        rw [Cond.holds_eq, hfl0, hone₂] at h; exact absurd h (by norm_num)) e₃)),
      ⟨hL, hI, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← hadv, step4CoAdvance_cons, ite_eq_right ht]
    · rw [hky go (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)]; exact hgo₂
    · intro k hk
      have a := keepF_ne' K k hk
      rw [hky k (a pfin (by simp)) (a ta (by simp)) (a tb (by simp)) (a tc (by simp))
        (a pent (by simp)) (a hd (by simp)) (a frontier (by simp)) (a cnt (by simp))
        (a jj (by simp)) (a ii (by simp)), r₂ k (mem_loopRegs_of_keepF K k hk), hkeep k hk]
    · intro c hc; rw [hmy c (by omega), hm₂' c (by omega), hmem c hc]
    · omega
    · omega
    · show _ + 4 + advTime K w G G' fr C ((q, none) :: tbl) rest' ≤ _
      omega

/-- **The body of the table loop on the word RAM**, in the form of
`ExecWithin.loop_potential_state`. -/
theorem advBody_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x₀ : Data (zone K + 64)) {f Fend : ℕ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {target : Yield (Step4CoState n n') n n'} (hfit : Fits w Fend) :
    ∀ (s : Option (Step4CoTable n n' × List (Vec n × Vec n'))) (x : Data (zone K + 64)),
      LoopInv K R G G' w x₀ f Fend fr C target s x → (Cond.eq go cOne).Holds x →
      ∃ s' y t, ExecWithin w (advBody K) x y t ∧ LoopInv K R G G' w x₀ f Fend fr C target s' y ∧
        t + 2 + loopμ K w G G' fr C s' ≤ loopμ K w G G' fr C s := by
  intro s x hs hc
  rcases s with _ | ⟨tbl, rest⟩
  · exfalso
    obtain ⟨-, hgo, hone, -⟩ := hs
    rw [Cond.holds_eq, hgo, hone] at hc
    exact absurd hc (by norm_num)
  · have hs₀ := hs
    obtain ⟨hx, hidx, hadv, hgo, hkeep, hmem, hlo, hhi⟩ := hs
    have hfin : ¬ (x.regs ii < x.regs len1 ∧ x.regs jj < x.regs len2) → ∃ y t,
        ExecWithin w (finStep K) x y t ∧ LoopInv K R G G' w x₀ f Fend fr C target none y ∧
        t + 5 ≤ advTime K w G G' fr C tbl rest := by
      intro hn
      have hrest : rest = [] := hidx.nil (by rw [← hx.hlen1, ← hx.hlen2]; exact hn)
      subst hrest
      have hT := advTime_nil K w G G' fr C tbl
      obtain ⟨y, e, hY, hgo', hlo', hhi', hm', hk'⟩ :=
        finStep_exec K hR hw x hx (hfit.of_le (by omega))
      refine ⟨y, _, e, ⟨?_, hgo', ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [← hadv, step4CoAdvance_nil]; exact hY
      · rw [hk' cOne (by simp)]; exact hx.h1
      · intro k hk; rw [hk' k hk, hkeep k hk]
      · intro c hc; rw [hm' c (by omega), hmem c hc]
      · omega
      · omega
    by_cases hc₁ : x.regs ii < x.regs len1
    · by_cases hc₂ : x.regs jj < x.regs len2
      · obtain ⟨s', y, t, e, hI, ht⟩ := pairStep_exec K hR hw x₀ x hs₀ hfit hc₁ hc₂
        exact ⟨s', y, t + 1 + 1, ExecWithin.branch_pos (Cond.holds_lt.2 hc₁)
          (ExecWithin.branch_pos (Cond.holds_lt.2 hc₂) e), hI, by
            show _ ≤ advTime K w G G' fr C tbl rest; omega⟩
      · obtain ⟨y, t, e, hI, ht⟩ := hfin (fun h => hc₂ h.2)
        exact ⟨none, y, t + 2 + 1, ExecWithin.branch_pos (Cond.holds_lt.2 hc₁)
          (ExecWithin.branch_neg (fun h => hc₂ (Cond.holds_lt.1 h)) e), hI, by
            show _ + 2 + 0 ≤ advTime K w G G' fr C tbl rest; omega⟩
    · obtain ⟨y, t, e, hI, ht⟩ := hfin (fun h => hc₁ h.1)
      exact ⟨none, y, t + 2, ExecWithin.branch_neg (fun h => hc₁ (Cond.holds_lt.1 h)) e, hI, by
        show _ + 2 + 0 ≤ advTime K w G G' fr C tbl rest; omega⟩

/-- **The table loop on the word RAM**: from the rows `tbl` and the pairs `rest` (`LoopAt`,
`IdxAt`), `adv` writes the outcome `step4CoAdvance … tbl rest` and puts its address in `res`,
within `advTime + 3` instructions, with the frontier staying below `Fend`. -/
theorem adv_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 64)) {f Fend : ℕ} {fr : Step4CoFrame n n'} {C : CosetF n n'}
    {tbl : Step4CoTable n n'} {rest : List (Vec n × Vec n')} (hx : LoopAt K G G' w fr C tbl x)
    (hidx : IdxAt G G' fr rest (x.regs ii) (x.regs jj)) (hlo : f ≤ x.regs frontier)
    (hhi : x.regs frontier + advTime K w G G' fr C tbl rest ≤ Fend) (hfit : Fits w Fend) :
    ∃ y, ExecWithin w (adv K) x y (advTime K w G G' fr C tbl rest + 3) ∧
      YieldAt R (stateRep (LatticeCoW.hermiteOf O) G G') w y.mem (y.regs res)
        (step4CoAdvance BS PF MO (LatticeCoW.hermiteOf O) G G' fr C tbl rest) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ Fend ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j ∈ keepF K, y.regs j = x.regs j := by
  have h₁ := hx.h1
  unfold adv
  wram_exec [h₁]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ k : Fin (zone K + 64), k ≠ go → x₁.regs k = x.regs k := by
    intro k a; subst hx₁; wram_simp
  have hgo₁ : x₁.regs go = 1 := by subst hx₁; wram_simp [h₁]
  have hI : LoopInv K R G G' w x f Fend fr C
      (step4CoAdvance BS PF MO (LatticeCoW.hermiteOf O) G G' fr C tbl rest) (some (tbl, rest))
      x₁ := by
    refine ⟨hx.transfer_same (fun k hk => e₁ k (loopRegs_ne' K k hk go (by simp)))
        (e₁ hd (by simp)) (e₁ cnt (by simp)) (fun c _ => by rw [em₁])
        (by rw [e₁ frontier (by simp)]),
      by rw [e₁ ii (by simp), e₁ jj (by simp)]; exact hidx, rfl, hgo₁,
      fun k hk => e₁ k (keepF_ne' K k hk go (by simp)), fun c _ => by rw [em₁],
      by rw [e₁ frontier (by simp)]; exact hlo, by rw [e₁ frontier (by simp)]; exact hhi⟩
  obtain ⟨s', y, hrun, hIy, hexit⟩ := ExecWithin.loop_potential_state
    (LoopInv K R G G' w x f Fend fr C _) (loopμ K w G G' fr C) (advBody_exec K hR hw x hfit) hI
  refine WP.of_execWithin hrun ?_
  rcases s' with _ | ⟨tbl', rest'⟩
  · obtain ⟨hY, -, -, hk, hm, hlo', hhi'⟩ := hIy
    exact ⟨by show advTime K w G G' fr C tbl rest + 2 + 1 ≤ _; omega, hY, hlo', hhi', hm, hk⟩
  · exfalso
    obtain ⟨hx', -, -, hgo', -⟩ := hIy
    exact hexit (Cond.holds_eq.2 (by rw [hgo', hx'.h1]))

end Loop

end Step4CoW

end SingleExponentialLIP.WordRAM
