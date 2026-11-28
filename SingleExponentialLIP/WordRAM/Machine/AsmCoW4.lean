import SingleExponentialLIP.WordRAM.Machine.AsmCoW3

/-!
# Lemma 18 on the word RAM: the table loop

Continuation of `AsmCoW3.lean`: the steps of the table loop of the coroutine `asmCo` and the loop
itself, refining `asmCoAdvance` (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors*, the first calls of a transversal element tabulated, then its second
call) exactly; no numbered statement of the paper is proved here.

* `stateAt_first_of_cells`, `stateAt_second_of_cells`: the records of the suspended states
  `first` and `second` from their cells.
* `reqStep` (a pair passing the test: the records of the state `first` and of the outcome
  `call J (first …)`), `finStep` (no pair left: the second call through `second1`, the records of
  the state `second` and of the outcome).
* `pairStep` (the first call through `first1`, its test through `pts1`, then `reqStep` or
  `skipStep`), `advBody`, and **`adv`** (`adv_exec`): the native loop with the proof state
  `LoopInv` and the potential `loopμ` (`advTime`), by `ExecWithin.loop_potential_state`; it writes
  `asmCoAdvance G fr ts T' cands tbl rest` within `advTime … tbl rest + 3` instructions.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmCoW

variable {n n' : ℕ}

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

/-! ### The records of the suspended states -/

section Records

/-- **The state `first` from its cells** at `F`: `[0, →fr, k, →T', →pd, →cands, |cands|, →tbl,
|tbl|, i, j]`, over data valid below `F`. -/
theorem stateAt_first_of_cells {G : Matrix (Fin n) (Fin n) ℚ} {w : ℕ} {m m₀ : ℕ → ℕ}
    {F F' PFR K PT PD PC NC PB NB I J : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))}
    {tbl : AsmCoTable n n'} {q : Vec n × Vec n} {rest : List (Vec n × Vec n)}
    (hm : ∀ c < F, m c = m₀ c) (hF : F + 11 ≤ F')
    (e₀ : m F = 0) (e₁ : m (F + 1) = PFR) (e₂ : m (F + 2) = K) (e₃ : m (F + 3) = PT)
    (e₄ : m (F + 4) = PD) (e₅ : m (F + 5) = PC) (e₆ : m (F + 6) = NC) (e₇ : m (F + 7) = PB)
    (e₈ : m (F + 8) = NB) (e₉ : m (F + 9) = I) (e₁₀ : m (F + 10) = J)
    (hfr : FrameAt HO w m₀ PFR fr F) (hts : ts = fr.R.drop K)
    (hT : Step4CoW.AsmTabAt w m₀ PT T' F) (hpd : PairDataAt G w m₀ PD fr T' F)
    (hc : CandsAt w m₀ PC cands F) (hnc : NC = cands.length) (htb : TblAt w m₀ PB tbl F)
    (hnb : NB = tbl.length) (hI : I < (labsY G fr T').length) (hJ : J < (labsZ G fr T').length)
    (hrest : q :: rest = (asmCoPairs G fr T').drop (I * (labsZ G fr T').length + J)) :
    StateAt HO G w m F (.first fr ts T' cands tbl q rest) F' := by
  refine ⟨by omega, e₀, ?_, by rw [e₂]; exact hts, ?_, ?_, ?_, by rw [e₆]; exact hnc, ?_,
    by rw [e₈]; exact hnb, by rw [e₉]; exact hI, by rw [e₁₀]; exact hJ,
    by rw [e₉, e₁₀]; exact hrest⟩
  · rw [e₁]; exact (hfr.mono_mem hm).mono (by omega)
  · rw [e₃]; exact (hT.mono_mem hm).mono (by omega)
  · rw [e₄]; exact (hpd.mono_mem hm).mono (by omega)
  · rw [e₅]; exact CandsAt.mono (by omega) (CandsAt.mono_mem hm hc)
  · rw [e₇]; exact TblAt.mono (by omega) (TblAt.mono_mem hm htb)

/-- **The state `second` from its cells** at `F`: `[1, →fr, k, →cands, |cands|]`, over data valid
below `F`. -/
theorem stateAt_second_of_cells {G : Matrix (Fin n) (Fin n) ℚ} {w : ℕ} {m m₀ : ℕ → ℕ}
    {F F' PFR K PC NC : ℕ} {fr : AsmCoFrame n n'} {ts : List (GL (Fin fr.node.w) ℤ)}
    {cands : List (Option (CosetF n n'))}
    (hm : ∀ c < F, m c = m₀ c) (hF : F + 5 ≤ F')
    (e₀ : m F = 1) (e₁ : m (F + 1) = PFR) (e₂ : m (F + 2) = K) (e₃ : m (F + 3) = PC)
    (e₄ : m (F + 4) = NC) (hfr : FrameAt HO w m₀ PFR fr F) (hts : ts = fr.R.drop K)
    (hc : CandsAt w m₀ PC cands F) (hnc : NC = cands.length) :
    StateAt HO G w m F (.second fr ts cands) F' := by
  refine ⟨by omega, e₀, ?_, by rw [e₂]; exact hts, ?_, by rw [e₄]; exact hnc⟩
  · rw [e₁]; exact (hfr.mono_mem hm).mono (by omega)
  · rw [e₃]; exact CandsAt.mono (by omega) (CandsAt.mono_mem hm hc)

/-- **The outcome `call J (first …)` from its cells**: at `F` the state `first` (as in
`stateAt_first_of_cells`), at `F + 11` the record `[0, →J, →state]`. -/
theorem yieldAt_first_of_cells {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {w : ℕ} {m m₀ : ℕ → ℕ} {F PFR K PT PD PC NC PB NB I J PJ : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))}
    {tbl : AsmCoTable n n'} {q : Vec n × Vec n} {rest : List (Vec n × Vec n)} {Jt : AsmTab n n'}
    (hm : ∀ c < F, m c = m₀ c)
    (e₀ : m F = 0) (e₁ : m (F + 1) = PFR) (e₂ : m (F + 2) = K) (e₃ : m (F + 3) = PT)
    (e₄ : m (F + 4) = PD) (e₅ : m (F + 5) = PC) (e₆ : m (F + 6) = NC) (e₇ : m (F + 7) = PB)
    (e₈ : m (F + 8) = NB) (e₉ : m (F + 9) = I) (e₁₀ : m (F + 10) = J) (e₁₁ : m (F + 11) = 0)
    (e₁₂ : m (F + 12) = PJ) (e₁₃ : m (F + 13) = F)
    (hJt : Step4CoW.AsmTabAt w m₀ PJ Jt F)
    (hfr : FrameAt HO w m₀ PFR fr F) (hts : ts = fr.R.drop K)
    (hT : Step4CoW.AsmTabAt w m₀ PT T' F) (hpd : PairDataAt G w m₀ PD fr T' F)
    (hc : CandsAt w m₀ PC cands F) (hnc : NC = cands.length) (htb : TblAt w m₀ PB tbl F)
    (hnb : NB = tbl.length) (hI : I < (labsY G fr T').length) (hJ : J < (labsZ G fr T').length)
    (hrest : q :: rest = (asmCoPairs G fr T').drop (I * (labsZ G fr T').length + J)) :
    GYieldAt (coRep G G') (stateRep HO G) w m (F + 11) (.call Jt (.first fr ts T' cands tbl q rest))
      (F + 14) := by
  refine ⟨by omega, e₁₁, ?_, ?_⟩
  · rw [show F + 11 + 1 = F + 12 by omega, e₁₂]
    exact (hJt.mono_mem hm).mono (by omega)
  · rw [show F + 11 + 2 = F + 13 by omega, e₁₃]
    exact stateAt_first_of_cells hm (by omega) e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ hfr hts hT hpd
      hc hnc htb hnb hI hJ hrest

/-- **The outcome `call J (second …)` from its cells**: at `F` the state `second` (as in
`stateAt_second_of_cells`), at `F + 5` the record `[0, →J, →state]`. -/
theorem yieldAt_second_of_cells {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {w : ℕ} {m m₀ : ℕ → ℕ} {F PFR K PC NC PJ : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {cands : List (Option (CosetF n n'))} {Jt : AsmTab n n'}
    (hm : ∀ c < F, m c = m₀ c)
    (e₀ : m F = 1) (e₁ : m (F + 1) = PFR) (e₂ : m (F + 2) = K) (e₃ : m (F + 3) = PC)
    (e₄ : m (F + 4) = NC) (e₅ : m (F + 5) = 0) (e₆ : m (F + 6) = PJ) (e₇ : m (F + 7) = F)
    (hJt : Step4CoW.AsmTabAt w m₀ PJ Jt F) (hfr : FrameAt HO w m₀ PFR fr F)
    (hts : ts = fr.R.drop K) (hc : CandsAt w m₀ PC cands F) (hnc : NC = cands.length) :
    GYieldAt (coRep G G') (stateRep HO G) w m (F + 5) (.call Jt (.second fr ts cands)) (F + 8) := by
  refine ⟨by omega, e₅, ?_, ?_⟩
  · rw [show F + 5 + 1 = F + 6 by omega, e₆]
    exact (hJt.mono_mem hm).mono (by omega)
  · rw [show F + 5 + 2 = F + 7 by omega, e₇]
    exact stateAt_second_of_cells (G := G) hm (by omega) e₀ e₁ e₂ e₃ e₄ hfr hts hc hnc

end Records

/-! ### The steps of the table loop -/

/-- The registers of the transitions kept by the table loop, the transversal loop and both
transitions: the environment pointer, `beta`, `half`. -/
abbrev keepT (Φ : Phases BS PF MO HO) : List (Fin (zone Φ + 48)) := [env, beta, half]

/-- The registers of `keepT` are kept by the steps of the table loop. -/
theorem mem_loopRegs_of_keepT (Φ : Phases BS PF MO HO) : ∀ j ∈ keepT Φ, j ∈ loopRegs Φ := by
  intro j hj
  simp only [keepT, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> simp

section Steps

variable (Φ : Phases BS PF MO HO)

/-- **A first call passing the test**: the record of the state `first` at the frontier, then the
record `[0, →J, →state]` of the outcome (`J` at `pJ`), and `go ← 0`. -/
def reqStep : Code .standard (zone Φ + 48) := ram[
  pst ← frontier; *pst ← cZero; ta ← pst + cOne; *ta ← pfr; ta ← ta + cOne; *ta ← kk;
  ta ← ta + cOne; *ta ← pT; ta ← ta + cOne; *ta ← ppd; ta ← ta + cOne; *ta ← pcn;
  ta ← ta + cOne; *ta ← ncn; ta ← ta + cOne; *ta ← ptb; ta ← ta + cOne; *ta ← ntb;
  ta ← ta + cOne; *ta ← ii; ta ← ta + cOne; *ta ← jj;
  res ← ta + cOne; *res ← cZero; ta ← res + cOne; *ta ← pJ; ta ← ta + cOne; *ta ← pst;
  frontier ← ta + cOne; go ← cZero ]

set_option maxHeartbeats 4000000 in
/-- **The request of a first call on the word RAM**: from the first call `J` at `pJ` of the pair
`q = (π₁Y[i], π₁Z[j])`, `reqStep` writes the outcome `call J (first fr ts T' cands tbl q rest)`,
within `40` instructions and `14` cells. -/
theorem reqStep_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data (zone Φ + 48)) {fr : AsmCoFrame n n'} {ts : List (GL (Fin fr.node.w) ℤ)}
    {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))} {tbl : AsmCoTable n n'}
    {q : Vec n × Vec n} {rest : List (Vec n × Vec n)} {i j : ℕ} {J : AsmTab n n'}
    (hx : LoopAt Φ G G' w fr ts T' cands tbl x) (hi : x.regs ii = i) (hj : x.regs jj = j)
    (hiY : i < (labsY G fr T').length) (hjZ : j < (labsZ G fr T').length)
    (hrest : q :: rest = (asmCoPairs G fr T').drop (i * (labsZ G fr T').length + j))
    (hJ : Step4CoW.AsmTabAt w x.mem (x.regs pJ) J (x.regs frontier))
    (hfit : Fits w (x.regs frontier + 14)) :
    ∃ y, ExecWithin w (reqStep Φ) x y 40 ∧
      GYieldAt (coRep G G') (stateRep HO G) w y.mem (y.regs res)
        (.call J (.first fr ts T' cands tbl q rest)) (y.regs frontier) ∧
      y.regs go = 0 ∧ y.regs frontier = x.regs frontier + 14 ∧
      (∀ c < x.regs frontier, y.mem c = x.mem c) ∧
      ∀ k : Fin (zone Φ + 48), k ≠ pst → k ≠ ta → k ≠ res → k ≠ frontier → k ≠ go →
        y.regs k = x.regs k := by
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PFR, hPFR⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ p, x.regs kk = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs ppd = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pcn = p := ⟨_, rfl⟩
  obtain ⟨NC, hNC⟩ : ∃ p, x.regs ncn = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ p, x.regs ntb = p := ⟨_, rfl⟩
  obtain ⟨PJ, hPJ⟩ : ∃ p, x.regs pJ = p := ⟨_, rfl⟩
  have c₁ : x.regs cOne = 1 := hx.ctx.h1
  have c₀ : x.regs cZero = 0 := hx.ctx.h0
  have hfr := hx.hpfr
  have hT := hx.hpT
  have hpd := hx.hppd
  have hc := hx.hpcn
  have htb := hx.hptb
  rw [hPFR, hF] at hfr
  rw [hPT, hF] at hT
  rw [hPD, hF] at hpd
  rw [hPC, hF] at hc
  rw [hPB, hF] at htb
  rw [hPJ, hF] at hJ
  have hnc : NC = cands.length := by rw [← hNC]; exact hx.hncn
  have hnb : NB = tbl.length := by rw [← hNB]; exact hx.hntb
  have hts : ts = fr.R.drop K := by rw [← hK]; exact hx.hkk
  rw [hF] at hfit
  have fz : ∀ c, c ≤ 14 → Fits w (F + c) := fun c hc => hfit.of_le (by omega)
  have g1 := fz 1 (by omega)
  have g2 : Fits w (F + 1 + 1) := fz 2 (by omega)
  have g3 : Fits w (F + 1 + 1 + 1) := fz 3 (by omega)
  have g4 : Fits w (F + 1 + 1 + 1 + 1) := fz 4 (by omega)
  have g5 : Fits w (F + 1 + 1 + 1 + 1 + 1) := fz 5 (by omega)
  have g6 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := fz 6 (by omega)
  have g7 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 7 (by omega)
  have g8 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 8 (by omega)
  have g9 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 9 (by omega)
  have g10 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 10 (by omega)
  have g11 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 11 (by omega)
  have g12 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 12 (by omega)
  have g13 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 13 (by omega)
  have g14 : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) :=
    fz 14 (by omega)
  unfold reqStep
  wram_exec [hF, hPFR, hK, hPT, hPD, hPC, hNC, hPB, hNB, hi, hj, hPJ, c₁, c₀]
  refine ⟨?_, by wram_simp, by wram_simp; omega, fun c hc => by wram_simp,
    fun k a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩
  wram_simp
  exact yieldAt_first_of_cells (m₀ := x.mem) (fun c hc => by
      simp (disch := omega) only [Function.update_of_ne]) (by asm_cell_tac) (by asm_cell_tac)
    (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac)
    (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac)
    (by asm_cell_tac) (by asm_cell_tac) hJ hfr hts hT hpd hc hnc htb hnb hiY hjZ hrest

/-- **No pair left**: the second call (`second1`), the record of the state `second` at the
frontier, then the record `[0, →J, →state]` of the outcome, and `go ← 0`. -/
def finStep : Code .standard (zone Φ + 48) := ram[
  ⟪second1 Φ⟫;
  pst ← frontier; *pst ← cOne; ta ← pst + cOne; *ta ← pfr; ta ← ta + cOne; *ta ← kk;
  ta ← ta + cOne; *ta ← pcn; ta ← ta + cOne; *ta ← ncn;
  res ← ta + cOne; *res ← cZero; ta ← res + cOne; *ta ← ao; ta ← ta + cOne; *ta ← pst;
  frontier ← ta + cOne; go ← cZero ]

set_option maxHeartbeats 4000000 in
/-- **The second call on the word RAM**: with no pair left, `finStep` writes the outcome
`call (asmCoSecondReq G fr T' tbl.reverse) (second fr ts cands)`, within
`Φ.second.time w G fr T' tbl.reverse + 50` instructions and cells. -/
theorem finStep_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))}
    {tbl : AsmCoTable n n'} (hx : LoopAt Φ G G' w fr ts T' cands tbl x)
    (hfit : Fits w (x.regs frontier + Φ.second.time w G fr T' tbl.reverse + 50)) :
    ∃ y, ExecWithin w (finStep Φ) x y (Φ.second.time w G fr T' tbl.reverse + 50) ∧
      GYieldAt (coRep G G') (stateRep HO G) w y.mem (y.regs res)
        (.call (asmCoSecondReq G fr T' tbl.reverse) (.second fr ts cands)) (y.regs frontier) ∧
      y.regs go = 0 ∧ x.regs frontier ≤ y.regs frontier ∧
      y.regs frontier ≤ x.regs frontier + Φ.second.time w G fr T' tbl.reverse + 50 ∧
      (∀ c < x.regs frontier, y.mem c = x.mem c) ∧
      ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ frontier → k ≠ pst → k ≠ ta →
        k ≠ res → k ≠ go → y.regs k = x.regs k := by
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hfit ⊢
  have hfr := hx.hpfr
  have hT := hx.hpT
  have hpd := hx.hppd
  have hc := hx.hpcn
  have htb := hx.hptb
  have hpg := hx.ctx.hpg1
  rw [hF] at hfr hT hpd hc htb hpg
  unfold finStep
  wram_exec
  wram_call (second1_exec Φ hw x hx.ctx.hG hx.ctx.hbeta hx.ctx.hhalf hF hpg hfr hT hpd htb
    hx.hntb hx.ctx.hnn2 (hfit.of_le (by omega))) with y₁ ⟨hO₁, hlo₁, hhi₁, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hO₁ hlo₁ hhi₁
  obtain ⟨PJ, hPJ⟩ : ∃ p, y₁.regs ao = p := ⟨_, rfl⟩
  rw [hPJ] at hO₁
  have k₁ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ frontier →
      y₁.regs k = x.regs k := hk₁
  obtain ⟨PFR, hPFR⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ p, x.regs kk = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pcn = p := ⟨_, rfl⟩
  obtain ⟨NC, hNC⟩ : ∃ p, x.regs ncn = p := ⟨_, rfl⟩
  have z₁ : y₁.regs pfr = PFR := by rw [k₁ pfr (by simp) (by simp) (by simp), hPFR]
  have z₂ : y₁.regs kk = K := by rw [k₁ kk (by simp) (by simp) (by simp), hK]
  have z₃ : y₁.regs pcn = PC := by rw [k₁ pcn (by simp) (by simp) (by simp), hPC]
  have z₄ : y₁.regs ncn = NC := by rw [k₁ ncn (by simp) (by simp) (by simp), hNC]
  have z₅ : y₁.regs cOne = 1 := by rw [k₁ cOne (by simp) (by simp) (by simp)]; exact hx.ctx.h1
  have z₆ : y₁.regs cZero = 0 := by rw [k₁ cZero (by simp) (by simp) (by simp)]; exact hx.ctx.h0
  rw [hPFR] at hfr
  rw [hPC] at hc
  have hnc : NC = cands.length := by rw [← hNC]; exact hx.hncn
  have hts : ts = fr.R.drop K := by rw [← hK]; exact hx.hkk
  have mx : ∀ c < F, y₁.mem c = x.mem c := hm₁
  have r₁ : FrameAt HO w y₁.mem PFR fr F₁ := (hfr.mono_mem mx).mono hlo₁
  have r₂ : CandsAt w y₁.mem PC cands F₁ := CandsAt.mono hlo₁ (CandsAt.mono_mem mx hc)
  have fz : ∀ c, c ≤ 8 → Fits w (F₁ + c) := fun c hc => hfit.of_le (by omega)
  have g1 : Fits w (F₁ + 1) := fz 1 (by omega)
  have g2 : Fits w (F₁ + 1 + 1) := fz 2 (by omega)
  have g3 : Fits w (F₁ + 1 + 1 + 1) := fz 3 (by omega)
  have g4 : Fits w (F₁ + 1 + 1 + 1 + 1) := fz 4 (by omega)
  have g5 : Fits w (F₁ + 1 + 1 + 1 + 1 + 1) := fz 5 (by omega)
  have g6 : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1) := fz 6 (by omega)
  have g7 : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 7 (by omega)
  have g8 : Fits w (F₁ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 8 (by omega)
  wram_exec [hF₁, hPJ, z₁, z₂, z₃, z₄, z₅, z₆]
  refine ⟨?_, by wram_simp, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; exact mx c hc, fun k hk a₁ a₂ a₃ a₄ a₅ a₆ => ?_⟩
  · wram_simp
    exact yieldAt_second_of_cells (m₀ := y₁.mem) (fun c hc => by
        simp (disch := omega) only [Function.update_of_ne]) (by asm_cell_tac) (by asm_cell_tac)
      (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac) (by asm_cell_tac)
      (by asm_cell_tac) hO₁ r₁ hts r₂ hnc
  · wram_simp
    exact k₁ k hk a₁ a₂

/-- The copies of the first call (`ao`) into `pJ` and `pti`. -/
def copyJ : Code .standard (zone Φ + 48) := ram[ pJ ← ao; pti ← ao ]

/-- `copyJ` copies `ao` into `pJ` and `pti` in `2` instructions. -/
theorem copyJ_exec {w : ℕ} (x : Data (zone Φ + 48)) :
    ExecWithin w (copyJ Φ) x ((x.set pJ (x.regs ao)).set pti (x.regs ao)) 2 := by
  unfold copyJ
  wram_exec

end Steps

/-! ### The table loop -/

/-- **The proof state of the table loop**, with target outcome `target`: at `some (tbl, rest)` the
loop registers (`LoopAt`) with the rows `tbl`, the index invariant for the pairs `rest`, the target
`asmCoAdvance … tbl rest`, `go = 1` and the budget `advTime` below `Fend`; at `none` once it has
written the outcome `target` (with `go = 0`). Both keep the registers of `keepT` and the memory
below `f` of `x₀`. -/
def LoopInv (Φ : Phases BS PF MO HO) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (x₀ : Data (zone Φ + 48)) (f Fend : ℕ)
    (fr : AsmCoFrame n n') (ts : List (GL (Fin fr.node.w) ℤ)) (T' : AsmTab n n')
    (cands : List (Option (CosetF n n')))
    (target : GYield (AsmCoState n n') (AsmTab n n') (Option (CosetF n n'))) :
    Option (AsmCoTable n n' × List (Vec n × Vec n)) → Data (zone Φ + 48) → Prop
  | some (tbl, rest), x => LoopAt Φ G G' w fr ts T' cands tbl x ∧
      IdxAt G fr T' rest (x.regs ii) (x.regs jj) ∧
      asmCoAdvance G fr ts T' cands tbl rest = target ∧
      x.regs go = 1 ∧ (∀ j ∈ keepT Φ, x.regs j = x₀.regs j) ∧ (∀ c < f, x.mem c = x₀.mem c) ∧
      f ≤ x.regs frontier ∧ x.regs frontier + advTime Φ w G fr T' tbl rest ≤ Fend
  | none, x => GYieldAt (coRep G G') (stateRep HO G) w x.mem (x.regs res) target
      (x.regs frontier) ∧ x.regs go = 0 ∧ x.regs cOne = 1 ∧
      (∀ j ∈ keepT Φ, x.regs j = x₀.regs j) ∧ (∀ c < f, x.mem c = x₀.mem c) ∧
      f ≤ x.regs frontier ∧ x.regs frontier ≤ Fend

/-- The potential of the table loop: `advTime` while it runs, `0` once it is done. -/
def loopμ (Φ : Phases BS PF MO HO) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (fr : AsmCoFrame n n') (T' : AsmTab n n') :
    Option (AsmCoTable n n' × List (Vec n × Vec n)) → ℕ
  | some (tbl, rest) => advTime Φ w G fr T' tbl rest
  | none => 0

section Loop

variable (Φ : Phases BS PF MO HO)

/-- **One label pair**: its first call (`first1`), the test (`pts1` on the first call), then the
request (`reqStep`) if the point counts agree and the row `none` (`skipStep`) otherwise. -/
def pairStep : Code .standard (zone Φ + 48) :=
  .seq (first1 Φ) (.seq (copyJ Φ) (.seq (pts1 Φ) (.branch (.eq d1 d2) (reqStep Φ) (skipStep Φ))))

/-- **The body of the table loop**: a label pair while one is left, the second call otherwise. -/
def advBody : Code .standard (zone Φ + 48) :=
  .branch (.lt ii lenA) (.branch (.lt jj lenB) (pairStep Φ) (finStep Φ)) (finStep Φ)

/-- **The table loop** (`asmCoAdvance`): `go ← 1`, then the body while `go = 1`. -/
def adv : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy go cOne)) (.loop (.eq go cOne) (advBody Φ))

set_option maxHeartbeats 8000000 in
/-- **One label pair on the word RAM**, paid by the potential of the loop. -/
theorem pairStep_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (hw : 2 ≤ w) (x₀ x : Data (zone Φ + 48)) {f Fend : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))}
    {target : GYield (AsmCoState n n') (AsmTab n n') (Option (CosetF n n'))}
    {tbl : AsmCoTable n n'} {rest : List (Vec n × Vec n)}
    (hs : LoopInv Φ G G' w x₀ f Fend fr ts T' cands target (some (tbl, rest)) x)
    (hfit : Fits w Fend) (hc₁ : x.regs ii < x.regs lenA) (hc₂ : x.regs jj < x.regs lenB) :
    ∃ s' y t, ExecWithin w (pairStep Φ) x y t ∧
      LoopInv Φ G G' w x₀ f Fend fr ts T' cands target s' y ∧
      t + 4 + loopμ Φ w G fr T' s' ≤ advTime Φ w G fr T' tbl rest := by
  obtain ⟨hx, hidx, hadv, hgo, hkeep, hmem, hlo, hhi⟩ := hs
  obtain ⟨i, hi⟩ : ∃ i, x.regs ii = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, x.regs jj = j := ⟨_, rfl⟩
  have hiY : i < (labsY G fr T').length := by rw [← hi, ← hx.hlenA]; exact hc₁
  have hjZ : j < (labsZ G fr T').length := by rw [← hj, ← hx.hlenB]; exact hc₂
  rw [hi, hj] at hidx
  have hrest₀ := hidx.2.2.2
  have hrest := hidx.cons hiY hjZ
  set q : Vec n × Vec n := ((labsY G fr T')[i], (labsZ G fr T')[j]) with hq
  set rest' := (asmCoPairs G fr T').drop (i * (labsZ G fr T').length + j + 1) with hrest'
  subst hrest
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi
  have hT := advTime_cons Φ w G fr T' tbl q rest'
  set J := asmCoFirstReq G fr T' q with hJdef
  have hpc : pairCost Φ w G fr T' q = Φ.first.time w G fr T' q + Φ.pts.time w J + 60 := rfl
  -- 1. the first call
  have a₁ : MatAt w x.mem (x.regs pg1) G F := hF ▸ hx.ctx.hpg1
  have a₂ : FrameAt HO w x.mem (x.regs pfr) fr F := hF ▸ hx.hpfr
  have a₃ : Step4CoW.AsmTabAt w x.mem (x.regs pT) T' F := hF ▸ hx.hpT
  have a₄ : PairDataAt G w x.mem (x.regs ppd) fr T' F := hF ▸ hx.hppd
  have a₅ : Fits w (F + Φ.first.time w G fr T' q + 20) := hfit.of_le (by omega)
  obtain ⟨x₁, e₁, hJ₁, hlo₁, hhi₁, hm₁, hk₁⟩ := first1_exec Φ hw x (q := q) hx.ctx.hG
    hx.ctx.hbeta hx.ctx.hhalf hF a₁ a₂ a₃ a₄ hi hj hiY hjZ hq a₅
  obtain ⟨F₁, hF₁⟩ : ∃ F, x₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hJ₁ hlo₁ hhi₁
  -- 2. the copies
  set x₂ := (x₁.set pJ (x₁.regs ao)).set pti (x₁.regs ao) with hx₂
  have e₂ := copyJ_exec Φ (w := w) x₁
  have em₂ : x₂.mem = x₁.mem := rfl
  have k₂ : ∀ k : Fin (zone Φ + 48), k ≠ pJ → k ≠ pti → x₂.regs k = x₁.regs k := by
    intro k a b; rw [hx₂]; wram_simp
  have v₂ : x₂.regs pJ = x₁.regs ao := by rw [hx₂]; wram_simp
  have v₂' : x₂.regs pti = x₁.regs ao := by rw [hx₂]; wram_simp
  have r₂ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ frontier → k ≠ pJ →
      k ≠ pti → x₂.regs k = x.regs k := fun k hk b₁ b₂ b₃ b₄ => by
    rw [k₂ k b₃ b₄, hk₁ k hk b₁ b₂]
  have hF₂ : x₂.regs frontier = F₁ := by rw [k₂ frontier (by simp) (by simp), hF₁]
  -- 3. the test
  have a₆ : Step4CoW.AsmTabAt w x₂.mem (x₂.regs pti) J F₁ := by rw [v₂', em₂]; exact hJ₁
  have hbeta₂ : x₂.regs beta = radix w := by
    rw [r₂ beta (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hx.ctx.hbeta
  have hhalf₂ : x₂.regs half = w / 2 := by
    rw [r₂ half (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hx.ctx.hhalf
  have a₇ : Fits w (F₁ + Φ.pts.time w J + 20) := hfit.of_le (by omega)
  obtain ⟨x₃, e₃, -, hd₁, hd₂, hlo₃, hhi₃, hm₃, hk₃⟩ :=
    pts1_exec Φ hw x₂ hbeta₂ hhalf₂ hF₂ a₆ a₇
  obtain ⟨F₂, hF₃⟩ : ∃ F, x₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hlo₃ hhi₃
  have r₃ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ frontier → k ≠ pJ →
      k ≠ pti → k ≠ d1 → k ≠ d2 → x₃.regs k = x.regs k := fun k hk b₁ b₂ b₃ b₄ b₅ b₆ => by
    rw [hk₃ k hk b₁ b₅ b₆ b₂, r₂ k hk b₁ b₂ b₃ b₄]
  have m₃ : ∀ c < F, x₃.mem c = x.mem c := fun c hc => by
    rw [hm₃ c (by omega), em₂, hm₁ c hc]
  have hloopR : ∀ k ∈ loopRegs Φ, x₃.regs k = x.regs k := fun k hk => by
    obtain ⟨hz, h⟩ := loopRegs_ne Φ k hk
    exact r₃ k hz (h ao (by simp)) (h frontier (by simp)) (h pJ (by simp)) (h pti (by simp))
      (h d1 (by simp)) (h d2 (by simp))
  have hptb₃ : x₃.regs ptb = x.regs ptb :=
    r₃ ptb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hntb₃ : x₃.regs ntb = x.regs ntb :=
    r₃ ntb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hx₃ : LoopAt Φ G G' w fr ts T' cands tbl x₃ :=
    hx.transfer_same hloopR hptb₃ hntb₃ (by rw [hF]; exact m₃) (by rw [hF, hF₃]; omega)
  have hi₃ : x₃.regs ii = i := by
    rw [r₃ ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hi
  have hj₃ : x₃.regs jj = j := by
    rw [r₃ jj (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hj
  have hJ₃ : Step4CoW.AsmTabAt w x₃.mem (x₃.regs pJ) J (x₃.regs frontier) := by
    rw [hk₃ pJ (by simp) (by simp) (by simp) (by simp) (by simp), v₂, hF₃]
    exact (hJ₁.mono_mem fun c hc => by rw [hm₃ c hc, em₂]).mono hlo₃
  have hkeep₃ : ∀ k ∈ keepT Φ, x₃.regs k = x₀.regs k := fun k hk => by
    rw [hloopR k (mem_loopRegs_of_keepT Φ k hk), hkeep k hk]
  have hgo₃ : x₃.regs go = 1 := by
    rw [r₃ go (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hgo
  have hone₃ : x₃.regs cOne = 1 := hx₃.ctx.h1
  have htest : asmCoTest G fr T' q = decide (x₃.regs d1 = x₃.regs d2) := by
    rw [hd₁, hd₂]; rfl
  by_cases ht : asmCoTest G fr T' q = true
  · -- the request
    have hdd : x₃.regs d1 = x₃.regs d2 := of_decide_eq_true (htest ▸ ht)
    have hTq : advTime Φ w G fr T' tbl (q :: rest') =
        pairCost Φ w G fr T' q + (60 + tbl.length) := by rw [hT, ite_eq_left ht]
    have a₈ : Fits w (x₃.regs frontier + 14) := by rw [hF₃]; exact hfit.of_le (by omega)
    obtain ⟨y, e₄, hY, hgo₄, hF₄, hm₄, hk₄⟩ :=
      reqStep_exec Φ x₃ hx₃ hi₃ hj₃ hiY hjZ hrest₀ hJ₃ a₈
    refine ⟨none, y, Φ.first.time w G fr T' q + 20 + (2 + (Φ.pts.time w J + 20 + (40 + 1))),
      e₁.seq (e₂.seq (e₃.seq (ExecWithin.branch_pos (Cond.holds_eq.2 hdd) e₄))),
      ⟨?_, hgo₄, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← hadv, asmCoAdvance_cons_of_true G fr ts T' cands tbl rest' ht]; exact hY
    · rw [hk₄ cOne (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hone₃
    · intro k hk
      have hk' := mem_loopRegs_of_keepT Φ k hk
      obtain ⟨-, h⟩ := loopRegs_ne Φ k hk'
      rw [hk₄ k (h pst (by simp)) (h ta (by simp)) (h res (by simp)) (h frontier (by simp))
        (h go (by simp)), hkeep₃ k hk]
    · intro c hc; rw [hm₄ c (by omega), m₃ c (by omega), hmem c hc]
    · omega
    · omega
    · show _ + 4 + 0 ≤ _
      omega
  · -- the row `none`
    have hf' : asmCoTest G fr T' q = false := by simpa using ht
    have hdd : ¬ x₃.regs d1 = x₃.regs d2 := fun h => by
      rw [htest] at hf'; exact absurd h (of_decide_eq_false hf')
    have hTq : advTime Φ w G fr T' tbl (q :: rest') =
        pairCost Φ w G fr T' q + (60 + advTime Φ w G fr T' ((q, none) :: tbl) rest') := by
      rw [hT, ite_eq_right ht]
    have hlen := length_le_advTime Φ w G fr T' rest' ((q, none) :: tbl)
    rw [List.length_cons] at hlen
    have a₈ : Fits w (x₃.regs frontier + 5) := by rw [hF₃]; exact hfit.of_le (by omega)
    have a₉ : Fits w (tbl.length + 1) := hfit.of_le (by omega)
    obtain ⟨y, e₄, hL, hI, hFy, hmy, hky⟩ := skipStep_exec Φ x₃ hx₃ hi₃ hj₃ hiY hjZ a₈ a₉
    refine ⟨some ((q, none) :: tbl, rest'), y,
      Φ.first.time w G fr T' q + 20 + (2 + (Φ.pts.time w J + 20 + (31 + 2))),
      e₁.seq (e₂.seq (e₃.seq (ExecWithin.branch_neg (fun h => hdd (Cond.holds_eq.1 h)) e₄))),
      ⟨hL, hI, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← hadv, asmCoAdvance_cons_of_false G fr ts T' cands tbl rest' hf']
    · rw [hky go (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp)]; exact hgo₃
    · intro k hk
      have hk' := mem_loopRegs_of_keepT Φ k hk
      obtain ⟨-, h⟩ := loopRegs_ne Φ k hk'
      rw [hky k (h pans (by simp)) (h ta (by simp)) (h tb (by simp)) (h tc (by simp))
        (h pent (by simp)) (h ptb (by simp)) (h frontier (by simp)) (h ntb (by simp))
        (h jj (by simp)) (h ii (by simp)), hkeep₃ k hk]
    · intro c hc; rw [hmy c (by omega), m₃ c (by omega), hmem c hc]
    · omega
    · omega
    · show _ + 4 + advTime Φ w G fr T' ((q, none) :: tbl) rest' ≤ _
      omega

/-- **The body of the table loop on the word RAM**, in the form of
`ExecWithin.loop_potential_state`. -/
theorem advBody_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (hw : 2 ≤ w) (x₀ : Data (zone Φ + 48)) {f Fend : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))}
    {target : GYield (AsmCoState n n') (AsmTab n n') (Option (CosetF n n'))}
    (hfit : Fits w Fend) :
    ∀ (s : Option (AsmCoTable n n' × List (Vec n × Vec n))) (x : Data (zone Φ + 48)),
      LoopInv Φ G G' w x₀ f Fend fr ts T' cands target s x → (Cond.eq go cOne).Holds x →
      ∃ s' y t, ExecWithin w (advBody Φ) x y t ∧
        LoopInv Φ G G' w x₀ f Fend fr ts T' cands target s' y ∧
        t + 2 + loopμ Φ w G fr T' s' ≤ loopμ Φ w G fr T' s := by
  intro s x hs hc
  rcases s with _ | ⟨tbl, rest⟩
  · exfalso
    obtain ⟨-, hgo, hone, -⟩ := hs
    rw [Cond.holds_eq, hgo, hone] at hc
    exact absurd hc (by norm_num)
  · have hs₀ := hs
    obtain ⟨hx, hidx, hadv, hgo, hkeep, hmem, hlo, hhi⟩ := hs
    have hfin : ¬ (x.regs ii < x.regs lenA ∧ x.regs jj < x.regs lenB) → ∃ y t,
        ExecWithin w (finStep Φ) x y t ∧
          LoopInv Φ G G' w x₀ f Fend fr ts T' cands target none y ∧
          t + 5 ≤ advTime Φ w G fr T' tbl rest := by
      intro hn
      have hrest : rest = [] := hidx.nil (by rw [← hx.hlenA, ← hx.hlenB]; exact hn)
      subst hrest
      have hT := advTime_nil Φ w G fr T' tbl
      obtain ⟨y, e, hY, hgo', hlo', hhi', hm', hk'⟩ :=
        finStep_exec Φ hw x hx (hfit.of_le (by omega))
      refine ⟨y, _, e, ⟨?_, hgo', ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [← hadv, asmCoAdvance_nil]; exact hY
      · rw [hk' cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hx.ctx.h1
      · intro k hk
        have hkk := mem_loopRegs_of_keepT Φ k hk
        obtain ⟨hz, h⟩ := loopRegs_ne Φ k hkk
        rw [hk' k hz (h ao (by simp)) (h frontier (by simp)) (h pst (by simp)) (h ta (by simp))
          (h res (by simp)) (h go (by simp)), hkeep k hk]
      · intro c hc; rw [hm' c (by omega), hmem c hc]
      · omega
      · omega
    by_cases hc₁ : x.regs ii < x.regs lenA
    · by_cases hc₂ : x.regs jj < x.regs lenB
      · obtain ⟨s', y, t, e, hI, ht⟩ := pairStep_exec Φ hw x₀ x hs₀ hfit hc₁ hc₂
        exact ⟨s', y, t + 1 + 1, ExecWithin.branch_pos (Cond.holds_lt.2 hc₁)
          (ExecWithin.branch_pos (Cond.holds_lt.2 hc₂) e), hI, by
            show _ ≤ advTime Φ w G fr T' tbl rest; omega⟩
      · obtain ⟨y, t, e, hI, ht⟩ := hfin (fun h => hc₂ h.2)
        exact ⟨none, y, t + 2 + 1, ExecWithin.branch_pos (Cond.holds_lt.2 hc₁)
          (ExecWithin.branch_neg (fun h => hc₂ (Cond.holds_lt.1 h)) e), hI, by
            show _ + 2 + 0 ≤ advTime Φ w G fr T' tbl rest; omega⟩
    · obtain ⟨y, t, e, hI, ht⟩ := hfin (fun h => hc₁ h.1)
      exact ⟨none, y, t + 2, ExecWithin.branch_neg (fun h => hc₁ (Cond.holds_lt.1 h)) e, hI, by
        show _ + 2 + 0 ≤ advTime Φ w G fr T' tbl rest; omega⟩

/-- **The table loop on the word RAM**: from the rows `tbl` and the pairs `rest` (`LoopAt`,
`IdxAt`), `adv` writes the outcome `asmCoAdvance G fr ts T' cands tbl rest` and puts its address
in `res`, within `advTime + 3` instructions, with the frontier staying below `Fend`. -/
theorem adv_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f Fend : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {T' : AsmTab n n'} {cands : List (Option (CosetF n n'))}
    {tbl : AsmCoTable n n'} {rest : List (Vec n × Vec n)}
    (hx : LoopAt Φ G G' w fr ts T' cands tbl x)
    (hidx : IdxAt G fr T' rest (x.regs ii) (x.regs jj)) (hlo : f ≤ x.regs frontier)
    (hhi : x.regs frontier + advTime Φ w G fr T' tbl rest ≤ Fend) (hfit : Fits w Fend) :
    ∃ y, ExecWithin w (adv Φ) x y (advTime Φ w G fr T' tbl rest + 3) ∧
      GYieldAt (coRep G G') (stateRep HO G) w y.mem (y.regs res)
        (asmCoAdvance G fr ts T' cands tbl rest) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ Fend ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j ∈ keepT Φ, y.regs j = x.regs j := by
  have h₁ := hx.ctx.h1
  unfold adv
  wram_exec [h₁]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ k : Fin (zone Φ + 48), k ≠ go → x₁.regs k = x.regs k := by
    intro k a; subst hx₁; wram_simp
  have hgo₁ : x₁.regs go = 1 := by subst hx₁; wram_simp [h₁]
  have hI : LoopInv Φ G G' w x f Fend fr ts T' cands
      (asmCoAdvance G fr ts T' cands tbl rest) (some (tbl, rest)) x₁ := by
    refine ⟨hx.transfer_same (fun k hk => e₁ k ((loopRegs_ne Φ k hk).2 go (by simp)))
        (e₁ ptb (by simp)) (e₁ ntb (by simp)) (fun c _ => by rw [em₁])
        (by rw [e₁ frontier (by simp)]),
      by rw [e₁ ii (by simp), e₁ jj (by simp)]; exact hidx, rfl, hgo₁,
      fun k hk => e₁ k ((loopRegs_ne Φ k (mem_loopRegs_of_keepT Φ k hk)).2 go (by simp)),
      fun c _ => by rw [em₁],
      by rw [e₁ frontier (by simp)]; exact hlo, by rw [e₁ frontier (by simp)]; exact hhi⟩
  obtain ⟨s', y, hrun, hIy, hexit⟩ := ExecWithin.loop_potential_state
    (LoopInv Φ G G' w x f Fend fr ts T' cands _) (loopμ Φ w G fr T') (advBody_exec Φ hw x hfit) hI
  refine WP.of_execWithin hrun ?_
  rcases s' with _ | ⟨tbl', rest'⟩
  · obtain ⟨hY, -, -, hk, hm, hlo', hhi'⟩ := hIy
    exact ⟨by show advTime Φ w G fr T' tbl rest + 2 + 1 ≤ _; omega, hY, hlo', hhi', hm, hk⟩
  · exfalso
    obtain ⟨hx', -, -, hgo', -⟩ := hIy
    exact hexit (Cond.holds_eq.2 (by rw [hgo', hx'.ctx.h1]))

end Loop

end AsmCoW

end SingleExponentialLIP.WordRAM
