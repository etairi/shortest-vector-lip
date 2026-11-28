import SingleExponentialLIP.WordRAM.Machine.AsmCoW4

/-!
# Lemma 18 on the word RAM: the transversal loop, the prologue and the done records

Continuation of `AsmCoW4.lean` (the transitions of the coroutine `asmCo BS PF MO HO G G'` of
`Algorithm/AssemblyCo.lean` on the word RAM, Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*); no numbered statement of the paper
is proved here.

* `prologue` (`prologue_exec`): the constants, the Gram matrices and their dimensions read from the
  environment, and a fresh record of the empty coset: the context `CtxAt` of a transition.
* `doneRec` (`doneRec_exec`): the outcome record `[1, →a]` of `done a`.
* **`next`** (`next_exec`): the transversal loop `asmCoNext MO HO G fr ts cands`: with an element
  `t` left (index `kk < |R|`), the relabeled node and its pair data (`node1`) and the table loop
  from the first label pair (`adv`); with none left, the merge of the answers (`merge1`, Lemma 17
  after the rebase to `spanBasis X`) and its done record; within `nextTime`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmCoW

variable {n n' : ℕ}

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

section Common

variable (Φ : Phases BS PF MO HO)

/-- **The prologue of a transition**: the constants `0`, `1`, `2`, the Gram matrices `G`, `G'`
read from the environment `[→G, →G']` at `env`, their dimensions, and a fresh record `[0, 0]` of the
empty coset at the frontier (address in `pnone`). -/
def prologue : Code .standard (zone Φ + 48) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2;
  pg1 ← *env; ta ← env + cOne; pg2 ← *ta; nn1 ← *pg1; nn2 ← *pg2;
  pnone ← frontier; *pnone ← cZero; ta ← pnone + cOne; *ta ← cZero; frontier ← ta + cOne ]

set_option maxHeartbeats 2000000 in
/-- **The prologue on the word RAM**: from the environment of `G`, `G'` below `f`, `prologue`
establishes the context `CtxAt` with the frontier at `f + 2`, within `15` instructions; memory below
`f` and the registers it does not write are unchanged. -/
theorem prologue_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f) (hfit : Fits w (f + 2)) :
    ∃ y, ExecWithin w (prologue Φ) x y 15 ∧ CtxAt Φ G G' w y ∧ y.regs frontier = f + 2 ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ k : Fin (zone Φ + 48), k ≠ cZero → k ≠ cOne → k ≠ cTwo → k ≠ pg1 → k ≠ ta → k ≠ pg2 →
        k ≠ nn1 → k ≠ nn2 → k ≠ pnone → k ≠ frontier → y.regs k = x.regs k := by
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPE] at henv
  obtain ⟨hp, hG₀, hG₀', hG, hG'⟩ := henv
  obtain ⟨P1, hP1⟩ : ∃ p, x.mem PE = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.mem (PE + 1) = p := ⟨_, rfl⟩
  rw [hP1] at hG₀
  rw [hP2] at hG₀'
  have hn1 : x.mem P1 = n := hG₀.2.1
  have hn2 : x.mem P2 = n' := hG₀'.2.1
  have h3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have h1 : Fits w 1 := h3.of_le (by norm_num)
  have h2 : Fits w 2 := h3.of_le (by norm_num)
  have fe : Fits w (PE + 1) := hfit.of_le (by omega)
  have g1 : Fits w (f + 1) := hfit.of_le (by omega)
  have g2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  unfold prologue
  wram_exec [hPE, hP1, hP2, hn1, hn2, hf]
  refine ⟨⟨?_, ?_, by wram_simp, by wram_simp, by wram_simp, hG, hG', ?_, ?_, by wram_simp,
    by wram_simp, ?_⟩, by wram_simp, fun c hc => by wram_simp,
    fun k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ => by wram_simp⟩
  · wram_simp; exact hbeta
  · wram_simp; exact hhalf
  · wram_simp
    exact RatVec.matAt_mono (hG₀.mono_mem fun c hc => by
      simp (disch := omega) only [Function.update_of_ne]) (by omega)
  · wram_simp
    exact RatVec.matAt_mono (hG₀'.mono_mem fun c hc => by
      simp (disch := omega) only [Function.update_of_ne]) (by omega)
  · wram_simp
    exact ⟨by omega, by asm_cell_tac⟩

/-- **The done record** `[1, →a]` of the answer at `ao`, at the frontier (address in `res`). -/
def doneRec : Code .standard (zone Φ + 48) := ram[
  res ← frontier; *res ← cOne; ta ← res + cOne; *ta ← ao; frontier ← ta + cOne ]

/-- **The done record on the word RAM**: from the answer `a` at `ao` (`OptCosetAt`) below the
frontier `F`, `doneRec` writes the outcome `done a` at `res`, within `5` instructions and `2`
cells. -/
theorem doneRec_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (x : Data (zone Φ + 48)) {F : ℕ} {a : Option (CosetF n n')} (hF : x.regs frontier = F)
    (h1 : x.regs cOne = 1) (ha : OptCosetAt w x.mem (x.regs ao) a F)
    (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w (doneRec Φ) x y 5 ∧
      GYieldAt (coRep G G') (stateRep (n' := n') HO G) w y.mem (y.regs res) (.done a)
        (y.regs frontier) ∧ y.regs frontier = F + 2 ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ k : Fin (zone Φ + 48), k ≠ res → k ≠ ta → k ≠ frontier → y.regs k = x.regs k := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs ao = p := ⟨_, rfl⟩
  rw [hPA] at ha
  have g1 : Fits w (F + 1) := hfit.of_le (by omega)
  have g2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  unfold doneRec
  wram_exec [hF, h1, hPA]
  refine ⟨?_, by wram_simp, fun c hc => by wram_simp, fun k a₁ a₂ a₃ => by wram_simp⟩
  wram_simp
  refine ⟨by omega, by asm_cell_tac, ?_⟩
  show OptCosetAt w _ _ a _
  simp (disch := omega) only [Function.update_apply, ite_eq_right, ite_true]
  exact (ha.mono_mem fun c hc => by
    simp (disch := omega) only [Function.update_of_ne]).mono (by omega)

end Common

/-! ### The transversal loop -/

section Next

variable (Φ : Phases BS PF MO HO)

/-- **The transversal loop** (`asmCoNext`): with the index `kk` below the number of transversal
elements, the relabeled node and its pair data (`node1`), the registers of the table loop, and the
table loop (`adv`); otherwise the merge of the answers (`merge1`) onto `spanBasis X` (cell `7` of
the frame) and its done record. -/
def next : Code .standard (zone Φ + 48) := ram[
  ta ← pfr + cOne; ta ← *ta; nR ← *ta;
  if kk < nR then [
    ⟪node1 Φ⟫; pT ← ao; ppd ← ao2; kk ← kk + cOne;
    pyl ← *ppd; ta ← ppd + cOne; pzl ← *ta; lenA ← *pyl; lenB ← *pzl;
    ptb ← cZero; ntb ← cZero; ii ← cZero; jj ← cZero;
    ⟪adv Φ⟫ ]
  else [
    ta ← #7; ta ← pfr + ta; pS ← *ta;
    ⟪merge1 Φ⟫; ⟪doneRec Φ⟫ ] ]


set_option maxHeartbeats 8000000 in
/-- **The transversal loop on the word RAM**: from the context, the frame `fr` at `pfr`, the index
`k` in `kk` with `ts = R.drop k`, and the answers `cands` at `pcn` (their number in `ncn`), `next`
writes the outcome `asmCoNext MO HO G fr ts cands` and puts its address in `res`, within
`nextTime Φ w G fr ts cands` instructions, with the frontier staying below `Fend`. -/
theorem next_exec {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f Fend : ℕ} {fr : AsmCoFrame n n'}
    {ts : List (GL (Fin fr.node.w) ℤ)} {cands : List (Option (CosetF n n'))}
    (hctx : CtxAt Φ G G' w x) (hfr : FrameAt HO w x.mem (x.regs pfr) fr (x.regs frontier))
    (hkk : ts = fr.R.drop (x.regs kk))
    (hc : CandsAt w x.mem (x.regs pcn) cands (x.regs frontier)) (hnc : x.regs ncn = cands.length)
    (hlo : f ≤ x.regs frontier) (hhi : x.regs frontier + nextTime Φ w G fr ts cands ≤ Fend)
    (hfit : Fits w Fend) :
    ∃ y, ExecWithin w (next Φ) x y (nextTime Φ w G fr ts cands) ∧
      GYieldAt (coRep G G') (stateRep HO G) w y.mem (y.regs res) (asmCoNext MO HO G fr ts cands)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ Fend ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j ∈ keepT Φ, y.regs j = x.regs j := by
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hfr hc hlo hhi
  obtain ⟨PFR, hPFR⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  rw [hPFR] at hfr
  have hfr₀ := hfr
  obtain ⟨hp7, -, hR, -, -, -, -, -, hS⟩ := hfr₀
  obtain ⟨PR, hPR⟩ : ∃ p, x.mem (PFR + 1) = p := ⟨_, rfl⟩
  rw [hPR] at hR
  have hnR : x.mem PR = fr.R.length := hR.2.1
  have hRlt : PR + 1 + fr.R.length ≤ F := hR.1
  obtain ⟨K, hK⟩ : ∃ k, x.regs kk = k := ⟨_, rfl⟩
  rw [hK] at hkk
  have c₀ := hctx.h0
  have c₁ := hctx.h1
  have hPC := hc
  obtain ⟨PC, hPCe⟩ : ∃ p, x.regs pcn = p := ⟨_, rfl⟩
  rw [hPCe] at hPC
  have f1 : Fits w (PFR + 1) := hfit.of_le (by omega)
  by_cases hk : K < fr.R.length
  · -- an element left: the relabeled node and the table loop
    have hts : ts = fr.R[K] :: fr.R.drop (K + 1) := by rw [hkk]; exact List.drop_eq_getElem_cons hk
    set t := fr.R[K] with htdef
    set ts' := fr.R.drop (K + 1) with hts'
    subst hts
    set T' := fr.node.relabel t with hT'
    have hnt : nextTime Φ w G fr (t :: ts') cands = Φ.node.time w G fr t + 80 +
        advTime Φ w G fr T' [] (asmCoPairs G fr T') := rfl
    rw [hnt] at hhi ⊢
    have hK1 : Fits w (K + 1) := hfit.of_le (by omega)
    unfold next
    wram_exec [hPFR, c₁, hPR, hnR, hK, hk]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ k : Fin (zone Φ + 48), k ≠ ta → k ≠ nR → x₁.regs k = x.regs k := by
      intro k a b; subst hx₁; wram_simp
    have a₁ : x₁.regs frontier = F := by rw [e₁ frontier (by simp) (by simp)]; exact hF
    have a₂ : MatAt w x₁.mem (x₁.regs pg1) G F := by
      rw [e₁ pg1 (by simp) (by simp), em₁, ← hF]; exact hctx.hpg1
    have a₃ : FrameAt HO w x₁.mem (x₁.regs pfr) fr F := by
      rw [e₁ pfr (by simp) (by simp), em₁, hPFR]; exact hfr
    have a₄ : x₁.regs kk = K := by rw [e₁ kk (by simp) (by simp)]; exact hK
    have a₅ : x₁.regs beta = radix w := by rw [e₁ beta (by simp) (by simp)]; exact hctx.hbeta
    have a₆ : x₁.regs half = w / 2 := by rw [e₁ half (by simp) (by simp)]; exact hctx.hhalf
    have hdrop : fr.R.drop K = t :: ts' := List.drop_eq_getElem_cons hk
    wram_call (node1_exec Φ hw x₁ (t := t) (ts := ts') hctx.hG a₅ a₆ a₁ a₂ a₃ a₄ hdrop
      (hfit.of_le (by omega))) with y₁ ⟨hT₁, hD₁, hlo₁, hhi₁, hm₁, hk₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hT₁ hD₁ hlo₁ hhi₁
    obtain ⟨PT, hPT⟩ : ∃ p, y₁.regs ao = p := ⟨_, rfl⟩
    obtain ⟨PD, hPD⟩ : ∃ p, y₁.regs ao2 = p := ⟨_, rfl⟩
    rw [hPT] at hT₁
    rw [hPD] at hD₁
    have hD₀ := hD₁
    obtain ⟨hpd5, hY₁, hZ₁, -, -, -, -⟩ := hD₀
    obtain ⟨PYL, hPYL⟩ : ∃ p, y₁.mem PD = p := ⟨_, rfl⟩
    obtain ⟨PZL, hPZL⟩ : ∃ p, y₁.mem (PD + 1) = p := ⟨_, rfl⟩
    rw [hPYL] at hY₁
    rw [hPZL] at hZ₁
    have hlA : y₁.mem PYL = (labsY G fr T').length := hY₁.2.1
    have hlB : y₁.mem PZL = (labsZ G fr T').length := hZ₁.2.1
    have k₁ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ ao2 → k ≠ frontier →
        y₁.regs k = x₁.regs k := hk₁
    have r₁ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ ao2 → k ≠ frontier →
        k ≠ ta → k ≠ nR → y₁.regs k = x.regs k := fun k hz b₁ b₂ b₃ b₄ b₅ => by
      rw [k₁ k hz b₁ b₂ b₃, e₁ k b₄ b₅]
    have z₁ : y₁.regs kk = K := by
      rw [r₁ kk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hK
    have z₂ : y₁.regs cOne = 1 := by
      rw [r₁ cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact c₁
    have z₃ : y₁.regs cZero = 0 := by
      rw [r₁ cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact c₀
    have fD : Fits w (PD + 1) := hfit.of_le (by omega)
    wram_exec [hPT, hPD, z₁, z₂, z₃, hPYL, hPZL, hlA, hlB]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have e₂ : ∀ k : Fin (zone Φ + 48), k ≠ pT → k ≠ ppd → k ≠ kk → k ≠ pyl → k ≠ ta →
        k ≠ pzl → k ≠ lenA → k ≠ lenB → k ≠ ptb → k ≠ ntb → k ≠ ii → k ≠ jj →
        x₂.regs k = y₁.regs k := by
      intro k a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂; subst hx₂; wram_simp
    have r₂ : ∀ k ∈ ctxRegs Φ, x₂.regs k = x.regs k := by
      intro k hk
      simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [e₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]
        exact r₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hF₂ : x₂.regs frontier = F₁ := by
      rw [e₂ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hF₁
    have m₂ : ∀ c < F, x₂.mem c = x.mem c := fun c hc => by rw [em₂, hm₁ c hc, em₁]
    have hctx₂ : CtxAt Φ G G' w x₂ := hctx.transfer r₂ (by rw [hF]; exact m₂)
      (by rw [hF, hF₂]; omega)
    have v : x₂.regs pT = PT ∧ x₂.regs ppd = PD ∧ x₂.regs kk = K + 1 ∧ x₂.regs pyl = PYL ∧
        x₂.regs pzl = PZL ∧ x₂.regs lenA = (labsY G fr T').length ∧
        x₂.regs lenB = (labsZ G fr T').length ∧ x₂.regs ptb = 0 ∧ x₂.regs ntb = 0 ∧
        x₂.regs ii = 0 ∧ x₂.regs jj = 0 := by
      subst hx₂
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
    obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀, v₁₁⟩ := v
    have hpcn₂ : x₂.regs pcn = PC := by
      rw [e₂ pcn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp), r₁ pcn (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), hPCe]
    have hncn₂ : x₂.regs ncn = cands.length := by
      rw [e₂ ncn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp), r₁ ncn (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)]; exact hnc
    have hpfr₂ : x₂.regs pfr = PFR := by
      rw [e₂ pfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp), r₁ pfr (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), hPFR]
    have mx₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
    have hL : LoopAt Φ G G' w fr ts' T' cands [] x₂ :=
      { ctx := hctx₂
        hpfr := by rw [hpfr₂, em₂, hF₂]; exact (hfr.mono_mem mx₁).mono hlo₁
        hkk := by rw [v₃]
        hpT := by rw [v₁, em₂, hF₂]; exact hT₁
        hppd := by rw [v₂, em₂, hF₂]; exact hD₁
        hpcn := by rw [hpcn₂, em₂, hF₂]; exact CandsAt.mono hlo₁ (CandsAt.mono_mem mx₁ hPC)
        hncn := hncn₂
        hptb := trivial
        hntb := by rw [v₉]; rfl
        hlenA := v₆
        hlenB := v₇
        hpyl := by rw [v₄, em₂, hF₂]; exact hY₁
        hpzl := by rw [v₅, em₂, hF₂]; exact hZ₁ }
    have hI : IdxAt G fr T' (asmCoPairs G fr T') (x₂.regs ii) (x₂.regs jj) := by
      rw [v₁₀, v₁₁]; exact idxAt_zero
    wram_call (adv_exec Φ hw x₂ (f := f) (Fend := Fend) hL hI (by rw [hF₂]; omega)
      (by rw [hF₂]; omega) hfit) with y ⟨hY, hlo', hhi', hm', hk'⟩
    refine ⟨by omega, by rw [asmCoNext_cons]; exact hY, hlo', hhi',
      fun c hc => by rw [hm' c hc, m₂ c (by omega)], fun j hj => ?_⟩
    rw [hk' j hj]
    simp only [keepT, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;>
    · rw [e₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]
      exact r₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · -- no element left: the merge
    have hts : ts = [] := by rw [hkk]; exact List.drop_eq_nil_of_le (by omega)
    subst hts
    set S := spanBasis HO fr.node.pts with hSdef
    have hnt : nextTime Φ w G fr [] cands = Φ.merge.time w S cands.reverse + 60 := rfl
    rw [hnt] at hhi ⊢
    obtain ⟨PS, hPS⟩ : ∃ p, x.mem (PFR + 7) = p := ⟨_, rfl⟩
    rw [hPS] at hS
    have f7 : Fits w (PFR + 7) := hfit.of_le (by omega)
    have f7' : Fits w 7 := hfit.of_le (by omega)
    unfold next
    wram_exec [hPFR, c₁, hPR, hnR, hK, hk, hPS]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ k : Fin (zone Φ + 48), k ≠ ta → k ≠ nR → k ≠ pS → x₁.regs k = x.regs k := by
      intro k a b c; subst hx₁; wram_simp
    have a₁ : x₁.regs frontier = F := by rw [e₁ frontier (by simp) (by simp) (by simp)]; exact hF
    have a₂ : VecListAt w x₁.mem (x₁.regs pS) S.get F := by
      have : x₁.regs pS = PS := by subst hx₁; wram_simp
      rw [this, em₁]; exact hS
    have a₃ : CandsAt w x₁.mem (x₁.regs pcn) cands F := by
      rw [e₁ pcn (by simp) (by simp) (by simp), em₁, hPCe]; exact hPC
    have a₄ : x₁.regs ncn = cands.length := by
      rw [e₁ ncn (by simp) (by simp) (by simp)]; exact hnc
    have a₅ : x₁.regs beta = radix w := by
      rw [e₁ beta (by simp) (by simp) (by simp)]; exact hctx.hbeta
    have a₆ : x₁.regs half = w / 2 := by
      rw [e₁ half (by simp) (by simp) (by simp)]; exact hctx.hhalf
    wram_call (merge1_exec Φ (MO := MO) hw x₁ a₅ a₆ a₁ a₂ a₃ a₄ (hfit.of_le (by omega)))
      with y₁ ⟨hO₁, hlo₁, hhi₁, hm₁, hk₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hO₁ hlo₁ hhi₁
    have k₁ : ∀ k : Fin (zone Φ + 48), zone Φ ≤ (k : ℕ) → k ≠ ao → k ≠ frontier →
        y₁.regs k = x₁.regs k := hk₁
    have z₁ : y₁.regs cOne = 1 := by
      rw [k₁ cOne (by simp) (by simp) (by simp), e₁ cOne (by simp) (by simp) (by simp)]; exact c₁
    wram_call (doneRec_exec Φ (G := G) (G' := G') y₁ hF₁ z₁ hO₁ (hfit.of_le (by omega)))
      with y ⟨hY, hFy, hmy, hky⟩
    refine ⟨by omega, ?_, by rw [hFy]; omega, by rw [hFy]; omega,
      fun c hc => by rw [hmy c (by omega), hm₁ c (by omega), em₁], fun j hj => ?_⟩
    · show GYieldAt (coRep G G') (stateRep HO G) w y.mem (y.regs res)
        (.done (asmMerge MO HO fr.node.pts cands.reverse)) (y.regs frontier)
      rw [asmMerge_eq]; exact hY
    · simp only [keepT, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;>
      · rw [hky _ (by simp) (by simp) (by simp), k₁ _ (by simp) (by simp) (by simp),
          e₁ _ (by simp) (by simp) (by simp)]

end Next

end AsmCoW

end SingleExponentialLIP.WordRAM
