import SingleExponentialLIP.WordRAM.Machine.Step5Tuples2

/-!
# Step 5 of `Shell_D`: the tuple loop on the word RAM

The tuple loop of the coroutine `step5Co` (`step5CoTuples`, `Algorithm/Step5Co.lean`) of Step 5 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (§3.3,
"Spanning stars", Eq. (17), Lemma 17): from the cursor `t`, each tuple `w` of index `t` is decoded
and tested (`TupStepW`: the rank test `dim U = dim U'` and the named gluing `G_w` of Lemma 5); at
the first tuple passing both, the star lattice request `L(π_{U⊥} J, π_{U'⊥} J')` is written with the
state `star …` (`StarRecAt`) and the loop stops; when no tuple is left, the kept cosets are merged
(`MergeW`, Lemma 17). This file gives the loop program `LoopW` and its contract: the outcome record
is `YieldAt` of `step5CoTuples PF MO HO G G' fr Mt Cs rest` exactly, for the tuples `rest` from the
cursor on.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

/-! ### The sizes of the merge -/

section MergeSizes

/-- The rank of the first coset of a list (`0` for the empty list). -/
def mD (Cs : List (CosetF n n')) : ℕ := (Cs.head?.map CosetF.d).getD 0

/-- The largest height of a coset of a list. -/
def mB (Cs : List (CosetF n n')) : ℕ := (Cs.map htCoset).foldr max 0

/-- The number of generators of the cosets of a list. -/
def mG (Cs : List (CosetF n n')) : ℕ := (Cs.map fun C => C.gens.length).sum

/-- A coset of a list has height at most `mB`. -/
theorem htCoset_le_mB {Cs : List (CosetF n n')} {C : CosetF n n'} (h : C ∈ Cs) :
    htCoset C ≤ mB Cs := by
  induction Cs with
  | nil => exact absurd h List.not_mem_nil
  | cons D Cs ih =>
    simp only [mB, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The representative images of the cosets have numerators and denominators at most `2 ^ mB`. -/
theorem rep_le_mB {Cs : List (CosetF n n')} :
    ∀ C ∈ Cs, ∀ i k, (C.rep i k).num.natAbs ≤ 2 ^ mB Cs ∧ (C.rep i k).den ≤ 2 ^ mB Cs := by
  intro C hC i k
  have h := ht_le_iff.1 (((htCoset_le_iff.1 (htCoset_le_mB hC)).2.1) i k)
  exact ⟨by have := le_max_left (C.rep i k).num.natAbs (C.rep i k).den; omega,
    by have := le_max_right (C.rep i k).num.natAbs (C.rep i k).den; omega⟩

/-- The generator entries of the cosets have at most `2 · mB` digits. -/
theorem gens_le_mB {w : ℕ} (hw : 2 ≤ w) {Cs : List (CosetF n n')} :
    ∀ C ∈ Cs, ∀ g ∈ C.gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ 2 * mB Cs := by
  intro C hC g hg i j
  have h := (SectionsW.bits_of_ht hw ((htCoset_le_iff.1 (htCoset_le_mB hC)).2.2 g hg i j)).2
  have : digitLen w (g.1 i j).natAbs ≤ ratDigits w ((g.1 i j : ℤ) : ℚ) := by
    unfold ratDigits
    rw [Rat.num_intCast]
    omega
  omega

/-- The cell bound and the instruction bound of the merge of the kept cosets (`Cs` most recent
first, merged in the order `Cs.reverse`). -/
def mergeCost {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (_w : ℕ) (Cs : List (CosetF n n')) : ℕ :=
  MergeW.time K.MC n' (mD Cs.reverse) (mB Cs.reverse) (mG Cs.reverse) Cs.reverse.length
      (2 * mB Cs.reverse) +
    MergeW.alloc K.MC n' (mD Cs.reverse) (mB Cs.reverse) (mG Cs.reverse) Cs.reverse.length

end MergeSizes

/-! ### The tuple loop: `LoopW` -/

namespace LoopW

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- The size of the bank of the called programs (`TupStepW`, `MergeW`). -/
abbrev zoneL (K : GlueW.GlueCodes PF MO O) : ℕ := (48 + TupStepW.zoneT K) + K.MC.r + 300

/-- The bank of a called program of `k` registers (registers `32, …`). -/
def bnk (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneL K) : Fin k → Fin (32 + zoneL K) :=
  fun q => Fin.natAdd 32 (Fin.castLE h q)

theorem bnk_injective (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneL K) :
    (bnk K h).Injective := fun a b e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  exact Fin.ext (by omega)

theorem bnk_ne (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneL K) (q : Fin k)
    {j : Fin (32 + zoneL K)} (hj : j.val < 32) : bnk K h q ≠ j := fun e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  omega

/-- The bank of `TupStepW`. -/
def bT (K : GlueW.GlueCodes PF MO O) : Fin (48 + TupStepW.zoneT K) → Fin (32 + zoneL K) :=
  bnk K (by unfold zoneL; omega)
/-- The bank of `MergeW`. -/
def bM (K : GlueW.GlueCodes PF MO O) : Fin (K.MC.r + 271) → Fin (32 + zoneL K) :=
  bnk K (by unfold zoneL; omega)
theorem bT_injective (K : GlueW.GlueCodes PF MO O) : (bT K).Injective := bnk_injective K _
theorem bM_injective (K : GlueW.GlueCodes PF MO O) : (bM K).Injective := bnk_injective K _
theorem bT_ne (K : GlueW.GlueCodes PF MO O) (q : Fin (48 + TupStepW.zoneT K))
    {j : Fin (32 + zoneL K)} (hj : j.val < 32) : bT K q ≠ j := bnk_ne K _ q hj
theorem bM_ne (K : GlueW.GlueCodes PF MO O) (q : Fin (K.MC.r + 271)) {j : Fin (32 + zoneL K)}
    (hj : j.val < 32) : bM K q ≠ j := bnk_ne K _ q hj

/-- Input: the frame (preserved). -/
abbrev pfr {z : ℕ} : Fin (32 + z) := ⟨0, by omega⟩
/-- Input: the data of the frame (preserved). -/
abbrev pctx {z : ℕ} : Fin (32 + z) := ⟨1, by omega⟩
/-- Input: the table (preserved). -/
abbrev pmt {z : ℕ} : Fin (32 + z) := ⟨2, by omega⟩
/-- Input: the cursor `t`. -/
abbrev tt {z : ℕ} : Fin (32 + z) := ⟨3, by omega⟩
/-- Input: the kept cosets (the array of `Cs.reverse`; preserved). -/
abbrev pcs {z : ℕ} : Fin (32 + z) := ⟨4, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (32 + z) := ⟨5, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (32 + z) := ⟨6, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (32 + z) := ⟨7, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (32 + z) := ⟨8, by omega⟩
/-- Output: the outcome record. -/
abbrev res {z : ℕ} : Fin (32 + z) := ⟨9, by omega⟩
/-- `1` while the loop runs. -/
abbrev go {z : ℕ} : Fin (32 + z) := ⟨10, by omega⟩
/-- The number of tuples. -/
abbrev cnt {z : ℕ} : Fin (32 + z) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (32 + z) := ⟨12, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (32 + z) := ⟨13, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (32 + z) := ⟨14, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (32 + z) := ⟨15, by omega⟩
/-- The source basis of the star lattice requests. -/
abbrev pB {z : ℕ} : Fin (32 + z) := ⟨16, by omega⟩
/-- The request record. -/
abbrev req {z : ℕ} : Fin (32 + z) := ⟨17, by omega⟩
/-- The state record. -/
abbrev st {z : ℕ} : Fin (32 + z) := ⟨18, by omega⟩
/-- The wrapper of the state record. -/
abbrev wr {z : ℕ} : Fin (32 + z) := ⟨19, by omega⟩
/-- The named gluing. -/
abbrev pgw {z : ℕ} : Fin (32 + z) := ⟨20, by omega⟩
/-- The tuple. -/
abbrev pws {z : ℕ} : Fin (32 + z) := ⟨21, by omega⟩
/-- The target basis. -/
abbrev pB2 {z : ℕ} : Fin (32 + z) := ⟨22, by omega⟩
/-- The outcome flag of the tuple. -/
abbrev flag {z : ℕ} : Fin (32 + z) := ⟨23, by omega⟩

/-- **One tuple** (`TupStepW` in the bank `bT`); outcomes in `flag`, `pgw`, `pws`, `pB2`. -/
def step1 (K : GlueW.GlueCodes PF MO O) : Code .standard (32 + zoneL K) :=
  .seq (.op (.copy (bT K TupStepW.pfr) pfr)) <| .seq (.op (.copy (bT K TupStepW.pctx) pctx)) <|
  .seq (.op (.copy (bT K TupStepW.pmt) pmt)) <| .seq (.op (.copy (bT K TupStepW.tt) tt)) <|
  .seq (.op (.copy (bT K TupStepW.env) env)) <| .seq (.op (.copy (bT K TupStepW.beta) beta)) <|
  .seq (.op (.copy (bT K TupStepW.half) half)) <|
  .seq (.op (.copy (bT K TupStepW.frontier) frontier)) <|
  .seq ((TupStepW.program K).rename (bT K)) <|
  .seq (.op (.copy flag (bT K TupStepW.flag))) <| .seq (.op (.copy pgw (bT K TupStepW.pgw))) <|
  .seq (.op (.copy pws (bT K TupStepW.pws))) <| .seq (.op (.copy pB2 (bT K TupStepW.pB2))) <|
  .op (.copy frontier (bT K TupStepW.frontier))

/-- The outcome of one tuple in the registers of the loop (as `TupStepW.Out`). -/
def Out (HO : HermiteOracle) (PF : PointFilter) (MO : MembershipOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (ws : List (Vec n')) (w : ℕ) {z : ℕ} (y : Data (32 + z)) : Prop :=
  match step5CoGlue PF MO HO G G' fr Mt ws with
  | none => y.regs flag = 0
  | some Gw => y.regs flag = 1 ∧ CosetAt w y.mem (y.regs pgw) Gw (y.regs frontier) ∧
      VecListAt w y.mem (y.regs pB2) (projBasis HO G' (spanBasis HO fr.X')
        (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws)).get (y.regs frontier)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **One tuple on the word RAM** (`TupStepW` in the loop). -/
theorem step1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + zoneL K))
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'}
    {Mt : Step5CoTable n n'} {f t : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pctx) fr f)
    (hmt : MTabAt G' w x.mem (x.regs pmt) fr Mt f) (htt : x.regs tt = t)
    (ht : t < (jsF G' fr).length) (hfit : Fits w (f + TupStepW.time K w G G' fr Mt t)) :
    ∃ y, ExecWithin w (step1 K) x y (TupStepW.time K w G G' fr Mt t + 14) ∧
      VecListAt w y.mem (y.regs pws) (TupStepW.wsT G' fr t).get (y.regs frontier) ∧
      Out (LatticeCoW.hermiteOf O) PF MO G G' fr Mt (TupStepW.wsT G' fr t) w y ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + TupStepW.time K w G G' fr Mt t ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + zoneL K), q.val < 32 → q ≠ flag → q ≠ pgw → q ≠ pws → q ≠ pB2 →
        q ≠ frontier → y.regs q = x.regs q := by
  have o₁ : ∀ q, bT K q ≠ pfr := fun q => bT_ne K q (by simp)
  have o₂ : ∀ q, bT K q ≠ pctx := fun q => bT_ne K q (by simp)
  have o₃ : ∀ q, bT K q ≠ pmt := fun q => bT_ne K q (by simp)
  have o₄ : ∀ q, bT K q ≠ tt := fun q => bT_ne K q (by simp)
  have o₅ : ∀ q, bT K q ≠ env := fun q => bT_ne K q (by simp)
  have o₆ : ∀ q, bT K q ≠ beta := fun q => bT_ne K q (by simp)
  have o₇ : ∀ q, bT K q ≠ half := fun q => bT_ne K q (by simp)
  have o₈ : ∀ q, bT K q ≠ frontier := fun q => bT_ne K q (by simp)
  have o₉ : ∀ q, bT K q ≠ flag := fun q => bT_ne K q (by simp)
  have o₁₀ : ∀ q, bT K q ≠ pgw := fun q => bT_ne K q (by simp)
  have o₁₁ : ∀ q, bT K q ≠ pws := fun q => bT_ne K q (by simp)
  have o₁₂ : ∀ q, bT K q ≠ pB2 := fun q => bT_ne K q (by simp)
  have hinj := bT_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pctx = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pmt = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hP1] at hfr
  rw [hP2] at hctx
  rw [hP3] at hmt
  rw [hP5] at henv
  unfold step1
  wram_exec [hP1, hP2, hP3, htt, hP5, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bT K TupStepW.pfr) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bT K TupStepW.pctx) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bT K TupStepW.pmt) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bT K TupStepW.tt) = t := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bT K TupStepW.env) = P5 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bT K TupStepW.beta) = radix w := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bT K TupStepW.half) = w / 2 := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bT K TupStepW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (32 + zoneL K), q.val < 32 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bT_ne K TupStepW.pfr hq
    have n₂ := bT_ne K TupStepW.pctx hq
    have n₃ := bT_ne K TupStepW.pmt hq
    have n₄ := bT_ne K TupStepW.tt hq
    have n₅ := bT_ne K TupStepW.env hq
    have n₆ := bT_ne K TupStepW.beta hq
    have n₇ := bT_ne K TupStepW.half hq
    have n₈ := bT_ne K TupStepW.frontier hq
    subst hx₁; wram_simp
  wram_call (TupStepW.exec K hw (x₁.comap (bT K)) (G := G) (G' := G') (fr := fr) (Mt := Mt)
      (f := f) (t := t) a₆ a₇ a₈
      (by show LatticeCoW.EnvAt G G' w x₁.mem (x₁.regs (bT K TupStepW.env)) f
          rw [a₅, em₁]; exact henv)
      (by show Step5CoW.FrameAt G G' w x₁.mem (x₁.regs (bT K TupStepW.pfr)) fr f
          rw [a₁, em₁]; exact hfr)
      (by show CtxAt _ G G' w x₁.mem (x₁.regs (bT K TupStepW.pctx)) fr f
          rw [a₂, em₁]; exact hctx)
      (by show MTabAt G' w x₁.mem (x₁.regs (bT K TupStepW.pmt)) fr Mt f
          rw [a₃, em₁]; exact hmt) a₄ ht hfit)
    renamed (bT_injective K) with y₁ ⟨⟨hW₁, hO₁, hF0₁, hF1₁, hmem₁, -, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bT K TupStepW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, y₁.regs (bT K TupStepW.pws) = p := ⟨_, rfl⟩
  obtain ⟨FL, hFL⟩ : ∃ p, y₁.regs (bT K TupStepW.flag) = p := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ p, y₁.regs (bT K TupStepW.pgw) = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y₁.regs (bT K TupStepW.pB2) = p := ⟨_, rfl⟩
  have hW₁' : VecListAt w y₁.mem PW (TupStepW.wsT G' fr t).get F₁ := by
    have := hW₁
    rw [show y₁.regs (bT K TupStepW.pws) = PW from hPW,
      show y₁.regs (bT K TupStepW.frontier) = F₁ from hF₁] at this
    exact this
  have hO₁' : match step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr Mt (TupStepW.wsT G' fr t) with
      | none => FL = 0
      | some Gw => FL = 1 ∧ CosetAt w y₁.mem PG Gw F₁ ∧
          VecListAt w y₁.mem PB (projBasis (LatticeCoW.hermiteOf O) G' (spanBasis
            (LatticeCoW.hermiteOf O) fr.X') (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')
              (TupStepW.wsT G' fr t))).get F₁ := by
    have := hO₁
    unfold TupStepW.Out at this
    revert this
    cases step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr Mt (TupStepW.wsT G' fr t) with
    | none => intro h; rw [← hFL]; exact h
    | some Gw => intro h; rw [← hFL, ← hPG, ← hPB, ← hF₁]; exact h
  have hF0' : f ≤ F₁ := hF₁ ▸ hF0₁
  have hF1' : F₁ ≤ f + TupStepW.time K w G G' fr Mt t := hF₁ ▸ hF1₁
  have hfr' : ∀ q : Fin (32 + zoneL K), q.val < 32 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bT_ne K j hq).trans (g₁ q hq)
  wram_exec [hFL, hPG, hPW, hPB, hF₁]
  refine ⟨by wram_simp; exact hW₁', ?_, by wram_simp; exact hF0', by wram_simp; exact hF1',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ e₃ e₄ e₅ => by wram_simp; exact hfr' q hq⟩
  show Out (LatticeCoW.hermiteOf O) PF MO G G' fr Mt (TupStepW.wsT G' fr t) w _
  unfold Out
  revert hO₁'
  cases step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr Mt (TupStepW.wsT G' fr t) with
  | none => intro h; wram_simp; exact h
  | some Gw =>
    intro h
    obtain ⟨h₁, h₂, h₃⟩ := h
    exact ⟨by wram_simp; exact h₁, by wram_simp; exact h₂, by wram_simp; exact h₃⟩

/-- **The merge of the kept cosets** (`MergeW` on the array at `pcs`); the optional coset in
`ta`. -/
def merge1 (K : GlueW.GlueCodes PF MO O) : Code .standard (32 + zoneL K) :=
  .seq (.op (.copy (bM K (MergeW.pcs (MC := K.MC))) pcs)) <|
  .seq (.op (.copy (bM K (MergeW.beta (MC := K.MC))) beta)) <|
  .seq (.op (.copy (bM K (MergeW.half (MC := K.MC))) half)) <|
  .seq (.op (.copy (bM K (MergeW.frontier (MC := K.MC))) frontier)) <|
  .seq ((MergeW.program K.MC).rename (bM K)) <|
  .seq (.op (.copy ta (bM K (MergeW.res (MC := K.MC))))) <|
  .op (.copy frontier (bM K (MergeW.frontier (MC := K.MC))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The merge on the word RAM** (Lemma 17, `CosetF.merge`). -/
theorem merge1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + zoneL K))
    {Cs : List (CosetF n n')} {f : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hCs : CosetListAt w x.mem (x.regs pcs) Cs.reverse f) (hfit : Fits w (f + mergeCost K w Cs)) :
    ∃ y, ExecWithin w (merge1 K) x y (mergeCost K w Cs + 7) ∧
      OptCosetAt w y.mem (y.regs ta) (CosetF.merge MO Cs.reverse) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + mergeCost K w Cs ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + zoneL K), q.val < 32 → q ≠ ta → q ≠ frontier → y.regs q = x.regs q := by
  have hMC : mergeCost K w Cs = MergeW.time K.MC n' (mD Cs.reverse) (mB Cs.reverse)
      (mG Cs.reverse) Cs.reverse.length (2 * mB Cs.reverse) +
      MergeW.alloc K.MC n' (mD Cs.reverse) (mB Cs.reverse) (mG Cs.reverse) Cs.reverse.length := rfl
  have o₁ : ∀ q, bM K q ≠ pcs := fun q => bM_ne K q (by simp)
  have o₂ : ∀ q, bM K q ≠ beta := fun q => bM_ne K q (by simp)
  have o₃ : ∀ q, bM K q ≠ half := fun q => bM_ne K q (by simp)
  have o₄ : ∀ q, bM K q ≠ frontier := fun q => bM_ne K q (by simp)
  have o₅ : ∀ q, bM K q ≠ ta := fun q => bM_ne K q (by simp)
  have hinj := bM_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pcs = p := ⟨_, rfl⟩
  rw [hP1] at hCs
  unfold merge1
  wram_exec [hP1, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bM K (MergeW.pcs (MC := K.MC))) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bM K (MergeW.beta (MC := K.MC))) = radix w := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bM K (MergeW.half (MC := K.MC))) = w / 2 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bM K (MergeW.frontier (MC := K.MC))) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (32 + zoneL K), q.val < 32 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bM_ne K (MergeW.pcs (MC := K.MC)) hq
    have n₂ := bM_ne K (MergeW.beta (MC := K.MC)) hq
    have n₃ := bM_ne K (MergeW.half (MC := K.MC)) hq
    have n₄ := bM_ne K (MergeW.frontier (MC := K.MC)) hq
    subst hx₁; wram_simp
  wram_call (MergeW.exec K.MC hw (x₁.comap (bM K)) (Cs := Cs.reverse) (f := f)
      (d := mD Cs.reverse) (b := mB Cs.reverse) (G := mG Cs.reverse) (N := Cs.reverse.length)
      (L₀ := 2 * mB Cs.reverse) a₂ a₃ a₄
      (by show CosetListAt w x₁.mem (x₁.regs (bM K (MergeW.pcs (MC := K.MC)))) _ f
          rw [a₁, em₁]; exact hCs)
      (fun C hC => by
        simp only [mD]
        rw [Option.mem_def] at hC
        rw [hC]; rfl)
      le_rfl le_rfl rep_le_mB (gens_le_mB hw) (hfit.of_le (by omega)))
    renamed (bM_injective K) with y₁ ⟨⟨hO₁, hF0₁, hF1₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bM K (MergeW.res (MC := K.MC))) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bM K (MergeW.frontier (MC := K.MC))) = F := ⟨_, rfl⟩
  have hO₁' : OptCosetAt w y₁.mem PO (CosetF.merge MO Cs.reverse) F₁ := by
    have := hO₁; rw [hPO, hF₁] at this; exact this
  have hF0' : f ≤ F₁ := hF₁ ▸ hF0₁
  have hF1' : F₁ ≤ f + mergeCost K w Cs := by rw [hMC]; have := hF₁ ▸ hF1₁; omega
  have hfr : ∀ q : Fin (32 + zoneL K), q.val < 32 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bM_ne K j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁]
  refine ⟨by wram_simp; exact hO₁', by wram_simp; exact hF0',
    by wram_simp; exact hF1', fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr q hq⟩

/-- **The records of a star lattice request** at the frontier `F`: the request `[0, →B, →B']`,
the state `[→fr, →ctx, →Mt, t, →Cs, →Gw, →ws]`, its wrapper `[1, →state]` and the outcome
`[0, →request, →wrapper]` (in `res`); the loop stops. -/
def callRec {z : ℕ} : Code .standard (32 + z) := ram[
  req ← frontier; *req ← zero;
  ta ← #1; ta ← req + ta; *ta ← pB; ta ← #2; ta ← req + ta; *ta ← pB2;
  ta ← #3; st ← req + ta; *st ← pfr;
  ta ← #4; ta ← req + ta; *ta ← pctx; ta ← #5; ta ← req + ta; *ta ← pmt;
  ta ← #6; ta ← req + ta; *ta ← tt; ta ← #7; ta ← req + ta; *ta ← pcs;
  ta ← #8; ta ← req + ta; *ta ← pgw; ta ← #9; ta ← req + ta; *ta ← pws;
  ta ← #10; wr ← req + ta; *wr ← one; ta ← #11; ta ← req + ta; *ta ← st;
  ta ← #12; res ← req + ta; *res ← zero; ta ← #13; ta ← req + ta; *ta ← req;
  ta ← #14; ta ← req + ta; *ta ← wr; ta ← #15; frontier ← req + ta; go ← zero ]

set_option maxHeartbeats 8000000 in
/-- The records of a star lattice request on the word RAM: the fifteen cells at `F`. -/
theorem callRec_exec {w z : ℕ} (x : Data (32 + z)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (hfit : Fits w (F + 15)) :
    ∃ y, ExecWithin w callRec x y 50 ∧ y.regs res = F + 12 ∧ y.regs frontier = F + 15 ∧
      y.regs go = 0 ∧ y.mem F = 0 ∧ y.mem (F + 1) = x.regs pB ∧ y.mem (F + 2) = x.regs pB2 ∧
      y.mem (F + 3) = x.regs pfr ∧ y.mem (F + 4) = x.regs pctx ∧ y.mem (F + 5) = x.regs pmt ∧
      y.mem (F + 6) = x.regs tt ∧ y.mem (F + 7) = x.regs pcs ∧ y.mem (F + 8) = x.regs pgw ∧
      y.mem (F + 9) = x.regs pws ∧ y.mem (F + 10) = 1 ∧ y.mem (F + 11) = F + 3 ∧
      y.mem (F + 12) = 0 ∧ y.mem (F + 13) = F ∧ y.mem (F + 14) = F + 10 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + z), q ≠ req → q ≠ st → q ≠ wr → q ≠ ta → q ≠ res → q ≠ frontier →
        q ≠ go → y.regs q = x.regs q := by
  have fs : ∀ i, i ≤ 15 → Fits w (F + i) := fun i hi => hfit.of_le (by omega)
  have c1 : Fits w 1 := hfit.of_le (by omega)
  have c2 : Fits w 2 := hfit.of_le (by omega)
  have c3 : Fits w 3 := hfit.of_le (by omega)
  have c4 : Fits w 4 := hfit.of_le (by omega)
  have c5 : Fits w 5 := hfit.of_le (by omega)
  have c6 : Fits w 6 := hfit.of_le (by omega)
  have c7 : Fits w 7 := hfit.of_le (by omega)
  have c8 : Fits w 8 := hfit.of_le (by omega)
  have c9 : Fits w 9 := hfit.of_le (by omega)
  have c10 : Fits w 10 := hfit.of_le (by omega)
  have c11 : Fits w 11 := hfit.of_le (by omega)
  have c12 : Fits w 12 := hfit.of_le (by omega)
  have c13 : Fits w 13 := hfit.of_le (by omega)
  have c14 : Fits w 14 := hfit.of_le (by omega)
  have c15 : Fits w 15 := hfit.of_le (by omega)
  have f1 := fs 1 (by omega); have f2 := fs 2 (by omega); have f3 := fs 3 (by omega)
  have f4 := fs 4 (by omega); have f5 := fs 5 (by omega); have f6 := fs 6 (by omega)
  have f7 := fs 7 (by omega); have f8 := fs 8 (by omega); have f9 := fs 9 (by omega)
  have f10 := fs 10 (by omega); have f11 := fs 11 (by omega); have f12 := fs 12 (by omega)
  have f13 := fs 13 (by omega); have f14 := fs 14 (by omega); have f15 := fs 15 (by omega)
  unfold callRec
  wram_exec [hF, h0, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun a ha => ?_, fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · have e₀ : a ≠ F := by omega
    have e₁ : a ≠ F + 1 := by omega
    have e₂ : a ≠ F + 2 := by omega
    have e₃ : a ≠ F + 3 := by omega
    have e₄ : a ≠ F + 4 := by omega
    have e₅ : a ≠ F + 5 := by omega
    have e₆ : a ≠ F + 6 := by omega
    have e₇ : a ≠ F + 7 := by omega
    have e₈ : a ≠ F + 8 := by omega
    have e₉ : a ≠ F + 9 := by omega
    have e₁₀ : a ≠ F + 10 := by omega
    have e₁₁ : a ≠ F + 11 := by omega
    have e₁₂ : a ≠ F + 12 := by omega
    have e₁₃ : a ≠ F + 13 := by omega
    have e₁₄ : a ≠ F + 14 := by omega
    wram_simp

/-- **The records of a star lattice request hold the outcome `call`**: the request
`step5CoLatticeReq` (independent bases, `linearIndependent_projBasis`) and the state
`star fr Mt Cs ws Gw rest` (`starRep`). -/
theorem yieldAt_call {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Step5CoW.Compat R G G') (HO : HermiteOracle) {w : ℕ}
    {m m₀ : ℕ → ℕ} {F PFR PCTX PMT T PCS PGW PWS PB PB2 : ℕ} {fr : Step5CoFrame n n'}
    {Mt : Step5CoTable n n'} {Cs : List (CosetF n n')} {ws : List (Vec n')} {Gw : CosetF n n'}
    {rest : List (List (Vec n'))}
    (c0 : m F = 0) (c1 : m (F + 1) = PB) (c2 : m (F + 2) = PB2) (c3 : m (F + 3) = PFR)
    (c4 : m (F + 4) = PCTX) (c5 : m (F + 5) = PMT) (c6 : m (F + 6) = T) (c7 : m (F + 7) = PCS)
    (c8 : m (F + 8) = PGW) (c9 : m (F + 9) = PWS) (c10 : m (F + 10) = 1)
    (c11 : m (F + 11) = F + 3) (c12 : m (F + 12) = 0) (c13 : m (F + 13) = F)
    (c14 : m (F + 14) = F + 10) (hm : ∀ a < F, m a = m₀ a)
    (hfr : Step5CoW.FrameAt G G' w m₀ PFR fr F) (hctx : CtxAt HO G G' w m₀ PCTX fr F)
    (hmt : MTabAt G' w m₀ PMT fr Mt F)
    (hdrop : ((jsF G' fr).drop T).map (wsOf G' fr) = ws :: rest)
    (hcs : CosetListAt w m₀ PCS Cs.reverse F) (hgw : CosetAt w m₀ PGW Gw F)
    (hws : VecListAt w m₀ PWS ws.get F)
    (hB : VecListAt w m₀ PB (projBasis HO G (spanBasis HO fr.X)
      (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs)).get F)
    (hB2 : VecListAt w m₀ PB2 (projBasis HO G' (spanBasis HO fr.X')
      (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws)).get F) :
    YieldAt R (Step5CoW.stateRep G G' (starRep HO G G')) w m (F + 12)
      (.call (step5CoLatticeReq HO G G' fr ws) (.star fr Mt Cs ws Gw rest)) (F + 15) := by
  refine ⟨by omega, c12, ?_, ?_⟩
  · rw [show F + 12 + 1 = F + 13 by omega, c13]
    refine hR.req ⟨c0, by omega, ?_, ?_, linearIndependent_projBasis HO _ _ _,
      linearIndependent_projBasis HO _ _ _⟩
    · rw [c1]; exact Proj.vecListAt_mono (hB.mono_mem hm) (by omega)
    · rw [c2]; exact Proj.vecListAt_mono (hB2.mono_mem hm) (by omega)
  · rw [show F + 12 + 2 = F + 14 by omega, c14]
    refine ⟨by omega, c10, ?_⟩
    rw [show F + 10 + 1 = F + 11 by omega, c11]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c3]; exact (hfr.mono_mem hm).mono (by omega)
    · rw [show F + 3 + 1 = F + 4 by omega, c4]; exact (hctx.mono_mem hm).mono (by omega)
    · rw [show F + 3 + 2 = F + 5 by omega, c5]; exact (hmt.mono_mem hm).mono (by omega)
    · rw [show F + 3 + 3 = F + 6 by omega, c6]; exact hdrop
    · rw [show F + 3 + 4 = F + 7 by omega, c7]; exact (hcs.mono_mem hm).mono (by omega)
    · rw [show F + 3 + 5 = F + 8 by omega, c8]; exact (hgw.mono_mem hm).mono (by omega)
    · rw [show F + 3 + 6 = F + 9 by omega, c9]
      exact Proj.vecListAt_mono (hws.mono_mem hm) (by omega)

/-- **The record of the end of the tuple loop**: `[1, →a]` at the frontier (in `res`) for the
optional coset at `ta`; the loop stops. -/
def doneRec {z : ℕ} : Code .standard (32 + z) := ram[
  res ← frontier; *res ← one; tb ← res + one; *tb ← ta; frontier ← tb + one; go ← zero ]

set_option maxHeartbeats 1600000 in
/-- The record of the end on the word RAM. -/
theorem doneRec_exec {w z : ℕ} (x : Data (32 + z)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w doneRec x y 6 ∧ y.regs res = F ∧ y.regs frontier = F + 2 ∧
      y.regs go = 0 ∧ y.mem F = 1 ∧ y.mem (F + 1) = x.regs ta ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + z), q ≠ res → q ≠ tb → q ≠ frontier → q ≠ go → y.regs q = x.regs q := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  unfold doneRec
  wram_exec [hF, h0, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun a ha => ?_, fun q h₁ h₂ h₃ h₄ => by wram_simp⟩
  have e₀ : a ≠ F := by omega
  have e₁ : a ≠ F + 1 := by omega
  wram_simp

/-- **One iteration**: the tuple at the cursor (`step1`, then the records of its request or the
next cursor), or the merge when no tuple is left. -/
def body (K : GlueW.GlueCodes PF MO O) : Code .standard (32 + zoneL K) := ram[
  if tt < cnt then [ ⟪step1 K⟫; if flag = one then [ ⟪callRec⟫ ] else [ tt ← tt + one ] ]
  else [ ⟪merge1 K⟫; ⟪doneRec⟫ ] ]

/-- **The tuple loop**: `body` while `go = 1`. -/
def loop (K : GlueW.GlueCodes PF MO O) : Code .standard (32 + zoneL K) :=
  .loop (.eq go one) (body K)

/-- **The instruction bound of the tuple loop** (and its cells), from the cursor `t` with `r`
tuples left: each tuple at its actual cost (`TupStepW.time`) until the first star lattice request,
or the merge (`mergeCost`) when no tuple is left. -/
def loopTime (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (Cs : List (CosetF n n')) : ℕ → ℕ → ℕ
  | 0, _ => mergeCost K w Cs + 20
  | r + 1, t => TupStepW.time K w G G' fr Mt t + 70 +
      (if (step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr Mt (TupStepW.wsT G' fr t)).isSome
        then 0 else loopTime K w G G' fr Mt Cs r (t + 1))

/-- **The invariant of the tuple loop** at the cursor `t`, relative to the state `x₀` before the
loop: the registers of the loop other than the cursor and the scratch are those of `x₀`,
`go = 1`, and memory below `f` is that of `x₀`. -/
def LInv (K : GlueW.GlueCodes PF MO O) (x₀ : Data (32 + zoneL K)) (f t : ℕ)
    (y : Data (32 + zoneL K)) : Prop :=
  (∀ q : Fin (32 + zoneL K), q.val < 32 → q ≠ tt → q ≠ frontier → q ≠ ta → q ≠ tb → q ≠ flag →
      q ≠ pgw → q ≠ pws → q ≠ pB2 → q ≠ req → q ≠ st → q ≠ wr → q ≠ res → y.regs q = x₀.regs q) ∧
    y.regs tt = t ∧ y.regs go = 1 ∧ (∀ a < f, y.mem a = x₀.mem a) ∧ f ≤ y.regs frontier

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The tuple loop on the word RAM** (refines `step5CoTuples` exactly): from a state `y` at the
cursor `t` with `r` tuples left (`LInv`), the loop writes the outcome record of
`step5CoTuples PF MO HO G G' fr Mt Cs rest` (`YieldAt`, in `res`) for the tuples `rest` from `t` on,
within `loopTime … r t` instructions and cells. -/
theorem loop_exec (K : GlueW.GlueCodes PF MO O) {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Step5CoW.Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x₀ : Data (32 + zoneL K)) {fr : Step5CoFrame n n'} {Mt : Step5CoTable n n'}
    {Cs : List (CosetF n n')} {f : ℕ}
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (henv : LatticeCoW.EnvAt G G' w x₀.mem (x₀.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x₀.mem (x₀.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x₀.mem (x₀.regs pctx) fr f)
    (hmt : MTabAt G' w x₀.mem (x₀.regs pmt) fr Mt f)
    (hcs : CosetListAt w x₀.mem (x₀.regs pcs) Cs.reverse f)
    (hB : VecListAt w x₀.mem (x₀.regs pB) (projBasis (LatticeCoW.hermiteOf O) G
      (spanBasis (LatticeCoW.hermiteOf O) fr.X)
      (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs)).get f)
    (hcnt : x₀.regs cnt = (jsF G' fr).length) (hone : x₀.regs one = 1)
    (hzero : x₀.regs zero = 0) :
    ∀ (r t : ℕ) (y : Data (32 + zoneL K)), t + r = (jsF G' fr).length → LInv K x₀ f t y →
      Fits w (y.regs frontier + loopTime K w G G' fr Mt Cs r t) →
      ∃ z, ExecWithin w (loop K) y z (loopTime K w G G' fr Mt Cs r t) ∧
        YieldAt R (Step5CoW.stateRep G G' (starRep (LatticeCoW.hermiteOf O) G G')) w z.mem
          (z.regs res) (step5CoTuples PF MO (LatticeCoW.hermiteOf O) G G' fr Mt Cs
            (((jsF G' fr).drop t).map (wsOf G' fr))) (z.regs frontier) ∧
        y.regs frontier ≤ z.regs frontier ∧
        z.regs frontier ≤ y.regs frontier + loopTime K w G G' fr Mt Cs r t ∧
        (∀ a < y.regs frontier, z.mem a = y.mem a) ∧ z.regs env = x₀.regs env ∧
        z.regs beta = x₀.regs beta ∧ z.regs half = x₀.regs half := by
  intro r
  induction r with
  | zero =>
    intro t y htr hI hfit
    obtain ⟨hregs, htt, hgo, hmem, hfF⟩ := hI
    rw [Nat.add_zero] at htr
    subst htr
    have yr : ∀ q : Fin (32 + zoneL K), q.val < 32 → q ≠ tt → q ≠ frontier → q ≠ ta → q ≠ tb →
        q ≠ flag → q ≠ pgw → q ≠ pws → q ≠ pB2 → q ≠ req → q ≠ st → q ≠ wr → q ≠ res →
        y.regs q = x₀.regs q := hregs
    have y_cnt : y.regs cnt = (jsF G' fr).length := by
      rw [yr cnt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), hcnt]
    have y_one : y.regs one = 1 := by
      rw [yr one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), hone]
    have y_zero : y.regs zero = 0 := by
      rw [yr zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
    have y_pcs : y.regs pcs = x₀.regs pcs := yr pcs (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_env : y.regs env = x₀.regs env := yr env (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_beta : y.regs beta = x₀.regs beta := yr beta (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_half : y.regs half = x₀.regs half := yr half (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
    rw [hF] at hfit hfF ⊢
    have hLT : loopTime K w G G' fr Mt Cs 0 (jsF G' fr).length = mergeCost K w Cs + 20 := rfl
    rw [hLT] at hfit ⊢
    have hgo' : (Cond.eq (go : Fin (32 + zoneL K)) one).Holds y := by
      rw [Cond.holds_eq, hgo, y_one]
    have hcsF : CosetListAt w y.mem (y.regs pcs) Cs.reverse F := by
      rw [y_pcs]; exact (hcs.mono_mem fun a ha => hmem a ha).mono hfF
    have hnlt : ¬ (y.regs tt < y.regs cnt) := by rw [htt, y_cnt]; exact lt_irrefl _
    obtain ⟨z, hz, hz0, hz1, hY, hzF0, hzF1, hzm, hzenv, hzbeta, hzhalf⟩ : ∃ z,
        ExecWithin w (body K) y z (mergeCost K w Cs + 15) ∧ z.regs go = 0 ∧ z.regs one = 1 ∧
        YieldAt R (Step5CoW.stateRep G G' (starRep (LatticeCoW.hermiteOf O) G G')) w z.mem
          (z.regs res) (.done (CosetF.merge MO Cs.reverse)) (z.regs frontier) ∧
        F ≤ z.regs frontier ∧ z.regs frontier ≤ F + (mergeCost K w Cs + 20) ∧
        (∀ a < F, z.mem a = y.mem a) ∧ z.regs env = x₀.regs env ∧ z.regs beta = x₀.regs beta ∧
        z.regs half = x₀.regs half := by
      unfold body
      wram_exec [hnlt]
      obtain ⟨y₁, hy₁, hO₁, hF0₁, hF1₁, hm₁, hr₁⟩ := merge1_exec K hw y (Cs := Cs) (f := F)
        (by rw [y_beta, hbeta]) (by rw [y_half, hhalf]) hF hcsF (hfit.of_le (by omega))
      refine WP.of_execWithin hy₁ ?_
      obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
      rw [hF₁] at hO₁ hF0₁ hF1₁
      obtain ⟨y₂, hy₂, h2res, h2fr, h2go, h2c0, h2c1, h2m, h2r⟩ := doneRec_exec y₁ hF₁
        (by rw [hr₁ zero (by simp) (by simp) (by simp), y_zero])
        (by rw [hr₁ one (by simp) (by simp) (by simp), y_one]) (hfit.of_le (by omega))
      refine WP.of_execWithin hy₂ ?_
      refine ⟨by omega, h2go, by rw [h2r one (by simp) (by simp) (by simp) (by simp),
        hr₁ one (by simp) (by simp) (by simp), y_one], ?_, by rw [h2fr]; omega,
        by rw [h2fr]; omega, fun a ha => by rw [h2m a (by omega), hm₁ a ha], ?_, ?_, ?_⟩
      · rw [h2res, h2fr]
        refine ⟨by omega, h2c0, ?_⟩
        rw [h2c1]
        exact hR.ans_mk (OptCosetAt.mono (OptCosetAt.mono_mem hO₁ fun a ha => h2m a ha)
          (by omega))
      · rw [h2r env (by simp) (by simp) (by simp) (by simp), hr₁ env (by simp) (by simp)
          (by simp), y_env]
      · rw [h2r beta (by simp) (by simp) (by simp) (by simp), hr₁ beta (by simp) (by simp)
          (by simp), y_beta]
      · rw [h2r half (by simp) (by simp) (by simp) (by simp), hr₁ half (by simp) (by simp)
          (by simp), y_half]
    have hstop : ¬ (Cond.eq (go : Fin (32 + zoneL K)) one).Holds z := by
      rw [Cond.holds_eq, hz0, hz1]
      omega
    refine ⟨z, (ExecWithin.loop_iter hgo' hz (ExecWithin.loop_exit hstop)).mono (by omega), ?_,
      hzF0, hzF1, hzm, hzenv, hzbeta, hzhalf⟩
    rw [drop_jsF_length, step5CoTuples_nil]
    exact hY
  | succ r ih =>
    intro t y htr hI hfit
    obtain ⟨hregs, htt, hgo, hmem, hfF⟩ := hI
    have ht : t < (jsF G' fr).length := by omega
    have yr : ∀ q : Fin (32 + zoneL K), q.val < 32 → q ≠ tt → q ≠ frontier → q ≠ ta → q ≠ tb →
        q ≠ flag → q ≠ pgw → q ≠ pws → q ≠ pB2 → q ≠ req → q ≠ st → q ≠ wr → q ≠ res →
        y.regs q = x₀.regs q := hregs
    have Y : ∀ q : Fin (32 + zoneL K), q.val < 32 → q ≠ tt → q ≠ frontier → q ≠ ta → q ≠ tb →
        q ≠ flag → q ≠ pgw → q ≠ pws → q ≠ pB2 → q ≠ req → q ≠ st → q ≠ wr → q ≠ res →
        y.regs q = x₀.regs q := yr
    have y_cnt : y.regs cnt = (jsF G' fr).length := by
      rw [Y cnt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), hcnt]
    have y_one : y.regs one = 1 := by
      rw [Y one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), hone]
    have y_zero : y.regs zero = 0 := by
      rw [Y zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
    have y_pfr := Y pfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_pctx := Y pctx (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_pmt := Y pmt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_pcs := Y pcs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_env := Y env (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_beta := Y beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_half := Y half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have y_pB := Y pB (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
    rw [hF] at hfit hfF ⊢
    have hgo' : (Cond.eq (go : Fin (32 + zoneL K)) one).Holds y := by
      rw [Cond.holds_eq, hgo, y_one]
    have hlt : y.regs tt < y.regs cnt := by rw [htt, y_cnt]; exact ht
    have hm₀ : ∀ a < f, y.mem a = x₀.mem a := hmem
    have henvF : LatticeCoW.EnvAt G G' w y.mem (y.regs env) F := by
      rw [y_env]; exact (henv.mono_mem hm₀).mono hfF
    have hfrF : Step5CoW.FrameAt G G' w y.mem (y.regs pfr) fr F := by
      rw [y_pfr]; exact (hfr.mono_mem hm₀).mono hfF
    have hctxF : CtxAt (LatticeCoW.hermiteOf O) G G' w y.mem (y.regs pctx) fr F := by
      rw [y_pctx]; exact (hctx.mono_mem hm₀).mono hfF
    have hmtF : MTabAt G' w y.mem (y.regs pmt) fr Mt F := by
      rw [y_pmt]; exact (hmt.mono_mem hm₀).mono hfF
    have hdrop := drop_jsF_eq G' fr ht
    have hTS : TupStepW.time K w G G' fr Mt t ≤ loopTime K w G G' fr Mt Cs (r + 1) t := by
      simp only [loopTime]; omega
    cases hg : step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr Mt (TupStepW.wsT G' fr t) with
    | none =>
      have hLT : loopTime K w G G' fr Mt Cs (r + 1) t =
          TupStepW.time K w G G' fr Mt t + 70 + loopTime K w G G' fr Mt Cs r (t + 1) := by
        simp only [loopTime, hg, Option.isSome_none]; rfl
      obtain ⟨z, hz, hzI, hzF0, hzF1, hzm, hzenv, hzbeta, hzhalf⟩ : ∃ z,
          ExecWithin w (body K) y z (TupStepW.time K w G G' fr Mt t + 18) ∧
          LInv K x₀ f (t + 1) z ∧ F ≤ z.regs frontier ∧
          z.regs frontier ≤ F + TupStepW.time K w G G' fr Mt t ∧ (∀ a < F, z.mem a = y.mem a) ∧
          z.regs env = x₀.regs env ∧ z.regs beta = x₀.regs beta ∧ z.regs half = x₀.regs half := by
        unfold body
        wram_exec [hlt]
        obtain ⟨y₁, hy₁, -, hO₁, hF0₁, hF1₁, hm₁, hr₁⟩ := step1_exec K hw y (f := F) (t := t)
          (by rw [y_beta, hbeta]) (by rw [y_half, hhalf]) hF henvF hfrF hctxF hmtF htt ht
          (hfit.of_le (by omega))
        refine WP.of_execWithin hy₁ ?_
        simp only [Out, hg] at hO₁
        have y₁one : y₁.regs one = 1 := by
          rw [hr₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_one]
        have hne : y₁.regs flag ≠ y₁.regs one := by rw [hO₁, y₁one]; omega
        have y₁tt : y₁.regs tt = t := by
          rw [hr₁ tt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htt]
        have htT : t + 1 ≤ TupStepW.time K w G G' fr Mt t := by
          unfold TupStepW.time TupStepW.frontTime; omega
        have fT : Fits w (t + 1) := hfit.of_le (by omega)
        wram_exec [hne, y₁tt, y₁one]
        refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_, by wram_simp,
          ?_, fun a ha => ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
          fun a ha => by wram_simp; exact hm₁ a ha, ?_, ?_, ?_⟩
        · wram_simp
          rw [hr₁ q hq h₅ h₆ h₇ h₈ h₂, Y q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂]
        · wram_simp
          rw [hr₁ go (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hgo]
        · wram_simp
          rw [hm₁ a (by omega), hm₀ a ha]
        · wram_simp; omega
        · wram_simp
          rw [hr₁ env (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_env]
        · wram_simp
          rw [hr₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_beta]
        · wram_simp
          rw [hr₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_half]
      obtain ⟨z', hz', hY', hz'F0, hz'F1, hz'm, hz'env, hz'beta, hz'half⟩ :=
        ih (t + 1) z (by omega) hzI (hfit.of_le (by rw [hLT]; omega))
      refine ⟨z', (ExecWithin.loop_iter hgo' hz hz').mono (by rw [hLT]; omega), ?_, by omega,
        by rw [hLT]; omega, fun a ha => by rw [hz'm a (by omega), hzm a ha], hz'env, hz'beta,
        hz'half⟩
      rw [hdrop, step5CoTuples_cons_of_eq_none _ _ _ _ _ _ _ _ _ _ hg]
      exact hY'
    | some Gw =>
      have hLT : loopTime K w G G' fr Mt Cs (r + 1) t = TupStepW.time K w G G' fr Mt t + 70 := by
        simp only [loopTime, hg, Option.isSome_some]; rfl
      have hcsF : CosetListAt w y.mem (y.regs pcs) Cs.reverse F := by
        rw [y_pcs]; exact (hcs.mono_mem hm₀).mono hfF
      have hBF : VecListAt w y.mem (y.regs pB) (projBasis (LatticeCoW.hermiteOf O) G
          (spanBasis (LatticeCoW.hermiteOf O) fr.X)
          (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs)).get F := by
        rw [y_pB]; exact Proj.vecListAt_mono (hB.mono_mem hm₀) hfF
      obtain ⟨z, hz, hz0, hz1, hY, hzF0, hzF1, hzm, hzenv, hzbeta, hzhalf⟩ : ∃ z,
          ExecWithin w (body K) y z (TupStepW.time K w G G' fr Mt t + 66) ∧ z.regs go = 0 ∧
          z.regs one = 1 ∧
          YieldAt R (Step5CoW.stateRep G G' (starRep (LatticeCoW.hermiteOf O) G G')) w z.mem
            (z.regs res) (.call (step5CoLatticeReq (LatticeCoW.hermiteOf O) G G' fr
              (TupStepW.wsT G' fr t)) (.star fr Mt Cs (TupStepW.wsT G' fr t) Gw
                (((jsF G' fr).drop (t + 1)).map (wsOf G' fr)))) (z.regs frontier) ∧
          F ≤ z.regs frontier ∧ z.regs frontier ≤ F + (TupStepW.time K w G G' fr Mt t + 70) ∧
          (∀ a < F, z.mem a = y.mem a) ∧ z.regs env = x₀.regs env ∧
          z.regs beta = x₀.regs beta ∧ z.regs half = x₀.regs half := by
        unfold body
        wram_exec [hlt]
        obtain ⟨y₁, hy₁, hW₁, hO₁, hF0₁, hF1₁, hm₁, hr₁⟩ := step1_exec K hw y (f := F) (t := t)
          (by rw [y_beta, hbeta]) (by rw [y_half, hhalf]) hF henvF hfrF hctxF hmtF htt ht
          (hfit.of_le (by omega))
        refine WP.of_execWithin hy₁ ?_
        simp only [Out, hg] at hO₁
        obtain ⟨hfl, hgw, hB2⟩ := hO₁
        have r₁ : ∀ q : Fin (32 + zoneL K), q.val < 32 → q ≠ flag → q ≠ pgw → q ≠ pws →
            q ≠ pB2 → q ≠ frontier → y₁.regs q = y.regs q := hr₁
        have y₁one : y₁.regs one = 1 := by
          rw [r₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_one]
        have y₁zero : y₁.regs zero = 0 := by
          rw [r₁ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_zero]
        have heq : y₁.regs flag = y₁.regs one := by rw [hfl, y₁one]
        obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
        rw [hF₁] at hW₁ hgw hB2 hF0₁ hF1₁
        wram_exec [heq]
        obtain ⟨y₂, hy₂, h2res, h2fr, h2go, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
          c13, c14, h2m, h2r⟩ := callRec_exec y₁ (F := F₁) hF₁ y₁zero y₁one (hfit.of_le (by omega))
        refine WP.of_execWithin hy₂ ?_
        have hm₁' : ∀ a < F, y₁.mem a = y.mem a := hm₁
        have hdrop' : ((jsF G' fr).drop (y₁.regs tt)).map (wsOf G' fr) =
            TupStepW.wsT G' fr t :: ((jsF G' fr).drop (t + 1)).map (wsOf G' fr) := by
          rw [r₁ tt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htt]; exact hdrop
        have hY := yieldAt_call (m := y₂.mem) (m₀ := y₁.mem) hR (LatticeCoW.hermiteOf O)
          (fr := fr) (Mt := Mt) (Cs := Cs) (ws := TupStepW.wsT G' fr t) (Gw := Gw)
          (rest := ((jsF G' fr).drop (t + 1)).map (wsOf G' fr)) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
          c12 c13 c14 h2m
          (by rw [r₁ pfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
              exact (hfrF.mono_mem hm₁').mono hF0₁)
          (by rw [r₁ pctx (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
              exact (hctxF.mono_mem hm₁').mono hF0₁)
          (by rw [r₁ pmt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
              exact (hmtF.mono_mem hm₁').mono hF0₁) hdrop'
          (by rw [r₁ pcs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
              exact (hcsF.mono_mem hm₁').mono hF0₁) hgw hW₁
          (by rw [r₁ pB (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
              exact Proj.vecListAt_mono (hBF.mono_mem hm₁') hF0₁) hB2
        refine ⟨by omega, h2go, by rw [h2r one (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp), y₁one], by rw [h2res, h2fr]; exact hY, by rw [h2fr]; omega,
          by rw [h2fr]; omega, fun a ha => by rw [h2m a (by omega), hm₁' a ha], ?_, ?_, ?_⟩
        · rw [h2r env (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
            r₁ env (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_env]
        · rw [h2r beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
            r₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_beta]
        · rw [h2r half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
            r₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y_half]
      have hstop : ¬ (Cond.eq (go : Fin (32 + zoneL K)) one).Holds z := by
        rw [Cond.holds_eq, hz0, hz1]; omega
      refine ⟨z, (ExecWithin.loop_iter hgo' hz (ExecWithin.loop_exit hstop)).mono
        (by rw [hLT]), ?_, hzF0, by rw [hLT]; omega, hzm, hzenv, hzbeta, hzhalf⟩
      rw [hdrop, step5CoTuples_cons_of_eq_some _ _ _ _ _ _ _ _ _ _ hg]
      exact hY

/-- **The tuple loop with its header**: the constants, the number of tuples and the source basis
from the data of the frame, then the loop. -/
def program (K : GlueW.GlueCodes PF MO O) : Code .standard (32 + zoneL K) := ram[
  one ← #1; zero ← #0; go ← #1; ta ← #7; ta ← pctx + ta; cnt ← *ta; ta ← #4; ta ← pctx + ta;
  pB ← *ta; ⟪loop K⟫ ]

/-- The instruction bound of the tuple loop from the cursor `t`. -/
def time (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (Cs : List (CosetF n n')) (t : ℕ) : ℕ :=
  loopTime K w G G' fr Mt Cs ((jsF G' fr).length - t) t + 10

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The tuple loop on the word RAM** (refines `step5CoTuples` from the cursor `t`): for a frame
`fr` (`FrameAt`), its data (`CtxAt`), the table `Mt` (`MTabAt`), the kept cosets `Cs` (the array of
`Cs.reverse`) and a cursor `t ≤ |jsF G' fr|`, below the frontier `f`, the program writes the outcome
record of `step5CoTuples PF MO HO G G' fr Mt Cs (((jsF G' fr).drop t).map (wsOf G' fr))`
(`YieldAt`, address in `res`) within `time` instructions and cells. Memory below `f` and `env`,
`beta`, `half` are unchanged. -/
theorem exec (K : GlueW.GlueCodes PF MO O) {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Step5CoW.Compat R G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + zoneL K)) {fr : Step5CoFrame n n'} {Mt : Step5CoTable n n'}
    {Cs : List (CosetF n n')} {f t : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pctx) fr f)
    (hmt : MTabAt G' w x.mem (x.regs pmt) fr Mt f)
    (hcs : CosetListAt w x.mem (x.regs pcs) Cs.reverse f) (htt : x.regs tt = t)
    (ht : t ≤ (jsF G' fr).length) (hfit : Fits w (f + time K w G G' fr Mt Cs t)) :
    ∃ y, ExecWithin w (program K) x y (time K w G G' fr Mt Cs t) ∧
      YieldAt R (Step5CoW.stateRep G G' (starRep (LatticeCoW.hermiteOf O) G G')) w y.mem
        (y.regs res) (step5CoTuples PF MO (LatticeCoW.hermiteOf O) G G' fr Mt Cs
          (((jsF G' fr).drop t).map (wsOf G' fr))) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + time K w G G' fr Mt Cs t ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pctx = p := ⟨_, rfl⟩
  have hctx' := hctx
  rw [hPC] at hctx'
  obtain ⟨hq7, -, -, -, -, hBc, -, -, hcntc⟩ := hctx'
  have h1 : Fits w 1 := hfit.of_le (by unfold time; omega)
  have f4 : Fits w (PC + 4) := hfit.of_le (by unfold time; omega)
  have f7 : Fits w (PC + 7) := hfit.of_le (by unfold time; omega)
  have c4 : Fits w 4 := hfit.of_le (by unfold time; omega)
  have c7 : Fits w 7 := hfit.of_le (by unfold time; omega)
  unfold program
  wram_exec [hPC]
  refine WP.name fun x₀ hx₀ => ?_
  have e_regs : ∀ q : Fin (32 + zoneL K), q ≠ one → q ≠ zero → q ≠ go → q ≠ ta → q ≠ cnt →
      q ≠ pB → x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆; subst hx₀; wram_simp
  have em : x₀.mem = x.mem := by subst hx₀; rfl
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_zero : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have e_go : x₀.regs go = 1 := by subst hx₀; wram_simp
  have e_cnt : x₀.regs cnt = (jsF G' fr).length := by subst hx₀; wram_simp [hPC]; exact hcntc
  have e_pB : x₀.regs pB = x.mem (PC + 4) := by subst hx₀; wram_simp [hPC]
  have E : ∀ q : Fin (32 + zoneL K), q.val ≤ 9 → x₀.regs q = x.regs q := fun q hq =>
    e_regs q (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  obtain ⟨z, hz, hY, hzF0, hzF1, hzm, hzenv, hzbeta, hzhalf⟩ :=
    loop_exec K hR hw x₀ (fr := fr) (Mt := Mt) (Cs := Cs) (f := f)
      (by rw [E beta (by simp), hbeta]) (by rw [E half (by simp), hhalf])
      (by rw [E env (by simp), em]; exact henv) (by rw [E pfr (by simp), em]; exact hfr)
      (by rw [E pctx (by simp), em]; exact hctx) (by rw [E pmt (by simp), em]; exact hmt)
      (by rw [E pcs (by simp), em]; exact hcs) (by rw [e_pB, em]; exact hBc) e_cnt e_one e_zero
      ((jsF G' fr).length - t) t x₀ (by omega)
      ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, by rw [E tt (by simp), htt], e_go,
        fun _ _ => rfl, by rw [E frontier (by simp), hf]⟩
      (by rw [E frontier (by simp), hf]; exact hfit.of_le (by unfold time; omega))
  rw [E frontier (by simp), hf] at hzF0 hzF1 hzm
  refine WP.of_execWithin hz ⟨by unfold time; omega, hY, hzF0, by unfold time; omega,
    fun a ha => by rw [hzm a (by omega), em], by rw [hzenv, E env (by simp)],
    by rw [hzbeta, E beta (by simp)], by rw [hzhalf, E half (by simp)]⟩

end LoopW

end Step5TuplesW

end SingleExponentialLIP.WordRAM
