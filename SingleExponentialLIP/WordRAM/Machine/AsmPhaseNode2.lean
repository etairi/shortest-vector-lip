import SingleExponentialLIP.WordRAM.Machine.AsmPhase5

/-!
# Lemma 18 on the word RAM: the label data of one side

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.

**`SideDataW`** (`SideDataW.exec`): for a list of labels `L` and the child bases `B₁`, `B₂`, the
projections `L.map (projF G B₁)`, `L.map (projF G B₂)` (`Step4CoW.ProjFListW`) and the new labels
`(L.map (projF G B₁)).dedup` (`DedupW`), all `VecListAt`. Run on `Y` and on the relabeled `Z`,
these are the pair data `AsmCoW.PairDataAt` of a relabeled node.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

namespace SideDataW

open Step4CoW

/-- Input: `G` (preserved). -/
abbrev pg : Fin 200 := 170
/-- Input: the labels `L` (preserved). -/
abbrev pl : Fin 200 := 171
/-- Input: the basis `B₁` (preserved). -/
abbrev pb1 : Fin 200 := 172
/-- Input: the basis `B₂` (preserved). -/
abbrev pb2 : Fin 200 := 173
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 200 := 174
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 200 := 175
/-- The first free address. -/
abbrev frontier : Fin 200 := 176
/-- Output: `L.map π₁`. -/
abbrev r1 : Fin 200 := 177
/-- Output: `L.map π₂`. -/
abbrev r2 : Fin 200 := 178
/-- Output: `(L.map π₁).dedup`. -/
abbrev r3 : Fin 200 := 179

/-- Bank register `ProjFListW.pg`. -/
abbrev jPg : Fin 200 := 155
/-- Bank register `ProjFListW.pb`. -/
abbrev jPb : Fin 200 := 156
/-- Bank register `ProjFListW.pw`. -/
abbrev jPw : Fin 200 := 157
/-- Bank register `ProjFListW.beta`. -/
abbrev jBeta : Fin 200 := 158
/-- Bank register `ProjFListW.half`. -/
abbrev jHalf : Fin 200 := 159
/-- Bank register `ProjFListW.frontier`. -/
abbrev jFrontier : Fin 200 := 160
/-- Bank register `ProjFListW.res`. -/
abbrev jRes : Fin 200 := 161
/-- Bank register `DedupW.pl`. -/
abbrev dPl : Fin 200 := 102
/-- Bank register `DedupW.beta`. -/
abbrev dBeta : Fin 200 := 103
/-- Bank register `DedupW.frontier`. -/
abbrev dFrontier : Fin 200 := 104
/-- Bank register `DedupW.res`. -/
abbrev dRes : Fin 200 := 105

/-- The bank of `ProjFListW`. -/
abbrev bJ : Fin 170 → Fin 200 := natBank (by norm_num)
/-- The bank of `DedupW`. -/
abbrev bD : Fin 120 → Fin 200 := natBank (by norm_num)

/-- **The label data of one side**: the two projections (`ProjFListW`) and the distinct
projections on `B₁` (`DedupW`). -/
def program : Code .standard 200 := ram[
  jPg ← pg; jPb ← pl; jPw ← pb1; jBeta ← beta; jHalf ← half; jFrontier ← frontier;
  ⟪ProjFListW.program.rename bJ⟫;
  r1 ← jRes; frontier ← jFrontier;
  jPg ← pg; jPb ← pl; jPw ← pb2; jBeta ← beta; jHalf ← half; jFrontier ← frontier;
  ⟪ProjFListW.program.rename bJ⟫;
  r2 ← jRes; frontier ← jFrontier;
  dPl ← r1; dBeta ← beta; dFrontier ← frontier;
  ⟪DedupW.program.rename bD⟫;
  r3 ← dRes; frontier ← dFrontier ]

variable {n : ℕ}

/-- The size bound of a projection: the bit lengths of `G`, of the points and of the basis. -/
def pfB (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n)) : ℕ :=
  max (matBits G) (max (listBits B) (listBits W))

/-- The instruction bound of a projection (also a bound on its cells). -/
def pfTime (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n)) : ℕ :=
  ProjFListW.time n B.length W.length (pfB G B W) (pfB G B W) +
    ProjFListW.alloc n B.length W.length (pfB G B W) (pfB G B W)

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (L B₁ B₂ : List (Vec n)) : ℕ :=
  pfTime G L B₁ + pfTime G L B₂ +
    DedupW.time n L.length (listDigits w (L.map (projF G B₁))) + 30

/-- The size facts of a projection. -/
theorem pfB_facts {w : ℕ} (hw : 2 ≤ w) (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n)) :
    (∀ i j, ratBits (G i j) ≤ pfB G B W) ∧ (∀ i j, ratDigits w (G i j) ≤ pfB G B W) ∧
    (∀ v ∈ B, ∀ i, ratBits (v i) ≤ pfB G B W) ∧ (∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ pfB G B W) ∧
    (∀ v ∈ W, ∀ i, ratBits (v i) ≤ pfB G B W) ∧ (∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ pfB G B W) := by
  have hG : ∀ i j, ratBits (G i j) ≤ pfB G B W := fun i j =>
    (ratBits_le_matBits G i j).trans (le_max_left _ _)
  have hB : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ pfB G B W := fun v hv i =>
    (ratBits_le_listBits hv i).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hW : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ pfB G B W := fun v hv i =>
    (ratBits_le_listBits hv i).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨hG, fun i j => (DichotomyW.ratDigits_le_ratBits hw _).trans (hG i j), hB,
    fun v hv i => (DichotomyW.ratDigits_le_ratBits hw _).trans (hB v hv i), hW,
    fun v hv i => (DichotomyW.ratDigits_le_ratBits hw _).trans (hW v hv i)⟩

set_option maxHeartbeats 8000000 in
/-- **The label data of one side on the word RAM.** For `w ≥ 2`, `G` at `pg` (`MatAt`) and lists
`L`, `B₁`, `B₂` at `pl`, `pb1`, `pb2` (`VecListAt`), below the frontier `f`, with
`f + time w G L B₁ B₂` fitting a word, the program leaves `L.map (projF G B₁)`,
`L.map (projF G B₂)` and `(L.map (projF G B₁)).dedup` (`VecListAt`) at `r1`, `r2`, `r3`, within
`time w G L B₁ B₂` instructions; in the shape `CitedRun` (the inputs, `beta`, `half` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {G : Matrix (Fin n) (Fin n) ℚ}
    {L B₁ B₂ : List (Vec n)} {f : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hL : VecListAt w x.mem (x.regs pl) L.get f)
    (hB₁ : VecListAt w x.mem (x.regs pb1) B₁.get f)
    (hB₂ : VecListAt w x.mem (x.regs pb2) B₂.get f) (hfit : Fits w (f + time w G L B₁ B₂)) :
    CitedRun w program x frontier [pg, pl, pb1, pb2, beta, half] f (time w G L B₁ B₂) fun y =>
      VecListAt w y.mem (y.regs r1) (L.map (projF G B₁)).get (y.regs frontier) ∧
        VecListAt w y.mem (y.regs r2) (L.map (projF G B₂)).get (y.regs frontier) ∧
        VecListAt w y.mem (y.regs r3) (L.map (projF G B₁)).dedup.get (y.regs frontier) := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pb1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pb2 = p := ⟨_, rfl⟩
  rw [hPG] at hG
  rw [hPL] at hL
  rw [hP1] at hB₁
  rw [hP2] at hB₂
  have htm : time w G L B₁ B₂ = pfTime G L B₁ + pfTime G L B₂ +
      DedupW.time n L.length (listDigits w (L.map (projF G B₁))) + 30 := rfl
  have hpt₁ : pfTime G L B₁ = ProjFListW.time n L.length B₁.length (pfB G L B₁) (pfB G L B₁) +
      ProjFListW.alloc n L.length B₁.length (pfB G L B₁) (pfB G L B₁) := rfl
  have hpt₂ : pfTime G L B₂ = ProjFListW.time n L.length B₂.length (pfB G L B₂) (pfB G L B₂) +
      ProjFListW.alloc n L.length B₂.length (pfB G L B₂) (pfB G L B₂) := rfl
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := pfB_facts hw G L B₁
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆⟩ := pfB_facts hw G L B₂
  -- the first projection
  unfold CitedRun program
  wram_exec [hPG, hPL, hP1, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bJ ProjFListW.pg) = PG := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bJ ProjFListW.pb) = PL := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bJ ProjFListW.pw) = P1 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bJ ProjFListW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bJ ProjFListW.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bJ ProjFListW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 200, 170 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ jPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ jPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ jPw := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ jBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ jHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ jFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (ProjFListW.exec_rename bJ (natBank_injective _) hw x₁ (G := G) (B := L) (W := B₁)
    (f := f) (β := pfB G L B₁) (ℓ := pfB G L B₁) a₄ a₅ a₆ (by rw [a₁, em₁]; exact hG)
    (by rw [a₂, em₁]; exact hL) (by rw [a₃, em₁]; exact hB₁) s₁ s₂ s₃ s₄ s₅ s₆
    (hfit.of_le (by omega))) with y₁ ⟨hres₁, hV₁, hhi₁, hmem₁, -, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs jFrontier = F := ⟨_, rfl⟩
  have hres₁' : y₁.regs jRes = f := hres₁
  have hV₁' : VecListAt w y₁.mem f (L.map (projF G B₁)).get F₁ := by
    rw [← hF₁]; exact ProjFListW.vecListAt_map hV₁
  have hhi₁' : F₁ ≤ f + ProjFListW.alloc n L.length B₁.length (pfB G L B₁) (pfB G L B₁) := by
    rw [← hF₁]; exact hhi₁
  have hlo₁' : f < F₁ := by have := hV₁'.1; omega
  have k₁ : ∀ q : Fin 200, 170 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pg : y₁.regs pg = PG := by rw [k₁ pg (by decide), g₁ pg (by decide), hPG]
  have y₁pl : y₁.regs pl = PL := by rw [k₁ pl (by decide), g₁ pl (by decide), hPL]
  have y₁p2 : y₁.regs pb2 = P2 := by rw [k₁ pb2 (by decide), g₁ pb2 (by decide), hP2]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), g₁ beta (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), g₁ half (by decide), hhalf]
  -- the second projection
  wram_exec [hres₁', hF₁, y₁pg, y₁pl, y₁p2, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bJ ProjFListW.pg) = PG := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bJ ProjFListW.pb) = PL := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bJ ProjFListW.pw) = P2 := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bJ ProjFListW.beta) = radix w := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bJ ProjFListW.half) = w / 2 := by subst hx₂; wram_simp
  have b₆ : x₂.regs (bJ ProjFListW.frontier) = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 200, 170 ≤ q.val → q ≠ r1 → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ jPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ jPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ jPw := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ jBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ jHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ jFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have x₂r1 : x₂.regs r1 = f := by subst hx₂; wram_simp
  have hG₂ : MatAt w x₂.mem PG G F₁ := by
    rw [em₂]; exact RatVec.matAt_mono (hG.mono_mem hm₁) (by omega)
  have hL₂ : VecListAt w x₂.mem PL L.get F₁ := by
    rw [em₂]; exact Proj.vecListAt_mono (hL.mono_mem hm₁) (by omega)
  have hB₂' : VecListAt w x₂.mem P2 B₂.get F₁ := by
    rw [em₂]; exact Proj.vecListAt_mono (hB₂.mono_mem hm₁) (by omega)
  wram_call (ProjFListW.exec_rename bJ (natBank_injective _) hw x₂ (G := G) (B := L) (W := B₂)
    (f := F₁) (β := pfB G L B₂) (ℓ := pfB G L B₂) b₄ b₅ b₆ (by rw [b₁]; exact hG₂)
    (by rw [b₂]; exact hL₂) (by rw [b₃]; exact hB₂') t₁ t₂ t₃ t₄ t₅ t₆
    (hfit.of_le (by omega))) with y₂ ⟨hres₂, hV₂, hhi₂, hmem₂, -, -, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs jFrontier = F := ⟨_, rfl⟩
  have hres₂' : y₂.regs jRes = F₁ := hres₂
  have hV₂' : VecListAt w y₂.mem F₁ (L.map (projF G B₂)).get F₂ := by
    rw [← hF₂]; exact ProjFListW.vecListAt_map hV₂
  have hhi₂' : F₂ ≤ F₁ + ProjFListW.alloc n L.length B₂.length (pfB G L B₂) (pfB G L B₂) := by
    rw [← hF₂]; exact hhi₂
  have hlo₂' : F₁ < F₂ := by have := hV₂'.1; omega
  have k₂ : ∀ q : Fin 200, 170 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂r1 : y₂.regs r1 = f := by rw [k₂ r1 (by decide), x₂r1]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide), g₂ beta (by decide) (by decide) (by decide), y₁beta]
  -- the distinct projections
  wram_exec [hres₂', hF₂, y₂r1, y₂beta]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (bD DedupW.pl) = f := by subst hx₃; wram_simp
  have c₂ : x₃.regs (bD DedupW.beta) = radix w := by subst hx₃; wram_simp
  have c₃ : x₃.regs (bD DedupW.frontier) = F₂ := by subst hx₃; wram_simp
  have g₃ : ∀ q : Fin 200, 170 ≤ q.val → q ≠ r2 → q ≠ frontier → x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ dPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ dBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ dFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have x₃r2 : x₃.regs r2 = F₁ := by subst hx₃; wram_simp
  have hY₃ : VecListAt w (x₃.comap bD).mem ((x₃.comap bD).regs DedupW.pl)
      (L.map (projF G B₁)).get F₂ := by
    show VecListAt w x₃.mem (x₃.regs (bD DedupW.pl)) _ F₂
    rw [c₁, em₃]
    exact Proj.vecListAt_mono (hV₁'.mono_mem hm₂) (by omega)
  have hlen : (L.map (projF G B₁)).length = L.length := List.length_map _
  have hfD : Fits w (F₂ + DedupW.time n (L.map (projF G B₁)).length
      (listDigits w (L.map (projF G B₁)))) := hfit.of_le (by rw [hlen]; omega)
  wram_call ((DedupW.exec hw (x₃.comap bD) (L := L.map (projF G B₁)) (f := F₂) c₂ c₃ hY₃
    hfD).rename (natBank_injective _)) with y₃ ⟨hV₃, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs dFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₃, hR₃⟩ : ∃ p, y₃.regs dRes = p := ⟨_, rfl⟩
  have hV₃' : VecListAt w y₃.mem R₃ (L.map (projF G B₁)).dedup.get F₃ := by
    rw [← hR₃, ← hF₃]; exact hV₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + DedupW.time n (L.map (projF G B₁)).length
      (listDigits w (L.map (projF G B₁))) := by rw [← hF₃]; exact hhi₃
  rw [hlen] at hhi₃'
  have k₃ : ∀ q : Fin 200, 170 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  have kq : ∀ q : Fin 200, 170 ≤ q.val → q ≠ r1 → q ≠ r2 → q ≠ frontier →
      y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    rw [k₃ q hq, g₃ q hq h₂ h₃, k₂ q hq, g₂ q hq h₁ h₃, k₁ q hq, g₁ q hq]
  have y₃r1 : y₃.regs r1 = f := by
    rw [k₃ r1 (by decide), g₃ r1 (by decide) (by decide) (by decide), y₂r1]
  have y₃r2 : y₃.regs r2 = F₁ := by rw [k₃ r2 (by decide), x₃r2]
  have hlenT : DedupW.time n (L.map (projF G B₁)).length (listDigits w (L.map (projF G B₁))) =
      DedupW.time n L.length (listDigits w (L.map (projF G B₁))) := by rw [hlen]
  wram_exec [hR₃, hF₃]
  refine ⟨⟨?_, ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
  · wram_simp
    rw [y₃r1]
    exact Proj.vecListAt_mono (hV₁'.mono_mem fun a ha => by
      rw [hm₃ a (by omega), hm₂ a (by omega)]) (by omega)
  · wram_simp
    rw [y₃r2]
    exact Proj.vecListAt_mono (hV₂'.mono_mem fun a ha => by rw [hm₃ a (by omega)]) (by omega)
  · wram_simp; exact hV₃'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (wram_simp; exact kq _ (by decide) (by decide) (by decide) (by decide))

end SideDataW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
