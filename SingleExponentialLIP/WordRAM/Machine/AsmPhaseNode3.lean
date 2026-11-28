import SingleExponentialLIP.WordRAM.Machine.AsmPhaseNode
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseNode2

/-!
# Lemma 18 on the word RAM: the phase `NodeCode`

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.

**`NodeW`** (`NodeW.exec`): from `G`, a frame `fr` and an index `k` with `fr.R.drop k = t :: ts`,
the relabeled node `T' = fr.node.relabel t` (`RelabelW`) and its pair data (`AsmCoW.PairDataAt`:
`SideDataW` on `T'.Y` and on `T'.Z`, then the six-cell record).
**`nodeCodeOf HO : AsmCoW.NodeCode HO`** (the contract of `Machine/AsmCoW.lean`), with
`nodeCodeOf_code` (`rfl`: the program `NodeW.program` mentions no instance data).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

/-- **Fewer preserved registers**: a run preserving the registers `keep` preserves any sublist. -/
theorem citedRun_keep_mono {r w : ℕ} {code : Code .standard r} {x : Data r} {fr : Fin r}
    {keep keep' : List (Fin r)} {f T : ℕ} {out : Data r → Prop}
    (h : CitedRun w code x fr keep f T out) (hk : ∀ i ∈ keep', i ∈ keep) :
    CitedRun w code x fr keep' f T out := by
  obtain ⟨y, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨y, h₁, h₂, h₃, h₄, h₅, fun i hi => h₆ i (hk i hi)⟩

/-- A first-order instance read in a memory agreeing below its bound, at a larger bound. -/
theorem asmTabAt_congr {w : ℕ} {m m' : ℕ → ℕ} {T : AsmTab n n'} {p p' F F' : ℕ}
    (h : Step4CoW.AsmTabAt w m p T F) (hm : ∀ a < F, m' a = m a) (hp : p' = p) (hF : F ≤ F') :
    Step4CoW.AsmTabAt w m' p' T F' := by
  subst hp
  exact (h.mono_mem hm).mono hF

/-- **The pair data**, cell by cell. -/
theorem pairData_at {w : ℕ} {m : ℕ → ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {fr : AsmCoFrame n n'}
    {T' : AsmTab n n'} {P F P' F' LY LZ Y1 Y2 Z1 Z2 : ℕ} (hPF : P + 5 < F)
    (c0 : m P = LY) (c1 : m (P + 1) = LZ) (c2 : m (P + 2) = Y1) (c3 : m (P + 3) = Y2)
    (c4 : m (P + 4) = Z1) (c5 : m (P + 5) = Z2)
    (hLY : VecListAt w m LY (T'.Y.map (projF G fr.B₁)).dedup.get F)
    (hLZ : VecListAt w m LZ (T'.Z.map (projF G fr.B₁)).dedup.get F)
    (hY1 : VecListAt w m Y1 (T'.Y.map (projF G fr.B₁)).get F)
    (hY2 : VecListAt w m Y2 (T'.Y.map (projF G fr.B₂)).get F)
    (hZ1 : VecListAt w m Z1 (T'.Z.map (projF G fr.B₁)).get F)
    (hZ2 : VecListAt w m Z2 (T'.Z.map (projF G fr.B₂)).get F) (hP' : P' = P) (hF' : F' = F) :
    AsmCoW.PairDataAt G w m P' fr T' F' := by
  subst hP' hF'
  exact ⟨hPF, by rw [c0]; exact hLY, by rw [c1]; exact hLZ, by rw [c2]; exact hY1,
    by rw [c3]; exact hY2, by rw [c4]; exact hZ1, by rw [c5]; exact hZ2⟩

namespace NodeW

/-- Input: `G` (preserved). -/
abbrev pg : Fin 230 := 200
/-- Input: the frame (preserved). -/
abbrev pfr : Fin 230 := 201
/-- Input: the index of the transversal element (preserved). -/
abbrev pk : Fin 230 := 202
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 230 := 203
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 230 := 204
/-- The first free address. -/
abbrev frontier : Fin 230 := 205
/-- Output: the relabeled node. -/
abbrev res : Fin 230 := 206
/-- Output: its pair data. -/
abbrev res2 : Fin 230 := 207
/-- Scratch. -/
abbrev t : Fin 230 := 208
/-- Constant one. -/
abbrev one : Fin 230 := 209
/-- The relabeled node. -/
abbrev rt : Fin 230 := 210
/-- The basis `B₁`. -/
abbrev pB1 : Fin 230 := 211
/-- The basis `B₂`. -/
abbrev pB2 : Fin 230 := 212
/-- The source labels. -/
abbrev pY : Fin 230 := 213
/-- The relabeled target labels. -/
abbrev pZ : Fin 230 := 214
/-- `Y.map π₁`. -/
abbrev y1 : Fin 230 := 215
/-- `Y.map π₂`. -/
abbrev y2 : Fin 230 := 216
/-- The new source labels. -/
abbrev ly : Fin 230 := 217
/-- `Z.map π₁`. -/
abbrev z1 : Fin 230 := 218
/-- `Z.map π₂`. -/
abbrev z2 : Fin 230 := 219
/-- The new target labels. -/
abbrev lz : Fin 230 := 220
/-- The pair data. -/
abbrev pd : Fin 230 := 221

/-- Bank register `RelabelW.pfr`. -/
abbrev rPfr : Fin 230 := 160
/-- Bank register `RelabelW.pk`. -/
abbrev rPk : Fin 230 := 161
/-- Bank register `RelabelW.beta`. -/
abbrev rBeta : Fin 230 := 162
/-- Bank register `RelabelW.half`. -/
abbrev rHalf : Fin 230 := 163
/-- Bank register `RelabelW.frontier`. -/
abbrev rFrontier : Fin 230 := 164
/-- Bank register `RelabelW.res`. -/
abbrev rRes : Fin 230 := 165
/-- Bank register `SideDataW.pg`. -/
abbrev sPg : Fin 230 := 170
/-- Bank register `SideDataW.pl`. -/
abbrev sPl : Fin 230 := 171
/-- Bank register `SideDataW.pb1`. -/
abbrev sPb1 : Fin 230 := 172
/-- Bank register `SideDataW.pb2`. -/
abbrev sPb2 : Fin 230 := 173
/-- Bank register `SideDataW.beta`. -/
abbrev sBeta : Fin 230 := 174
/-- Bank register `SideDataW.half`. -/
abbrev sHalf : Fin 230 := 175
/-- Bank register `SideDataW.frontier`. -/
abbrev sFrontier : Fin 230 := 176
/-- Bank register `SideDataW.r1`. -/
abbrev sR1 : Fin 230 := 177
/-- Bank register `SideDataW.r2`. -/
abbrev sR2 : Fin 230 := 178
/-- Bank register `SideDataW.r3`. -/
abbrev sR3 : Fin 230 := 179

/-- The bank of `RelabelW`. -/
abbrev bR : Fin 200 → Fin 230 := natBank (by norm_num)
/-- The bank of `SideDataW`. -/
abbrev bS : Fin 200 → Fin 230 := natBank (by norm_num)

/-- **The relabeled node and its pair data.** -/
def program : Code .standard 230 := ram[
  rPfr ← pfr; rPk ← pk; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RelabelW.program.rename bR⟫;
  rt ← rRes; frontier ← rFrontier;
  one ← #1; t ← #3; t ← pfr + t; pB1 ← *t; t ← #4; t ← pfr + t; pB2 ← *t;
  t ← #3; t ← rt + t; pY ← *t; t ← #4; t ← rt + t; pZ ← *t;
  sPg ← pg; sPl ← pY; sPb1 ← pB1; sPb2 ← pB2; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪SideDataW.program.rename bS⟫;
  y1 ← sR1; y2 ← sR2; ly ← sR3; frontier ← sFrontier;
  sPg ← pg; sPl ← pZ; sPb1 ← pB1; sPb2 ← pB2; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪SideDataW.program.rename bS⟫;
  z1 ← sR1; z2 ← sR2; lz ← sR3; frontier ← sFrontier;
  pd ← frontier; *pd ← ly; t ← pd + one; *t ← lz; t ← #2; t ← pd + t; *t ← y1;
  t ← #3; t ← pd + t; *t ← y2; t ← #4; t ← pd + t; *t ← z1; t ← #5; t ← pd + t; *t ← z2;
  t ← #6; frontier ← pd + t;
  res ← rt; res2 ← pd ]

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n')
    (t₀ : GL (Fin fr.node.w) ℤ) : ℕ :=
  RelabelW.time fr t₀ + SideDataW.time w G fr.node.Y fr.B₁ fr.B₂ +
    SideDataW.time w G (fr.node.Z.map (actF fr.node.basis t₀⁻¹)) fr.B₁ fr.B₂ + 80

set_option maxHeartbeats 8000000 in
/-- **The relabeled node and its pair data on the word RAM.** For `w ≥ 2`, `G` at `pg` (`MatAt`)
and a frame `fr` at `pfr` (`FrameAt`) below the frontier `f`, and `k` in `pk` with
`fr.R.drop k = t :: ts`, with `f + time w G fr t` fitting a word, the program leaves at `res` the
relabeled node `fr.node.relabel t` (`AsmTabAt`) and at `res2` its pair data (`PairDataAt`),
within `time w G fr t` instructions; in the shape `CitedRun` (inputs, `beta`, `half`
preserved). -/
theorem exec {HO : HermiteOracle} {w : ℕ} (hw : 2 ≤ w) (x : Data 230)
    {G : Matrix (Fin n) (Fin n) ℚ} {fr : AsmCoFrame n n'} {k : ℕ} {t₀ : GL (Fin fr.node.w) ℤ}
    {ts : List (GL (Fin fr.node.w) ℤ)} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hfr : AsmCoW.FrameAt HO w x.mem (x.regs pfr) fr f)
    (hk : x.regs pk = k) (hR : fr.R.drop k = t₀ :: ts) (hfit : Fits w (f + time w G fr t₀)) :
    CitedRun w program x frontier [pg, pfr, pk, beta, half] f (time w G fr t₀) fun y =>
      Step4CoW.AsmTabAt w y.mem (y.regs res) (fr.node.relabel t₀) (y.regs frontier) ∧
        AsmCoW.PairDataAt G w y.mem (y.regs res2) fr (fr.node.relabel t₀) (y.regs frontier) := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  rw [hPG] at hG
  have hfr' := hfr
  rw [hPF] at hfr'
  obtain ⟨hp7, -, -, -, hB1, hB2, -, -, -⟩ := hfr'
  obtain ⟨PB1, hPB1⟩ : ∃ p, x.mem (PF + 3) = p := ⟨_, rfl⟩
  obtain ⟨PB2, hPB2⟩ : ∃ p, x.mem (PF + 4) = p := ⟨_, rfl⟩
  rw [hPB1] at hB1
  rw [hPB2] at hB2
  have htm : time w G fr t₀ = RelabelW.time fr t₀ + SideDataW.time w G fr.node.Y fr.B₁ fr.B₂ +
      SideDataW.time w G (fr.node.Z.map (actF fr.node.basis t₀⁻¹)) fr.B₁ fr.B₂ + 80 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h10 : Fits w 10 := hfit.of_le (by omega)
  -- the relabeled node
  unfold CitedRun program
  wram_exec [hPF, hk, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bR RelabelW.pfr) = PF := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bR RelabelW.pk) = k := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bR RelabelW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bR RelabelW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bR RelabelW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 230, 200 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ rPfr := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rPk := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hfrR : AsmCoW.FrameAt HO w (x₁.comap bR).mem ((x₁.comap bR).regs RelabelW.pfr) fr f := by
    show AsmCoW.FrameAt HO w x₁.mem (x₁.regs (bR RelabelW.pfr)) fr f
    rw [a₁, em₁, ← hPF]; exact hfr
  wram_call ((RelabelW.exec hw (x₁.comap bR) (HO := HO) (fr := fr) (k := k) (t₀ := t₀) (ts := ts)
    (f := f) a₃ a₄ a₅ hfrR a₂ hR (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hT₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs rFrontier = F := ⟨_, rfl⟩
  obtain ⟨RT, hRT⟩ : ∃ p, y₁.regs rRes = p := ⟨_, rfl⟩
  have hT₁' : Step4CoW.AsmTabAt w y₁.mem RT (fr.node.relabel t₀) F₁ := by
    rw [← hRT, ← hF₁]; exact hT₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + RelabelW.time fr t₀ := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 230, 200 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pg : y₁.regs pg = PG := by rw [k₁ pg (by decide), g₁ pg (by decide), hPG]
  have y₁pfr : y₁.regs pfr = PF := by rw [k₁ pfr (by decide), g₁ pfr (by decide), hPF]
  have y₁pk : y₁.regs pk = k := by rw [k₁ pk (by decide), g₁ pk (by decide), hk]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), g₁ beta (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), g₁ half (by decide), hhalf]
  have y₁B1 : y₁.mem (PF + 3) = PB1 := by rw [hm₁ _ (by omega), hPB1]
  have y₁B2 : y₁.mem (PF + 4) = PB2 := by rw [hm₁ _ (by omega), hPB2]
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.mem (RT + 3) = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, y₁.mem (RT + 4) = p := ⟨_, rfl⟩
  have hRT9 : RT + 9 < F₁ := hT₁'.1
  have hY₁ : VecListAt w y₁.mem PY fr.node.Y.get F₁ := by rw [← hPY]; exact hT₁'.2.2.2.2.1
  have hZ₁ : VecListAt w y₁.mem PZ (fr.node.Z.map (actF fr.node.basis t₀⁻¹)).get F₁ := by
    rw [← hPZ]; exact hT₁'.2.2.2.2.2.1
  have fp3 : Fits w (PF + 3) := hfit.of_le (by omega)
  have fp4 : Fits w (PF + 4) := hfit.of_le (by omega)
  have fr3 : Fits w (RT + 3) := hfit.of_le (by omega)
  have fr4 : Fits w (RT + 4) := hfit.of_le (by omega)
  have h3 : Fits w 3 := h10.of_le (by omega)
  have h4 : Fits w 4 := h10.of_le (by omega)
  -- the source side
  wram_exec [hRT, hF₁, y₁pfr, y₁B1, y₁B2, hPY, hPZ, y₁pg, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bS SideDataW.pg) = PG := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bS SideDataW.pl) = PY := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bS SideDataW.pb1) = PB1 := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bS SideDataW.pb2) = PB2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bS SideDataW.beta) = radix w := by subst hx₂; wram_simp
  have b₆ : x₂.regs (bS SideDataW.half) = w / 2 := by subst hx₂; wram_simp
  have b₇ : x₂.regs (bS SideDataW.frontier) = F₁ := by subst hx₂; wram_simp
  have x₂pZ : x₂.regs pZ = PZ := by subst hx₂; wram_simp
  have x₂pg : x₂.regs pg = PG := by subst hx₂; wram_simp [y₁pg]
  have x₂pB1 : x₂.regs pB1 = PB1 := by subst hx₂; wram_simp
  have x₂pB2 : x₂.regs pB2 = PB2 := by subst hx₂; wram_simp
  have x₂rt : x₂.regs rt = RT := by subst hx₂; wram_simp
  have x₂one : x₂.regs one = 1 := by subst hx₂; wram_simp
  have x₂beta : x₂.regs beta = radix w := by subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs half = w / 2 := by subst hx₂; wram_simp [y₁half]
  have x₂pfr : x₂.regs pfr = PF := by subst hx₂; wram_simp [y₁pfr]
  have x₂pk : x₂.regs pk = k := by subst hx₂; wram_simp [y₁pk]
  have hG₂ : MatAt w x₂.mem PG G F₁ := by
    rw [em₂]; exact RatVec.matAt_mono (hG.mono_mem hm₁) hlo₁'
  have hB1₂ : VecListAt w x₂.mem PB1 fr.B₁.get F₁ := by
    rw [em₂]; exact Proj.vecListAt_mono (hB1.mono_mem hm₁) hlo₁'
  have hB2₂ : VecListAt w x₂.mem PB2 fr.B₂.get F₁ := by
    rw [em₂]; exact Proj.vecListAt_mono (hB2.mono_mem hm₁) hlo₁'
  have hS₁ : MatAt w (x₂.comap bS).mem ((x₂.comap bS).regs SideDataW.pg) G F₁ := by
    show MatAt w x₂.mem (x₂.regs (bS SideDataW.pg)) G F₁; rw [b₁]; exact hG₂
  have hS₂ : VecListAt w (x₂.comap bS).mem ((x₂.comap bS).regs SideDataW.pl) fr.node.Y.get F₁ := by
    show VecListAt w x₂.mem (x₂.regs (bS SideDataW.pl)) _ F₁; rw [b₂, em₂]; exact hY₁
  have hS₃ : VecListAt w (x₂.comap bS).mem ((x₂.comap bS).regs SideDataW.pb1) fr.B₁.get F₁ := by
    show VecListAt w x₂.mem (x₂.regs (bS SideDataW.pb1)) _ F₁; rw [b₃]; exact hB1₂
  have hS₄ : VecListAt w (x₂.comap bS).mem ((x₂.comap bS).regs SideDataW.pb2) fr.B₂.get F₁ := by
    show VecListAt w x₂.mem (x₂.regs (bS SideDataW.pb2)) _ F₁; rw [b₄]; exact hB2₂
  wram_call ((SideDataW.exec hw (x₂.comap bS) (G := G) (L := fr.node.Y) (B₁ := fr.B₁)
    (B₂ := fr.B₂) (f := F₁) b₅ b₆ b₇ hS₁ hS₂ hS₃ hS₄ (hfit.of_le (by omega))).rename
    (natBank_injective _)) with y₂ ⟨⟨hY1₂, hY2₂, hLY₂⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs sFrontier = F := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ p, y₂.regs sR1 = p := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ p, y₂.regs sR2 = p := ⟨_, rfl⟩
  obtain ⟨LY, hLY⟩ : ∃ p, y₂.regs sR3 = p := ⟨_, rfl⟩
  have hY1₂' : VecListAt w y₂.mem Y1 (fr.node.Y.map (projF G fr.B₁)).get F₂ := by
    rw [← hY1, ← hF₂]; exact hY1₂
  have hY2₂' : VecListAt w y₂.mem Y2 (fr.node.Y.map (projF G fr.B₂)).get F₂ := by
    rw [← hY2, ← hF₂]; exact hY2₂
  have hLY₂' : VecListAt w y₂.mem LY (fr.node.Y.map (projF G fr.B₁)).dedup.get F₂ := by
    rw [← hLY, ← hF₂]; exact hLY₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + SideDataW.time w G fr.node.Y fr.B₁ fr.B₂ := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 230, 200 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂pZ : y₂.regs pZ = PZ := by rw [k₂ pZ (by decide), x₂pZ]
  have y₂pg : y₂.regs pg = PG := by rw [k₂ pg (by decide), x₂pg]
  have y₂pB1 : y₂.regs pB1 = PB1 := by rw [k₂ pB1 (by decide), x₂pB1]
  have y₂pB2 : y₂.regs pB2 = PB2 := by rw [k₂ pB2 (by decide), x₂pB2]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide), x₂beta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by decide), x₂half]
  have y₂pfr : y₂.regs pfr = PF := by rw [k₂ pfr (by decide), x₂pfr]
  have y₂pk : y₂.regs pk = k := by rw [k₂ pk (by decide), x₂pk]
  -- the target side
  wram_exec [hY1, hY2, hLY, hF₂, y₂pg, y₂pZ, y₂pB1, y₂pB2, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (bS SideDataW.pg) = PG := by subst hx₃; wram_simp
  have c₂ : x₃.regs (bS SideDataW.pl) = PZ := by subst hx₃; wram_simp
  have c₃ : x₃.regs (bS SideDataW.pb1) = PB1 := by subst hx₃; wram_simp
  have c₄ : x₃.regs (bS SideDataW.pb2) = PB2 := by subst hx₃; wram_simp
  have c₅ : x₃.regs (bS SideDataW.beta) = radix w := by subst hx₃; wram_simp
  have c₆ : x₃.regs (bS SideDataW.half) = w / 2 := by subst hx₃; wram_simp
  have c₇ : x₃.regs (bS SideDataW.frontier) = F₂ := by subst hx₃; wram_simp
  have x₃y1 : x₃.regs y1 = Y1 := by subst hx₃; wram_simp
  have x₃y2 : x₃.regs y2 = Y2 := by subst hx₃; wram_simp
  have x₃ly : x₃.regs ly = LY := by subst hx₃; wram_simp
  have x₃rt : x₃.regs rt = RT := by subst hx₃; wram_simp [k₂ rt (by decide), x₂rt]
  have x₃one : x₃.regs one = 1 := by subst hx₃; wram_simp [k₂ one (by decide), x₂one]
  have x₃pg : x₃.regs pg = PG := by subst hx₃; wram_simp [y₂pg]
  have x₃pfr : x₃.regs pfr = PF := by subst hx₃; wram_simp [y₂pfr]
  have x₃pk : x₃.regs pk = k := by subst hx₃; wram_simp [y₂pk]
  have x₃beta : x₃.regs beta = radix w := by subst hx₃; wram_simp [y₂beta]
  have x₃half : x₃.regs half = w / 2 := by subst hx₃; wram_simp [y₂half]
  have hT₃ : MatAt w (x₃.comap bS).mem ((x₃.comap bS).regs SideDataW.pg) G F₂ := by
    show MatAt w x₃.mem (x₃.regs (bS SideDataW.pg)) G F₂
    rw [c₁, em₃]; exact RatVec.matAt_mono (hG₂.mono_mem fun a ha => by rw [hm₂ a ha, em₂])
      hlo₂'
  have hT₄ : VecListAt w (x₃.comap bS).mem ((x₃.comap bS).regs SideDataW.pl)
      (fr.node.Z.map (actF fr.node.basis t₀⁻¹)).get F₂ := by
    show VecListAt w x₃.mem (x₃.regs (bS SideDataW.pl)) _ F₂
    rw [c₂, em₃]; exact Proj.vecListAt_mono (hZ₁.mono_mem hm₂) hlo₂'
  have hT₅ : VecListAt w (x₃.comap bS).mem ((x₃.comap bS).regs SideDataW.pb1) fr.B₁.get F₂ := by
    show VecListAt w x₃.mem (x₃.regs (bS SideDataW.pb1)) _ F₂
    rw [c₃, em₃]; exact Proj.vecListAt_mono (hB1₂.mono_mem fun a ha => by rw [hm₂ a ha, em₂])
      hlo₂'
  have hT₆ : VecListAt w (x₃.comap bS).mem ((x₃.comap bS).regs SideDataW.pb2) fr.B₂.get F₂ := by
    show VecListAt w x₃.mem (x₃.regs (bS SideDataW.pb2)) _ F₂
    rw [c₄, em₃]; exact Proj.vecListAt_mono (hB2₂.mono_mem fun a ha => by rw [hm₂ a ha, em₂])
      hlo₂'
  wram_call ((SideDataW.exec hw (x₃.comap bS) (G := G)
    (L := fr.node.Z.map (actF fr.node.basis t₀⁻¹)) (B₁ := fr.B₁) (B₂ := fr.B₂) (f := F₂) c₅ c₆ c₇
    hT₃ hT₄ hT₅ hT₆ (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₃ ⟨⟨hZ1₃, hZ2₃, hLZ₃⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs sFrontier = F := ⟨_, rfl⟩
  obtain ⟨Z1, hZ1⟩ : ∃ p, y₃.regs sR1 = p := ⟨_, rfl⟩
  obtain ⟨Z2, hZ2⟩ : ∃ p, y₃.regs sR2 = p := ⟨_, rfl⟩
  obtain ⟨LZ, hLZ⟩ : ∃ p, y₃.regs sR3 = p := ⟨_, rfl⟩
  have hZ1₃' : VecListAt w y₃.mem Z1
      ((fr.node.Z.map (actF fr.node.basis t₀⁻¹)).map (projF G fr.B₁)).get F₃ := by
    rw [← hZ1, ← hF₃]; exact hZ1₃
  have hZ2₃' : VecListAt w y₃.mem Z2
      ((fr.node.Z.map (actF fr.node.basis t₀⁻¹)).map (projF G fr.B₂)).get F₃ := by
    rw [← hZ2, ← hF₃]; exact hZ2₃
  have hLZ₃' : VecListAt w y₃.mem LZ
      ((fr.node.Z.map (actF fr.node.basis t₀⁻¹)).map (projF G fr.B₁)).dedup.get F₃ := by
    rw [← hLZ, ← hF₃]; exact hLZ₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + SideDataW.time w G (fr.node.Z.map (actF fr.node.basis t₀⁻¹)) fr.B₁
      fr.B₂ := by rw [← hF₃]; exact hhi₃
  have k₃ : ∀ q : Fin 230, 200 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ hq)
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have hm₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a ha]
  have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃₁ a (by omega), hm₁ a ha]
  have y₃y1 : y₃.regs y1 = Y1 := by rw [k₃ y1 (by decide), x₃y1]
  have y₃y2 : y₃.regs y2 = Y2 := by rw [k₃ y2 (by decide), x₃y2]
  have y₃ly : y₃.regs ly = LY := by rw [k₃ ly (by decide), x₃ly]
  have y₃rt : y₃.regs rt = RT := by rw [k₃ rt (by decide), x₃rt]
  have y₃one : y₃.regs one = 1 := by rw [k₃ one (by decide), x₃one]
  have y₃pg : y₃.regs pg = PG := by rw [k₃ pg (by decide), x₃pg]
  have y₃pfr : y₃.regs pfr = PF := by rw [k₃ pfr (by decide), x₃pfr]
  have y₃pk : y₃.regs pk = k := by rw [k₃ pk (by decide), x₃pk]
  have y₃beta : y₃.regs beta = radix w := by rw [k₃ beta (by decide), x₃beta]
  have y₃half : y₃.regs half = w / 2 := by rw [k₃ half (by decide), x₃half]
  have fq : ∀ c, c ≤ 6 → Fits w (F₃ + c) := fun c hc => hfit.of_le (by omega)
  have g1 := fq 1 (by omega)
  have g2 := fq 2 (by omega)
  have g3 := fq 3 (by omega)
  have g4 := fq 4 (by omega)
  have g5 := fq 5 (by omega)
  have g6 := fq 6 (by omega)
  have h2 : Fits w 2 := h10.of_le (by omega)
  have h5 : Fits w 5 := h10.of_le (by omega)
  have h6 : Fits w 6 := h10.of_le (by omega)
  wram_exec [hZ1, hZ2, hLZ, hF₃, y₃y1, y₃y2, y₃ly, y₃rt, y₃one]
  refine ⟨⟨?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
  · refine asmTabAt_congr hT₁' (fun a ha => ?_) ?_ ?_
    · wram_simp; exact hm₃₁ a ha
    · wram_simp
    · wram_simp; omega
  · refine pairData_at (P := F₃) (F := F₃ + 6) (LY := LY) (LZ := LZ) (Y1 := Y1) (Y2 := Y2)
      (Z1 := Z1) (Z2 := Z2) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (try (wram_simp; done))
    · exact Proj.vecListAt_mono (hLY₂'.mono_mem fun a ha => by
        wram_simp; exact hm₃ a ha) (by omega)
    · exact Proj.vecListAt_mono (hLZ₃'.mono_mem fun a ha => by wram_simp) (by omega)
    · exact Proj.vecListAt_mono (hY1₂'.mono_mem fun a ha => by
        wram_simp; exact hm₃ a ha) (by omega)
    · exact Proj.vecListAt_mono (hY2₂'.mono_mem fun a ha => by
        wram_simp; exact hm₃ a ha) (by omega)
    · exact Proj.vecListAt_mono (hZ1₃'.mono_mem fun a ha => by wram_simp) (by omega)
    · exact Proj.vecListAt_mono (hZ2₃'.mono_mem fun a ha => by wram_simp) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · wram_simp; rw [y₃pg, hPG]
    · wram_simp; rw [y₃pfr, hPF]
    · wram_simp; rw [y₃pk, hk]
    · wram_simp; rw [y₃beta, hbeta]
    · wram_simp; rw [y₃half, hhalf]

end NodeW

/-- **The phase `NodeCode`** (the relabeled node and its pair data), for every Hermite oracle. -/
def nodeCodeOf (HO : HermiteOracle) : AsmCoW.NodeCode HO where
  r := 230
  code := NodeW.program
  pg := NodeW.pg
  pfr := NodeW.pfr
  pk := NodeW.pk
  beta := NodeW.beta
  half := NodeW.half
  frontier := NodeW.frontier
  res := NodeW.res
  res' := NodeW.res2
  roles_nodup := by decide
  time := fun w {_ _} G fr t => NodeW.time w G fr t
  exec := fun {_} x {_ _ _ _ _ _ _ _} hw hbeta hhalf hf _ hG hfr hk hR hfit =>
    citedRun_keep_mono (NodeW.exec hw x hbeta hhalf hf hG hfr hk hR hfit) fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      rcases hi with rfl | rfl <;> simp

/-- **One fixed program**: the program of `nodeCodeOf HO` is `NodeW.program` (proof `rfl`). -/
theorem nodeCodeOf_code (HO : HermiteOracle) : (nodeCodeOf HO).code = NodeW.program :=
  rfl

end AsmPhaseW

end SingleExponentialLIP.WordRAM
