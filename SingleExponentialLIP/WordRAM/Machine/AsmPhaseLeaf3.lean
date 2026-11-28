import SingleExponentialLIP.WordRAM.Machine.AsmPhaseLeaf2
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseMerge2

/-!
# Lemma 18 on the word RAM: the leaf, given its candidates

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.

**`LeafW Dc CH MC`** (`LeafW.exec`): the leaf `asmTabLeaf PF MO HO G G' T = asmMerge MO HO T.pts
((1 :: T.gens).map (asmTabLeafCand PF MO HO G G' T))` with `HO = LatticeCoW.hermiteOf O`, from
any element routine `Dc` of the candidates (contract `ElemCode Dc (leafEnvRep G G' T) (glRep T.w)
(optCosetRep n n') …`): `LeafPrepW` (`1 :: T.gens` and the environment), `MapW` with the candidates,
`SpanBasisW` (the integral basis of the points) and `MergeCoreW` (the rebase and Lemma 17). The
banks of the cited codes have the sizes of the codes, so the own registers lie above
`zone Dc CH MC`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

namespace LeafW

variable {O : SquareHNFOracle} {MO : MembershipOracle}

/-- The bank of the called programs. -/
def zone (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) : ℕ :=
  Dc.r + CH.r + MC.r + 600

/-- Input: `G` (preserved). -/
abbrev pg {z : ℕ} : Fin (z + 30) := ⟨z, by omega⟩
/-- Input: `G'` (preserved). -/
abbrev pg2 {z : ℕ} : Fin (z + 30) := ⟨z + 1, by omega⟩
/-- Input: the instance (preserved). -/
abbrev pt {z : ℕ} : Fin (z + 30) := ⟨z + 2, by omega⟩
/-- Input: the points of the instance (preserved). -/
abbrev pp {z : ℕ} : Fin (z + 30) := ⟨z + 3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 30) := ⟨z + 4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 30) := ⟨z + 5, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 30) := ⟨z + 6, by omega⟩
/-- Output: the leaf. -/
abbrev res {z : ℕ} : Fin (z + 30) := ⟨z + 7, by omega⟩
/-- The list `1 :: T.gens`. -/
abbrev gl {z : ℕ} : Fin (z + 30) := ⟨z + 8, by omega⟩
/-- The environment record. -/
abbrev env {z : ℕ} : Fin (z + 30) := ⟨z + 9, by omega⟩
/-- The candidates. -/
abbrev cds {z : ℕ} : Fin (z + 30) := ⟨z + 10, by omega⟩
/-- The integral basis of the points. -/
abbrev sb {z : ℕ} : Fin (z + 30) := ⟨z + 11, by omega⟩

/-- The bank of `LeafPrepW`. -/
def bP (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    Fin 40 → Fin (zone Dc CH MC + 30) := Fin.castLE (by unfold zone; omega)
/-- The bank of `MapW` with the candidates. -/
def bM (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    Fin (Dc.r + 34) → Fin (zone Dc CH MC + 30) := Fin.castLE (by unfold zone; omega)
/-- The bank of `SpanBasisW`. -/
def bS (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    Fin (CH.r + 170) → Fin (zone Dc CH MC + 30) := Fin.castLE (by unfold zone; omega)
/-- The bank of `MergeCoreW`. -/
def bG (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    Fin (MC.r + 300) → Fin (zone Dc CH MC + 30) := Fin.castLE (by unfold zone; omega)

/-- **The leaf**: `1 :: T.gens` and the environment (`LeafPrepW`), the candidates (`MapW`), the
integral basis of the points (`SpanBasisW`), and the rebase and merge (`MergeCoreW`). -/
def program (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    Code .standard (zone Dc CH MC + 30) :=
  .seq (.op (.copy (bP Dc CH MC LeafPrepW.pg) pg)) <|
  .seq (.op (.copy (bP Dc CH MC LeafPrepW.pg2) pg2)) <|
  .seq (.op (.copy (bP Dc CH MC LeafPrepW.pt) pt)) <|
  .seq (.op (.copy (bP Dc CH MC LeafPrepW.frontier) frontier)) <|
  .seq (LeafPrepW.program.rename (bP Dc CH MC)) <|
  .seq (.op (.copy gl (bP Dc CH MC LeafPrepW.gl))) <|
  .seq (.op (.copy env (bP Dc CH MC LeafPrepW.env))) <|
  .seq (.op (.copy frontier (bP Dc CH MC LeafPrepW.frontier))) <|
  .seq (.op (.copy (bM Dc CH MC MapW.pa) gl)) <|
  .seq (.op (.copy (bM Dc CH MC MapW.pe) env)) <|
  .seq (.op (.copy (bM Dc CH MC MapW.beta) beta)) <|
  .seq (.op (.copy (bM Dc CH MC MapW.half) half)) <|
  .seq (.op (.copy (bM Dc CH MC MapW.frontier) frontier)) <|
  .seq (.op (.copy (bM Dc CH MC MapW.dimv) pg)) <|
  .seq ((MapW.program Dc 1 1).rename (bM Dc CH MC)) <|
  .seq (.op (.copy cds (bM Dc CH MC MapW.res))) <|
  .seq (.op (.copy frontier (bM Dc CH MC MapW.frontier))) <|
  .seq (.op (.copy (bS Dc CH MC (SpanBasisW.pv CH)) pp)) <|
  .seq (.op (.copy (bS Dc CH MC (SpanBasisW.beta CH)) beta)) <|
  .seq (.op (.copy (bS Dc CH MC (SpanBasisW.half CH)) half)) <|
  .seq (.op (.copy (bS Dc CH MC (SpanBasisW.frontier CH)) frontier)) <|
  .seq ((SpanBasisW.program CH).rename (bS Dc CH MC)) <|
  .seq (.op (.copy sb (bS Dc CH MC (SpanBasisW.res CH)))) <|
  .seq (.op (.copy frontier (bS Dc CH MC (SpanBasisW.frontier CH)))) <|
  .seq (.op (.copy (bG Dc CH MC MergeCoreW.ps) sb)) <|
  .seq (.op (.copy (bG Dc CH MC MergeCoreW.pa) cds)) <|
  .seq (.op (.copy (bG Dc CH MC MergeCoreW.beta) beta)) <|
  .seq (.op (.copy (bG Dc CH MC MergeCoreW.half) half)) <|
  .seq (.op (.copy (bG Dc CH MC MergeCoreW.frontier) frontier)) <|
  .seq ((MergeCoreW.program MC).rename (bG Dc CH MC)) <|
  .seq (.op (.copy res (bG Dc CH MC MergeCoreW.res))) <|
  .op (.copy frontier (bG Dc CH MC MergeCoreW.frontier))

variable {n n' : ℕ}

/-- The banks are injective. -/
theorem bP_injective (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    (bP Dc CH MC).Injective := Fin.castLE_injective _
/-- The banks are injective. -/
theorem bM_injective (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    (bM Dc CH MC).Injective := Fin.castLE_injective _
/-- The banks are injective. -/
theorem bS_injective (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    (bS Dc CH MC).Injective := Fin.castLE_injective _
/-- The banks are injective. -/
theorem bG_injective (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO) :
    (bG Dc CH MC).Injective := Fin.castLE_injective _

/-- A bank register lies below `zone`. -/
theorem castLE_ne {k z : ℕ} (h : k ≤ z) {h' : k ≤ z + 30} (i : Fin k) {q : Fin (z + 30)}
    (hq : z ≤ (q : ℕ)) : Fin.castLE h' i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The time of a map, from the times of the elements. -/
def mapTime {α : Type*} (ct : α → ℕ) (l : List α) : ℕ := l.length * ((l.map ct).sum + 50) + 40

/-- **The instruction bound** of the leaf, for the candidate times `ct` (also a bound on the
cells). -/
def time (CH : SquareHNFCode O) (MC : MembershipCode MO) (PF : PointFilter) (w : ℕ)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (T : AsmTab n n')
    (ct : GL (Fin T.w) ℤ → ℕ) : ℕ :=
  LeafPrepW.time T + mapTime ct (1 :: T.gens) + SpanBasisW.time CH T.pts +
    SpanBasisW.alloc CH T.pts +
    MergeCoreW.time MC w (spanBasis (LatticeCoW.hermiteOf O) T.pts)
      ((1 :: T.gens).map (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T)) + 40

set_option maxHeartbeats 16000000 in
/-- **The leaf on the word RAM**, given the candidates. For `w ≥ 2`, an element routine `C` of the
candidates (data `Dc`, element times `ct`), `G` at `pg`, `G'` at `pg2` (`MatAt`), an instance `T`
at `pt` (`AsmTabAt`) and its points at `pp` (`VecListAt`), below the frontier `f`, with
`f + time CH MC PF w G G' T ct` fitting a word, the program leaves at `res` the leaf
`asmTabLeaf PF MO (hermiteOf O) G G' T` (`OptCosetAt`); in the shape `CitedRun` (the inputs,
`beta`, `half` preserved). -/
theorem exec {PF : PointFilter} (Dc : ElemData) (CH : SquareHNFCode O) (MC : MembershipCode MO)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (zone Dc CH MC + 30)) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'} {f : ℕ} {ct : GL (Fin T.w) ℤ → ℕ}
    (C : ElemCode Dc (leafEnvRep G G' T) (glRep T.w) (optCosetRep n n')
      fun _ g => some (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T g))
    (hct : ∀ g, C.time w () g = ct g)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hG' : MatAt w x.mem (x.regs pg2) G' f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pt) T f)
    (hP : VecListAt w x.mem (x.regs pp) T.pts.get f)
    (hfit : Fits w (f + time CH MC PF w G G' T ct)) :
    CitedRun w (program Dc CH MC) x frontier [pg, pg2, pt, pp, beta, half] f
      (time CH MC PF w G G' T ct) fun y =>
      OptCosetAt w y.mem (y.regs res) (asmTabLeaf PF MO (LatticeCoW.hermiteOf O) G G' T)
        (y.regs frontier) := by
  have hPi := bP_injective Dc CH MC
  have hMi := bM_injective Dc CH MC
  have hSi := bS_injective Dc CH MC
  have hGi := bG_injective Dc CH MC
  have zP : 40 ≤ zone Dc CH MC := by unfold zone; omega
  have zM : Dc.r + 34 ≤ zone Dc CH MC := by unfold zone; omega
  have zS : CH.r + 170 ≤ zone Dc CH MC := by unfold zone; omega
  have zG : MC.r + 300 ≤ zone Dc CH MC := by unfold zone; omega
  have oP : ∀ (i : Fin 40) {q : Fin (zone Dc CH MC + 30)}, zone Dc CH MC ≤ (q : ℕ) →
      bP Dc CH MC i ≠ q := fun i _ hq => castLE_ne zP i hq
  have oM : ∀ (i : Fin (Dc.r + 34)) {q : Fin (zone Dc CH MC + 30)}, zone Dc CH MC ≤ (q : ℕ) →
      bM Dc CH MC i ≠ q := fun i _ hq => castLE_ne zM i hq
  have oS : ∀ (i : Fin (CH.r + 170)) {q : Fin (zone Dc CH MC + 30)}, zone Dc CH MC ≤ (q : ℕ) →
      bS Dc CH MC i ≠ q := fun i _ hq => castLE_ne zS i hq
  have oG : ∀ (i : Fin (MC.r + 300)) {q : Fin (zone Dc CH MC + 30)}, zone Dc CH MC ≤ (q : ℕ) →
      bG Dc CH MC i ≠ q := fun i _ hq => castLE_ne zG i hq
  have p₁ : ∀ i, bP Dc CH MC i ≠ pg := fun i => oP i (by simp)
  have p₂ : ∀ i, bP Dc CH MC i ≠ pg2 := fun i => oP i (by simp)
  have p₃ : ∀ i, bP Dc CH MC i ≠ pt := fun i => oP i (by simp)
  have p₄ : ∀ i, bP Dc CH MC i ≠ frontier := fun i => oP i (by simp)
  have p₅ : ∀ i, bP Dc CH MC i ≠ gl := fun i => oP i (by simp)
  have p₆ : ∀ i, bP Dc CH MC i ≠ env := fun i => oP i (by simp)
  have m₁ : ∀ i, bM Dc CH MC i ≠ gl := fun i => oM i (by simp)
  have m₂ : ∀ i, bM Dc CH MC i ≠ env := fun i => oM i (by simp)
  have m₃ : ∀ i, bM Dc CH MC i ≠ beta := fun i => oM i (by simp)
  have m₄ : ∀ i, bM Dc CH MC i ≠ half := fun i => oM i (by simp)
  have m₅ : ∀ i, bM Dc CH MC i ≠ frontier := fun i => oM i (by simp)
  have m₆ : ∀ i, bM Dc CH MC i ≠ pg := fun i => oM i (by simp)
  have m₇ : ∀ i, bM Dc CH MC i ≠ cds := fun i => oM i (by simp)
  have s₁ : ∀ i, bS Dc CH MC i ≠ pp := fun i => oS i (by simp)
  have s₂ : ∀ i, bS Dc CH MC i ≠ beta := fun i => oS i (by simp)
  have s₃ : ∀ i, bS Dc CH MC i ≠ half := fun i => oS i (by simp)
  have s₄ : ∀ i, bS Dc CH MC i ≠ frontier := fun i => oS i (by simp)
  have s₅ : ∀ i, bS Dc CH MC i ≠ sb := fun i => oS i (by simp)
  have g₁ : ∀ i, bG Dc CH MC i ≠ sb := fun i => oG i (by simp)
  have g₂ : ∀ i, bG Dc CH MC i ≠ cds := fun i => oG i (by simp)
  have g₃ : ∀ i, bG Dc CH MC i ≠ beta := fun i => oG i (by simp)
  have g₄ : ∀ i, bG Dc CH MC i ≠ half := fun i => oG i (by simp)
  have g₅ : ∀ i, bG Dc CH MC i ≠ frontier := fun i => oG i (by simp)
  have g₆ : ∀ i, bG Dc CH MC i ≠ res := fun i => oG i (by simp)
  have d₁ : SpanBasisW.pv CH ≠ SpanBasisW.beta CH := by
    simp [SpanBasisW.pv, SpanBasisW.beta, Fin.ext_iff]
  have d₂ : SpanBasisW.pv CH ≠ SpanBasisW.half CH := by
    simp [SpanBasisW.pv, SpanBasisW.half, Fin.ext_iff]
  have d₃ : SpanBasisW.pv CH ≠ SpanBasisW.frontier CH := by
    simp [SpanBasisW.pv, SpanBasisW.frontier, Fin.ext_iff]
  have d₄ : SpanBasisW.beta CH ≠ SpanBasisW.half CH := by
    simp [SpanBasisW.beta, SpanBasisW.half, Fin.ext_iff]
  have d₅ : SpanBasisW.beta CH ≠ SpanBasisW.frontier CH := by
    simp [SpanBasisW.beta, SpanBasisW.frontier, Fin.ext_iff]
  have d₆ : SpanBasisW.half CH ≠ SpanBasisW.frontier CH := by
    simp [SpanBasisW.half, SpanBasisW.frontier, Fin.ext_iff]
  have d₇ : SpanBasisW.res CH ≠ SpanBasisW.frontier CH := by
    simp [SpanBasisW.res, SpanBasisW.frontier, Fin.ext_iff]
  have d₈ : SpanBasisW.frontier CH ≠ SpanBasisW.res CH := Ne.symm d₇
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ p, x.regs pp = p := ⟨_, rfl⟩
  rw [hPG] at hG
  rw [hPG2] at hG'
  rw [hPT] at hT
  rw [hPP] at hP
  have hcands : (1 :: T.gens).filterMap
      (fun g => some (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T g)) =
      (1 :: T.gens).map (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T) := by
    simp
  have hmt : MapW.time C w () (1 :: T.gens) = mapTime ct (1 :: T.gens) := by
    unfold MapW.time MapW.sumTime mapTime
    rw [show C.time w () = ct from funext hct]
  have htm : time CH MC PF w G G' T ct = LeafPrepW.time T + mapTime ct (1 :: T.gens) +
      SpanBasisW.time CH T.pts + SpanBasisW.alloc CH T.pts +
      MergeCoreW.time MC w (spanBasis (LatticeCoW.hermiteOf O) T.pts)
        ((1 :: T.gens).map (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T)) + 40 := rfl
  -- the label maps and the environment
  unfold CitedRun program
  wram_exec [hPG, hPG2, hPT, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bP Dc CH MC LeafPrepW.pg) = PG := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bP Dc CH MC LeafPrepW.pg2) = PG2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bP Dc CH MC LeafPrepW.pt) = PT := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bP Dc CH MC LeafPrepW.frontier) = f := by subst hx₁; wram_simp
  have kx₁ : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := oP LeafPrepW.pg hq
    have n₂ := oP LeafPrepW.pg2 hq
    have n₃ := oP LeafPrepW.pt hq
    have n₄ := oP LeafPrepW.frontier hq
    subst hx₁; wram_simp
  have hG₁ : MatAt w (x₁.comap (bP Dc CH MC)).mem ((x₁.comap (bP Dc CH MC)).regs LeafPrepW.pg)
      G f := by
    show MatAt w x₁.mem (x₁.regs (bP Dc CH MC LeafPrepW.pg)) G f; rw [a₁, em₁]; exact hG
  have hG'₁ : MatAt w (x₁.comap (bP Dc CH MC)).mem
      ((x₁.comap (bP Dc CH MC)).regs LeafPrepW.pg2) G' f := by
    show MatAt w x₁.mem (x₁.regs (bP Dc CH MC LeafPrepW.pg2)) G' f; rw [a₂, em₁]; exact hG'
  have hT₁ : Step4CoW.AsmTabAt w (x₁.comap (bP Dc CH MC)).mem
      ((x₁.comap (bP Dc CH MC)).regs LeafPrepW.pt) T f := by
    show Step4CoW.AsmTabAt w x₁.mem (x₁.regs (bP Dc CH MC LeafPrepW.pt)) T f
    rw [a₃, em₁]; exact hT
  wram_call ((LeafPrepW.exec hw (x₁.comap (bP Dc CH MC)) (G := G) (G' := G') (T := T) (f := f)
    a₄ hG₁ hG'₁ hT₁ (hfit.of_le (by omega))).rename hPi)
    with y₁ ⟨⟨hgl₁, henv₁⟩, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bP Dc CH MC LeafPrepW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨GL₁, hGL₁⟩ : ∃ p, y₁.regs (bP Dc CH MC LeafPrepW.gl) = p := ⟨_, rfl⟩
  obtain ⟨EN, hEN⟩ : ∃ p, y₁.regs (bP Dc CH MC LeafPrepW.env) = p := ⟨_, rfl⟩
  rw [hGL₁, hF₁] at hgl₁
  rw [hEN, hF₁] at henv₁
  rw [hF₁] at hlo₁ hhi₁
  have k₁ : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => oP j hq).trans (kx₁ q hq)
  have hm₁ : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), hhalf]
  have y₁pg : y₁.regs pg = PG := by rw [k₁ pg (by simp), hPG]
  -- the candidates
  wram_exec [hGL₁, hEN, hF₁, y₁beta, y₁half, y₁pg]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bM Dc CH MC MapW.pa) = GL₁ := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bM Dc CH MC MapW.pe) = EN := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bM Dc CH MC MapW.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bM Dc CH MC MapW.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bM Dc CH MC MapW.frontier) = F₁ := by subst hx₂; wram_simp
  have kx₂ : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → q ≠ gl → q ≠ env →
      q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ := oM MapW.pa hq
    have n₂ := oM MapW.pe hq
    have n₃ := oM MapW.beta hq
    have n₄ := oM MapW.half hq
    have n₅ := oM MapW.frontier hq
    have n₆ := oM MapW.dimv hq
    subst hx₂; wram_simp
  have hE₂ : (leafEnvRep G G' T).At w (x₂.comap (bM Dc CH MC)).mem
      ((x₂.comap (bM Dc CH MC)).regs MapW.pe) () F₁ := by
    show (leafEnvRep G G' T).At w x₂.mem (x₂.regs (bM Dc CH MC MapW.pe)) () F₁
    rw [b₂, em₂]; exact henv₁
  have hL₂ : ArrAt (glRep T.w) 1 w (x₂.comap (bM Dc CH MC)).mem
      ((x₂.comap (bM Dc CH MC)).regs MapW.pa) (1 :: T.gens) F₁ := by
    show ArrAt (glRep T.w) 1 w x₂.mem (x₂.regs (bM Dc CH MC MapW.pa)) (1 :: T.gens) F₁
    rw [b₁, em₂]; exact hgl₁
  wram_call ((MapW.exec C 1 1 (by omega) le_rfl (by omega) hw (x₂.comap (bM Dc CH MC)) (e := ())
    (l := 1 :: T.gens) (f := F₁) b₃ b₄ b₅ hE₂ hL₂ (hfit.of_le (by rw [hmt]; omega))).rename hMi)
    with y₂ ⟨⟨hC₂, -⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (bM Dc CH MC MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨CD, hCD⟩ : ∃ p, y₂.regs (bM Dc CH MC MapW.res) = p := ⟨_, rfl⟩
  rw [hCD, hF₂, hcands] at hC₂
  rw [hF₂] at hlo₂ hhi₂
  rw [hmt] at hhi₂
  have k₂ : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → q ≠ gl → q ≠ env →
      q ≠ frontier → y₂.regs q = y₁.regs q :=
    fun q hq h₁ h₂ h₃ => (hout₂ q fun j => oM j hq).trans (kx₂ q hq h₁ h₂ h₃)
  have hm₂ : ∀ b < F₁, y₂.mem b = y₁.mem b := fun b hb => by rw [hmem₂ b hb, em₂]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp) (by simp) (by simp) (by simp), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by simp) (by simp) (by simp) (by simp), y₁half]
  have y₂pp : y₂.regs pp = PP := by
    rw [k₂ pp (by simp) (by simp) (by simp) (by simp), k₁ pp (by simp), hPP]
  -- the integral basis of the points
  wram_exec [hCD, hF₂, y₂pp, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have x₃cds : x₃.regs cds = CD := by subst hx₃; wram_simp
  have c₁ : x₃.regs (bS Dc CH MC (SpanBasisW.pv CH)) = PP := by subst hx₃; wram_simp
  have c₂ : x₃.regs (bS Dc CH MC (SpanBasisW.beta CH)) = radix w := by subst hx₃; wram_simp
  have c₃ : x₃.regs (bS Dc CH MC (SpanBasisW.half CH)) = w / 2 := by subst hx₃; wram_simp
  have c₄ : x₃.regs (bS Dc CH MC (SpanBasisW.frontier CH)) = F₂ := by subst hx₃; wram_simp
  have kx₃ : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → q ≠ cds →
      q ≠ frontier → x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    have n₁ := oS (SpanBasisW.pv CH) hq
    have n₂ := oS (SpanBasisW.beta CH) hq
    have n₃ := oS (SpanBasisW.half CH) hq
    have n₄ := oS (SpanBasisW.frontier CH) hq
    subst hx₃; wram_simp
  have hP₃ : VecListAt w x₃.mem (x₃.regs (bS Dc CH MC (SpanBasisW.pv CH))) T.pts.get F₂ := by
    rw [c₁, em₃]
    exact Proj.vecListAt_mono (hP.mono_mem fun b hb => by
      rw [hm₂ b (by omega), hm₁ b hb]) (by omega)
  wram_call (SpanBasisW.exec_rename CH (bS Dc CH MC) hSi hw x₃ (f := F₂) (B := T.pts) c₂ c₃ c₄
    hP₃ (hfit.of_le (by omega)))
    with y₃ ⟨hS₃, -, -, hlo₃, hhi₃, hmem₃, -, -, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (bS Dc CH MC (SpanBasisW.frontier CH)) = F := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ p, y₃.regs (bS Dc CH MC (SpanBasisW.res CH)) = p := ⟨_, rfl⟩
  rw [hSB, hF₃] at hS₃
  rw [hF₃] at hlo₃ hhi₃
  have k₃ : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → q ≠ cds →
      q ≠ frontier → y₃.regs q = y₂.regs q :=
    fun q hq h₁ h₂ => (hout₃ q fun j => oS j hq).trans (kx₃ q hq h₁ h₂)
  have hm₃ : ∀ b < F₂, y₃.mem b = y₂.mem b := fun b hb => by rw [hmem₃ b hb, em₃]
  have y₃beta : y₃.regs beta = radix w := by rw [k₃ beta (by simp) (by simp) (by simp), y₂beta]
  have y₃half : y₃.regs half = w / 2 := by rw [k₃ half (by simp) (by simp) (by simp), y₂half]
  have y₃cds : y₃.regs cds = CD := by rw [hout₃ cds fun j => oS j (by simp), x₃cds]
  -- the rebase and the merge
  wram_exec [hSB, hF₃, y₃cds, y₃beta, y₃half]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have e₁ : x₄.regs (bG Dc CH MC MergeCoreW.ps) = SB := by subst hx₄; wram_simp
  have e₂ : x₄.regs (bG Dc CH MC MergeCoreW.pa) = CD := by subst hx₄; wram_simp
  have e₃ : x₄.regs (bG Dc CH MC MergeCoreW.beta) = radix w := by subst hx₄; wram_simp
  have e₄ : x₄.regs (bG Dc CH MC MergeCoreW.half) = w / 2 := by subst hx₄; wram_simp
  have e₅ : x₄.regs (bG Dc CH MC MergeCoreW.frontier) = F₃ := by subst hx₄; wram_simp
  have kx₄ : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → q ≠ sb →
      q ≠ frontier → x₄.regs q = y₃.regs q := by
    intro q hq h₁ h₂
    have n₁ := oG MergeCoreW.ps hq
    have n₂ := oG MergeCoreW.pa hq
    have n₃ := oG MergeCoreW.beta hq
    have n₄ := oG MergeCoreW.half hq
    have n₅ := oG MergeCoreW.frontier hq
    subst hx₄; wram_simp
  have hS₄ : VecListAt w (x₄.comap (bG Dc CH MC)).mem
      ((x₄.comap (bG Dc CH MC)).regs MergeCoreW.ps)
      (spanBasis (LatticeCoW.hermiteOf O) T.pts).get F₃ := by
    show VecListAt w x₄.mem (x₄.regs (bG Dc CH MC MergeCoreW.ps)) _ F₃
    rw [e₁, em₄]; exact hS₃
  have hc₄ : ArrAt (optCosetRep n n') 1 w (x₄.comap (bG Dc CH MC)).mem
      ((x₄.comap (bG Dc CH MC)).regs MergeCoreW.pa)
      ((1 :: T.gens).map (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T)) F₃ := by
    show ArrAt (optCosetRep n n') 1 w x₄.mem (x₄.regs (bG Dc CH MC MergeCoreW.pa)) _ F₃
    rw [e₂, em₄]; exact (hC₂.mono_mem hm₃).mono hlo₃
  wram_call ((MergeCoreW.exec MC hw (x₄.comap (bG Dc CH MC))
    (S := spanBasis (LatticeCoW.hermiteOf O) T.pts)
    (cands := (1 :: T.gens).map (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T))
    (f := F₃) e₃ e₄ e₅ hS₄ hc₄ (hfit.of_le (by omega))).rename hGi)
    with y₄ ⟨hR₄, hlo₄, hhi₄, hmem₄, -, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs (bG Dc CH MC MergeCoreW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨R₄, hRR⟩ : ∃ p, y₄.regs (bG Dc CH MC MergeCoreW.res) = p := ⟨_, rfl⟩
  rw [hRR, hF₄] at hR₄
  rw [hF₄] at hlo₄ hhi₄
  have k₄ : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → q ≠ sb →
      q ≠ frontier → y₄.regs q = y₃.regs q :=
    fun q hq h₁ h₂ => (hout₄ q fun j => oG j hq).trans (kx₄ q hq h₁ h₂)
  have hm₄ : ∀ b < F₃, y₄.mem b = y₃.mem b := fun b hb => by rw [hmem₄ b hb, em₄]
  have hmx : ∀ b < f, y₄.mem b = x.mem b := fun b hb => by
    rw [hm₄ b (by omega), hm₃ b (by omega), hm₂ b (by omega), hm₁ b hb]
  have kall : ∀ q : Fin (zone Dc CH MC + 30), zone Dc CH MC ≤ (q : ℕ) → q ≠ sb → q ≠ cds →
      q ≠ frontier → q ≠ gl → q ≠ env → y₄.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [k₄ q hq h₁ h₃, k₃ q hq h₂ h₃, k₂ q hq h₄ h₅ h₃, k₁ q hq]
  wram_exec [hRR, hF₄]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun b hb => by wram_simp; exact hmx b hb,
    fun q hq => ?_⟩
  · wram_simp; exact hR₄
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (wram_simp; exact kall _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))

end LeafW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
