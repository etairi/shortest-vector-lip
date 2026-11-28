import SingleExponentialLIP.WordRAM.Machine.AsmPhaseLeaf
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseLeaf2
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet6
import SingleExponentialLIP.WordRAM.Shell.Glue

/-!
# Lemma 18 on the word RAM: the candidates of the leaf

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.

**`CandW`** (`CandW.exec`, `candCode`): the leaf candidate `asmTabLeafCand PF MO HO G G' T g` for a
label map `g` (`HO = LatticeCoW.hermiteOf O`), as an element routine of `MapW` in the environment
`[→G, →G', →T]` (`leafEnvRep`): the test `(T.Y.map (T.act g)).toFinset = T.Z.toFinset` and the
acted labels (`LeafEqW`), the environments `[→T, n]`, `[→T, n']`, the source pieces
`T.Y.map T.getP` and the target pieces `(T.Y.map (actF T.basis g)).map T.getP'` (`MapW` with
`getPCode`, `getPpCode`), the label pairs (`ZipW`) and their cosets (`MapW` with any routine `CC`
of `T.getC`), and Lemma 5 (`GlueW.GlueFoldW`); on a failed test the fresh empty coset `[0, 0]`.
The gluing is run in both cases (the bound covers it); its result is used only when the test
passes. The banks of the called programs have the sizes of the codes, so the own registers lie
above `zone K DC`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

/-! ### Level F -/

section LevelF

/-- The source pieces of the candidate, by index of the labels. -/
def candP (T : AsmTab n n') : Fin T.Y.length → List (Vec n) := fun i => T.getP (T.Y.get i)

/-- The target pieces of the candidate for the label map `g`. -/
def candP' (T : AsmTab n n') (g : GL (Fin T.w) ℤ) : Fin T.Y.length → List (Vec n') :=
  fun i => T.getP' (T.act g (T.Y.get i))

/-- The pair cosets of the candidate for the label map `g`. -/
def candC (T : AsmTab n n') (g : GL (Fin T.w) ℤ) : Fin T.Y.length → Option (CosetF n n') :=
  fun i => T.getC (T.Y.get i) (T.act g (T.Y.get i))

/-- The leaf candidate is the gluing of `candP`, `candP'`, `candC` on a passed test. -/
theorem asmTabLeafCand_eq (PF : PointFilter) (MO : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (T : AsmTab n n')
    (g : GL (Fin T.w) ℤ) :
    asmTabLeafCand PF MO H G G' T g =
      if (T.Y.map (T.act g)).toFinset = T.Z.toFinset then
        glueF PF MO H G G' T.Y.length (candP T) (candP' T g) (candC T g)
      else none :=
  rfl

/-- The source pieces as a list. -/
theorem ofFn_candP (T : AsmTab n n') : List.ofFn (candP T) = T.Y.map T.getP := by
  apply List.ext_getElem <;> simp [candP]

/-- The target pieces as a list. -/
theorem ofFn_candP' (T : AsmTab n n') (g : GL (Fin T.w) ℤ) :
    List.ofFn (candP' T g) = (T.Y.map (actF T.basis g)).map T.getP' := by
  apply List.ext_getElem <;> simp [candP', act_eq_actF]

/-- The pair cosets as a list. -/
theorem ofFn_candC (T : AsmTab n n') (g : GL (Fin T.w) ℤ) :
    List.ofFn (candC T g) =
      (T.Y.zip (T.Y.map (actF T.basis g))).map fun yz => T.getC yz.1 yz.2 := by
  apply List.ext_getElem <;> simp [candC, act_eq_actF]

end LevelF

namespace CandW

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- The bank of the called programs. -/
def zone (K : GlueW.GlueCodes PF MO O) (DC : ElemData) : ℕ := GlueW.Glue2W.zone K + DC.r + 300

/-- Input: the environment `[→G, →G', →T]` (preserved). -/
abbrev pe {z : ℕ} : Fin (z + 40) := ⟨z, by omega⟩
/-- Input: the label map `g` (preserved). -/
abbrev pin {z : ℕ} : Fin (z + 40) := ⟨z + 1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 40) := ⟨z + 2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 40) := ⟨z + 3, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 40) := ⟨z + 4, by omega⟩
/-- Output: the candidate. -/
abbrev res {z : ℕ} : Fin (z + 40) := ⟨z + 5, by omega⟩
/-- Output: always `1`. -/
abbrev ok {z : ℕ} : Fin (z + 40) := ⟨z + 6, by omega⟩
/-- Scratch. -/
abbrev t {z : ℕ} : Fin (z + 40) := ⟨z + 7, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (z + 40) := ⟨z + 8, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (z + 40) := ⟨z + 9, by omega⟩
/-- Constant three. -/
abbrev three {z : ℕ} : Fin (z + 40) := ⟨z + 10, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (z + 40) := ⟨z + 11, by omega⟩
/-- `G`. -/
abbrev pG {z : ℕ} : Fin (z + 40) := ⟨z + 12, by omega⟩
/-- `G'`. -/
abbrev pG2 {z : ℕ} : Fin (z + 40) := ⟨z + 13, by omega⟩
/-- The instance. -/
abbrev pT {z : ℕ} : Fin (z + 40) := ⟨z + 14, by omega⟩
/-- The acted labels. -/
abbrev ay {z : ℕ} : Fin (z + 40) := ⟨z + 15, by omega⟩
/-- The flag of the test. -/
abbrev eqf {z : ℕ} : Fin (z + 40) := ⟨z + 16, by omega⟩
/-- The labels `T.Y`. -/
abbrev pY {z : ℕ} : Fin (z + 40) := ⟨z + 17, by omega⟩
/-- `n`. -/
abbrev nn {z : ℕ} : Fin (z + 40) := ⟨z + 18, by omega⟩
/-- `n'`. -/
abbrev nn2 {z : ℕ} : Fin (z + 40) := ⟨z + 19, by omega⟩
/-- The environment `[→T, n]`. -/
abbrev eP {z : ℕ} : Fin (z + 40) := ⟨z + 20, by omega⟩
/-- The environment `[→T, n']`. -/
abbrev eP2 {z : ℕ} : Fin (z + 40) := ⟨z + 21, by omega⟩
/-- The source pieces. -/
abbrev lP {z : ℕ} : Fin (z + 40) := ⟨z + 22, by omega⟩
/-- The target pieces. -/
abbrev lP2 {z : ℕ} : Fin (z + 40) := ⟨z + 23, by omega⟩
/-- The label pairs. -/
abbrev lZ {z : ℕ} : Fin (z + 40) := ⟨z + 24, by omega⟩
/-- The pair cosets. -/
abbrev lC {z : ℕ} : Fin (z + 40) := ⟨z + 25, by omega⟩
/-- The gluing. -/
abbrev gr {z : ℕ} : Fin (z + 40) := ⟨z + 26, by omega⟩

/-- The bank of `LeafEqW`. -/
def bE (K : GlueW.GlueCodes PF MO O) (DC : ElemData) : Fin 230 → Fin (zone K DC + 40) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `MapW` with `getPCode`. -/
def bP (K : GlueW.GlueCodes PF MO O) (DC : ElemData) :
    Fin (getPData.r + 34) → Fin (zone K DC + 40) :=
  Fin.castLE (by have : getPData.r = 230 := rfl; unfold zone; omega)
/-- The bank of `MapW` with `getPpCode`. -/
def bQ (K : GlueW.GlueCodes PF MO O) (DC : ElemData) :
    Fin (getPpData.r + 34) → Fin (zone K DC + 40) :=
  Fin.castLE (by have : getPpData.r = 230 := rfl; unfold zone; omega)
/-- The bank of `ZipW`. -/
def bZ (K : GlueW.GlueCodes PF MO O) (DC : ElemData) : Fin 16 → Fin (zone K DC + 40) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `MapW` with the routine of the pair cosets. -/
def bC (K : GlueW.GlueCodes PF MO O) (DC : ElemData) : Fin (DC.r + 34) → Fin (zone K DC + 40) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `GlueFoldW`. -/
def bG (K : GlueW.GlueCodes PF MO O) (DC : ElemData) :
    Fin (GlueW.Glue2W.zone K + 70) → Fin (zone K DC + 40) :=
  Fin.castLE (by unfold zone; omega)

/-- **The leaf candidate**: the test and the acted labels (`LeafEqW`), the environments, the
pieces (`MapW` twice), the label pairs (`ZipW`), the pair cosets (`MapW`), the gluing
(`GlueFoldW`), and the answer (the gluing on a passed test, else `[0, 0]`). -/
def program (K : GlueW.GlueCodes PF MO O) (DC : ElemData) : Code .standard (zone K DC + 40) :=
  .seq (.op (.const one 1)) <|
  .seq (.op (.const two 2)) <|
  .seq (.op (.const three 3)) <|
  .seq (.op (.const zero 0)) <|
  .seq (.op (.load pG pe)) <|
  .seq (.op (.bin .add t pe one)) <|
  .seq (.op (.load pG2 t)) <|
  .seq (.op (.bin .add t pe two)) <|
  .seq (.op (.load pT t)) <|
  .seq (.op (.copy (bE K DC LeafEqW.pT) pT)) <|
  .seq (.op (.copy (bE K DC LeafEqW.pg) pin)) <|
  .seq (.op (.copy (bE K DC LeafEqW.beta) beta)) <|
  .seq (.op (.copy (bE K DC LeafEqW.half) half)) <|
  .seq (.op (.copy (bE K DC LeafEqW.frontier) frontier)) <|
  .seq (LeafEqW.program.rename (bE K DC)) <|
  .seq (.op (.copy ay (bE K DC LeafEqW.ay))) <|
  .seq (.op (.copy eqf (bE K DC LeafEqW.eq))) <|
  .seq (.op (.copy frontier (bE K DC LeafEqW.frontier))) <|
  .seq (.op (.bin .add t pT three)) <|
  .seq (.op (.load pY t)) <|
  .seq (.op (.bin .add t pY one)) <|
  .seq (.op (.load nn t)) <|
  .seq (.op (.load nn2 pG2)) <|
  .seq (.op (.copy eP frontier)) <|
  .seq (.op (.store eP pT)) <|
  .seq (.op (.bin .add t eP one)) <|
  .seq (.op (.store t nn)) <|
  .seq (.op (.bin .add eP2 eP two)) <|
  .seq (.op (.store eP2 pT)) <|
  .seq (.op (.bin .add t eP2 one)) <|
  .seq (.op (.store t nn2)) <|
  .seq (.op (.bin .add frontier eP2 two)) <|
  .seq (.op (.copy (bP K DC MapW.pa) pY)) <|
  .seq (.op (.copy (bP K DC MapW.pe) eP)) <|
  .seq (.op (.copy (bP K DC MapW.beta) beta)) <|
  .seq (.op (.copy (bP K DC MapW.half) half)) <|
  .seq (.op (.copy (bP K DC MapW.frontier) frontier)) <|
  .seq (.op (.copy (bP K DC MapW.dimv) nn)) <|
  .seq ((MapW.program getPData 2 1).rename (bP K DC)) <|
  .seq (.op (.copy lP (bP K DC MapW.res))) <|
  .seq (.op (.copy frontier (bP K DC MapW.frontier))) <|
  .seq (.op (.copy (bQ K DC MapW.pa) ay)) <|
  .seq (.op (.copy (bQ K DC MapW.pe) eP2)) <|
  .seq (.op (.copy (bQ K DC MapW.beta) beta)) <|
  .seq (.op (.copy (bQ K DC MapW.half) half)) <|
  .seq (.op (.copy (bQ K DC MapW.frontier) frontier)) <|
  .seq (.op (.copy (bQ K DC MapW.dimv) nn2)) <|
  .seq ((MapW.program getPpData 2 1).rename (bQ K DC)) <|
  .seq (.op (.copy lP2 (bQ K DC MapW.res))) <|
  .seq (.op (.copy frontier (bQ K DC MapW.frontier))) <|
  .seq (.op (.copy (bZ K DC ZipW.pa) pY)) <|
  .seq (.op (.copy (bZ K DC ZipW.pb) ay)) <|
  .seq (.op (.copy (bZ K DC ZipW.frontier) frontier)) <|
  .seq ((ZipW.program 2 2).rename (bZ K DC)) <|
  .seq (.op (.copy lZ (bZ K DC ZipW.res))) <|
  .seq (.op (.copy frontier (bZ K DC ZipW.frontier))) <|
  .seq (.op (.copy (bC K DC MapW.pa) lZ)) <|
  .seq (.op (.copy (bC K DC MapW.pe) eP)) <|
  .seq (.op (.copy (bC K DC MapW.beta) beta)) <|
  .seq (.op (.copy (bC K DC MapW.half) half)) <|
  .seq (.op (.copy (bC K DC MapW.frontier) frontier)) <|
  .seq (.op (.copy (bC K DC MapW.dimv) nn)) <|
  .seq ((MapW.program DC 1 1).rename (bC K DC)) <|
  .seq (.op (.copy lC (bC K DC MapW.res))) <|
  .seq (.op (.copy frontier (bC K DC MapW.frontier))) <|
  .seq (.op (.copy (bG K DC GlueW.GlueFoldW.pg) pG)) <|
  .seq (.op (.copy (bG K DC GlueW.GlueFoldW.pg') pG2)) <|
  .seq (.op (.copy (bG K DC GlueW.GlueFoldW.pP) lP)) <|
  .seq (.op (.copy (bG K DC GlueW.GlueFoldW.pP') lP2)) <|
  .seq (.op (.copy (bG K DC GlueW.GlueFoldW.pC) lC)) <|
  .seq (.op (.copy (bG K DC GlueW.GlueFoldW.beta) beta)) <|
  .seq (.op (.copy (bG K DC GlueW.GlueFoldW.half) half)) <|
  .seq (.op (.copy (bG K DC GlueW.GlueFoldW.frontier) frontier)) <|
  .seq ((GlueW.GlueFoldW.program K).rename (bG K DC)) <|
  .seq (.op (.copy frontier (bG K DC GlueW.GlueFoldW.frontier))) <|
  .seq (.op (.copy gr (bG K DC GlueW.GlueFoldW.res))) <|
  .seq (.branch (.eq eqf zero)
    (.seq (.op (.copy res frontier)) <|
      .seq (.op (.store res zero)) <|
      .seq (.op (.bin .add t res one)) <|
      .seq (.op (.store t zero)) <|
      .op (.bin .add frontier res two))
    (.op (.copy res gr))) <|
  .op (.copy ok one)

/-- **The instruction bound** of the candidate (also a bound on the cells), for the routine `CC`
of the pair cosets. -/
def time (K : GlueW.GlueCodes PF MO O) {DC : ElemData}
    (CC : ElemCode DC (tabDimRep n n' n) (pairRep (vecRep n) (vecRep n)) (optCosetRep n n')
      fun T yz => some (T.getC yz.1 yz.2))
    (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (T : AsmTab n n')
    (g : GL (Fin T.w) ℤ) : ℕ :=
  LeafEqW.time w T g + MapW.time (getPCode n n' n) w T T.Y +
    MapW.time (getPpCode n n' n') w T (T.Y.map (actF T.basis g)) + ZipW.time T.Y.length +
    MapW.time CC w T (T.Y.zip (T.Y.map (actF T.basis g))) +
    GlueW.GlueFoldW.time K w G G' (candP T) (candP' T g) (candC T g) +
    GlueW.GlueFoldW.alloc K w G G' (candP T) (candP' T g) (candC T g) + 150

/-- A bank register lies below `zone`. -/
theorem castLE_ne {k z : ℕ} (h : k ≤ z) {h' : k ≤ z + 40} (i : Fin k) {q : Fin (z + 40)}
    (hq : z ≤ (q : ℕ)) : Fin.castLE h' i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

set_option maxHeartbeats 40000000 in
/-- **The leaf candidate on the word RAM.** For `w ≥ 2`, positive definite `G`, `G'`, a routine
`CC` of the pair cosets, the environment `[→G, →G', →T]` at `pe` (`leafEnvRep`) and a label map `g`
at `pin` (`glRep`), below the frontier `f`, with `f + time K CC w G G' T g` fitting a word, the
program sets `ok` to `1` and leaves at `res` the candidate
`asmTabLeafCand PF MO (hermiteOf O) G G' T g` (`OptCosetAt`), within `time K CC w G G' T g`
instructions; in the shape `CitedRun` (`pe`, `pin`, `beta`, `half` preserved). -/
theorem exec (K : GlueW.GlueCodes PF MO O) {DC : ElemData}
    (CC : ElemCode DC (tabDimRep n n' n) (pairRep (vecRep n) (vecRep n)) (optCosetRep n n')
      fun T yz => some (T.getC yz.1 yz.2))
    {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K DC + 40)) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'} {g : GL (Fin T.w) ℤ} {f : ℕ}
    (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (he : (leafEnvRep G G' T).At w x.mem (x.regs pe) () f)
    (hg : (glRep T.w).At w x.mem (x.regs pin) g f)
    (hfit : Fits w (f + time K CC w G G' T g)) :
    CitedRun w (program K DC) x frontier [pe, pin, beta, half] f (time K CC w G G' T g) fun y =>
      y.regs ok =
          (if (some (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T g)).isSome then 1
            else 0) ∧
        ∀ b, some (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T g) = some b →
          OptCosetAt w y.mem (y.regs res) b (y.regs frontier) := by
  have hEi : (bE K DC).Injective := Fin.castLE_injective _
  have hPi : (bP K DC).Injective := Fin.castLE_injective _
  have hQi : (bQ K DC).Injective := Fin.castLE_injective _
  have hZi : (bZ K DC).Injective := Fin.castLE_injective _
  have hCi : (bC K DC).Injective := Fin.castLE_injective _
  have hGi : (bG K DC).Injective := Fin.castLE_injective _
  have zE : 230 ≤ zone K DC := by unfold zone; omega
  have zP : getPData.r + 34 ≤ zone K DC := by
    have : getPData.r = 230 := rfl
    unfold zone; omega
  have zQ : getPpData.r + 34 ≤ zone K DC := by
    have : getPpData.r = 230 := rfl
    unfold zone; omega
  have zZ : 16 ≤ zone K DC := by unfold zone; omega
  have zC : DC.r + 34 ≤ zone K DC := by unfold zone; omega
  have zG : GlueW.Glue2W.zone K + 70 ≤ zone K DC := by unfold zone; omega
  have oE : ∀ (i : Fin 230) {q : Fin (zone K DC + 40)}, zone K DC ≤ (q : ℕ) →
      bE K DC i ≠ q := fun i _ hq => castLE_ne zE i hq
  have oP : ∀ (i : Fin (getPData.r + 34)) {q : Fin (zone K DC + 40)}, zone K DC ≤ (q : ℕ) →
      bP K DC i ≠ q := fun i _ hq => castLE_ne zP i hq
  have oQ : ∀ (i : Fin (getPpData.r + 34)) {q : Fin (zone K DC + 40)}, zone K DC ≤ (q : ℕ) →
      bQ K DC i ≠ q := fun i _ hq => castLE_ne zQ i hq
  have oZ : ∀ (i : Fin 16) {q : Fin (zone K DC + 40)}, zone K DC ≤ (q : ℕ) →
      bZ K DC i ≠ q := fun i _ hq => castLE_ne zZ i hq
  have oC : ∀ (i : Fin (DC.r + 34)) {q : Fin (zone K DC + 40)}, zone K DC ≤ (q : ℕ) →
      bC K DC i ≠ q := fun i _ hq => castLE_ne zC i hq
  have oG : ∀ (i : Fin (GlueW.Glue2W.zone K + 70)) {q : Fin (zone K DC + 40)},
      zone K DC ≤ (q : ℕ) → bG K DC i ≠ q := fun i _ hq => castLE_ne zG i hq
  have nE : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) →
      bE K DC LeafEqW.pT ≠ q ∧ bE K DC LeafEqW.pg ≠ q ∧ bE K DC LeafEqW.beta ≠ q ∧
        bE K DC LeafEqW.half ≠ q ∧ bE K DC LeafEqW.frontier ≠ q :=
    fun q hq => ⟨oE _ hq, oE _ hq, oE _ hq, oE _ hq, oE _ hq⟩
  have nP : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) →
      bP K DC MapW.pa ≠ q ∧ bP K DC MapW.pe ≠ q ∧ bP K DC MapW.beta ≠ q ∧
        bP K DC MapW.half ≠ q ∧ bP K DC MapW.frontier ≠ q ∧ bP K DC MapW.dimv ≠ q :=
    fun q hq => ⟨oP _ hq, oP _ hq, oP _ hq, oP _ hq, oP _ hq, oP _ hq⟩
  have nQ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) →
      bQ K DC MapW.pa ≠ q ∧ bQ K DC MapW.pe ≠ q ∧ bQ K DC MapW.beta ≠ q ∧
        bQ K DC MapW.half ≠ q ∧ bQ K DC MapW.frontier ≠ q ∧ bQ K DC MapW.dimv ≠ q :=
    fun q hq => ⟨oQ _ hq, oQ _ hq, oQ _ hq, oQ _ hq, oQ _ hq, oQ _ hq⟩
  have nZ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) →
      bZ K DC ZipW.pa ≠ q ∧ bZ K DC ZipW.pb ≠ q ∧ bZ K DC ZipW.frontier ≠ q :=
    fun q hq => ⟨oZ _ hq, oZ _ hq, oZ _ hq⟩
  have nC : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) →
      bC K DC MapW.pa ≠ q ∧ bC K DC MapW.pe ≠ q ∧ bC K DC MapW.beta ≠ q ∧
        bC K DC MapW.half ≠ q ∧ bC K DC MapW.frontier ≠ q ∧ bC K DC MapW.dimv ≠ q :=
    fun q hq => ⟨oC _ hq, oC _ hq, oC _ hq, oC _ hq, oC _ hq, oC _ hq⟩
  have nG : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) →
      bG K DC GlueW.GlueFoldW.pg ≠ q ∧ bG K DC GlueW.GlueFoldW.pg' ≠ q ∧
        bG K DC GlueW.GlueFoldW.pP ≠ q ∧ bG K DC GlueW.GlueFoldW.pP' ≠ q ∧
        bG K DC GlueW.GlueFoldW.pC ≠ q ∧ bG K DC GlueW.GlueFoldW.beta ≠ q ∧
        bG K DC GlueW.GlueFoldW.half ≠ q ∧ bG K DC GlueW.GlueFoldW.frontier ≠ q :=
    fun q hq => ⟨oG _ hq, oG _ hq, oG _ hq, oG _ hq, oG _ hq, oG _ hq, oG _ hq, oG _ hq⟩
  -- the inputs
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at he
  rw [hPI] at hg
  obtain ⟨he2, hG, hG', hT⟩ := he
  obtain ⟨PG, hPG⟩ : ∃ p, x.mem PE = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.mem (PE + 1) = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.mem (PE + 2) = p := ⟨_, rfl⟩
  rw [hPG] at hG
  rw [hPG2] at hG'
  rw [hPT] at hT
  have hTc := hT
  obtain ⟨hT9, -, -, -, hTY, -, -, -, -, -, -⟩ := hT
  obtain ⟨PY, hPY⟩ : ∃ p, x.mem (PT + 3) = p := ⟨_, rfl⟩
  rw [hPY] at hTY
  have hYn : x.mem (PY + 1) = n := hTY.2.2.1
  have hG'n : x.mem PG2 = n' := hG'.2.1
  have hG'lt : PG2 < f := by have := hG'.1; omega
  have hYlt : PY + 1 < f := by have := hTY.1; omega
  have hLPe : T.Y.filterMap (fun y => some (T.getP y)) = List.ofFn (candP T) := by
    rw [ofFn_candP]; simp
  have hLP2e : (T.Y.map (actF T.basis g)).filterMap (fun z => some (T.getP' z)) =
      List.ofFn (candP' T g) := by
    rw [ofFn_candP']; simp
  have hLCe : (T.Y.zip (T.Y.map (actF T.basis g))).filterMap
      (fun yz => some (T.getC yz.1 yz.2)) = List.ofFn (candC T g) := by
    rw [ofFn_candC]; simp
  have htm : time K CC w G G' T g = LeafEqW.time w T g + MapW.time (getPCode n n' n) w T T.Y +
      MapW.time (getPpCode n n' n') w T (T.Y.map (actF T.basis g)) + ZipW.time T.Y.length +
      MapW.time CC w T (T.Y.zip (T.Y.map (actF T.basis g))) +
      GlueW.GlueFoldW.time K w G G' (candP T) (candP' T g) (candC T g) +
      GlueW.GlueFoldW.alloc K w G G' (candP T) (candP' T g) (candC T g) + 150 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h0 : Fits w 0 := h1.of_le (by omega)
  have fe1 : Fits w (PE + 1) := hfit.of_le (by omega)
  have fe2 : Fits w (PE + 2) := hfit.of_le (by omega)
  -- 1. the test and the acted labels (`LeafEqW`)
  unfold CitedRun program
  wram_exec [hPE, hPG, hPG2, hPT, hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bE K DC LeafEqW.pT) = PT := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bE K DC LeafEqW.pg) = PI := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bE K DC LeafEqW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bE K DC LeafEqW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bE K DC LeafEqW.frontier) = f := by subst hx₁; wram_simp
  have x₁pe : x₁.regs pe = PE := by
    obtain ⟨_, _, _, _, _⟩ := nE pe (by simp); subst hx₁; wram_simp [hPE]
  have x₁pin : x₁.regs pin = PI := by
    obtain ⟨_, _, _, _, _⟩ := nE pin (by simp); subst hx₁; wram_simp [hPI]
  have x₁beta : x₁.regs beta = radix w := by
    obtain ⟨_, _, _, _, _⟩ := nE beta (by simp); subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by
    obtain ⟨_, _, _, _, _⟩ := nE half (by simp); subst hx₁; wram_simp [hhalf]
  have x₁one : x₁.regs one = 1 := by
    obtain ⟨_, _, _, _, _⟩ := nE one (by simp); subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by
    obtain ⟨_, _, _, _, _⟩ := nE two (by simp); subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by
    obtain ⟨_, _, _, _, _⟩ := nE three (by simp); subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by
    obtain ⟨_, _, _, _, _⟩ := nE zero (by simp); subst hx₁; wram_simp
  have x₁pG : x₁.regs pG = PG := by
    obtain ⟨_, _, _, _, _⟩ := nE pG (by simp); subst hx₁; wram_simp
  have x₁pG2 : x₁.regs pG2 = PG2 := by
    obtain ⟨_, _, _, _, _⟩ := nE pG2 (by simp); subst hx₁; wram_simp
  have x₁pT : x₁.regs pT = PT := by
    obtain ⟨_, _, _, _, _⟩ := nE pT (by simp); subst hx₁; wram_simp
  have hT₁ : Step4CoW.AsmTabAt w (x₁.comap (bE K DC)).mem
      ((x₁.comap (bE K DC)).regs LeafEqW.pT) T f := by
    show Step4CoW.AsmTabAt w x₁.mem (x₁.regs (bE K DC LeafEqW.pT)) T f
    rw [a₁, em₁]; exact hTc
  have hg₁ : IntMatTableAt w (x₁.comap (bE K DC)).mem ((x₁.comap (bE K DC)).regs LeafEqW.pg)
      g.1 f := by
    show IntMatTableAt w x₁.mem (x₁.regs (bE K DC LeafEqW.pg)) g.1 f
    rw [a₂, em₁]; exact hg
  wram_call ((LeafEqW.exec hw (x₁.comap (bE K DC)) (T := T) (g := g) (f := f) a₃ a₄ a₅ hT₁ hg₁
    (hfit.of_le (by omega))).rename hEi) with y₁ ⟨⟨hay₁, heq₁⟩, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bE K DC LeafEqW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨AY, hAY⟩ : ∃ p, y₁.regs (bE K DC LeafEqW.ay) = p := ⟨_, rfl⟩
  obtain ⟨EQ, hEQ⟩ : ∃ v, y₁.regs (bE K DC LeafEqW.eq) = v := ⟨_, rfl⟩
  rw [hAY, hF₁] at hay₁
  rw [hEQ] at heq₁
  rw [hF₁] at hlo₁ hhi₁
  have k₁ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => oE j hq
  have hm₁ : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  have y₁pe : y₁.regs pe = PE := by rw [k₁ pe (by simp), x₁pe]
  have y₁pin : y₁.regs pin = PI := by rw [k₁ pin (by simp), x₁pin]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), x₁half]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), x₁one]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by simp), x₁two]
  have y₁three : y₁.regs three = 3 := by rw [k₁ three (by simp), x₁three]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by simp), x₁zero]
  have y₁pG : y₁.regs pG = PG := by rw [k₁ pG (by simp), x₁pG]
  have y₁pG2 : y₁.regs pG2 = PG2 := by rw [k₁ pG2 (by simp), x₁pG2]
  have y₁pT : y₁.regs pT = PT := by rw [k₁ pT (by simp), x₁pT]
  have y₁m3 : y₁.mem (PT + 3) = PY := by rw [hm₁ _ (by omega), hPY]
  have y₁mY : y₁.mem (PY + 1) = n := by rw [hm₁ _ hYlt, hYn]
  have y₁mG2 : y₁.mem PG2 = n' := by rw [hm₁ _ hG'lt, hG'n]
  -- 2. the environments `[→T, n]`, `[→T, n']` and the source pieces
  have fT3 : Fits w (PT + 3) := hfit.of_le (by omega)
  have fY1 : Fits w (PY + 1) := hfit.of_le (by omega)
  have gF1 : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have gF2 : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have gF3 : Fits w (F₁ + 2 + 1) := hfit.of_le (by omega)
  have gF4 : Fits w (F₁ + 2 + 2) := hfit.of_le (by omega)
  wram_exec [hAY, hEQ, hF₁, y₁pT, y₁three, y₁m3, y₁one, y₁mY, y₁pG2, y₁mG2, y₁two, y₁beta,
    y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : ∀ b < F₁, x₂.mem b = y₁.mem b := fun b hb => by subst hx₂; wram_simp
  have w₀ : x₂.mem F₁ = PT := by subst hx₂; wram_simp
  have w₁ : x₂.mem (F₁ + 1) = n := by subst hx₂; wram_simp
  have w₂ : x₂.mem (F₁ + 2) = PT := by subst hx₂; wram_simp
  have w₃ : x₂.mem (F₁ + 2 + 1) = n' := by subst hx₂; wram_simp
  have b₁ : x₂.regs (bP K DC MapW.pa) = PY := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bP K DC MapW.pe) = F₁ := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bP K DC MapW.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bP K DC MapW.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bP K DC MapW.frontier) = F₁ + 2 + 2 := by subst hx₂; wram_simp
  have x₂pe : x₂.regs pe = PE := by
    obtain ⟨_, _, _, _, _, _⟩ := nP pe (by simp); subst hx₂; wram_simp [y₁pe]
  have x₂pin : x₂.regs pin = PI := by
    obtain ⟨_, _, _, _, _, _⟩ := nP pin (by simp); subst hx₂; wram_simp [y₁pin]
  have x₂beta : x₂.regs beta = radix w := by
    obtain ⟨_, _, _, _, _, _⟩ := nP beta (by simp); subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs half = w / 2 := by
    obtain ⟨_, _, _, _, _, _⟩ := nP half (by simp); subst hx₂; wram_simp [y₁half]
  have x₂one : x₂.regs one = 1 := by
    obtain ⟨_, _, _, _, _, _⟩ := nP one (by simp); subst hx₂; wram_simp [y₁one]
  have x₂two : x₂.regs two = 2 := by
    obtain ⟨_, _, _, _, _, _⟩ := nP two (by simp); subst hx₂; wram_simp [y₁two]
  have x₂zero : x₂.regs zero = 0 := by
    obtain ⟨_, _, _, _, _, _⟩ := nP zero (by simp); subst hx₂; wram_simp [y₁zero]
  have x₂pG : x₂.regs pG = PG := by
    obtain ⟨_, _, _, _, _, _⟩ := nP pG (by simp); subst hx₂; wram_simp [y₁pG]
  have x₂pG2 : x₂.regs pG2 = PG2 := by
    obtain ⟨_, _, _, _, _, _⟩ := nP pG2 (by simp); subst hx₂; wram_simp [y₁pG2]
  have x₂pY : x₂.regs pY = PY := by
    obtain ⟨_, _, _, _, _, _⟩ := nP pY (by simp); subst hx₂; wram_simp
  have x₂ay : x₂.regs ay = AY := by
    obtain ⟨_, _, _, _, _, _⟩ := nP ay (by simp); subst hx₂; wram_simp
  have x₂eqf : x₂.regs eqf = EQ := by
    obtain ⟨_, _, _, _, _, _⟩ := nP eqf (by simp); subst hx₂; wram_simp
  have x₂eP : x₂.regs eP = F₁ := by
    obtain ⟨_, _, _, _, _, _⟩ := nP eP (by simp); subst hx₂; wram_simp
  have x₂eP2 : x₂.regs eP2 = F₁ + 2 := by
    obtain ⟨_, _, _, _, _, _⟩ := nP eP2 (by simp); subst hx₂; wram_simp
  have hE₂' : (tabDimRep n n' n).At w x₂.mem F₁ T (F₁ + 2 + 2) := by
    refine ⟨by omega, ?_, w₁⟩
    rw [w₀]
    exact (hTc.mono_mem fun b hb => by rw [em₂ b (by omega), hm₁ b hb]).mono (by omega)
  have hE₂ : (tabDimRep n n' n).At w (x₂.comap (bP K DC)).mem
      ((x₂.comap (bP K DC)).regs MapW.pe) T (F₁ + 2 + 2) := by
    show (tabDimRep n n' n).At w x₂.mem (x₂.regs (bP K DC MapW.pe)) T (F₁ + 2 + 2)
    rw [b₂]; exact hE₂'
  have hL₂ : ArrAt (vecRep n) 2 w (x₂.comap (bP K DC)).mem
      ((x₂.comap (bP K DC)).regs MapW.pa) T.Y (F₁ + 2 + 2) := by
    show ArrAt (vecRep n) 2 w x₂.mem (x₂.regs (bP K DC MapW.pa)) T.Y (F₁ + 2 + 2)
    rw [b₁]
    exact ((arrAt_of_vecListAt hTY).mono_mem fun b hb => by
      rw [em₂ b (by omega), hm₁ b hb]).mono (by omega)
  wram_call ((MapW.exec (getPCode n n' n) 2 1 (by omega) (by omega) (by omega) hw
    (x₂.comap (bP K DC)) (e := T) (l := T.Y) (f := F₁ + 2 + 2) b₃ b₄ b₅ hE₂ hL₂
    (hfit.of_le (by omega))).rename hPi) with y₂ ⟨⟨hP₂, -⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (bP K DC MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨LP, hLP⟩ : ∃ p, y₂.regs (bP K DC MapW.res) = p := ⟨_, rfl⟩
  rw [hLP, hF₂, hLPe] at hP₂
  rw [hF₂] at hlo₂ hhi₂
  have k₂ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => oP j hq
  have hm₂ : ∀ b < F₁ + 2 + 2, y₂.mem b = x₂.mem b := hmem₂
  have y₂ay : y₂.regs ay = AY := by rw [k₂ ay (by simp), x₂ay]
  have y₂eP2 : y₂.regs eP2 = F₁ + 2 := by rw [k₂ eP2 (by simp), x₂eP2]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp), x₂beta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp), x₂half]
  -- 3. the target pieces
  wram_exec [hLP, hF₂, y₂ay, y₂eP2, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have d₁ : x₃.regs (bQ K DC MapW.pa) = AY := by subst hx₃; wram_simp
  have d₂ : x₃.regs (bQ K DC MapW.pe) = F₁ + 2 := by subst hx₃; wram_simp
  have d₃ : x₃.regs (bQ K DC MapW.beta) = radix w := by subst hx₃; wram_simp
  have d₄ : x₃.regs (bQ K DC MapW.half) = w / 2 := by subst hx₃; wram_simp
  have d₅ : x₃.regs (bQ K DC MapW.frontier) = F₂ := by subst hx₃; wram_simp
  have kx₃ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → q ≠ lP → q ≠ frontier →
      x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    obtain ⟨_, _, _, _, _, _⟩ := nQ q hq
    subst hx₃; wram_simp
  have x₃lP : x₃.regs lP = LP := by
    obtain ⟨_, _, _, _, _, _⟩ := nQ lP (by simp); subst hx₃; wram_simp
  have hE₃ : (tabDimRep n n' n').At w (x₃.comap (bQ K DC)).mem
      ((x₃.comap (bQ K DC)).regs MapW.pe) T F₂ := by
    show (tabDimRep n n' n').At w x₃.mem (x₃.regs (bQ K DC MapW.pe)) T F₂
    rw [d₂, em₃]
    refine ⟨by omega, ?_, by rw [hm₂ _ (by omega)]; exact w₃⟩
    rw [hm₂ _ (by omega), w₂]
    exact (hTc.mono_mem fun b hb => by
      rw [hm₂ b (by omega), em₂ b (by omega), hm₁ b hb]).mono (by omega)
  have hL₃ : ArrAt (vecRep n) 2 w (x₃.comap (bQ K DC)).mem ((x₃.comap (bQ K DC)).regs MapW.pa)
      (T.Y.map (actF T.basis g)) F₂ := by
    show ArrAt (vecRep n) 2 w x₃.mem (x₃.regs (bQ K DC MapW.pa)) _ F₂
    rw [d₁, em₃]
    exact ((arrAt_of_vecListAt hay₁).mono_mem fun b hb => by
      rw [hm₂ b (by omega), em₂ b hb]).mono (by omega)
  wram_call ((MapW.exec (getPpCode n n' n') 2 1 (by omega) (by omega) (by omega) hw
    (x₃.comap (bQ K DC)) (e := T) (l := T.Y.map (actF T.basis g)) (f := F₂) d₃ d₄ d₅ hE₃ hL₃
    (hfit.of_le (by omega))).rename hQi) with y₃ ⟨⟨hP₃, -⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (bQ K DC MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨LP2, hLP2⟩ : ∃ p, y₃.regs (bQ K DC MapW.res) = p := ⟨_, rfl⟩
  rw [hLP2, hF₃, hLP2e] at hP₃
  rw [hF₃] at hlo₃ hhi₃
  have k₃ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => oQ j hq
  have hm₃ : ∀ b < F₂, y₃.mem b = y₂.mem b := fun b hb => by rw [hmem₃ b hb, em₃]
  have c₃ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → q ≠ lP → q ≠ frontier →
      y₃.regs q = x₂.regs q := fun q hq h₁ h₂ => by rw [k₃ q hq, kx₃ q hq h₁ h₂, k₂ q hq]
  have y₃pY : y₃.regs pY = PY := by rw [c₃ pY (by simp) (by simp) (by simp), x₂pY]
  have y₃ay : y₃.regs ay = AY := by rw [c₃ ay (by simp) (by simp) (by simp), x₂ay]
  -- 4. the label pairs
  wram_exec [hLP2, hF₃, y₃pY, y₃ay]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have z₁ : x₄.regs (bZ K DC ZipW.pa) = PY := by subst hx₄; wram_simp
  have z₂ : x₄.regs (bZ K DC ZipW.pb) = AY := by subst hx₄; wram_simp
  have z₃ : x₄.regs (bZ K DC ZipW.frontier) = F₃ := by subst hx₄; wram_simp
  have kx₄ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → q ≠ lP2 → q ≠ frontier →
      x₄.regs q = y₃.regs q := by
    intro q hq h₁ h₂
    obtain ⟨_, _, _⟩ := nZ q hq
    subst hx₄; wram_simp
  have x₄lP2 : x₄.regs lP2 = LP2 := by
    obtain ⟨_, _, _⟩ := nZ lP2 (by simp); subst hx₄; wram_simp
  have hA₄ : ArrAt (vecRep n) 2 w (x₄.comap (bZ K DC)).mem ((x₄.comap (bZ K DC)).regs ZipW.pa)
      T.Y F₃ := by
    show ArrAt (vecRep n) 2 w x₄.mem (x₄.regs (bZ K DC ZipW.pa)) T.Y F₃
    rw [z₁, em₄]
    exact ((arrAt_of_vecListAt hTY).mono_mem fun b hb => by
      rw [hm₃ b (by omega), hm₂ b (by omega), em₂ b (by omega), hm₁ b hb]).mono (by omega)
  have hB₄ : ArrAt (vecRep n) 2 w (x₄.comap (bZ K DC)).mem ((x₄.comap (bZ K DC)).regs ZipW.pb)
      (T.Y.map (actF T.basis g)) F₃ := by
    show ArrAt (vecRep n) 2 w x₄.mem (x₄.regs (bZ K DC ZipW.pb)) _ F₃
    rw [z₂, em₄]
    exact ((arrAt_of_vecListAt hay₁).mono_mem fun b hb => by
      rw [hm₃ b (by omega), hm₂ b (by omega), em₂ b hb]).mono (by omega)
  wram_call ((ZipW.exec hw (x₄.comap (bZ K DC)) 2 2 (by omega) (by omega)
    (la := T.Y) (lb := T.Y.map (actF T.basis g)) (f := F₃) (by simp) z₃ hA₄ hB₄
    (hfit.of_le (by omega))).rename hZi) with y₄ ⟨⟨hZ₄, -⟩, hlo₄, hhi₄, hmem₄, -, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs (bZ K DC ZipW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨LZ, hLZ⟩ : ∃ p, y₄.regs (bZ K DC ZipW.res) = p := ⟨_, rfl⟩
  rw [hLZ, hF₄] at hZ₄
  rw [hF₄] at hlo₄ hhi₄
  have k₄ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q fun j => oZ j hq
  have hm₄ : ∀ b < F₃, y₄.mem b = y₃.mem b := fun b hb => by rw [hmem₄ b hb, em₄]
  have c₄ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → q ≠ lP → q ≠ lP2 → q ≠ frontier →
      y₄.regs q = x₂.regs q := fun q hq h₁ h₂ h₃ => by
    rw [k₄ q hq, kx₄ q hq h₂ h₃, c₃ q hq h₁ h₃]
  have y₄eP : y₄.regs eP = F₁ := by
    rw [c₄ eP (by simp) (by simp) (by simp) (by simp), x₂eP]
  have y₄beta : y₄.regs beta = radix w := by
    rw [c₄ beta (by simp) (by simp) (by simp) (by simp), x₂beta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [c₄ half (by simp) (by simp) (by simp) (by simp), x₂half]
  -- 5. the pair cosets
  wram_exec [hLZ, hF₄, y₄eP, y₄beta, y₄half]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have e₁ : x₅.regs (bC K DC MapW.pa) = LZ := by subst hx₅; wram_simp
  have e₂ : x₅.regs (bC K DC MapW.pe) = F₁ := by subst hx₅; wram_simp
  have e₃ : x₅.regs (bC K DC MapW.beta) = radix w := by subst hx₅; wram_simp
  have e₄ : x₅.regs (bC K DC MapW.half) = w / 2 := by subst hx₅; wram_simp
  have e₅ : x₅.regs (bC K DC MapW.frontier) = F₄ := by subst hx₅; wram_simp
  have kx₅ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → q ≠ lZ → q ≠ frontier →
      x₅.regs q = y₄.regs q := by
    intro q hq h₁ h₂
    obtain ⟨_, _, _, _, _, _⟩ := nC q hq
    subst hx₅; wram_simp
  have hE₅ : (tabDimRep n n' n).At w (x₅.comap (bC K DC)).mem
      ((x₅.comap (bC K DC)).regs MapW.pe) T F₄ := by
    show (tabDimRep n n' n).At w x₅.mem (x₅.regs (bC K DC MapW.pe)) T F₄
    rw [e₂, em₅]
    exact (tabDimRep n n' n).mono ((tabDimRep n n' n).mono_mem hE₂' fun b hb => by
      rw [hm₄ b (by omega), hm₃ b (by omega), hm₂ b hb]) (by omega)
  have hL₅ : ArrAt (pairRep (vecRep n) (vecRep n)) 1 w (x₅.comap (bC K DC)).mem
      ((x₅.comap (bC K DC)).regs MapW.pa) (T.Y.zip (T.Y.map (actF T.basis g))) F₄ := by
    show ArrAt (pairRep (vecRep n) (vecRep n)) 1 w x₅.mem (x₅.regs (bC K DC MapW.pa)) _ F₄
    rw [e₁, em₅]; exact hZ₄
  wram_call ((MapW.exec CC 1 1 (by omega) (by omega) (by omega) hw (x₅.comap (bC K DC))
    (e := T) (l := T.Y.zip (T.Y.map (actF T.basis g))) (f := F₄) e₃ e₄ e₅ hE₅ hL₅
    (hfit.of_le (by omega))).rename hCi) with y₅ ⟨⟨hC₅, -⟩, hlo₅, hhi₅, hmem₅, -, hout₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs (bC K DC MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨LC, hLC⟩ : ∃ p, y₅.regs (bC K DC MapW.res) = p := ⟨_, rfl⟩
  rw [hLC, hF₅, hLCe] at hC₅
  rw [hF₅] at hlo₅ hhi₅
  have k₅ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → y₅.regs q = x₅.regs q :=
    fun q hq => hout₅ q fun j => oC j hq
  have hm₅ : ∀ b < F₄, y₅.mem b = y₄.mem b := fun b hb => by rw [hmem₅ b hb, em₅]
  have c₅ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → q ≠ lP → q ≠ lP2 → q ≠ lZ →
      q ≠ frontier → y₅.regs q = x₂.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [k₅ q hq, kx₅ q hq h₃ h₄, c₄ q hq h₁ h₂ h₄]
  have y₅lP : y₅.regs lP = LP := by
    rw [k₅ lP (by simp), kx₅ lP (by simp) (by simp) (by simp), k₄ lP (by simp),
      kx₄ lP (by simp) (by simp) (by simp), k₃ lP (by simp), x₃lP]
  have y₅lP2 : y₅.regs lP2 = LP2 := by
    rw [k₅ lP2 (by simp), kx₅ lP2 (by simp) (by simp) (by simp), k₄ lP2 (by simp), x₄lP2]
  have y₅pG : y₅.regs pG = PG := by
    rw [c₅ pG (by simp) (by simp) (by simp) (by simp) (by simp), x₂pG]
  have y₅pG2 : y₅.regs pG2 = PG2 := by
    rw [c₅ pG2 (by simp) (by simp) (by simp) (by simp) (by simp), x₂pG2]
  have y₅beta : y₅.regs beta = radix w := by
    rw [c₅ beta (by simp) (by simp) (by simp) (by simp) (by simp), x₂beta]
  have y₅half : y₅.regs half = w / 2 := by
    rw [c₅ half (by simp) (by simp) (by simp) (by simp) (by simp), x₂half]
  have hmx₅ : ∀ b < f, y₅.mem b = x.mem b := fun b hb => by
    rw [hm₅ b (by omega), hm₄ b (by omega), hm₃ b (by omega), hm₂ b (by omega),
      em₂ b (by omega), hm₁ b hb]
  -- 6. the gluing (Lemma 5)
  wram_exec [hLC, hF₅, y₅pG, y₅pG2, y₅lP, y₅lP2, y₅beta, y₅half]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  have r₁ : x₆.regs (bG K DC GlueW.GlueFoldW.pg) = PG := by subst hx₆; wram_simp
  have r₂ : x₆.regs (bG K DC GlueW.GlueFoldW.pg') = PG2 := by subst hx₆; wram_simp
  have r₃ : x₆.regs (bG K DC GlueW.GlueFoldW.pP) = LP := by subst hx₆; wram_simp
  have r₄ : x₆.regs (bG K DC GlueW.GlueFoldW.pP') = LP2 := by subst hx₆; wram_simp
  have r₅ : x₆.regs (bG K DC GlueW.GlueFoldW.pC) = LC := by subst hx₆; wram_simp
  have r₆ : x₆.regs (bG K DC GlueW.GlueFoldW.beta) = radix w := by subst hx₆; wram_simp
  have r₇ : x₆.regs (bG K DC GlueW.GlueFoldW.half) = w / 2 := by subst hx₆; wram_simp
  have r₈ : x₆.regs (bG K DC GlueW.GlueFoldW.frontier) = F₅ := by subst hx₆; wram_simp
  have kx₆ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → q ≠ lC → q ≠ frontier →
      x₆.regs q = y₅.regs q := by
    intro q hq h₁ h₂
    obtain ⟨_, _, _, _, _, _, _, _⟩ := nG q hq
    subst hx₆; wram_simp
  have hG₆ : MatAt w x₆.mem (x₆.regs (bG K DC GlueW.GlueFoldW.pg)) G F₅ := by
    rw [r₁, em₆]
    exact RatVec.matAt_mono (hG.mono_mem fun b hb => hmx₅ b hb) (by omega)
  have hG'₆ : MatAt w x₆.mem (x₆.regs (bG K DC GlueW.GlueFoldW.pg')) G' F₅ := by
    rw [r₂, em₆]
    exact RatVec.matAt_mono (hG'.mono_mem fun b hb => hmx₅ b hb) (by omega)
  have hPs₆ : DichotomyW.VecListListAt w x₆.mem (x₆.regs (bG K DC GlueW.GlueFoldW.pP))
      (List.ofFn (candP T)) F₅ := by
    rw [r₃, em₆]
    exact vecListListAt_of_pieces ((hP₂.mono_mem fun b hb => by
      rw [hm₅ b (by omega), hm₄ b (by omega), hm₃ b hb]).mono (by omega))
  have hPs'₆ : DichotomyW.VecListListAt w x₆.mem (x₆.regs (bG K DC GlueW.GlueFoldW.pP'))
      (List.ofFn (candP' T g)) F₅ := by
    rw [r₄, em₆]
    exact vecListListAt_of_pieces ((hP₃.mono_mem fun b hb => by
      rw [hm₅ b (by omega), hm₄ b hb]).mono (by omega))
  have hCs₆ : GlueW.OptCosetListAt w x₆.mem (x₆.regs (bG K DC GlueW.GlueFoldW.pC))
      (List.ofFn (candC T g)) F₅ := by
    rw [r₅, em₆]
    exact optCosetListAt_iff.2 hC₅
  wram_call (GlueW.GlueFoldW.exec_rename K (bG K DC) hGi hw x₆ (G := G) (G' := G')
    (k := T.Y.length) (P := candP T) (P' := candP' T g) (C := candC T g) (f := F₅) hGp hGp'
    r₆ r₇ r₈ hG₆ hG'₆ hPs₆ hPs'₆ hCs₆ (hfit.of_le (by omega)))
    with y₆ ⟨hR₆, hlo₆, hhi₆, hmem₆, -, hout₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs (bG K DC GlueW.GlueFoldW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨GR, hGR⟩ : ∃ p, y₆.regs (bG K DC GlueW.GlueFoldW.res) = p := ⟨_, rfl⟩
  rw [hGR, hF₆] at hR₆
  rw [hF₆] at hlo₆ hhi₆
  have k₆ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → y₆.regs q = x₆.regs q :=
    fun q hq => hout₆ q fun j => oG j hq
  have hm₆ : ∀ b < F₅, y₆.mem b = y₅.mem b := fun b hb => by rw [hmem₆ b hb, em₆]
  have c₆ : ∀ q : Fin (zone K DC + 40), zone K DC ≤ (q : ℕ) → q ≠ lP → q ≠ lP2 → q ≠ lZ →
      q ≠ lC → q ≠ frontier → y₆.regs q = x₂.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [k₆ q hq, kx₆ q hq h₄ h₅, c₅ q hq h₁ h₂ h₃ h₅]
  have y₆eqf : y₆.regs eqf = EQ := by
    rw [c₆ eqf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₂eqf]
  have y₆zero : y₆.regs zero = 0 := by
    rw [c₆ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₂zero]
  have y₆one : y₆.regs one = 1 := by
    rw [c₆ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₂one]
  have y₆two : y₆.regs two = 2 := by
    rw [c₆ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₂two]
  have y₆pe : y₆.regs pe = PE := by
    rw [c₆ pe (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₂pe]
  have y₆pin : y₆.regs pin = PI := by
    rw [c₆ pin (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₂pin]
  have y₆beta : y₆.regs beta = radix w := by
    rw [c₆ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₂beta]
  have y₆half : y₆.regs half = w / 2 := by
    rw [c₆ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₂half]
  have hmx : ∀ b < f, y₆.mem b = x.mem b := fun b hb => by
    rw [hm₆ b (by omega), hmx₅ b hb]
  have hcand := asmTabLeafCand_eq PF MO (LatticeCoW.hermiteOf O) G G' T g
  -- 7. the answer
  by_cases hc : (T.Y.map (T.act g)).toFinset = T.Z.toFinset
  · rw [ite_eq_left hc] at heq₁ hcand
    rw [heq₁] at y₆eqf
    wram_exec [hF₆, hGR, y₆eqf, y₆zero, y₆one]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun b hb => by wram_simp; exact hmx b hb, fun q hq => ?_⟩
    · rw [Option.isSome_some, ite_eq_left rfl]; wram_simp
    · rw [← Option.some.inj hb, hcand]; wram_simp; exact hR₆
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; rw [y₆pe, hPE]
      · wram_simp; rw [y₆pin, hPI]
      · wram_simp; rw [y₆beta, hbeta]
      · wram_simp; rw [y₆half, hhalf]
  · rw [ite_eq_right hc] at heq₁ hcand
    rw [heq₁] at y₆eqf
    have g1 : Fits w (F₆ + 1) := hfit.of_le (by omega)
    have g2 : Fits w (F₆ + 2) := hfit.of_le (by omega)
    wram_exec [hF₆, hGR, y₆eqf, y₆zero, y₆one, y₆two]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun b hb => by wram_simp; exact hmx b hb, fun q hq => ?_⟩
    · rw [Option.isSome_some, ite_eq_left rfl]; wram_simp
    · rw [← Option.some.inj hb, hcand]
      exact ⟨by wram_simp; omega, by wram_simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; rw [y₆pe, hPE]
      · wram_simp; rw [y₆pin, hPI]
      · wram_simp; rw [y₆beta, hbeta]
      · wram_simp; rw [y₆half, hhalf]

end CandW

/-- The code data of the leaf candidate. -/
def candData {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (DC : ElemData) : ElemData :=
  ⟨CandW.zone K DC + 40, CandW.program K DC, CandW.pe, CandW.pin, CandW.beta, CandW.half,
    CandW.frontier, CandW.res, CandW.ok⟩

/-- **The leaf candidate as an element routine** of `MapW` (`CandW.exec`): in the environment
`[→G, →G', →T]` (`leafEnvRep`), the label map `g` (`glRep`) gives
`asmTabLeafCand PF MO (hermiteOf O) G G' T g` (`optCosetRep`), for positive definite `G`, `G'` and
a routine `CC` of the pair cosets. -/
def candCode {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) {DC : ElemData}
    (CC : ElemCode DC (tabDimRep n n' n) (pairRep (vecRep n) (vecRep n)) (optCosetRep n n')
      fun T yz => some (T.getC yz.1 yz.2))
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'}
    (hGp : G.PosDef) (hGp' : G'.PosDef) :
    ElemCode (candData K DC) (leafEnvRep G G' T) (glRep T.w) (optCosetRep n n')
      (fun _ g => some (asmTabLeafCand PF MO (LatticeCoW.hermiteOf O) G G' T g)) where
  roles_nodup := by simp [candData, Fin.ext_iff]
  time := fun w _ g => CandW.time K CC w G G' T g
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    CandW.exec K CC hw x hGp hGp' hbeta hhalf hf he ha hfit

end AsmPhaseW

end SingleExponentialLIP.WordRAM
