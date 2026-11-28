import SingleExponentialLIP.WordRAM.Machine.Step5Tuples4

/-!
# Step 5 of `Shell_D`: the data of a frame for the tuple phase on the word RAM

On entering the tuple phase of Step 5 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* (§3.3, "Spanning stars"), the word-RAM tuple loop
(`WordRAM/Machine/Step5Tuples3.lean`) reads the data of the frame `CtxAt`
(`WordRAM/Machine/Step5Tuples2.lean`): the canonical indices of the eligible target pivots `Z'`,
the radices of the tuple indices, the source stars, the integral basis `spanBasis H X'`, the source
basis `projBasis H G (spanBasis H X) (starsOfF G X ρ s zs)` of the star lattice requests (Lemma 1),
the source records `pivotRecordsF X zs`, the singleton records of `X'` and the number of tuples.

This file computes them: `CtxW.program K` (a function of the cited codes `K` only) and
`CtxW.exec`, the contract `CtxSpec` of `WordRAM/Machine/Step5Tuples4.lean`; `ctxData K` and
`ctxSpec K G G'` package them.

## Programs

On `48 + zoneX K` registers: the program's own registers `0, …, 47` and the bank `48, …` of the
called routines: `CanonW` (`canon1`), `RadixW` (`radix1`), `StarsW` (`stars1`, the source stars from
the indices of the pivots in `X` kept in the frame), `SpanBasisW` (`span1`, on `X'` and on `X`, with
the cited normal form), `ProjBasisW` (`proj1`), `SingletonsW` (`sing1`) and `PivRecsW` (`piv1`).
The eight-cell record is written last, at the frontier after all calls.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

namespace CtxW

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- The size of the bank of the called programs. -/
abbrev zoneX (K : GlueW.GlueCodes PF MO O) : ℕ := K.CH.r + 300

/-- The bank of a called program of `k` registers (registers `48, …`). -/
def bnk (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneX K) : Fin k → Fin (48 + zoneX K) :=
  fun q => Fin.natAdd 48 (Fin.castLE h q)

theorem bnk_injective (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneX K) :
    (bnk K h).Injective := fun a b e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  exact Fin.ext (by omega)

theorem bnk_ne (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneX K) (q : Fin k)
    {j : Fin (48 + zoneX K)} (hj : j.val < 48) : bnk K h q ≠ j := fun e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  omega

/-- The bank of `CanonW`. -/
def bCan (K : GlueW.GlueCodes PF MO O) : Fin 100 → Fin (48 + zoneX K) :=
  bnk K (by unfold zoneX; omega)
/-- The bank of `RadixW`. -/
def bRad (K : GlueW.GlueCodes PF MO O) : Fin 10 → Fin (48 + zoneX K) :=
  bnk K (by unfold zoneX; omega)
/-- The bank of `StarsW`. -/
def bSt (K : GlueW.GlueCodes PF MO O) : Fin 120 → Fin (48 + zoneX K) :=
  bnk K (by unfold zoneX; omega)
/-- The bank of `SpanBasisW`. -/
def bSp (K : GlueW.GlueCodes PF MO O) : Fin (K.CH.r + 170) → Fin (48 + zoneX K) :=
  bnk K (by unfold zoneX; omega)
/-- The bank of `ProjBasisW`. -/
def bPj (K : GlueW.GlueCodes PF MO O) : Fin (K.CH.r + 200) → Fin (48 + zoneX K) :=
  bnk K (by unfold zoneX; omega)
/-- The bank of `SingletonsW`. -/
def bSg (K : GlueW.GlueCodes PF MO O) : Fin 16 → Fin (48 + zoneX K) :=
  bnk K (by unfold zoneX; omega)
/-- The bank of `PivRecsW`. -/
def bPv (K : GlueW.GlueCodes PF MO O) : Fin 20 → Fin (48 + zoneX K) :=
  bnk K (by unfold zoneX; omega)

theorem bCan_injective (K : GlueW.GlueCodes PF MO O) : (bCan K).Injective := bnk_injective K _
theorem bRad_injective (K : GlueW.GlueCodes PF MO O) : (bRad K).Injective := bnk_injective K _
theorem bSt_injective (K : GlueW.GlueCodes PF MO O) : (bSt K).Injective := bnk_injective K _
theorem bSp_injective (K : GlueW.GlueCodes PF MO O) : (bSp K).Injective := bnk_injective K _
theorem bPj_injective (K : GlueW.GlueCodes PF MO O) : (bPj K).Injective := bnk_injective K _
theorem bSg_injective (K : GlueW.GlueCodes PF MO O) : (bSg K).Injective := bnk_injective K _
theorem bPv_injective (K : GlueW.GlueCodes PF MO O) : (bPv K).Injective := bnk_injective K _
theorem bCan_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 100) {j : Fin (48 + zoneX K)}
    (hj : j.val < 48) : bCan K q ≠ j := bnk_ne K _ q hj
theorem bRad_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 10) {j : Fin (48 + zoneX K)}
    (hj : j.val < 48) : bRad K q ≠ j := bnk_ne K _ q hj
theorem bSt_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 120) {j : Fin (48 + zoneX K)}
    (hj : j.val < 48) : bSt K q ≠ j := bnk_ne K _ q hj
theorem bSp_ne (K : GlueW.GlueCodes PF MO O) (q : Fin (K.CH.r + 170)) {j : Fin (48 + zoneX K)}
    (hj : j.val < 48) : bSp K q ≠ j := bnk_ne K _ q hj
theorem bPj_ne (K : GlueW.GlueCodes PF MO O) (q : Fin (K.CH.r + 200)) {j : Fin (48 + zoneX K)}
    (hj : j.val < 48) : bPj K q ≠ j := bnk_ne K _ q hj
theorem bSg_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 16) {j : Fin (48 + zoneX K)}
    (hj : j.val < 48) : bSg K q ≠ j := bnk_ne K _ q hj
theorem bPv_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 20) {j : Fin (48 + zoneX K)}
    (hj : j.val < 48) : bPv K q ≠ j := bnk_ne K _ q hj

/-- Input: the frame. -/
abbrev pfr {z : ℕ} : Fin (48 + z) := ⟨0, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (48 + z) := ⟨1, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (48 + z) := ⟨2, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (48 + z) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (48 + z) := ⟨4, by omega⟩
/-- Output: the address of the data. -/
abbrev res {z : ℕ} : Fin (48 + z) := ⟨5, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (48 + z) := ⟨6, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (48 + z) := ⟨7, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (48 + z) := ⟨8, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (48 + z) := ⟨9, by omega⟩
/-- The points `X`. -/
abbrev pX {z : ℕ} : Fin (48 + z) := ⟨10, by omega⟩
/-- The points `X'`. -/
abbrev pX2 {z : ℕ} : Fin (48 + z) := ⟨11, by omega⟩
/-- The pivots `zs`. -/
abbrev pzs {z : ℕ} : Fin (48 + z) := ⟨12, by omega⟩
/-- The correlation table of `X`. -/
abbrev pT {z : ℕ} : Fin (48 + z) := ⟨13, by omega⟩
/-- The threshold of `X`. -/
abbrev ps {z : ℕ} : Fin (48 + z) := ⟨14, by omega⟩
/-- The eligible target pivots `Z'`. -/
abbrev pZ {z : ℕ} : Fin (48 + z) := ⟨15, by omega⟩
/-- The indices of the pivots in `X`. -/
abbrev pI {z : ℕ} : Fin (48 + z) := ⟨16, by omega⟩
/-- `|Z'|`. -/
abbrev nn {z : ℕ} : Fin (48 + z) := ⟨17, by omega⟩
/-- `|zs|`. -/
abbrev kk {z : ℕ} : Fin (48 + z) := ⟨18, by omega⟩
/-- The canonical indices. -/
abbrev pcl {z : ℕ} : Fin (48 + z) := ⟨20, by omega⟩
/-- The radices. -/
abbrev prad {z : ℕ} : Fin (48 + z) := ⟨21, by omega⟩
/-- The source stars. -/
abbrev psL {z : ℕ} : Fin (48 + z) := ⟨22, by omega⟩
/-- Their concatenation. -/
abbrev psC {z : ℕ} : Fin (48 + z) := ⟨23, by omega⟩
/-- `spanBasis H X'`. -/
abbrev pspX2 {z : ℕ} : Fin (48 + z) := ⟨24, by omega⟩
/-- `spanBasis H X`. -/
abbrev pspX {z : ℕ} : Fin (48 + z) := ⟨25, by omega⟩
/-- The matrix `G`. -/
abbrev pG {z : ℕ} : Fin (48 + z) := ⟨19, by omega⟩
/-- The source basis of the star lattice requests. -/
abbrev pB {z : ℕ} : Fin (48 + z) := ⟨26, by omega⟩
/-- The singleton records of `X`. -/
abbrev psX {z : ℕ} : Fin (48 + z) := ⟨27, by omega⟩
/-- The source records. -/
abbrev precX {z : ℕ} : Fin (48 + z) := ⟨28, by omega⟩
/-- The singleton records of `X'`. -/
abbrev psX2 {z : ℕ} : Fin (48 + z) := ⟨29, by omega⟩
/-- Scratch. -/
abbrev tc {z : ℕ} : Fin (48 + z) := ⟨30, by omega⟩

/-! ### The called routines -/

/-- **The canonical indices** (`CanonW`) of the list at `pZ`; result in `pcl`. -/
def canon1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneX K) :=
  .seq (.op (.copy (bCan K CanonW.pz) pZ)) <|
  .seq (.op (.copy (bCan K CanonW.beta) beta)) <|
  .seq (.op (.copy (bCan K CanonW.frontier) frontier)) <|
  .seq (CanonW.program.rename (bCan K)) <|
  .seq (.op (.copy pcl (bCan K CanonW.res))) <|
  .op (.copy frontier (bCan K CanonW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The canonical indices on the word RAM** (`canon1`). -/
theorem canon1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneX K))
    {k : ℕ} {Z : List (Fin k → ℚ)} {f ℓ : ℕ} (hbeta : x.regs beta = radix w)
    (hf : x.regs frontier = f) (hZ : VecListAt w x.mem (x.regs pZ) Z.get f)
    (hZd : ∀ v ∈ Z, ∀ i, ratDigits w (v i) ≤ ℓ) (hfit : Fits w (f + Z.length + ShellW.VecEqW.alloc ℓ)) :
    ∃ y, ExecWithin w (canon1 K) x y (CanonW.time k Z.length ℓ + 5) ∧
      WordsAt y.mem (y.regs pcl) (canonF Z) (y.regs frontier) ∧
      y.regs frontier = f + Z.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneX K), q.val < 48 → q ≠ pcl → q ≠ frontier → y.regs q = x.regs q := by
  have hinj := bCan_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pZ = p := ⟨_, rfl⟩
  rw [hP1] at hZ
  unfold canon1
  wram_exec [hP1, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bCan K CanonW.pz) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bCan K CanonW.beta) = radix w := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bCan K CanonW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bCan_ne K CanonW.pz hq
    have n₂ := bCan_ne K CanonW.beta hq
    have n₃ := bCan_ne K CanonW.frontier hq
    subst hx₁; wram_simp
  wram_call (CanonW.exec hw (x₁.comap (bCan K)) (Z := Z) (f := f) (ℓ := ℓ) a₂ a₃
    (by show VecListAt w x₁.mem (x₁.regs (bCan K CanonW.pz)) Z.get f
        rw [a₁, em₁]; exact hZ) hZd hfit)
    renamed (bCan_injective K) with y₁ ⟨⟨hres₁, hF₁, hW₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs (bCan K CanonW.res) = f := hres₁
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bCan K CanonW.frontier) = F := ⟨_, rfl⟩
  have hF₁' : F₁ = f + Z.length := hF₁r ▸ hF₁
  have hfr₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bCan_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁', hF₁r]
  refine ⟨by wram_simp; rw [hF₁']; exact hW₁, by wram_simp; exact hF₁',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The radices** (`RadixW`) for `N` in `nn` and `k` in `kk`; result in `prad`. -/
def radix1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneX K) :=
  .seq (.op (.copy (bRad K RadixW.nn) nn)) <|
  .seq (.op (.copy (bRad K RadixW.kk) kk)) <|
  .seq (.op (.copy (bRad K RadixW.frontier) frontier)) <|
  .seq (RadixW.program.rename (bRad K)) <|
  .seq (.op (.copy prad (bRad K RadixW.res))) <|
  .op (.copy frontier (bRad K RadixW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The radices on the word RAM** (`radix1`). -/
theorem radix1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (x : Data (48 + zoneX K))
    {N k f : ℕ} (hnn : x.regs nn = N) (hkk : x.regs kk = k) (hf : x.regs frontier = f)
    (hfit : Fits w (f + k + max (N.descFactorial k) 1 + N + 1)) :
    ∃ y, ExecWithin w (radix1 K) x y (RadixW.time k + 5) ∧
      WordsAt y.mem (y.regs prad) ((List.range (k + 1)).map (radF N k)) (y.regs frontier) ∧
      y.regs frontier = f + k + 1 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneX K), q.val < 48 → q ≠ prad → q ≠ frontier → y.regs q = x.regs q := by
  have hinj := bRad_injective K
  unfold radix1
  wram_exec [hnn, hkk, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bRad K RadixW.nn) = N := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bRad K RadixW.kk) = k := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bRad K RadixW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bRad_ne K RadixW.nn hq
    have n₂ := bRad_ne K RadixW.kk hq
    have n₃ := bRad_ne K RadixW.frontier hq
    subst hx₁; wram_simp
  wram_call (RadixW.exec (x₁.comap (bRad K)) (N := N) (k := k) (f := f) a₁ a₂ a₃ hfit)
    renamed (bRad_injective K) with y₁ ⟨⟨hres₁, hF₁, hW₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs (bRad K RadixW.res) = f := hres₁
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bRad K RadixW.frontier) = F := ⟨_, rfl⟩
  have hF₁' : F₁ = f + k + 1 := hF₁r ▸ hF₁
  have hfr₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bRad_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁', hF₁r]
  refine ⟨by wram_simp; rw [hF₁']; exact hW₁, by wram_simp; exact hF₁',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The source stars** (`StarsW`) of the pivots of indices `I` (at `pI`, `|I|` in `kk`) in the
points at `pX`, with the table at `pT` and the threshold at `ps`; results in `psL`, `psC`. -/
def stars1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneX K) :=
  .seq (.op (.copy (bSt K StarsW.pv) pX)) <| .seq (.op (.copy (bSt K StarsW.pt) pT)) <|
  .seq (.op (.copy (bSt K StarsW.ps) ps)) <| .seq (.op (.copy (bSt K StarsW.pidx) pI)) <|
  .seq (.op (.copy (bSt K StarsW.kk) kk)) <| .seq (.op (.copy (bSt K StarsW.beta) beta)) <|
  .seq (.op (.copy (bSt K StarsW.frontier) frontier)) <|
  .seq (StarsW.program.rename (bSt K)) <|
  .seq (.op (.copy psL (bSt K StarsW.resL))) <| .seq (.op (.copy psC (bSt K StarsW.resC))) <|
  .op (.copy frontier (bSt K StarsW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- **The source stars on the word RAM** (`stars1`). -/
theorem stars1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneX K))
    {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ} {I : List ℕ} {f ℓ L : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hX : VecListAt w x.mem (x.regs pX) X.get f)
    (hT : RatTableAt w x.mem (x.regs pT) (ShellW.corrTable G X rho2) f)
    (hs : RatAt w x.mem (x.regs ps) s f) (hI : WordsAt x.mem (x.regs pI) I f)
    (hkk : x.regs kk = I.length) (hIX : ∀ j ∈ I, j < X.length)
    (hXd : ∀ v ∈ X, ∀ k, ratDigits w (v k) ≤ ℓ) (hsd : ratDigits w s ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + StarsW.alloc X.length I.length ℓ L)) :
    ∃ y, ExecWithin w (stars1 K) x y (StarsW.time n X.length I.length ℓ L + 10) ∧
      DichotomyW.VecListListAt w y.mem (y.regs psL)
        ((StarsW.pivs X I).map (starF G X rho2 s)) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs psC) (starsOfF G X rho2 s (StarsW.pivs X I)).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + StarsW.alloc X.length I.length ℓ L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneX K), q.val < 48 → q ≠ psL → q ≠ psC → q ≠ frontier →
        y.regs q = x.regs q := by
  have hinj := bSt_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pX = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs pI = p := ⟨_, rfl⟩
  rw [hP1] at hX
  rw [hP2] at hT
  rw [hP3] at hs
  rw [hP4] at hI
  unfold stars1
  wram_exec [hP1, hP2, hP3, hP4, hkk, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSt K StarsW.pv) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSt K StarsW.pt) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bSt K StarsW.ps) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bSt K StarsW.pidx) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bSt K StarsW.kk) = I.length := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bSt K StarsW.beta) = radix w := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bSt K StarsW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSt_ne K StarsW.pv hq
    have n₂ := bSt_ne K StarsW.pt hq
    have n₃ := bSt_ne K StarsW.ps hq
    have n₄ := bSt_ne K StarsW.pidx hq
    have n₅ := bSt_ne K StarsW.kk hq
    have n₆ := bSt_ne K StarsW.beta hq
    have n₇ := bSt_ne K StarsW.frontier hq
    subst hx₁; wram_simp
  wram_call (StarsW.exec hw (x₁.comap (bSt K)) (G := G) (X := X) (rho2 := rho2) (s' := s)
      (I := I) (f := f) (ℓ := ℓ) (L := L) a₆ a₇
      (by show VecListAt w x₁.mem (x₁.regs (bSt K StarsW.pv)) X.get f
          rw [a₁, em₁]; exact hX)
      (by show RatTableAt w x₁.mem (x₁.regs (bSt K StarsW.pt)) (ShellW.corrTable G X rho2) f
          rw [a₂, em₁]; exact hT)
      (by show RatAt w x₁.mem (x₁.regs (bSt K StarsW.ps)) s f
          rw [a₃, em₁]; exact hs)
      (by show WordsAt x₁.mem (x₁.regs (bSt K StarsW.pidx)) I f
          rw [a₄, em₁]; exact hI)
      a₅ hIX hXd hsd hTd hfit)
    renamed (bSt_injective K) with y₁ ⟨⟨hL₁, hC₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨PL, hPL⟩ : ∃ p, y₁.regs (bSt K StarsW.resL) = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, y₁.regs (bSt K StarsW.resC) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSt K StarsW.frontier) = F := ⟨_, rfl⟩
  have hL₁' : DichotomyW.VecListListAt w y₁.mem PL ((StarsW.pivs X I).map (starF G X rho2 s))
      F₁ := by have := hL₁; rw [← hPL, ← hF₁r]; exact this
  have hC₁' : VecListAt w y₁.mem PC (starsOfF G X rho2 s (StarsW.pivs X I)).get F₁ := by
    have := hC₁; rw [← hPC, ← hF₁r]; exact this
  have hF0' : f ≤ F₁ := hF₁r ▸ hF0₁
  have hF1' : F₁ ≤ f + StarsW.alloc X.length I.length ℓ L := hF₁r ▸ hF1₁
  have hfr₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSt_ne K j hq).trans (g₁ q hq)
  wram_exec [hPL, hPC, hF₁r]
  refine ⟨by wram_simp; exact hL₁', by wram_simp; exact hC₁', by wram_simp; exact hF0',
    by wram_simp; exact hF1', fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ e₃ => by wram_simp; exact hfr₁ q hq⟩

/-- **The integral basis of the span** (`SpanBasisW`, with the cited normal form) of the list at
`pin`; result in `pout`. -/
def span1 (K : GlueW.GlueCodes PF MO O) (pin pout : Fin (48 + zoneX K)) :
    Code .standard (48 + zoneX K) :=
  .seq (.op (.copy (bSp K (SpanBasisW.pv K.CH)) pin)) <|
  .seq (.op (.copy (bSp K (SpanBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bSp K (SpanBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bSp K (SpanBasisW.frontier K.CH)) frontier)) <|
  .seq ((SpanBasisW.program K.CH).rename (bSp K)) <|
  .seq (.op (.copy pout (bSp K (SpanBasisW.res K.CH)))) <|
  .op (.copy frontier (bSp K (SpanBasisW.frontier K.CH)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The integral basis of the span on the word RAM** (`span1`). -/
theorem span1_exec (K : GlueW.GlueCodes PF MO O) (pin pout : Fin (48 + zoneX K))
    (hin : pin.val < 48) (hout : pout.val < 48) (hne : pout ≠ frontier) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (48 + zoneX K)) {k : ℕ} {B : List (Vec k)} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hB : VecListAt w x.mem (x.regs pin) B.get f) (hfit : Fits w (f + SpanBasisW.alloc K.CH B)) :
    ∃ y, ExecWithin w (span1 K pin pout) x y (SpanBasisW.time K.CH B + 7) ∧
      VecListAt w y.mem (y.regs pout) (spanBasis (LatticeCoW.hermiteOf O) B).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + SpanBasisW.alloc K.CH B ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneX K), q.val < 48 → q ≠ pout → q ≠ frontier → y.regs q = x.regs q := by
  have hinj := bSp_injective K
  have u₁ : ((SpanBasisW.pv K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 150 := rfl
  have u₂ : ((SpanBasisW.beta K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 151 := rfl
  have u₃ : ((SpanBasisW.half K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 152 := rfl
  have u₄ : ((SpanBasisW.frontier K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 153 := rfl
  have u₅ : ((SpanBasisW.res K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 154 := rfl
  have o₁ : ∀ q, bSp K q ≠ pin := fun q => bSp_ne K q hin
  have o₂ : ∀ q, bSp K q ≠ pout := fun q => bSp_ne K q hout
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hP1] at hB
  unfold span1
  wram_exec [hP1, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSp K (SpanBasisW.pv K.CH)) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSp K (SpanBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bSp K (SpanBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bSp K (SpanBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSp_ne K (SpanBasisW.pv K.CH) hq
    have n₂ := bSp_ne K (SpanBasisW.beta K.CH) hq
    have n₃ := bSp_ne K (SpanBasisW.half K.CH) hq
    have n₄ := bSp_ne K (SpanBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (SpanBasisW.exec K.CH hw (x₁.comap (bSp K)) (B := B) (f := f) a₂ a₃ a₄
      (by show VecListAt w x₁.mem (x₁.regs (bSp K (SpanBasisW.pv K.CH))) B.get f
          rw [a₁, em₁]; exact hB) hfit)
    renamed (bSp_injective K) with y₁ ⟨⟨hV₁, -, -, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨PV, hPV⟩ : ∃ p, y₁.regs (bSp K (SpanBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSp K (SpanBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem PV (spanBasis (LatticeCoW.hermiteOf O) B).get F₁ := by
    have := hV₁; rw [← hPV, ← hF₁r]; exact this
  have hF0' : f ≤ F₁ := hF₁r ▸ hF0₁
  have hF1' : F₁ ≤ f + SpanBasisW.alloc K.CH B := hF₁r ▸ hF1₁
  have hfr₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSp_ne K j hq).trans (g₁ q hq)
  wram_exec [hPV, hF₁r]
  refine ⟨by wram_simp; exact hV₁', by wram_simp; exact hF0', by wram_simp; exact hF1',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The source basis** (`ProjBasisW`, Lemma 1) for `G` at `pG`, the basis at `pspX` and the
stars at `psC`; result in `pB`. -/
def proj1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneX K) :=
  .seq (.op (.copy (bPj K (ProjBasisW.pg K.CH)) pG)) <|
  .seq (.op (.copy (bPj K (ProjBasisW.pb K.CH)) pspX)) <|
  .seq (.op (.copy (bPj K (ProjBasisW.pw K.CH)) psC)) <|
  .seq (.op (.copy (bPj K (ProjBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bPj K (ProjBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bPj K (ProjBasisW.frontier K.CH)) frontier)) <|
  .seq ((ProjBasisW.program K.CH).rename (bPj K)) <|
  .seq (.op (.copy pB (bPj K (ProjBasisW.res K.CH)))) <|
  .op (.copy frontier (bPj K (ProjBasisW.frontier K.CH)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The source basis on the word RAM** (`proj1`, `projBasis`, Lemma 1). -/
theorem proj1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneX K))
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pG) G f) (hpb : VecListAt w x.mem (x.regs pspX) B.get f)
    (hpw : VecListAt w x.mem (x.regs psC) W.get f)
    (hfit : Fits w (f + LatticeCoW.quotCost K.CH G B W)) :
    ∃ y, ExecWithin w (proj1 K) x y (LatticeCoW.quotCost K.CH G B W + 8) ∧
      VecListAt w y.mem (y.regs pB) (projBasis (LatticeCoW.hermiteOf O) G B W).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + LatticeCoW.quotCost K.CH G B W ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneX K), q.val < 48 → q ≠ pB → q ≠ frontier → y.regs q = x.regs q := by
  have hT : LatticeCoW.quotCost K.CH G B W = ProjBasisW.time K.CH G B W (LatticeCoW.quotH G B W) +
      ProjBasisW.alloc K.CH G B W (LatticeCoW.quotH G B W) := rfl
  have hGH : ∀ i j, ht (G i j) ≤ LatticeCoW.quotH G B W := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hBH : ∀ b ∈ B, ∀ j, ht (b j) ≤ LatticeCoW.quotH G B W := fun b hb j =>
    ((htPts_le_iff.1 le_rfl) b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hWH : ∀ v ∈ W, ∀ j, ht (v j) ≤ LatticeCoW.quotH G B W := fun v hv j =>
    ((htPts_le_iff.1 le_rfl) v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hinj := bPj_injective K
  have u₁ : ((ProjBasisW.pg K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 170 := rfl
  have u₂ : ((ProjBasisW.pb K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 171 := rfl
  have u₃ : ((ProjBasisW.pw K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 172 := rfl
  have u₄ : ((ProjBasisW.beta K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 173 := rfl
  have u₅ : ((ProjBasisW.half K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 174 := rfl
  have u₆ : ((ProjBasisW.frontier K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 175 := rfl
  have u₇ : ((ProjBasisW.res K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 176 := rfl
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pG = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pspX = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs psC = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpb
  rw [hP3] at hpw
  unfold proj1
  wram_exec [hP1, hP2, hP3, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bPj K (ProjBasisW.pg K.CH)) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bPj K (ProjBasisW.pb K.CH)) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bPj K (ProjBasisW.pw K.CH)) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bPj K (ProjBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bPj K (ProjBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bPj K (ProjBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bPj_ne K (ProjBasisW.pg K.CH) hq
    have n₂ := bPj_ne K (ProjBasisW.pb K.CH) hq
    have n₃ := bPj_ne K (ProjBasisW.pw K.CH) hq
    have n₄ := bPj_ne K (ProjBasisW.beta K.CH) hq
    have n₅ := bPj_ne K (ProjBasisW.half K.CH) hq
    have n₆ := bPj_ne K (ProjBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (ProjBasisW.exec K.CH hw (x₁.comap (bPj K)) (G := G) (B := B) (W := W) (f := f)
      (H := LatticeCoW.quotH G B W) a₄ a₅ a₆
      (by show MatAt w x₁.mem (x₁.regs (bPj K (ProjBasisW.pg K.CH))) G f
          rw [a₁, em₁]; exact hpg)
      (by show VecListAt w x₁.mem (x₁.regs (bPj K (ProjBasisW.pb K.CH))) B.get f
          rw [a₂, em₁]; exact hpb)
      (by show VecListAt w x₁.mem (x₁.regs (bPj K (ProjBasisW.pw K.CH))) W.get f
          rw [a₃, em₁]; exact hpw)
      hGH hBH hWH (hfit.of_le (by rw [hT]; omega)))
    renamed (bPj_injective K) with y₁ ⟨⟨hV₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨PV, hPV⟩ : ∃ p, y₁.regs (bPj K (ProjBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bPj K (ProjBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem PV (projBasis (LatticeCoW.hermiteOf O) G B W).get F₁ := by
    have := hV₁; rw [← hPV, ← hF₁r]; exact this
  have hF0' : f ≤ F₁ := hF₁r ▸ hF0₁
  have hF1' : F₁ ≤ f + LatticeCoW.quotCost K.CH G B W := by
    have := hF₁r ▸ hF1₁; rw [hT]; omega
  have hfr₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bPj_ne K j hq).trans (g₁ q hq)
  wram_exec [hPV, hF₁r]
  refine ⟨by wram_simp; exact hV₁', by wram_simp; exact hF0', by wram_simp; exact hF1',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The singleton records** (`SingletonsW`) of the list at `pin`; result in `pout`. -/
def sing1 (K : GlueW.GlueCodes PF MO O) (pin pout : Fin (48 + zoneX K)) :
    Code .standard (48 + zoneX K) :=
  .seq (.op (.copy (bSg K ShellCoW.SingletonsW.px) pin)) <|
  .seq (.op (.copy (bSg K ShellCoW.SingletonsW.frontier) frontier)) <|
  .seq (ShellCoW.SingletonsW.program.rename (bSg K)) <|
  .seq (.op (.copy pout (bSg K ShellCoW.SingletonsW.res))) <|
  .op (.copy frontier (bSg K ShellCoW.SingletonsW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The singleton records on the word RAM** (`sing1`). -/
theorem sing1_exec (K : GlueW.GlueCodes PF MO O) (pin pout : Fin (48 + zoneX K))
    (hin : pin.val < 48) (hout : pout.val < 48) (hne : pout ≠ frontier) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (48 + zoneX K)) {k : ℕ} {X : List (Vec k)} {f : ℕ} (hf : x.regs frontier = f)
    (hX : VecListAt w x.mem (x.regs pin) X.get f)
    (hfit : Fits w (f + ShellCoW.SingletonsW.alloc X.length)) :
    ∃ y, ExecWithin w (sing1 K pin pout) x y (ShellCoW.SingletonsW.time X.length + 5) ∧
      ShellCoW.RecordListAt w y.mem (y.regs pout) (singletonRecords X) (y.regs frontier) ∧
      y.regs frontier = f + ShellCoW.SingletonsW.alloc X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneX K), q.val < 48 → q ≠ pout → q ≠ frontier → y.regs q = x.regs q := by
  have hinj := bSg_injective K
  have o₁ : ∀ q, bSg K q ≠ pin := fun q => bSg_ne K q hin
  have o₂ : ∀ q, bSg K q ≠ pout := fun q => bSg_ne K q hout
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hP1] at hX
  unfold sing1
  wram_exec [hP1, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSg K ShellCoW.SingletonsW.px) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSg K ShellCoW.SingletonsW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSg_ne K ShellCoW.SingletonsW.px hq
    have n₂ := bSg_ne K ShellCoW.SingletonsW.frontier hq
    subst hx₁; wram_simp
  wram_call (ShellCoW.SingletonsW.exec hw (x₁.comap (bSg K)) (X := X) (f := f) a₂
      (by show VecListAt w x₁.mem (x₁.regs (bSg K ShellCoW.SingletonsW.px)) X.get f
          rw [a₁, em₁]; exact hX) hfit)
    renamed (bSg_injective K) with y₁ ⟨⟨hres₁, hR₁, hF₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs (bSg K ShellCoW.SingletonsW.res) = f := hres₁
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSg K ShellCoW.SingletonsW.frontier) = F := ⟨_, rfl⟩
  have hR₁' : ShellCoW.RecordListAt w y₁.mem f (singletonRecords X) F₁ := by
    have := hR₁; rw [← hF₁r]; exact this
  have hF₁' : F₁ = f + ShellCoW.SingletonsW.alloc X.length := hF₁r ▸ hF₁
  have hfr₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSg_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁', hF₁r]
  refine ⟨by wram_simp; exact hR₁', by wram_simp; exact hF₁',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The source records** `S ++ markRecordsF 1 zs` (`PivRecsW`) of the records at `psX` and the
pivots at `pzs`; result in `precX`. -/
def piv1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneX K) :=
  .seq (.op (.copy (bPv K PivRecsW.psr) psX)) <|
  .seq (.op (.copy (bPv K PivRecsW.pz) pzs)) <|
  .seq (.op (.copy (bPv K PivRecsW.frontier) frontier)) <|
  .seq (PivRecsW.program.rename (bPv K)) <|
  .seq (.op (.copy precX (bPv K PivRecsW.res))) <|
  .op (.copy frontier (bPv K PivRecsW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The source records on the word RAM** (`piv1`). -/
theorem piv1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (x : Data (48 + zoneX K))
    {S : List (Record n)} {zs : List (Vec n)} {f : ℕ} (hf : x.regs frontier = f)
    (hS : ShellCoW.RecordListAt w x.mem (x.regs psX) S f)
    (hz : VecListAt w x.mem (x.regs pzs) zs.get f)
    (hfit : Fits w (f + 12 * (S.length + zs.length) + 8)) :
    ∃ y, ExecWithin w (piv1 K) x y (PivRecsW.time S.length zs.length + 5) ∧
      ShellCoW.RecordListAt w y.mem (y.regs precX) (S ++ markRecordsF 1 zs) (y.regs frontier) ∧
      y.regs frontier = f + PivRecsW.alloc S.length zs.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneX K), q.val < 48 → q ≠ precX → q ≠ frontier → y.regs q = x.regs q := by
  have hinj := bPv_injective K
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs psX = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pzs = p := ⟨_, rfl⟩
  rw [hPA] at hS
  rw [hPB] at hz
  unfold piv1
  wram_exec [hPA, hPB, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bPv K PivRecsW.psr) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bPv K PivRecsW.pz) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bPv K PivRecsW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bPv_ne K PivRecsW.psr hq
    have n₂ := bPv_ne K PivRecsW.pz hq
    have n₃ := bPv_ne K PivRecsW.frontier hq
    subst hx₁; wram_simp
  wram_call (PivRecsW.exec (x₁.comap (bPv K)) (S := S) (zs := zs) a₃
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bPv K PivRecsW.psr)) S f
        rw [a₁, em₁]; exact hS)
    (by show VecListAt w x₁.mem (x₁.regs (bPv K PivRecsW.pz)) zs.get f
        rw [a₂, em₁]; exact hz) hfit)
    renamed (bPv_injective K) with y₁ ⟨⟨hR₁, hF₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₁.regs (bPv K PivRecsW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bPv K PivRecsW.frontier) = F := ⟨_, rfl⟩
  rw [hPR, hF₁r] at hR₁
  rw [hF₁r] at hF₁
  have hfr₁ : ∀ q : Fin (48 + zoneX K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bPv_ne K j hq).trans (g₁ q hq)
  wram_exec [hPR, hF₁r]
  refine ⟨by wram_simp; exact hR₁, by wram_simp; exact hF₁,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-! ### The data of the frame -/

/-- A list is the list of its entries by index. -/
theorem map_range_getD_self (l : List (Vec n)) :
    (List.range l.length).map (fun e => l.getD e 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h₂

/-- **The indices of an index array** (`IdxArrAt`, from its cell `q + 1` on) as a word list: its
length, its range, and its pivots. -/
theorem idx_words {m : ℕ → ℕ} {q f : ℕ} {X Z : List (Vec n)} (h : Step5CoW.IdxArrAt m q X Z f) :
    WordsAt m (q + 1) ((List.range Z.length).map fun e => m (q + 1 + e)) f ∧
    ((List.range Z.length).map fun e => m (q + 1 + e)).length = Z.length ∧
    (∀ j ∈ (List.range Z.length).map (fun e => m (q + 1 + e)), j < X.length) ∧
    StarsW.pivs X ((List.range Z.length).map fun e => m (q + 1 + e)) = Z := by
  have hq := h.1
  refine ⟨⟨by simp; omega, fun a ha => ?_⟩, by simp, ?_, ?_⟩
  · simp only [List.length_map, List.length_range] at ha
    rw [List.getD_eq_getElem _ _ (by simpa using ha)]
    simp
  · intro j hj
    simp only [List.mem_map, List.mem_range] at hj
    obtain ⟨e, he, rfl⟩ := hj
    exact (TupStepW.idxArr_getD h he).1
  · rw [TupStepW.pivs_tix h (jsl := List.range Z.length) (fun e he => by simpa using he)]
    exact map_range_getD_self Z

/-- **The record of the data of the frame** at the frontier:
`[→cl, →rad, →stars, →spanX', →B, →recX, →singX', |jsF|]`, the last cell read from the radices. -/
def record {z : ℕ} : Code .standard (48 + z) := ram[
  res ← frontier; *res ← pcl;
  ta ← #1; ta ← res + ta; *ta ← prad; ta ← #2; ta ← res + ta; *ta ← psL;
  ta ← #3; ta ← res + ta; *ta ← pspX2; ta ← #4; ta ← res + ta; *ta ← pB;
  ta ← #5; ta ← res + ta; *ta ← precX; ta ← #6; ta ← res + ta; *ta ← psX2;
  tc ← *prad; ta ← #7; ta ← res + ta; *ta ← tc; ta ← #8; frontier ← res + ta ]

set_option maxHeartbeats 8000000 in
/-- The record of the data of the frame on the word RAM: the eight cells at `F`. -/
theorem record_exec {w z : ℕ} (x : Data (48 + z)) {F : ℕ} (hF : x.regs frontier = F)
    (hprad : x.regs prad < F) (hfit : Fits w (F + 8)) :
    ∃ y, ExecWithin w record x y 30 ∧ y.regs res = F ∧ y.regs frontier = F + 8 ∧
      y.mem F = x.regs pcl ∧ y.mem (F + 1) = x.regs prad ∧ y.mem (F + 2) = x.regs psL ∧
      y.mem (F + 3) = x.regs pspX2 ∧ y.mem (F + 4) = x.regs pB ∧
      y.mem (F + 5) = x.regs precX ∧ y.mem (F + 6) = x.regs psX2 ∧
      y.mem (F + 7) = x.mem (x.regs prad) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + z), q ≠ res → q ≠ frontier → q ≠ ta → q ≠ tc → y.regs q = x.regs q := by
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs prad = p := ⟨_, rfl⟩
  rw [hPR] at hprad ⊢
  have c8 : Fits w 8 := hfit.of_le (by omega)
  unfold record
  wram_exec [hF, hPR]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun a ha => by wram_simp, fun q h₁ h₂ h₃ h₄ => by wram_simp⟩

/-- **The data of the frame for the tuple phase**: the fields of the frame, the routines, and the
eight-cell record `[→cl, →rad, →stars, →spanX', →B, →recX, →singX', |jsF|]`. -/
def program (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneX K) := ram[
  one ← #1; zero ← #0;
  ta ← #1; ta ← pfr + ta; pX ← *ta; ta ← #2; ta ← pfr + ta; pX2 ← *ta;
  ta ← #5; ta ← pfr + ta; pzs ← *ta; ta ← #6; ta ← pfr + ta; pT ← *ta;
  ta ← #8; ta ← pfr + ta; ps ← *ta; ta ← #10; ta ← pfr + ta; pZ ← *ta;
  ta ← #11; ta ← pfr + ta; pI ← *ta; pI ← pI + one;
  nn ← *pZ; kk ← *pzs; pG ← *env;
  ⟪canon1 K⟫; ⟪radix1 K⟫; ⟪stars1 K⟫; ⟪span1 K pX2 pspX2⟫; ⟪span1 K pX pspX⟫; ⟪proj1 K⟫;
  ⟪sing1 K pX psX⟫; ⟪piv1 K⟫; ⟪sing1 K pX2 psX2⟫; ⟪record⟫ ]

/-- **The instruction bound of `program`** (also a bound on the cells allocated): the routines at
the sizes of the frame, `β = frβ G G' fr` and the digit bound `cL n n' β`. -/
def time (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (_w : ℕ) (fr : Step5CoFrame n n') : ℕ :=
  100 + (CanonW.time n' (tgtF G' fr).length (Step5TriplesW.frβ G G' fr) + 5) +
    ((tgtF G' fr).length + ShellW.VecEqW.alloc (Step5TriplesW.frβ G G' fr)) +
    (RadixW.time fr.zs.length + 5) +
    (fr.zs.length + max ((tgtF G' fr).length.descFactorial fr.zs.length) 1 +
      (tgtF G' fr).length + 1) +
    (StarsW.time n fr.X.length fr.zs.length (Step5TriplesW.frβ G G' fr)
      (Step5TriplesW.cL n n' (Step5TriplesW.frβ G G' fr)) + 10) +
    StarsW.alloc fr.X.length fr.zs.length (Step5TriplesW.frβ G G' fr)
      (Step5TriplesW.cL n n' (Step5TriplesW.frβ G G' fr)) +
    (SpanBasisW.time K.CH fr.X' + 7) + SpanBasisW.alloc K.CH fr.X' +
    (SpanBasisW.time K.CH fr.X + 7) + SpanBasisW.alloc K.CH fr.X +
    (LatticeCoW.quotCost K.CH G (spanBasis (LatticeCoW.hermiteOf O) fr.X)
      (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) + 8) +
    (ShellCoW.SingletonsW.time fr.X.length + 5) + ShellCoW.SingletonsW.alloc fr.X.length +
    (PivRecsW.time fr.X.length fr.zs.length + 5) + (12 * (fr.X.length + fr.zs.length) + 8) +
    (ShellCoW.SingletonsW.time fr.X'.length + 5) + ShellCoW.SingletonsW.alloc fr.X'.length

set_option maxRecDepth 16000 in
set_option maxHeartbeats 64000000 in
/-- **The data of the frame on the word RAM** (the contract `CtxSpec.exec`): `program K` writes
`CtxAt H G G' … fr` (address in `res`). -/
theorem exec (K : GlueW.GlueCodes PF MO O) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} (x : Data (48 + zoneX K)) {f : ℕ}
    {fr : Step5CoFrame n n'} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hfit : Fits w (f + time K G G' w fr)) :
    CitedRun w (program K) x frontier [env, beta, half] f (time K G G' w fr) fun y =>
      CtxAt (LatticeCoW.hermiteOf O) G G' w y.mem (y.regs res) fr (y.regs frontier) := by
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  have henv' := henv
  rw [hPE] at henv'
  obtain ⟨hpe, hMG, -, -, -⟩ := henv'
  obtain ⟨P0, hP0⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  have hfr' := hfr
  rw [hP0] at hfr'
  obtain ⟨hp13, -, -, hX, hX', -, -, hZS, hT, -, hs, -, hZ', hZI, -, -⟩ := hfr'
  have hsz := Step5TriplesW.sizes_frβ G G' fr
  unfold time at hfit ⊢
  -- the cells read by the fields
  have hZc := hZ'
  obtain ⟨hZf, hZn, -, -⟩ := hZc
  have hZSc := hZS
  obtain ⟨-, hzsn, -, -⟩ := hZSc
  have hZIf := hZI.1
  obtain ⟨hIw, hIl, hIX, hIp⟩ := idx_words hZI
  have hZn' : x.mem (x.mem (P0 + 10)) = (tgtF G' fr).length := hZn
  have hzsn' : x.mem (x.mem (P0 + 5)) = fr.zs.length := hzsn
  have f1 : Fits w (P0 + 13) := hfit.of_le (by omega)
  have c11 : Fits w 11 := hfit.of_le (by omega)
  have fI : Fits w (x.mem (P0 + 11) + 1) := hfit.of_le (by omega)
  have c8 : Fits w 8 := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hP0, hPE, hZn', hzsn']
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have x₁pX : x₁.regs pX = x.mem (P0 + 1) := by subst hx₁; wram_simp
  have x₁pX2 : x₁.regs pX2 = x.mem (P0 + 2) := by subst hx₁; wram_simp
  have x₁pzs : x₁.regs pzs = x.mem (P0 + 5) := by subst hx₁; wram_simp
  have x₁pT : x₁.regs pT = x.mem (P0 + 6) := by subst hx₁; wram_simp
  have x₁ps : x₁.regs ps = x.mem (P0 + 8) := by subst hx₁; wram_simp
  have x₁pZ : x₁.regs pZ = x.mem (P0 + 10) := by subst hx₁; wram_simp
  have x₁pI : x₁.regs pI = x.mem (P0 + 11) + 1 := by subst hx₁; wram_simp
  have x₁nn : x₁.regs nn = (tgtF G' fr).length := by subst hx₁; wram_simp [hZn']
  have x₁kk : x₁.regs kk = fr.zs.length := by subst hx₁; wram_simp [hzsn']
  have x₁pG : x₁.regs pG = x.mem PE := by subst hx₁; wram_simp [hPE]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have E₁ : ∀ q : Fin (48 + zoneX K), q.val < 6 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ ta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ pX := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : q ≠ pX2 := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : q ≠ pzs := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : q ≠ pT := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : q ≠ ps := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : q ≠ pZ := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : q ≠ pI := Fin.ne_of_val_ne (by simp; omega)
    have n₁₁ : q ≠ nn := Fin.ne_of_val_ne (by simp; omega)
    have n₁₂ : q ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    have n₁₃ : q ≠ pG := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  -- the register frame of the routines: registers below `20` except the frontier are kept
  have keep : ∀ (o : Fin (48 + zoneX K)), 20 ≤ o.val → ∀ q : Fin (48 + zoneX K), q.val < 20 →
      q ≠ o := fun o ho q hq => Fin.ne_of_val_ne (by omega)
  -- 1. the canonical indices
  have hZd : ∀ v ∈ tgtF G' fr, ∀ i, ratDigits w (v i) ≤ Step5TriplesW.frβ G G' fr := fun v hv i =>
    hsz.X'd hw v (List.mem_filter.1 hv).1 i
  obtain ⟨y₁, hy₁, hW₁, hF₁, hm₁, hr₁⟩ := canon1_exec K hw x₁ (Z := tgtF G' fr) (f := f)
    (ℓ := Step5TriplesW.frβ G G' fr) (by rw [E₁ beta (by simp), hbeta]) (by rw [E₁ frontier (by simp), hf])
    (by rw [x₁pZ, em₁]; exact hZ') hZd (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁r] at hW₁ hF₁
  have R₁ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₁.regs q = x₁.regs q :=
    fun q hq h => hr₁ q (by omega) (keep _ (by simp) q hq) h
  have mm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  -- 2. the radices
  obtain ⟨y₂, hy₂, hW₂, hF₂, hm₂, hr₂⟩ := radix1_exec K y₁ (N := (tgtF G' fr).length) (k := fr.zs.length) (f := F₁)
    (by rw [R₁ nn (by simp) (by simp), x₁nn]) (by rw [R₁ kk (by simp) (by simp), x₁kk]) hF₁r
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  obtain ⟨F₂, hF₂r⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂r] at hW₂ hF₂
  have R₂ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₂.regs q = x₁.regs q :=
    fun q hq h => (hr₂ q (by omega) (keep _ (by simp) q hq) h).trans (R₁ q hq h)
  have mm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), mm₁ a ha]
  -- 3. the source stars
  have hstars := stars1_exec K hw y₂ (G := G) (X := fr.X) (rho2 := fr.rho2)
    (s := thresholdF G fr.X fr.rho2) (I := (List.range fr.zs.length).map fun e =>
      x.mem (x.mem (P0 + 11) + 1 + e)) (f := F₂) (ℓ := Step5TriplesW.frβ G G' fr)
    (L := Step5TriplesW.cL n n' (Step5TriplesW.frβ G G' fr))
    (by rw [R₂ beta (by simp) (by simp), E₁ beta (by simp), hbeta]) hF₂r
    (by rw [R₂ pX (by simp) (by simp), x₁pX]
        exact Proj.vecListAt_mono (hX.mono_mem mm₂) (by omega))
    (by rw [R₂ pT (by simp) (by simp), x₁pT]
        exact (hT.mono_mem mm₂).mono (by omega))
    (by rw [R₂ ps (by simp) (by simp), x₁ps]
        exact (hs.mono_mem mm₂).mono (by omega))
    (by rw [R₂ pI (by simp) (by simp), x₁pI]
        exact (hIw.mono_mem mm₂).mono (by omega))
    (by rw [R₂ kk (by simp) (by simp), x₁kk, hIl])
    hIX (hsz.Xd hw) (hsz.sd hw) (hsz.Td hw)
    (by rw [hIl]; exact hfit.of_le (by omega))
  rw [hIl, hIp] at hstars
  obtain ⟨y₃, hy₃, hL₃, hC₃, hF0₃, hF1₃, hm₃, hr₃⟩ := hstars
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  obtain ⟨F₃, hF₃r⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃r] at hL₃ hC₃ hF0₃ hF1₃
  have R₃ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₃.regs q = x₁.regs q :=
    fun q hq h => (hr₃ q (by omega) (keep _ (by simp) q hq) (keep _ (by simp) q hq) h).trans
      (R₂ q hq h)
  have mm₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [hm₃ a (by omega), mm₂ a ha]
  -- 4. the integral basis of the span of `X'`
  obtain ⟨y₄, hy₄, hV₄, hF0₄, hF1₄, hm₄, hr₄⟩ := span1_exec K pX2 pspX2 (by simp) (by simp)
    (by simp) hw y₃ (B := fr.X') (f := F₃)
    (by rw [R₃ beta (by simp) (by simp), E₁ beta (by simp), hbeta])
    (by rw [R₃ half (by simp) (by simp), E₁ half (by simp), hhalf]) hF₃r
    (by rw [R₃ pX2 (by simp) (by simp), x₁pX2]
        exact Proj.vecListAt_mono (hX'.mono_mem mm₃) (by omega))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  wram_exec
  obtain ⟨F₄, hF₄r⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄r] at hV₄ hF0₄ hF1₄
  have R₄ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₄.regs q = x₁.regs q :=
    fun q hq h => (hr₄ q (by omega) (keep _ (by simp) q hq) h).trans (R₃ q hq h)
  have mm₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [hm₄ a (by omega), mm₃ a ha]
  -- 5. the integral basis of the span of `X`
  obtain ⟨y₅, hy₅, hV₅, hF0₅, hF1₅, hm₅, hr₅⟩ := span1_exec K pX pspX (by simp) (by simp)
    (by simp) hw y₄ (B := fr.X) (f := F₄)
    (by rw [R₄ beta (by simp) (by simp), E₁ beta (by simp), hbeta])
    (by rw [R₄ half (by simp) (by simp), E₁ half (by simp), hhalf]) hF₄r
    (by rw [R₄ pX (by simp) (by simp), x₁pX]
        exact Proj.vecListAt_mono (hX.mono_mem mm₄) (by omega))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₅ ?_
  wram_exec
  obtain ⟨F₅, hF₅r⟩ : ∃ F, y₅.regs frontier = F := ⟨_, rfl⟩
  rw [hF₅r] at hV₅ hF0₅ hF1₅
  have R₅ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₅.regs q = x₁.regs q :=
    fun q hq h => (hr₅ q (by omega) (keep _ (by simp) q hq) h).trans (R₄ q hq h)
  have mm₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by rw [hm₅ a (by omega), mm₄ a ha]
  have y₅psC : y₅.regs psC = y₃.regs psC := by
    rw [hr₅ psC (by simp) (by simp) (by simp), hr₄ psC (by simp) (by simp) (by simp)]
  -- 6. the source basis
  obtain ⟨y₆, hy₆, hB₆, hF0₆, hF1₆, hm₆, hr₆⟩ := proj1_exec K hw y₅ (G := G)
    (B := spanBasis (LatticeCoW.hermiteOf O) fr.X)
    (W := starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) (f := F₅)
    (by rw [R₅ beta (by simp) (by simp), E₁ beta (by simp), hbeta])
    (by rw [R₅ half (by simp) (by simp), E₁ half (by simp), hhalf]) hF₅r
    (by rw [R₅ pG (by simp) (by simp), x₁pG]
        exact RatVec.matAt_mono (hMG.mono_mem mm₅) (by omega)) hV₅
    (by rw [y₅psC]
        exact Proj.vecListAt_mono (hC₃.mono_mem fun a ha => by
          rw [hm₅ a (by omega), hm₄ a ha]) (by omega))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  wram_exec
  obtain ⟨F₆, hF₆r⟩ : ∃ F, y₆.regs frontier = F := ⟨_, rfl⟩
  rw [hF₆r] at hB₆ hF0₆ hF1₆
  have R₆ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₆.regs q = x₁.regs q :=
    fun q hq h => (hr₆ q (by omega) (keep _ (by simp) q hq) h).trans (R₅ q hq h)
  have mm₆ : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by rw [hm₆ a (by omega), mm₅ a ha]
  -- 7. the singleton records of `X`
  obtain ⟨y₇, hy₇, hS₇, hF₇, hm₇, hr₇⟩ := sing1_exec K pX psX (by simp) (by simp) (by simp)
    hw y₆ (X := fr.X) (f := F₆) hF₆r
    (by rw [R₆ pX (by simp) (by simp), x₁pX]
        exact Proj.vecListAt_mono (hX.mono_mem mm₆) (by omega))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₇ ?_
  wram_exec
  obtain ⟨F₇, hF₇r⟩ : ∃ F, y₇.regs frontier = F := ⟨_, rfl⟩
  rw [hF₇r] at hS₇ hF₇
  have R₇ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₇.regs q = x₁.regs q :=
    fun q hq h => (hr₇ q (by omega) (keep _ (by simp) q hq) h).trans (R₆ q hq h)
  have mm₇ : ∀ a < f, y₇.mem a = x.mem a := fun a ha => by rw [hm₇ a (by omega), mm₆ a ha]
  -- 8. the source records
  have hSL : (singletonRecords fr.X).length = fr.X.length := by
    simp only [singletonRecords, List.length_map]
  have hpiv := piv1_exec K y₇ (S := singletonRecords fr.X) (zs := fr.zs) (f := F₇) hF₇r hS₇
    (by rw [R₇ pzs (by simp) (by simp), x₁pzs]
        exact Proj.vecListAt_mono (hZS.mono_mem mm₇) (by omega))
    (by rw [hSL]; exact hfit.of_le (by omega))
  rw [hSL] at hpiv
  obtain ⟨y₈, hy₈, hR₈, hF₈, hm₈, hr₈⟩ := hpiv
  refine WP.of_execWithin hy₈ ?_
  wram_exec
  obtain ⟨F₈, hF₈r⟩ : ∃ F, y₈.regs frontier = F := ⟨_, rfl⟩
  rw [hF₈r] at hR₈ hF₈
  have hPA : PivRecsW.alloc fr.X.length fr.zs.length ≤ 12 * (fr.X.length + fr.zs.length) + 8 := by
    unfold PivRecsW.alloc; omega
  have R₈ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₈.regs q = x₁.regs q :=
    fun q hq h => (hr₈ q (by omega) (keep _ (by simp) q hq) h).trans (R₇ q hq h)
  have mm₈ : ∀ a < f, y₈.mem a = x.mem a := fun a ha => by rw [hm₈ a (by omega), mm₇ a ha]
  -- 9. the singleton records of `X'`
  obtain ⟨y₉, hy₉, hS₉, hF₉, hm₉, hr₉⟩ := sing1_exec K pX2 psX2 (by simp) (by simp) (by simp)
    hw y₈ (X := fr.X') (f := F₈) hF₈r
    (by rw [R₈ pX2 (by simp) (by simp), x₁pX2]
        exact Proj.vecListAt_mono (hX'.mono_mem mm₈) (by omega))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₉ ?_
  obtain ⟨F₉, hF₉r⟩ : ∃ F, y₉.regs frontier = F := ⟨_, rfl⟩
  rw [hF₉r] at hS₉ hF₉
  have R₉ : ∀ q : Fin (48 + zoneX K), q.val < 20 → q ≠ frontier → y₉.regs q = x₁.regs q :=
    fun q hq h => (hr₉ q (by omega) (keep _ (by simp) q hq) h).trans (R₈ q hq h)
  -- the outputs at the end of the calls
  have o_cl : y₉.regs pcl = y₁.regs pcl := by
    rw [hr₉ pcl (by simp) (by simp) (by simp), hr₈ pcl (by simp) (by simp) (by simp),
      hr₇ pcl (by simp) (by simp) (by simp), hr₆ pcl (by simp) (by simp) (by simp),
      hr₅ pcl (by simp) (by simp) (by simp), hr₄ pcl (by simp) (by simp) (by simp),
      hr₃ pcl (by simp) (by simp) (by simp) (by simp), hr₂ pcl (by simp) (by simp) (by simp)]
  have o_rad : y₉.regs prad = y₂.regs prad := by
    rw [hr₉ prad (by simp) (by simp) (by simp), hr₈ prad (by simp) (by simp) (by simp),
      hr₇ prad (by simp) (by simp) (by simp), hr₆ prad (by simp) (by simp) (by simp),
      hr₅ prad (by simp) (by simp) (by simp), hr₄ prad (by simp) (by simp) (by simp),
      hr₃ prad (by simp) (by simp) (by simp) (by simp)]
  have o_sL : y₉.regs psL = y₃.regs psL := by
    rw [hr₉ psL (by simp) (by simp) (by simp), hr₈ psL (by simp) (by simp) (by simp),
      hr₇ psL (by simp) (by simp) (by simp), hr₆ psL (by simp) (by simp) (by simp),
      hr₅ psL (by simp) (by simp) (by simp), hr₄ psL (by simp) (by simp) (by simp)]
  have o_spX2 : y₉.regs pspX2 = y₄.regs pspX2 := by
    rw [hr₉ pspX2 (by simp) (by simp) (by simp), hr₈ pspX2 (by simp) (by simp) (by simp),
      hr₇ pspX2 (by simp) (by simp) (by simp), hr₆ pspX2 (by simp) (by simp) (by simp),
      hr₅ pspX2 (by simp) (by simp) (by simp)]
  have o_B : y₉.regs pB = y₆.regs pB := by
    rw [hr₉ pB (by simp) (by simp) (by simp), hr₈ pB (by simp) (by simp) (by simp),
      hr₇ pB (by simp) (by simp) (by simp)]
  have o_recX : y₉.regs precX = y₈.regs precX := by
    rw [hr₉ precX (by simp) (by simp) (by simp)]
  have y₉one : y₉.regs one = 1 := by rw [R₉ one (by simp) (by simp), x₁one]
  -- memory frames up to the end of the calls
  have M₉ : ∀ a < F₈, y₉.mem a = y₈.mem a := hm₉
  have M₈ : ∀ a < F₇, y₉.mem a = y₇.mem a := fun a ha => by
    rw [M₉ a (by omega), hm₈ a ha]
  have M₇ : ∀ a < F₆, y₉.mem a = y₆.mem a := fun a ha => by
    rw [M₈ a (by omega), hm₇ a ha]
  have M₆ : ∀ a < F₅, y₉.mem a = y₅.mem a := fun a ha => by
    rw [M₇ a (by omega), hm₆ a ha]
  have M₅ : ∀ a < F₄, y₉.mem a = y₄.mem a := fun a ha => by
    rw [M₆ a (by omega), hm₅ a ha]
  have M₄ : ∀ a < F₃, y₉.mem a = y₃.mem a := fun a ha => by
    rw [M₅ a (by omega), hm₄ a ha]
  have M₃ : ∀ a < F₂, y₉.mem a = y₂.mem a := fun a ha => by
    rw [M₄ a (by omega), hm₃ a ha]
  have M₂ : ∀ a < F₁, y₉.mem a = y₁.mem a := fun a ha => by
    rw [M₃ a (by omega), hm₂ a ha]
  have M₁ : ∀ a < f, y₉.mem a = x.mem a := fun a ha => by
    rw [M₂ a (by omega), mm₁ a ha]
  -- the number of tuples
  have hrad₂ : y₂.regs prad + (fr.zs.length + 1) ≤ F₂ := by have := hW₂.1; simpa using this
  have hrad0 : y₉.mem (y₂.regs prad) = (jsF G' fr).length := by
    have h₀ := hW₂.2 0 (by simp)
    rw [Nat.add_zero] at h₀
    rw [M₃ _ (by omega), h₀, length_jsF, List.getD_eq_getElem _ _ (by simp)]
    simp [radF_zero]
  obtain ⟨z, hz, hzres, hzF, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hzm, hzr⟩ :=
    record_exec y₉ (F := F₉) hF₉r (by rw [o_rad]; omega) (hfit.of_le (by omega))
  have N₉ : ∀ a < F₉, z.mem a = y₉.mem a := hzm
  refine WP.of_execWithin hz ⟨by omega, ?_, by rw [hzF]; omega, by rw [hzF]; omega,
    fun a ha => by rw [N₉ a (by omega), M₁ a ha], ?_⟩
  · show CtxAt (LatticeCoW.hermiteOf O) G G' w z.mem (z.regs res) fr (z.regs frontier)
    rw [hzres, hzF]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hz0, o_cl]
      exact (hW₁.mono_mem fun a ha => by rw [N₉ a (by omega), M₂ a ha]).mono (by omega)
    · rw [hz1, o_rad]
      exact (hW₂.mono_mem fun a ha => by rw [N₉ a (by omega), M₃ a ha]).mono (by omega)
    · rw [hz2, o_sL]
      exact vecListListAt_mono (hL₃.mono_mem fun a ha => by rw [N₉ a (by omega), M₄ a ha])
        (by omega)
    · rw [hz3, o_spX2]
      exact Proj.vecListAt_mono (hV₄.mono_mem fun a ha => by rw [N₉ a (by omega), M₅ a ha])
        (by omega)
    · rw [hz4, o_B]
      exact Proj.vecListAt_mono (hB₆.mono_mem fun a ha => by rw [N₉ a (by omega), M₇ a ha])
        (by omega)
    · rw [hz5, o_recX]
      exact (hR₈.mono_mem fun a ha => by rw [N₉ a (by omega), M₉ a ha]).mono (by omega)
    · rw [hz6]
      exact (hS₉.mono_mem fun a ha => N₉ a ha).mono (by omega)
    · rw [hz7, o_rad, hrad0]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl)
    · rw [hzr env (by simp) (by simp) (by simp) (by simp), R₉ env (by simp) (by simp),
        E₁ env (by simp)]
    · rw [hzr beta (by simp) (by simp) (by simp) (by simp), R₉ beta (by simp) (by simp),
        E₁ beta (by simp)]
    · rw [hzr half (by simp) (by simp) (by simp) (by simp), R₉ half (by simp) (by simp),
        E₁ half (by simp)]

/-- The roles of the frame-data routine are distinct. -/
theorem roles_nodup (K : GlueW.GlueCodes PF MO O) :
    [(pfr : Fin (48 + zoneX K)), env, beta, half, frontier, res].Nodup := by
  simp [List.nodup_cons, Fin.ext_iff]

end CtxW

/-- **The code part of the frame-data routine** (`CtxData`): `CtxW.program K` and its roles; a
function of the cited codes `K` only. -/
def ctxData {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) : CtxData :=
  ⟨48 + CtxW.zoneX K, CtxW.program K, CtxW.pfr, CtxW.env, CtxW.beta, CtxW.half, CtxW.frontier,
    CtxW.res, CtxW.roles_nodup K⟩

/-- **The contract of the frame-data routine** (`CtxSpec`) for the instance `G`, `G'`. -/
def ctxSpec {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : CtxSpec (LatticeCoW.hermiteOf O) G G' (ctxData K) where
  time w fr := CtxW.time K G G' w fr
  exec := by
    intro w x f fr hw hbeta hhalf hf henv hfr hfit
    exact CtxW.exec K x hw hbeta hhalf hf henv hfr hfit

end Step5TuplesW

end SingleExponentialLIP.WordRAM
