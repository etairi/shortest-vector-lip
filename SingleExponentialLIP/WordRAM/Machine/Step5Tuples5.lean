import SingleExponentialLIP.WordRAM.Machine.Step5Tuples4

/-!
# Step 5 of `Shell_D`: the coset `C_w` on the word RAM

On resuming the tuple phase of Step 5 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* (§3.3, "Spanning stars", Eq. (17)) with the answer `a` to the star
lattice request of a tuple `w`, the coset `C_w` is computed from the named gluing `G_w`
(`step5CoTupleCoset`, `Algorithm/Step5Co.lean`): for `a = some L_w`, the product `G_w ⊕ L_w`, the
point filter `Φ(G_w ⊕ L_w; X, X'; z, w)` of Corollary 1 on the records `pivotRecordsF X zs` and
`pivotRecordsF X' w`, the coset with the filtered data and the rebase to `spanBasis H X`; for
`a = none`, `none`.

This file implements it: `CosetW.program K` (a function of the cited codes `K` only) and
`CosetW.exec`, the contract `CosetSpec` of `WordRAM/Machine/Step5Tuples4.lean`; `cosetData K` and
`cosetSpec K G G'` package them.

## Programs

On `48 + zoneC K` registers: the program's own registers `0, …, 47` and the bank `48, …` of the
called routines (`bnk`): `ProdW` (`prod1`), `PivRecsW` (`piv1`, the target records
`singletonRecords X' ++ markRecordsF 1 w` from the singleton records of `X'` kept in the data of the
frame), the point filter `K.P` (`pf1`), `WithRepW` (`with1`) and `RebaseSpanW` (`reb1`). All
writes are at or above the current frontier and follow the calls whose outputs they reference.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

namespace CosetW

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- The size of the bank of the called programs. -/
abbrev zoneC (K : GlueW.GlueCodes PF MO O) : ℕ := K.P.r + K.CH.r + 500

/-- The bank of a called program of `k` registers (registers `48, …`). -/
def bnk (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneC K) : Fin k → Fin (48 + zoneC K) :=
  fun q => Fin.natAdd 48 (Fin.castLE h q)

theorem bnk_injective (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneC K) :
    (bnk K h).Injective := fun a b e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  exact Fin.ext (by omega)

theorem bnk_ne (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneC K) (q : Fin k)
    {j : Fin (48 + zoneC K)} (hj : j.val < 48) : bnk K h q ≠ j := fun e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  omega

/-- The bank of `ProdW`. -/
def bProd (K : GlueW.GlueCodes PF MO O) : Fin 56 → Fin (48 + zoneC K) :=
  bnk K (by unfold zoneC; omega)
/-- The bank of `PivRecsW`. -/
def bPiv (K : GlueW.GlueCodes PF MO O) : Fin 20 → Fin (48 + zoneC K) :=
  bnk K (by unfold zoneC; omega)
/-- The bank of the point filter. -/
def bPF (K : GlueW.GlueCodes PF MO O) : Fin K.P.r → Fin (48 + zoneC K) :=
  bnk K (by unfold zoneC; omega)
/-- The bank of `WithRepW`. -/
def bWith (K : GlueW.GlueCodes PF MO O) : Fin 8 → Fin (48 + zoneC K) :=
  bnk K (by unfold zoneC; omega)
/-- The bank of `RebaseSpanW`. -/
def bReb (K : GlueW.GlueCodes PF MO O) : Fin (K.CH.r + 409) → Fin (48 + zoneC K) :=
  bnk K (by unfold zoneC; omega)

theorem bProd_injective (K : GlueW.GlueCodes PF MO O) : (bProd K).Injective := bnk_injective K _
theorem bPiv_injective (K : GlueW.GlueCodes PF MO O) : (bPiv K).Injective := bnk_injective K _
theorem bPF_injective (K : GlueW.GlueCodes PF MO O) : (bPF K).Injective := bnk_injective K _
theorem bWith_injective (K : GlueW.GlueCodes PF MO O) : (bWith K).Injective := bnk_injective K _
theorem bReb_injective (K : GlueW.GlueCodes PF MO O) : (bReb K).Injective := bnk_injective K _
theorem bProd_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 56) {j : Fin (48 + zoneC K)}
    (hj : j.val < 48) : bProd K q ≠ j := bnk_ne K _ q hj
theorem bPiv_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 20) {j : Fin (48 + zoneC K)}
    (hj : j.val < 48) : bPiv K q ≠ j := bnk_ne K _ q hj
theorem bPF_ne (K : GlueW.GlueCodes PF MO O) (q : Fin K.P.r) {j : Fin (48 + zoneC K)}
    (hj : j.val < 48) : bPF K q ≠ j := bnk_ne K _ q hj
theorem bWith_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 8) {j : Fin (48 + zoneC K)}
    (hj : j.val < 48) : bWith K q ≠ j := bnk_ne K _ q hj
theorem bReb_ne (K : GlueW.GlueCodes PF MO O) (q : Fin (K.CH.r + 409)) {j : Fin (48 + zoneC K)}
    (hj : j.val < 48) : bReb K q ≠ j := bnk_ne K _ q hj

/-- Input: the frame. -/
abbrev pfr {z : ℕ} : Fin (48 + z) := ⟨0, by omega⟩
/-- Input: the data of the frame. -/
abbrev pctx {z : ℕ} : Fin (48 + z) := ⟨1, by omega⟩
/-- Input: the named gluing `G_w`. -/
abbrev pgw {z : ℕ} : Fin (48 + z) := ⟨2, by omega⟩
/-- Input: the answer. -/
abbrev pb {z : ℕ} : Fin (48 + z) := ⟨3, by omega⟩
/-- Input: the tuple `w`. -/
abbrev pws {z : ℕ} : Fin (48 + z) := ⟨4, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (48 + z) := ⟨5, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (48 + z) := ⟨6, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (48 + z) := ⟨7, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (48 + z) := ⟨8, by omega⟩
/-- Output: the optional coset `C_w`. -/
abbrev res {z : ℕ} : Fin (48 + z) := ⟨9, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (48 + z) := ⟨10, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (48 + z) := ⟨11, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (48 + z) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (48 + z) := ⟨13, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (48 + z) := ⟨14, by omega⟩
/-- The matrix `G`. -/
abbrev pg1 {z : ℕ} : Fin (48 + z) := ⟨15, by omega⟩
/-- The matrix `G'`. -/
abbrev pg2 {z : ℕ} : Fin (48 + z) := ⟨16, by omega⟩
/-- The coset `L_w`. -/
abbrev pL {z : ℕ} : Fin (48 + z) := ⟨17, by omega⟩
/-- The product `G_w ⊕ L_w`. -/
abbrev pP {z : ℕ} : Fin (48 + z) := ⟨18, by omega⟩
/-- The source records. -/
abbrev prX {z : ℕ} : Fin (48 + z) := ⟨19, by omega⟩
/-- The singleton records of `X'`. -/
abbrev pS {z : ℕ} : Fin (48 + z) := ⟨20, by omega⟩
/-- The target records. -/
abbrev prY {z : ℕ} : Fin (48 + z) := ⟨21, by omega⟩
/-- The output of the point filter. -/
abbrev pfo {z : ℕ} : Fin (48 + z) := ⟨22, by omega⟩
/-- The coset with the filtered data. -/
abbrev pW {z : ℕ} : Fin (48 + z) := ⟨23, by omega⟩
/-- The points `X`. -/
abbrev pX {z : ℕ} : Fin (48 + z) := ⟨24, by omega⟩

/-! ### The called routines -/

/-- **The product `G_w ⊕ L_w`** (`ProdW`) of the cosets at `pgw`, `pL`; result in `pP`. -/
def prod1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneC K) :=
  .seq (.op (.copy (bProd K ProdW.pc1) pgw)) <|
  .seq (.op (.copy (bProd K ProdW.pc2) pL)) <|
  .seq (.op (.copy (bProd K ProdW.frontier) frontier)) <|
  .seq (ProdW.program.rename (bProd K)) <|
  .seq (.op (.copy pP (bProd K ProdW.res))) <|
  .op (.copy frontier (bProd K ProdW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The product on the word RAM** (`prod1`), within `prodCost C₁ C₂` instructions and cells. -/
theorem prod1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneC K))
    {f : ℕ} {C₁ C₂ : CosetF n n'} (hf : x.regs frontier = f)
    (hC₁ : CosetAt w x.mem (x.regs pgw) C₁ f) (hC₂ : CosetAt w x.mem (x.regs pL) C₂ f)
    (hfit : Fits w (f + ShellCoW.prodCost C₁ C₂)) :
    ∃ y, ExecWithin w (prod1 K) x y (ShellCoW.prodCost C₁ C₂) ∧
      CosetAt w y.mem (y.regs pP) (C₁.prod C₂) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.prodCost C₁ C₂ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ pP → q ≠ frontier → y.regs q = x.regs q := by
  have hT : ShellCoW.prodCost C₁ C₂ = ProdW.time C₁.d C₂.d C₁.gens.length C₂.gens.length +
      ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) + 10 := rfl
  have hinj := bProd_injective K
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pgw = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pL = p := ⟨_, rfl⟩
  rw [hPA] at hC₁
  rw [hPB] at hC₂
  unfold prod1
  wram_exec [hPA, hPB, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bProd K ProdW.pc1) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bProd K ProdW.pc2) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bProd K ProdW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bProd_ne K ProdW.pc1 hq
    have n₂ := bProd_ne K ProdW.pc2 hq
    have n₃ := bProd_ne K ProdW.frontier hq
    subst hx₁; wram_simp
  wram_call (ProdW.exec hw (x₁.comap (bProd K)) (C₁ := C₁) (C₂ := C₂) a₃
    (by show CosetAt w x₁.mem (x₁.regs (bProd K ProdW.pc1)) C₁ f
        rw [a₁, em₁]; exact hC₁)
    (by show CosetAt w x₁.mem (x₁.regs (bProd K ProdW.pc2)) C₂ f
        rw [a₂, em₁]; exact hC₂)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bProd_injective K) with y₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y₁.regs (bProd K ProdW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bProd K ProdW.frontier) = F := ⟨_, rfl⟩
  rw [hPP, hF₁r] at hP₁
  rw [hF₁r] at hfr₁
  have hfr₁' : ∀ q : Fin (48 + zoneC K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bProd_ne K j hq).trans (g₁ q hq)
  wram_exec [hPP, hF₁r]
  refine ⟨by wram_simp; exact hP₁, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁' q hq⟩

/-- **The target records** `S ++ markRecordsF 1 w` (`PivRecsW`) of the records at `pS` and the
tuple at `pws`; result in `prY`. -/
def piv1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneC K) :=
  .seq (.op (.copy (bPiv K PivRecsW.psr) pS)) <|
  .seq (.op (.copy (bPiv K PivRecsW.pz) pws)) <|
  .seq (.op (.copy (bPiv K PivRecsW.frontier) frontier)) <|
  .seq (PivRecsW.program.rename (bPiv K)) <|
  .seq (.op (.copy prY (bPiv K PivRecsW.res))) <|
  .op (.copy frontier (bPiv K PivRecsW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The target records on the word RAM** (`piv1`). -/
theorem piv1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (x : Data (48 + zoneC K))
    {S : List (Record n')} {zs : List (Vec n')} {f : ℕ} (hf : x.regs frontier = f)
    (hS : ShellCoW.RecordListAt w x.mem (x.regs pS) S f)
    (hz : VecListAt w x.mem (x.regs pws) zs.get f)
    (hfit : Fits w (f + 12 * (S.length + zs.length) + 8)) :
    ∃ y, ExecWithin w (piv1 K) x y (PivRecsW.time S.length zs.length + 5) ∧
      ShellCoW.RecordListAt w y.mem (y.regs prY) (S ++ markRecordsF 1 zs) (y.regs frontier) ∧
      y.regs frontier = f + PivRecsW.alloc S.length zs.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ prY → q ≠ frontier → y.regs q = x.regs q := by
  have hinj := bPiv_injective K
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pS = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pws = p := ⟨_, rfl⟩
  rw [hPA] at hS
  rw [hPB] at hz
  unfold piv1
  wram_exec [hPA, hPB, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bPiv K PivRecsW.psr) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bPiv K PivRecsW.pz) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bPiv K PivRecsW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bPiv_ne K PivRecsW.psr hq
    have n₂ := bPiv_ne K PivRecsW.pz hq
    have n₃ := bPiv_ne K PivRecsW.frontier hq
    subst hx₁; wram_simp
  wram_call (PivRecsW.exec (x₁.comap (bPiv K)) (S := S) (zs := zs) a₃
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bPiv K PivRecsW.psr)) S f
        rw [a₁, em₁]; exact hS)
    (by show VecListAt w x₁.mem (x₁.regs (bPiv K PivRecsW.pz)) zs.get f
        rw [a₂, em₁]; exact hz) hfit)
    renamed (bPiv_injective K) with y₁ ⟨⟨hR₁, hF₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₁.regs (bPiv K PivRecsW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bPiv K PivRecsW.frontier) = F := ⟨_, rfl⟩
  rw [hPR, hF₁r] at hR₁
  rw [hF₁r] at hF₁
  have hfr₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bPiv_ne K j hq).trans (g₁ q hq)
  wram_exec [hPR, hF₁r]
  refine ⟨by wram_simp; exact hR₁, by wram_simp; exact hF₁,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The point filter** (the code `K.P`) on `G`, `G'` at `pg1`, `pg2`, the coset at `pP` and the
record lists at `prX`, `prY`; result in `pfo`. -/
def pf1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneC K) :=
  .seq (.op (.copy (bPF K K.P.pg) pg1)) <|
  .seq (.op (.copy (bPF K K.P.pg') pg2)) <|
  .seq (.op (.copy (bPF K K.P.pc) pP)) <|
  .seq (.op (.copy (bPF K K.P.px) prX)) <|
  .seq (.op (.copy (bPF K K.P.py) prY)) <|
  .seq (.op (.copy (bPF K K.P.beta) beta)) <|
  .seq (.op (.copy (bPF K K.P.half) half)) <|
  .seq (.op (.copy (bPF K K.P.frontier) frontier)) <|
  .seq (K.P.code.rename (bPF K)) <|
  .seq (.op (.copy pfo (bPF K K.P.res))) <|
  .op (.copy frontier (bPF K K.P.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The point filter on the word RAM** (`pf1`): `PF.run G G' C X Y` (`OptRepGensAt`) at `pfo`,
within `K.P.time w G G' C X Y + 20` instructions and cells. -/
theorem pf1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneC K))
    {f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hC : CosetAt w x.mem (x.regs pP) C f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs prX) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs prY) Y f)
    (hfit : Fits w (f + K.P.time w G G' C X Y + 20)) :
    ∃ y, ExecWithin w (pf1 K) x y (K.P.time w G G' C X Y + 20) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs pfo) (PF.run G G' C X Y) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.P.time w G G' C X Y + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ pfo → q ≠ frontier → y.regs q = x.regs q := by
  have hnd := K.P.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩, ⟨e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅⟩,
    ⟨e₁₆, e₁₇, e₁₈, e₁₉, e₂₀, e₂₁⟩, ⟨e₂₂, e₂₃, e₂₄, e₂₅, e₂₆⟩, ⟨e₂₇, e₂₈, e₂₉, e₃₀⟩,
    ⟨e₃₁, e₃₂, e₃₃⟩, ⟨e₃₄, e₃₅⟩, e₃₆⟩ := hnd
  have hinj := bPF_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pP = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs prX = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs prY = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpg'
  rw [hP3] at hC
  rw [hP4] at hX
  rw [hP5] at hY
  unfold pf1
  wram_exec [hP1, hP2, hP3, hP4, hP5, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bPF K K.P.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bPF K K.P.pg') = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bPF K K.P.pc) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bPF K K.P.px) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bPF K K.P.py) = P5 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bPF K K.P.beta) = radix w := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bPF K K.P.half) = w / 2 := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bPF K K.P.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bPF_ne K K.P.pg hq
    have m₂ := bPF_ne K K.P.pg' hq
    have m₃ := bPF_ne K K.P.pc hq
    have m₄ := bPF_ne K K.P.px hq
    have m₅ := bPF_ne K K.P.py hq
    have m₆ := bPF_ne K K.P.beta hq
    have m₇ := bPF_ne K K.P.half hq
    have m₈ := bPF_ne K K.P.frontier hq
    subst hx₁; wram_simp
  wram_call ((K.P.exec (x₁.comap (bPF K)) (G := G) (G' := G') (C := C) (X := X) (Y := Y) hw
    a₆ a₇ a₈ hG hG'
    (by show MatAt w x₁.mem (x₁.regs (bPF K K.P.pg)) G f
        rw [a₁, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bPF K K.P.pg')) G' f
        rw [a₂, em₁]; exact hpg')
    (by show CosetAt w x₁.mem (x₁.regs (bPF K K.P.pc)) C f
        rw [a₃, em₁]; exact hC)
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bPF K K.P.px)) X f
        rw [a₄, em₁]; exact hX)
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bPF K K.P.py)) Y f
        rw [a₅, em₁]; exact hY)
    (hfit.of_le (by omega))).rename (bPF_injective K))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bPF K K.P.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bPF K K.P.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bPF_ne K j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The coset with the filtered data** (`WithRepW`): `C.withRep r gs` for the coset at `pP` and
the output `some (r, gs)` of the point filter at `pfo`; result in `pW`. -/
def with1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneC K) :=
  .seq (.op (.bin .add ta pfo one)) <| .seq (.op (.load ta ta)) <|
  .seq (.op (.bin .add tb pfo two)) <| .seq (.op (.load tb tb)) <|
  .seq (.op (.copy (bWith K WithRepW.pc) pP)) <|
  .seq (.op (.copy (bWith K WithRepW.pr) ta)) <|
  .seq (.op (.copy (bWith K WithRepW.pg) tb)) <|
  .seq (.op (.copy (bWith K WithRepW.frontier) frontier)) <|
  .seq (WithRepW.program.rename (bWith K)) <|
  .seq (.op (.copy pW (bWith K WithRepW.res))) <|
  .op (.copy frontier (bWith K WithRepW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The coset with the filtered data on the word RAM** (`with1`), within `30` instructions and
`4` cells. -/
theorem with1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (x : Data (48 + zoneC K)) {f : ℕ}
    {C : CosetF n n'} {r : Fin C.d → Vec n'} {gs : List (GL (Fin C.d) ℤ)}
    (hf : x.regs frontier = f) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hC : CosetAt w x.mem (x.regs pP) C f)
    (ho : ShellCoW.OptRepGensAt w x.mem (x.regs pfo) (some (r, gs)) f) (hfit : Fits w (f + 4)) :
    ∃ y, ExecWithin w (with1 K) x y 30 ∧
      CosetAt w y.mem (y.regs pW) (C.withRep r gs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 4 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ ta → q ≠ tb → q ≠ pW → q ≠ frontier →
        y.regs q = x.regs q := by
  have hwa : WithRepW.alloc = 4 := rfl
  have hinj := bWith_injective K
  obtain ⟨PO, hPO⟩ : ∃ p, x.regs pfo = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pP = p := ⟨_, rfl⟩
  rw [hPO] at ho
  rw [hPC] at hC
  obtain ⟨hp3, -, hr, hg⟩ := ho
  have fP1 : Fits w (PO + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (PO + 2) := hfit.of_le (by omega)
  unfold with1
  wram_exec [hPO, hPC, h1, h2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bWith K WithRepW.pc) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bWith K WithRepW.pr) = x.mem (PO + 1) := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bWith K WithRepW.pg) = x.mem (PO + 2) := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bWith K WithRepW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ ta → q ≠ tb → x₁.regs q = x.regs q := by
    intro q hq e₁ e₂
    have n₁ := bWith_ne K WithRepW.pc hq
    have n₂ := bWith_ne K WithRepW.pr hq
    have n₃ := bWith_ne K WithRepW.pg hq
    have n₄ := bWith_ne K WithRepW.frontier hq
    subst hx₁; wram_simp
  wram_call (WithRepW.exec (x₁.comap (bWith K)) (C := C) (r := r) (gs := gs) a₄
    (by show CosetAt w x₁.mem (x₁.regs (bWith K WithRepW.pc)) C f
        rw [a₁, em₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bWith K WithRepW.pr)) r f
        rw [a₂, em₁]; exact hr)
    (by show GLListAt w x₁.mem (x₁.regs (bWith K WithRepW.pg)) gs f
        rw [a₃, em₁]; exact hg)
    (by rw [hwa]; exact hfit))
    renamed (bWith_injective K) with y₁ ⟨⟨hres₁, hC₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  rw [hwa] at hfr₁
  rw [hfr₁] at hC₁
  have hfr₁' : ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ ta → q ≠ tb → y₁.regs q = x.regs q :=
    fun q hq e₁ e₂ => (hout₁ q fun j => bWith_ne K j hq).trans (g₁ q hq e₁ e₂)
  wram_exec [hres₁, hfr₁]
  refine ⟨by wram_simp; exact hC₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ e₃ e₄ => by wram_simp; exact hfr₁' q hq e₁ e₂⟩

/-- **The rebasing to the integral basis of the span of `X`** (`RebaseSpanW`) of the coset at
`pW`, for the list at `pX`; the result in `res`. -/
def reb1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneC K) :=
  .seq (.op (.copy (bReb K RebaseSpanW.pc) pW)) <|
  .seq (.op (.copy (bReb K RebaseSpanW.px) pX)) <|
  .seq (.op (.copy (bReb K RebaseSpanW.beta) beta)) <|
  .seq (.op (.copy (bReb K RebaseSpanW.half) half)) <|
  .seq (.op (.copy (bReb K RebaseSpanW.frontier) frontier)) <|
  .seq ((RebaseSpanW.program K.CH).rename (bReb K)) <|
  .seq (.op (.copy res (bReb K RebaseSpanW.res))) <|
  .op (.copy frontier (bReb K RebaseSpanW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The rebasing on the word RAM** (`reb1`): `C.rebaseList (spanBasis (hermiteOf O) X)`
(`OptCosetAt`) at `res`, within `rebCost K.CH C X` instructions and cells. -/
theorem reb1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneC K))
    {f : ℕ} {C : CosetF n n'} {X : List (Vec n)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hC : CosetAt w x.mem (x.regs pW) C f) (hX : VecListAt w x.mem (x.regs pX) X.get f)
    (hfit : Fits w (f + ShellCoW.rebCost K.CH C X)) :
    ∃ y, ExecWithin w (reb1 K) x y (ShellCoW.rebCost K.CH C X) ∧
      OptCosetAt w y.mem (y.regs res) (C.rebaseList (spanBasis (LatticeCoW.hermiteOf O) X))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.rebCost K.CH C X ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ res → q ≠ frontier → y.regs q = x.regs q := by
  have hT : ShellCoW.rebCost K.CH C X = RebaseSpanW.time K.CH X n' C.d (ShellCoW.rebHt O C X)
      (2 * htCoset C) (2 * htCoset C) C.gens.length + RebaseSpanW.alloc K.CH X n' C.d
      (ShellCoW.rebHt O C X) (2 * htCoset C) (2 * htCoset C) C.gens.length + 10 := rfl
  obtain ⟨hsrc, hrep, hgen⟩ := htCoset_le_iff.1 (le_refl (htCoset C))
  have hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ ShellCoW.rebHt O C X ∧
      (C.src k l).den ≤ 2 ^ ShellCoW.rebHt O C X := fun k l => by
    have h := ht_le_iff.1 ((hsrc k l).trans (le_max_left _ _) :
      ht (C.src k l) ≤ ShellCoW.rebHt O C X)
    exact ⟨by have := le_max_left (C.src k l).num.natAbs (C.src k l).den; omega,
      by have := le_max_right (C.src k l).num.natAbs (C.src k l).den; omega⟩
  have hSb : ∀ v ∈ spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X, ∀ l,
      (v l).num.natAbs ≤ 2 ^ ShellCoW.rebHt O C X ∧ (v l).den ≤ 2 ^ ShellCoW.rebHt O C X :=
    fun v hv l => by
    have h := ht_le_iff.1 (((htPts_le_iff.1 le_rfl) v hv l).trans (le_max_right _ _) :
      ht (v l) ≤ ShellCoW.rebHt O C X)
    exact ⟨by have := le_max_left (v l).num.natAbs (v l).den; omega,
      by have := le_max_right (v l).num.natAbs (v l).den; omega⟩
  have hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ 2 * htCoset C := fun g hg i j =>
    (SectionsW.ratBits_le_two_mul_ht _).trans (by have := hgen g hg i j; omega)
  have hrb : ∀ k l, ratBits (C.rep k l) ≤ 2 * htCoset C := fun k l =>
    (SectionsW.ratBits_le_two_mul_ht _).trans (by have := hrep k l; omega)
  have hinj := bReb_injective K
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pW = p := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs pX = p := ⟨_, rfl⟩
  rw [hPC] at hC
  rw [hPX] at hX
  unfold reb1
  wram_exec [hPC, hPX, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bReb K RebaseSpanW.pc) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bReb K RebaseSpanW.px) = PX := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bReb K RebaseSpanW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bReb K RebaseSpanW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bReb K RebaseSpanW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bReb_ne K (RebaseSpanW.pc (SC := K.CH)) hq
    have m₂ := bReb_ne K (RebaseSpanW.px (SC := K.CH)) hq
    have m₃ := bReb_ne K (RebaseSpanW.beta (SC := K.CH)) hq
    have m₄ := bReb_ne K (RebaseSpanW.half (SC := K.CH)) hq
    have m₅ := bReb_ne K (RebaseSpanW.frontier (SC := K.CH)) hq
    subst hx₁; wram_simp
  wram_call (RebaseSpanW.exec K.CH hw (x₁.comap (bReb K)) (C := C) (X := X)
    (b := ShellCoW.rebHt O C X) (βg := 2 * htCoset C) (βr := 2 * htCoset C) a₃ a₄ a₅
    (by show CosetAt w x₁.mem (x₁.regs (bReb K RebaseSpanW.pc)) C f
        rw [a₁, em₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bReb K RebaseSpanW.px)) X.get f
        rw [a₂, em₁]; exact hX)
    hsb hSb hgb hrb (hfit.of_le (by rw [hT]; omega)))
    renamed (bReb_injective K) with y₁ ⟨⟨hO₁, hres₁, hF1₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs (bReb K RebaseSpanW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bReb K RebaseSpanW.frontier) = F := ⟨_, rfl⟩
  rw [hPA, hF₁r] at hO₁
  rw [hPA] at hres₁
  rw [hF₁r] at hF1₁
  have hF0₁ : f ≤ F₁ := by
    cases hc : C.rebaseList (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X) with
    | none => rw [hc] at hO₁; have := hO₁.1; omega
    | some D => rw [hc] at hO₁; have := hO₁.1; omega
  have hfr₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bReb_ne K j hq).trans (g₁ q hq)
  wram_exec [hPA, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- **The record of `none`** at the frontier: `[0, ·]` (two cells), address in `res`. -/
def noneRec {z : ℕ} : Code .standard (48 + z) := ram[
  res ← frontier; *res ← zero; frontier ← res + two ]

/-- The record of `none` on the word RAM. -/
theorem noneRec_exec {w z : ℕ} (x : Data (48 + z)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h2 : x.regs two = 2) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w noneRec x y 3 ∧ y.regs res = F ∧ y.mem F = 0 ∧ y.regs frontier = F + 2 ∧
      (∀ a, a ≠ F → y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + z), q ≠ res → q ≠ frontier → y.regs q = x.regs q := by
  unfold noneRec
  wram_exec [hF, h0, h2]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun a ha => by wram_simp,
    fun q h₁ h₂ => by wram_simp⟩

/-! ### The coset `C_w` -/

/-- **The bound of the case `a = some L_w`**: the product, the target records, the point filter,
and on `some (r, gs)` the coset with the filtered data and the rebase. -/
def someTime (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (fr : Step5CoFrame n n') (ws : List (Vec n'))
    (Gw Lw : CosetF n n') : ℕ :=
  ShellCoW.prodCost Gw Lw +
    (PivRecsW.time fr.X'.length ws.length + 12 * (fr.X'.length + ws.length) + 8) +
    (K.P.time w G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws) + 20) +
    (match PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws) with
      | none => 20
      | some p => ShellCoW.rebCost K.CH ((Gw.prod Lw).withRep p.1 p.2) fr.X + 60) + 60

/-- **The case `a = some L_w`**: the product `G_w ⊕ L_w`, the target records, the point filter on
the records of the data of the frame, and on `some (r, gs)` the coset with the filtered data and
its rebase to `spanBasis H X` (on `none` the record of `none`). -/
def someCase (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneC K) := ram[
  tb ← pb + one; pL ← *tb; ⟪prod1 K⟫;
  ta ← #6; ta ← pctx + ta; pS ← *ta; ⟪piv1 K⟫;
  ta ← #5; ta ← pctx + ta; prX ← *ta; pg1 ← *env; ta ← env + one; pg2 ← *ta; ⟪pf1 K⟫;
  ta ← *pfo;
  if ta = zero then [ ⟪noneRec⟫ ] else [ ⟪with1 K⟫; ta ← pfr + one; pX ← *ta; ⟪reb1 K⟫ ] ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The case `a = some L_w` on the word RAM** (`someCase`). -/
theorem someCase_exec (K : GlueW.GlueCodes PF MO O) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneC K)) {f : ℕ}
    {fr : Step5CoFrame n n'} {ws : List (Vec n')} {Gw Lw : CosetF n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h1 : x.regs one = 1) (h0 : x.regs zero = 0) (h2 : x.regs two = 2)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pctx) fr f)
    (hgw : CosetAt w x.mem (x.regs pgw) Gw f) (hpb : x.regs pb + 2 ≤ f)
    (hL : CosetAt w x.mem (x.mem (x.regs pb + 1)) Lw f)
    (hws : VecListAt w x.mem (x.regs pws) ws.get f)
    (hfit : Fits w (f + someTime K G G' w fr ws Gw Lw)) :
    ∃ y, ExecWithin w (someCase K) x y (someTime K G G' w fr ws Gw Lw) ∧
      OptCosetAt w y.mem (y.regs res)
        ((PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws)).bind
          fun p => ((Gw.prod Lw).withRep p.1 p.2).rebaseList
            (spanBasis (LatticeCoW.hermiteOf O) fr.X)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + someTime K G G' w fr ws Gw Lw ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneC K), q.val < 10 → q ≠ res → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPB] at hpb hL
  obtain ⟨PL, hPL⟩ : ∃ p, x.mem (PB + 1) = p := ⟨_, rfl⟩
  rw [hPL] at hL
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPE] at henv
  obtain ⟨hpe, hMG, hMG', hG, hG'⟩ := henv
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pctx = p := ⟨_, rfl⟩
  rw [hPC] at hctx
  obtain ⟨hq7, -, -, -, -, -, hrecX, hsingX', -⟩ := hctx
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  rw [hPR] at hfr
  obtain ⟨hp13, -, -, hXv, -⟩ := hfr
  have hST : someTime K G G' w fr ws Gw Lw = ShellCoW.prodCost Gw Lw +
      (PivRecsW.time fr.X'.length ws.length + 12 * (fr.X'.length + ws.length) + 8) +
      (K.P.time w G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws) + 20) +
      (match PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws) with
        | none => 20
        | some p => ShellCoW.rebCost K.CH ((Gw.prod Lw).withRep p.1 p.2) fr.X + 60) + 60 := rfl
  have hPA : PivRecsW.alloc (singletonRecords fr.X').length ws.length ≤
      12 * (fr.X'.length + ws.length) + 8 := by
    unfold PivRecsW.alloc; simp only [singletonRecords, List.length_map]; omega
  have f1 : Fits w (PB + 1) := hfit.of_le (by omega)
  have fE : Fits w (PE + 1) := hfit.of_le (by omega)
  have fC6 : Fits w (PC + 6) := hfit.of_le (by omega)
  have fR1 : Fits w (PR + 1) := hfit.of_le (by omega)
  have c6 : Fits w 6 := hfit.of_le (by omega)
  unfold someCase
  wram_exec [hPB, hPL, h1]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have x₁L : x₁.regs pL = PL := by subst hx₁; wram_simp
  have e₁ : ∀ q : Fin (48 + zoneC K), q ≠ tb → q ≠ pL → x₁.regs q = x.regs q := by
    intro q a₁ a₂; subst hx₁; wram_simp
  obtain ⟨y₁, hy₁, hP₁, hF0₁, hF1₁, hm₁, hr₁⟩ := prod1_exec K hw x₁ (C₁ := Gw) (C₂ := Lw) (f := f)
    (by rw [e₁ frontier (by simp) (by simp), hf]) (by rw [e₁ pgw (by simp) (by simp), em₁]; exact hgw)
    (by rw [x₁L, em₁]; exact hL) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hP₁ hF0₁ hF1₁
  have mm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have Y₁ : ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ pP → q ≠ frontier → q ≠ tb → q ≠ pL →
      y₁.regs q = x.regs q := fun q hq a₁ a₂ a₃ a₄ => by rw [hr₁ q hq a₁ a₂, e₁ q a₃ a₄]
  have y₁ctx : y₁.regs pctx = PC := by
    rw [Y₁ pctx (by simp) (by simp) (by simp) (by simp) (by simp), hPC]
  have y₁m6 : y₁.mem (PC + 6) = x.mem (PC + 6) := mm₁ _ (by omega)
  wram_exec [y₁ctx, y₁m6]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂S : x₂.regs pS = x.mem (PC + 6) := by subst hx₂; wram_simp
  have e₂ : ∀ q : Fin (48 + zoneC K), q ≠ ta → q ≠ pS → x₂.regs q = y₁.regs q := by
    intro q a₁ a₂; subst hx₂; wram_simp
  obtain ⟨y₂, hy₂, hR₂, hF₂, hm₂, hr₂⟩ := piv1_exec K x₂ (S := singletonRecords fr.X') (zs := ws)
    (f := F₁) (by rw [e₂ frontier (by simp) (by simp), hF₁])
    (by rw [x₂S, em₂]; exact (hsingX'.mono_mem mm₁).mono hF0₁)
    (by rw [e₂ pws (by simp) (by simp), Y₁ pws (by simp) (by simp) (by simp) (by simp) (by simp),
          em₂]
        exact Proj.vecListAt_mono (hws.mono_mem mm₁) hF0₁)
    (by simp only [singletonRecords, List.length_map]; exact hfit.of_le (by omega))
  have hSL : (singletonRecords fr.X').length = fr.X'.length := by
    simp only [singletonRecords, List.length_map]
  rw [hSL] at hy₂ hF₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂r⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂r] at hR₂ hF₂
  have hF12 : F₁ ≤ F₂ := by rw [hF₂]; omega
  have hF2b : F₂ ≤ F₁ + (12 * (fr.X'.length + ws.length) + 8) := by
    rw [hF₂]; rw [hSL] at hPA; omega
  have mm₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [hm₂ c (by omega), em₂, mm₁ c hc]
  have Y₂ : ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ prY → q ≠ frontier → q ≠ ta → q ≠ pS →
      y₂.regs q = y₁.regs q := fun q hq a₁ a₂ a₃ a₄ => by rw [hr₂ q hq a₁ a₂, e₂ q a₃ a₄]
  have y₂ctx : y₂.regs pctx = PC := by
    rw [Y₂ pctx (by simp) (by simp) (by simp) (by simp) (by simp), y₁ctx]
  have y₂env : y₂.regs env = PE := by
    rw [Y₂ env (by simp) (by simp) (by simp) (by simp) (by simp),
      Y₁ env (by simp) (by simp) (by simp) (by simp) (by simp), hPE]
  have y₂m5 : y₂.mem (PC + 5) = x.mem (PC + 5) := mm₂ _ (by omega)
  have y₂mE : y₂.mem PE = x.mem PE := mm₂ _ (by omega)
  have y₂mE1 : y₂.mem (PE + 1) = x.mem (PE + 1) := mm₂ _ (by omega)
  have y₂one : y₂.regs one = 1 := by
    rw [Y₂ one (by simp) (by simp) (by simp) (by simp) (by simp),
      Y₁ one (by simp) (by simp) (by simp) (by simp) (by simp), h1]
  wram_exec [y₂ctx, y₂env, y₂m5, y₂mE, y₂mE1, y₂one]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have x₃X : x₃.regs prX = x.mem (PC + 5) := by subst hx₃; wram_simp
  have x₃g1 : x₃.regs pg1 = x.mem PE := by subst hx₃; wram_simp
  have x₃g2 : x₃.regs pg2 = x.mem (PE + 1) := by subst hx₃; wram_simp
  have e₃ : ∀ q : Fin (48 + zoneC K), q ≠ ta → q ≠ prX → q ≠ pg1 → q ≠ pg2 →
      x₃.regs q = y₂.regs q := by
    intro q a₁ a₂ a₃ a₄; subst hx₃; wram_simp
  have x₃P : x₃.regs pP = y₁.regs pP := by
    rw [e₃ pP (by simp) (by simp) (by simp) (by simp),
      Y₂ pP (by simp) (by simp) (by simp) (by simp) (by simp)]
  obtain ⟨y₃, hy₃, hO₃, hF0₃, hF1₃, hm₃, hr₃⟩ := pf1_exec K hw x₃ (G := G) (G' := G')
    (C := Gw.prod Lw) (X := pivotRecordsF fr.X fr.zs) (Y := pivotRecordsF fr.X' ws) (f := F₂)
    hG hG'
    (by rw [e₃ beta (by simp) (by simp) (by simp) (by simp),
          Y₂ beta (by simp) (by simp) (by simp) (by simp) (by simp),
          Y₁ beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta])
    (by rw [e₃ half (by simp) (by simp) (by simp) (by simp),
          Y₂ half (by simp) (by simp) (by simp) (by simp) (by simp),
          Y₁ half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf])
    (by rw [e₃ frontier (by simp) (by simp) (by simp) (by simp), hF₂r])
    (by rw [x₃g1, em₃]
        exact RatVec.matAt_mono (hMG.mono_mem mm₂) (by omega))
    (by rw [x₃g2, em₃]
        exact RatVec.matAt_mono (hMG'.mono_mem mm₂) (by omega))
    (by rw [x₃P, em₃]
        exact (hP₁.mono_mem fun c hc => by rw [hm₂ c hc, em₂]).mono hF12)
    (by rw [x₃X, em₃]; exact (hrecX.mono_mem mm₂).mono (by omega))
    (by rw [e₃ prY (by simp) (by simp) (by simp) (by simp), em₃]
        exact hR₂)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨F₃, hF₃r⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃r] at hO₃ hF0₃ hF1₃
  have mm₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [hm₃ c (by omega), em₃, mm₂ c hc]
  have Y₃ : ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ pfo → q ≠ frontier → q ≠ ta →
      q ≠ prX → q ≠ pg1 → q ≠ pg2 → y₃.regs q = y₂.regs q :=
    fun q hq a₁ a₂ a₃ a₄ a₅ a₆ => by rw [hr₃ q hq a₁ a₂, e₃ q a₃ a₄ a₅ a₆]
  have U₃ : ∀ q : Fin (48 + zoneC K), q.val < 10 → q ≠ res → q ≠ frontier →
      y₃.regs q = x.regs q := by
    intro q hq a₁ a₂
    rw [Y₃ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) a₂ (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)),
      Y₂ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) a₂ (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)),
      Y₁ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) a₂ (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))]
  have y₃zero : y₃.regs zero = 0 := by
    rw [Y₃ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      Y₂ zero (by simp) (by simp) (by simp) (by simp) (by simp),
      Y₁ zero (by simp) (by simp) (by simp) (by simp) (by simp), h0]
  obtain ⟨PO, hPO⟩ : ∃ p, y₃.regs pfo = p := ⟨_, rfl⟩
  rw [hPO] at hO₃
  cases hrun : PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws) with
  | none =>
    rw [hrun] at hO₃ hST
    simp only at hST
    obtain ⟨hpo, hpo0⟩ := hO₃
    wram_exec [hPO, hpo0, y₃zero]
    refine WP.name fun x₄ hx₄ => ?_
    have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
    have e₄ : ∀ q : Fin (48 + zoneC K), q ≠ ta → x₄.regs q = y₃.regs q := by
      intro q a₁; subst hx₄; wram_simp
    have y₃two : y₃.regs two = 2 := by
      rw [Y₃ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        Y₂ two (by simp) (by simp) (by simp) (by simp) (by simp),
        Y₁ two (by simp) (by simp) (by simp) (by simp) (by simp), h2]
    obtain ⟨y₄, hy₄, hres₄, hm0₄, hfr₄, hmo₄, hro₄⟩ := noneRec_exec x₄ (F := F₃)
      (by rw [e₄ frontier (by simp), hF₃r]) (by rw [e₄ zero (by simp), y₃zero])
      (by rw [e₄ two (by simp), y₃two]) (hfit.of_le (by omega))
    refine WP.of_execWithin hy₄ ⟨by omega, ?_, by omega, by omega,
      fun c hc => by rw [hmo₄ c (by omega), em₄, mm₃ c hc], fun q hq a₁ a₂ => ?_⟩
    · rw [hres₄, hfr₄]; exact ⟨by omega, hm0₄⟩
    · rw [hro₄ q a₁ a₂, e₄ q (Fin.ne_of_val_ne (by simp; omega)), U₃ q hq a₁ a₂]
  | some pr =>
    obtain ⟨r, gs⟩ := pr
    rw [hrun] at hO₃ hST
    simp only at hST
    have hpo1 : y₃.mem PO ≠ 0 := by rw [hO₃.2.1]; omega
    wram_exec [hPO, hpo1, y₃zero]
    refine WP.name fun x₄ hx₄ => ?_
    have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
    have e₄ : ∀ q : Fin (48 + zoneC K), q ≠ ta → x₄.regs q = y₃.regs q := by
      intro q a₁; subst hx₄; wram_simp
    have y₃two : y₃.regs two = 2 := by
      rw [Y₃ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        Y₂ two (by simp) (by simp) (by simp) (by simp) (by simp),
        Y₁ two (by simp) (by simp) (by simp) (by simp) (by simp), h2]
    have y₃one : y₃.regs one = 1 := by
      rw [Y₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₂one]
    have y₃P : y₃.regs pP = y₁.regs pP := by
      rw [Y₃ pP (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        Y₂ pP (by simp) (by simp) (by simp) (by simp) (by simp)]
    obtain ⟨y₄, hy₄, hW₄, hF0₄, hF1₄, hm₄, hr₄⟩ := with1_exec K x₄ (C := Gw.prod Lw) (r := r)
      (gs := gs) (f := F₃) (by rw [e₄ frontier (by simp), hF₃r])
      (by rw [e₄ one (by simp), y₃one]) (by rw [e₄ two (by simp), y₃two])
      (by rw [e₄ pP (by simp), y₃P, em₄]
          exact (hP₁.mono_mem fun c hc => by
            rw [hm₃ c (by omega), em₃, hm₂ c hc, em₂]).mono (by omega))
      (by rw [e₄ pfo (by simp), hPO, em₄]; exact hO₃) (hfit.of_le (by omega))
    refine WP.of_execWithin hy₄ ?_
    obtain ⟨F₄, hF₄r⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
    rw [hF₄r] at hW₄ hF0₄ hF1₄
    have Y₄ : ∀ q : Fin (48 + zoneC K), q.val < 48 → q ≠ ta → q ≠ tb → q ≠ pW → q ≠ frontier →
        y₄.regs q = y₃.regs q := fun q hq a₁ a₂ a₃ a₄ => by rw [hr₄ q hq a₁ a₂ a₃ a₄, e₄ q a₁]
    have mm₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
      rw [hm₄ c (by omega), em₄, mm₃ c hc]
    have y₄fr : y₄.regs pfr = PR := by
      rw [Y₄ pfr (by simp) (by simp) (by simp) (by simp) (by simp),
        U₃ pfr (by simp) (by simp) (by simp), hPR]
    have y₄one : y₄.regs one = 1 := by
      rw [Y₄ one (by simp) (by simp) (by simp) (by simp) (by simp), y₃one]
    have y₄m : y₄.mem (PR + 1) = x.mem (PR + 1) := mm₄ _ (by omega)
    wram_exec [y₄fr, y₄one, y₄m]
    refine WP.name fun x₅ hx₅ => ?_
    have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
    have x₅X : x₅.regs pX = x.mem (PR + 1) := by subst hx₅; wram_simp
    have e₅ : ∀ q : Fin (48 + zoneC K), q ≠ ta → q ≠ pX → x₅.regs q = y₄.regs q := by
      intro q a₁ a₂; subst hx₅; wram_simp
    obtain ⟨y₅, hy₅, hO₅, hF0₅, hF1₅, hm₅, hr₅⟩ := reb1_exec K hw x₅
      (C := (Gw.prod Lw).withRep r gs) (X := fr.X) (f := F₄)
      (by rw [e₅ beta (by simp) (by simp), Y₄ beta (by simp) (by simp) (by simp) (by simp) (by simp),
            U₃ beta (by simp) (by simp) (by simp), hbeta])
      (by rw [e₅ half (by simp) (by simp), Y₄ half (by simp) (by simp) (by simp) (by simp) (by simp),
            U₃ half (by simp) (by simp) (by simp), hhalf])
      (by rw [e₅ frontier (by simp) (by simp), hF₄r])
      (by rw [e₅ pW (by simp) (by simp), em₅]; exact hW₄)
      (by rw [x₅X, em₅]
          exact Proj.vecListAt_mono (hXv.mono_mem mm₄) (by omega))
      (hfit.of_le (by omega))
    refine WP.of_execWithin hy₅ ⟨by omega, ?_, by omega, by omega,
      fun c hc => by rw [hm₅ c (by omega), em₅, mm₄ c hc], fun q hq a₁ a₂ => ?_⟩
    · exact hO₅
    · rw [hr₅ q (by omega) a₁ a₂, e₅ q (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)),
        Y₄ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega)) a₂, U₃ q hq a₁ a₂]

/-- **The coset `C_w` on the word RAM**: on `a = none` the record of `none`, otherwise
`someCase`. -/
def program (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneC K) := ram[
  one ← #1; zero ← #0; two ← #2; ta ← *pb;
  if ta = zero then [ ⟪noneRec⟫ ] else [ ⟪someCase K⟫ ] ]

/-- **The instruction bound of `program`** (also a bound on the cells allocated). -/
def time (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (fr : Step5CoFrame n n') (ws : List (Vec n'))
    (Gw : CosetF n n') : Ans n n' → ℕ
  | none => 20
  | some Lw => someTime K G G' w fr ws Gw Lw + 20

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The coset `C_w` on the word RAM** (the contract `CosetSpec.exec`): `program K` writes
`step5CoTupleCoset PF H G G' fr ws Gw a` (`OptCosetAt`, address in `res`). -/
theorem exec (K : GlueW.GlueCodes PF MO O) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} (x : Data (48 + zoneC K)) {f : ℕ}
    {fr : Step5CoFrame n n'} {ws : List (Vec n')} {Gw : CosetF n n'} {a : Ans n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pctx) fr f)
    (hgw : CosetAt w x.mem (x.regs pgw) Gw f) (ha : OptCosetAt w x.mem (x.regs pb) a f)
    (hws : VecListAt w x.mem (x.regs pws) ws.get f)
    (hfit : Fits w (f + time K G G' w fr ws Gw a)) :
    CitedRun w (program K) x frontier [env, beta, half] f (time K G G' w fr ws Gw a) fun y =>
      OptCosetAt w y.mem (y.regs res)
        (step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr ws Gw a) (y.regs frontier) := by
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  have keep : ∀ q : Fin (48 + zoneC K), q ∈ [env, beta, half] → q.val < 10 ∧ q ≠ res ∧
      q ≠ frontier ∧ q ≠ one ∧ q ≠ zero ∧ q ≠ two ∧ q ≠ ta := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  unfold CitedRun program
  cases a with
  | none =>
    have hT : time K G G' w fr ws Gw none = 20 := rfl
    rw [hT] at hfit ⊢
    rw [hPB] at ha
    obtain ⟨hpb, h0⟩ := ha
    have c2 : Fits w 2 := hfit.of_le (by omega)
    wram_exec [hPB, h0]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ q : Fin (48 + zoneC K), q ≠ one → q ≠ zero → q ≠ two → q ≠ ta →
        x₁.regs q = x.regs q := by
      intro q a₁ a₂ a₃ a₄; subst hx₁; wram_simp
    have x₁0 : x₁.regs zero = 0 := by subst hx₁; wram_simp
    have x₁2 : x₁.regs two = 2 := by subst hx₁; wram_simp
    obtain ⟨y, hy, hres, hm0, hfr', hmo, hro⟩ := noneRec_exec x₁ (F := f)
      (by rw [e₁ frontier (by simp) (by simp) (by simp) (by simp), hf]) x₁0 x₁2
      (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, ?_, by omega, by omega,
      fun c hc => by rw [hmo c (by omega), em₁], fun q hq => ?_⟩
    · show OptCosetAt w y.mem (y.regs res) none (y.regs frontier)
      rw [hres, hfr']; exact ⟨by omega, hm0⟩
    · obtain ⟨-, a₁, a₂, a₃, a₄, a₅, a₆⟩ := keep q hq
      rw [hro q a₁ a₂, e₁ q a₃ a₄ a₅ a₆]
  | some Lw =>
    have hT : time K G G' w fr ws Gw (some Lw) = someTime K G G' w fr ws Gw Lw + 20 := rfl
    rw [hT] at hfit ⊢
    rw [hPB] at ha
    obtain ⟨hpb, h1, hL⟩ := ha
    have c2 : Fits w 2 := hfit.of_le (by omega)
    have h10 : x.mem PB ≠ 0 := by rw [h1]; omega
    wram_exec [hPB, h1]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ q : Fin (48 + zoneC K), q ≠ one → q ≠ zero → q ≠ two → q ≠ ta →
        x₁.regs q = x.regs q := by
      intro q a₁ a₂ a₃ a₄; subst hx₁; wram_simp
    have E₁ : ∀ q : Fin (48 + zoneC K), q.val < 10 → x₁.regs q = x.regs q := fun q hq =>
      e₁ q (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
    obtain ⟨y, hy, hO, hF0, hF1, hm, hr⟩ := someCase_exec K hw x₁ (f := f) (fr := fr) (ws := ws)
      (Gw := Gw) (Lw := Lw) (by rw [E₁ beta (by simp), hbeta]) (by rw [E₁ half (by simp), hhalf])
      (by rw [E₁ frontier (by simp), hf]) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
      (by subst hx₁; wram_simp) (by rw [E₁ env (by simp), em₁]; exact henv)
      (by rw [E₁ pfr (by simp), em₁]; exact hfr) (by rw [E₁ pctx (by simp), em₁]; exact hctx)
      (by rw [E₁ pgw (by simp), em₁]; exact hgw) (by rw [E₁ pb (by simp), hPB]; exact hpb)
      (by rw [E₁ pb (by simp), hPB, em₁]; exact hL) (by rw [E₁ pws (by simp), em₁]; exact hws)
      (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hO, hF0, by omega,
      fun c hc => by rw [hm c hc, em₁], fun q hq => ?_⟩
    obtain ⟨a₀, a₁, a₂, -, -, -, -⟩ := keep q hq
    rw [hr q a₀ a₁ a₂, E₁ q a₀]

/-- The roles of the coset routine are distinct. -/
theorem roles_nodup (K : GlueW.GlueCodes PF MO O) :
    [(pfr : Fin (48 + zoneC K)), pctx, pgw, pb, pws, env, beta, half, frontier, res].Nodup := by
  simp [List.nodup_cons, Fin.ext_iff]

end CosetW

/-- **The code part of the coset routine** (`CosetData`): `CosetW.program K` and its roles; a
function of the cited codes `K` only. -/
def cosetData {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) : CosetData :=
  ⟨48 + CosetW.zoneC K, CosetW.program K, CosetW.pfr, CosetW.pctx, CosetW.pgw, CosetW.pb,
    CosetW.pws, CosetW.env, CosetW.beta, CosetW.half, CosetW.frontier, CosetW.res,
    CosetW.roles_nodup K⟩

/-- **The contract of the coset routine** (`CosetSpec`) for the instance `G`, `G'`. -/
def cosetSpec {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) :
    CosetSpec PF (LatticeCoW.hermiteOf O) G G' (cosetData K) where
  time w fr ws Gw a := CosetW.time K G G' w fr ws Gw a
  exec := by
    intro w x f fr ws Gw a hw hbeta hhalf hf henv hfr hctx hgw ha hws hfit
    exact CosetW.exec K x hw hbeta hhalf hf henv hfr hctx hgw ha hws hfit

end Step5TuplesW

end SingleExponentialLIP.WordRAM
