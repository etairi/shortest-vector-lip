import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval3
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval4
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter2
import SingleExponentialLIP.WordRAM.Groups.CosetOps

/-!
# Removing the solvable radical on the word RAM, part 5: inverses, chains with programs, outputs

Continuation of `WordRAM/Groups/RadicalRemoval.lean` … `RadicalRemoval4.lean` (Lemma 9). This part
provides the word-RAM (Level W) routines that compute the two outputs of `removeRadical`
(`Algorithm/RadicalRemoval.lean`): the generators `stabGensAt O S f pts` of the pointwise
stabilizer and the left transversal `cosetReps O S f pts`, for any map `f` of `GL_d(ℤ)` to
permutations given by the images `S.map f` (for Lemma 9, `f = combPerm Rg` and `pts = zPoints z`).
Every routine computes its Level-F value exactly (same lists, same order), follows the allocation
discipline of `docs/BIGNUM_BRIEF.md`, and has `exec` (and, where it is called renamed, an
`exec_rename` form) with explicit `time` and `alloc`.

## Inverses (resolving "inverses not stored")

* `InvF`: `invSol g`, the exact solutions of the systems for the columns of `g⁻¹` in the columns
  of `g`; `solNumMat_invSol` (their numerators are the entries of `g⁻¹`).
* `GLInvW` (164 registers): the record of `g` with `g⁻¹` (`GLPairAt`) from the table of `g`
  (`GLOneW`, `ColsOfIntW`, `CoordsW` (Bareiss), `IntCheckW`); `time d b`, `alloc d b` with `b` a bit
  bound on the entries of `g` (for `Q`-isometries `b` comes from Eq. (20), `TupleTransporterW`).
* `GLPairsOfW` (178 registers): `GLListAt S → GLPairListAt S`; the pointer cells are filled with
  the sentinel `2^w - 1` first (the solver's outputs are only known to be valid below their
  frontiers), so every record stays valid (`GLPairAt.congr_sent`).

## Pointwise stabilizers with programs (`PermGroup.pstab`)

* `SubstF`, `SubstW` (20 registers): the words of `SLP.substFrom (refsOf idx) L 0 P`;
  `time n = 24 n + 8`.
* `PStabF`: `appendGens_append`, `pstabStep_eq` (`pstabStep` by the indices `pruneIdx`),
  `pstabInit_idx`, `slpRefsLe_schreier`, `pstabChain_prog_append` (programs only grow).
* `StabChainAt`: a chain state (shared program `SLPAt`, generators `PermListAt`, indices, word
  count).
* `PStabInitW`, `PStabStepW` (`110 + (C.r + 16)` registers; `SchreierW`, `PermProgToListW`,
  `PruneW` with the membership code `C`, `ArrayCopy`, `SubstW`): refine `pstabInit` and `pstabStep`
  exactly; `PStabStepW.time C N s W = frontTime N s + PruneW.time C N (N s) + prepTime W +
  N s (appTime N + 2) + 40` for `s` generators and a shared program of `W` words.
* `PStabW` (`16 + (110 + (C.r + 16))` registers): refines `pstabChain O S βs` exactly (hence
  `pstab`, `pstab_eq_state`), through a word array of points; `time C N s np`, `alloc C N s np`
  at the worst sizes (`N²` generators, `length_perms_pstabChain_le`; `wordBound N s np` words,
  `words_pstabChain_le`).

## The outputs of Lemma 9

* `RemRadF` (Level F): `stabGensAt_eq`, `stabGensAt_take_eq` (`stabGensAt` is read off the values
  of the one shared program of the chain, `SLP.eval_take`); `repsFrom`, `map_eval_cosetProgs`,
  `cosetReps_eq`, `repsFrom_take` (`cosetReps` level by level as values: the programs
  `SLP.mul (SLP.subst …) q` of `cosetProgs` are never built, `SLP.eval_subst`, `SLP.eval_mul`);
  membership in `⟨S⟩` and the sizes `length_repsFrom_le`.
* `GatherW` (16 registers): the values with given indices (`l.map (V.getD · 1)`); `MulRowW`
  (84 registers): a row of products `v · L'[j]` (`GLMulW`) stored into sentinel cells
  (`GLPairAt.keep_sent`); `TransLevelW` (120 registers): one level
  `levelOf H (orbitTransversal ps β) L'` (`OrbitTransversalW`, `SLPEvalGLW`, `MulRowW`).
* `ChainRepsW` (`32 + (178 + (C.r + 16))` registers): **`stabGensAt O S f pts` and
  `cosetReps O S f pts` exactly**, for generators `S` (`GLListAt`) and their images `S.map f`
  (`PermListAt`): the chain through all points, `GLPairsOfW`, one `SLPEvalGLW` on the shared
  program, `GatherW`; then for each level from the last, the chain through the prefix, `GatherW`
  and `TransLevelW`. Output: two `GLPairListAt` (matrices with inverses).

## Hazard

Cited codes are called only inside `PruneW` (which uses only the flag); every array reserved
before a call is either filled with the sentinel (`GLPairsOfW`, `TransLevelW`) or reserved after
the last oracle call of its phase (`PStabStepW`, `PStabInitW`).

## Not done here

The top-level composition `removeRadical O P16 S` (`PermOf3ListW`, `PermOf2ListW`,
`RadicalGensW`, `Mat3ListW`, `SocleFiltrationW`, `CombListW`, `SearchW`, the six points from the
search index, then `ChainRepsW` with `f = combPerm Rg`, `pts = zPoints z`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace RadicalRemovalW

/-! ### Level F: the inverse of an integer unimodular matrix by exact solving -/

namespace InvF

open Algorithm CosetOps Cslib.LinearAlgebra

variable {d : ℕ}

/-- The columns of the identity, as read from its integer table, are the columns of the rational
identity matrix. -/
theorem cols_one :
    (fun i l : Fin d => ((((1 : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) l i : ℤ) : ℚ)) =
      colsOf (1 : Matrix (Fin d) (Fin d) ℚ) := by
  funext i l
  rw [Units.val_one]
  simp only [colsOf, Matrix.one_apply]
  split_ifs <;> simp

/-- The solution of the system for column `i` of `g⁻¹`: the coordinates of the unit vector `e_i`
in the columns of `g` (it exists, `isSome_inv_sol`). -/
def invSol (g : GL (Fin d) ℤ) (i : Fin d) : List ℚ :=
  (ratSolve (coordSys (colsOf (ratMat g.1)) (colsOf 1 i))).solution.get (isSome_inv_sol g 1 i)

/-- The systems for the columns of `g⁻¹` are solved by `invSol`. -/
theorem solution_eq_invSol (g : GL (Fin d) ℤ) (i : Fin d) :
    (ratSolve (coordSys (colsOf (ratMat g.1)) (colsOf 1 i))).solution = some (invSol g i) :=
  (Option.some_get _).symm

/-- **The numerators of the solutions are the entries of `g⁻¹`** (the solutions are integers,
since `g` is unimodular). -/
theorem solNumMat_invSol (g : GL (Fin d) ℤ) : solNumMat (invSol g) = g⁻¹.1 := by
  have h := solMat_inv_mul g 1 (solution_eq_invSol g)
  rw [Matrix.mul_one] at h
  ext k i
  have hki := congrFun (congrFun h k) i
  simp only [solMat, Matrix.of_apply, Matrix.map_apply] at hki
  simp only [solNumMat, Matrix.of_apply, hki, Rat.num_intCast]

/-- The rational entries of the columns of an integer matrix with entries of at most `2^b` in
absolute value are within `2^b`. -/
theorem cols_bound {M : Matrix (Fin d) (Fin d) ℤ} {b : ℕ} (hb : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (k l : Fin d) :
    (((M l k : ℤ) : ℚ)).num.natAbs ≤ 2 ^ b ∧ (((M l k : ℤ) : ℚ)).den ≤ 2 ^ b := by
  rw [Rat.num_intCast, Rat.den_intCast]
  exact ⟨hb l k, Nat.one_le_two_pow⟩

/-- The entries of the identity have absolute value at most `1`. -/
theorem one_entry_le (i j : Fin d) :
    ((((1 : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i j)).natAbs ≤ 1 := by
  rw [Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

end InvF

/-! ### `GLInvW`: the inverse of an integer unimodular matrix -/

namespace GLInvW

open TupleTransporterW CosetOps Algorithm

/-- Bank register `GLOneW.dd`. -/
abbrev oDd : Fin 164 := 0
/-- Bank register `GLOneW.frontier`. -/
abbrev oFr : Fin 164 := 1
/-- Bank register `GLOneW.res`. -/
abbrev oRes : Fin 164 := 2
/-- Bank register `ColsOfIntW.pu`. -/
abbrev cPu : Fin 164 := 0
/-- Bank register `ColsOfIntW.frontier`. -/
abbrev cFr : Fin 164 := 1
/-- Bank register `ColsOfIntW.res`. -/
abbrev cRes : Fin 164 := 2
/-- Bank register `CoordsW.pB`. -/
abbrev kPB : Fin 164 := 140
/-- Bank register `CoordsW.pY`. -/
abbrev kPY : Fin 164 := 141
/-- Bank register `CoordsW.beta`. -/
abbrev kBeta : Fin 164 := 142
/-- Bank register `CoordsW.half`. -/
abbrev kHalf : Fin 164 := 143
/-- Bank register `CoordsW.frontier`. -/
abbrev kFr : Fin 164 := 144
/-- Bank register `CoordsW.res`. -/
abbrev kRes : Fin 164 := 145
/-- Bank register `IntCheckW.pp`. -/
abbrev iPp : Fin 164 := 0
/-- Bank register `IntCheckW.dd`. -/
abbrev iDd : Fin 164 := 1
/-- Bank register `IntCheckW.frontier`. -/
abbrev iFr : Fin 164 := 2
/-- Bank register `IntCheckW.resA`. -/
abbrev iResA : Fin 164 := 3
/-- The address of the table of `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin 164 := 152
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 164 := 153
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 164 := 154
/-- The frontier. -/
abbrev frontier : Fin 164 := 155
/-- The result: the address of the record of `g` with its inverse (`GLPairAt`). -/
abbrev res : Fin 164 := 156
/-- The dimension `d`, read from the table. -/
abbrev dd : Fin 164 := 157
/-- The columns of the identity (`VecListAt`). -/
abbrev cI : Fin 164 := 158
/-- The columns of `g` (`VecListAt`). -/
abbrev cG : Fin 164 := 159
/-- The array of pointers to the solutions. -/
abbrev sol : Fin 164 := 160
/-- The table of `g⁻¹`. -/
abbrev tab : Fin 164 := 161
/-- Scratch. -/
abbrev t : Fin 164 := 162
/-- Constant one. -/
abbrev one : Fin 164 := 163

/-- The identity (`GLOneW`) and its columns (`ColsOfIntW`), the columns of `g` (`ColsOfIntW`), the
coordinates of the unit vectors in the columns of `g` (`CoordsW`), the integer table of the
numerators (`IntCheckW`), and the record of `g` (shared) with `g⁻¹` at the frontier. -/
def program : Code .standard 164 := ram[
  one ← #1; dd ← *pg;
  oDd ← dd; oFr ← frontier; ⟪GLOneW.program.rename (natBank (by norm_num))⟫;
  t ← oRes; t ← *t; frontier ← oFr;
  cPu ← t; cFr ← frontier; ⟪ColsOfIntW.program.rename (natBank (by norm_num))⟫;
  cI ← cRes; frontier ← cFr;
  cPu ← pg; cFr ← frontier; ⟪ColsOfIntW.program.rename (natBank (by norm_num))⟫;
  cG ← cRes; frontier ← cFr;
  kPB ← cG; kPY ← cI; kBeta ← beta; kHalf ← half; kFr ← frontier;
  ⟪CoordsW.program.rename (natBank (by norm_num))⟫; sol ← kRes; frontier ← kFr;
  iPp ← sol; iDd ← dd; iFr ← frontier; ⟪IntCheckW.program.rename (natBank (by norm_num))⟫;
  tab ← iResA; frontier ← iFr;
  res ← frontier; *res ← pg; t ← res + one; *t ← tab; frontier ← t + one ]

/-- The instruction bound, for dimension `d` and entries of absolute value at most `2^b`. -/
def time (d b : ℕ) : ℕ :=
  GLOneW.time d + 2 * ColsOfIntW.time d + CoordsW.time d d b + IntCheckW.time d + 40

/-- The cells allocated at the frontier. -/
def alloc (d b : ℕ) : ℕ :=
  GLOneW.alloc d + 2 * ColsOfIntW.alloc d + CoordsW.alloc d d b + IntCheckW.alloc d + 2

set_option maxHeartbeats 12000000 in
/-- **The inverse of an integer unimodular matrix** (exactly). For `w ≥ 2`, the radix in `beta`,
`w / 2` in `half`, the table of `g ∈ GL_d(ℤ)` at `pg` (`IntMatTableAt`) below the frontier `f`,
entries of absolute value at most `2^b`, and `f + alloc d b` fitting a word, the program computes
the coordinates of the unit vectors in the columns of `g` by exact rational solving (`CoordsW`,
Bareiss), which are the columns of `g⁻¹`, takes their numerators (`IntCheckW`; they are integers),
and writes the record of `g` with its inverse (`GLPairAt`: the table of `g` is shared, the table of
`g⁻¹` is new) at the address left in `res`, two cells below the final frontier, within
`time d b` instructions. Memory below `f` and the registers `pg`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 164) {dim b f : ℕ} {g : GL (Fin dim) ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f) (hb : ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + alloc dim b)) :
    ∃ y, ExecWithin w program x y (time dim b) ∧
      GLPairAt w y.mem (y.regs res) g (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier = y.regs res + 2 ∧ y.regs frontier ≤ f + alloc dim b ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pg = x.regs pg ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  rw [hPG] at hg
  obtain ⟨hgsz, hgr, -, -⟩ := intMatTableAt_iff.1 hg
  have hal : alloc dim b = GLOneW.alloc dim + 2 * ColsOfIntW.alloc dim +
      CoordsW.alloc dim dim b + IntCheckW.alloc dim + 2 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hPG, hgr, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs oDd = dim := by subst hx₁; wram_simp
  have e₂ : x₁.regs oFr = f := by subst hx₁; wram_simp [hf]
  have g₁ : ∀ q : Fin 164, 152 ≤ q.val → q ≠ one → q ≠ dd → x₁.regs q = x.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ oDd := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ oFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁dd : x₁.regs dd = dim := by subst hx₁; wram_simp
  wram_call (GLOneW.exec hw (x₁.comap (natBank (k := 16) (n := 164) (by norm_num)))
      (dim := dim) (f := f) e₁ e₂ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs oRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, v = f + GLOneW.alloc dim := ⟨_, rfl⟩
  have hfr₁' : y₁.regs oFr = F₁ := by rw [hF₁]; exact hfr₁
  have hI₁ : GLPairAt w y₁.mem f (1 : GL (Fin dim) ℤ) F₁ := by
    rw [hF₁]; exact hP₁ y₁.mem fun _ _ _ => rfl
  have k₁ : ∀ q : Fin 164, 152 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pg : y₁.regs pg = PG := by
    rw [k₁ pg (by decide), g₁ pg (by decide) (by decide) (by decide), hPG]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by decide), g₁ beta (by decide) (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by decide), g₁ half (by decide) (by decide) (by decide), hhalf]
  have y₁dd : y₁.regs dd = dim := by rw [k₁ dd (by decide), x₁dd]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  wram_exec [hres₁', hfr₁']
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₃ : x₂.regs cFr = F₁ := by subst hx₂; wram_simp
  have e₄ : IntMatTableAt w x₂.mem (x₂.regs cPu) (1 : GL (Fin dim) ℤ).1 F₁ := by
    rw [em₂, show x₂.regs cPu = y₁.mem f by subst hx₂; wram_simp]
    exact hI₁.2.1
  have g₂ : ∀ q : Fin 164, 152 ≤ q.val → q ≠ t → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ cPu := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ cFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₂
    wram_simp
  wram_call (ColsOfIntW.exec hw (x₂.comap (natBank (k := 16) (n := 164) (by norm_num)))
      (M := (1 : GL (Fin dim) ℤ).1) (f := F₁) e₃ e₄ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs cRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, v = F₁ + ColsOfIntW.alloc dim := ⟨_, rfl⟩
  have hfr₂' : y₂.regs cFr = F₂ := by rw [hF₂]; exact hfr₂
  have hV₂' : VecListAt w y₂.mem F₁ (fun i l : Fin dim =>
      ((((1 : GL (Fin dim) ℤ) : Matrix (Fin dim) (Fin dim) ℤ) l i : ℤ) : ℚ)) F₂ := by
    rw [← hfr₂']; exact hV₂
  have k₂ : ∀ q : Fin 164, 152 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have y₂pg : y₂.regs pg = PG := by
    rw [k₂ pg (by decide), g₂ pg (by decide) (by decide) (by decide), y₁pg]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide), g₂ beta (by decide) (by decide) (by decide), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide), g₂ half (by decide) (by decide) (by decide), y₁half]
  have y₂dd : y₂.regs dd = dim := by
    rw [k₂ dd (by decide), g₂ dd (by decide) (by decide) (by decide), y₁dd]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide), g₂ one (by decide) (by decide) (by decide), y₁one]
  wram_exec [hres₂', hfr₂', y₂pg]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have e₅ : x₃.regs cFr = F₂ := by subst hx₃; wram_simp
  have e₆ : IntMatTableAt w x₃.mem (x₃.regs cPu) g.1 F₂ := by
    rw [em₃, show x₃.regs cPu = PG by subst hx₃; wram_simp]
    refine (hg.mono_mem fun c hc => ?_).mono (by omega)
    rw [m₂ c (by omega), m₁ c hc]
  have g₃ : ∀ q : Fin 164, 152 ≤ q.val → q ≠ cI → q ≠ frontier → x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ cPu := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ cFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₃
    wram_simp
  have x₃cI : x₃.regs cI = F₁ := by subst hx₃; wram_simp
  wram_call (ColsOfIntW.exec hw (x₃.comap (natBank (k := 16) (n := 164) (by norm_num)))
      (M := g.1) (f := F₂) e₅ e₆ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hV₃, hfr₃, hmem₃, -⟩, hout₃⟩
  have hres₃' : y₃.regs cRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, v = F₂ + ColsOfIntW.alloc dim := ⟨_, rfl⟩
  have hfr₃' : y₃.regs cFr = F₃ := by rw [hF₃]; exact hfr₃
  have hV₃' : VecListAt w y₃.mem F₂ (colsOf (ratMat g.1)) F₃ := by
    rw [← hfr₃']; exact hV₃
  have k₃ : ∀ q : Fin 164, 152 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have y₃pg : y₃.regs pg = PG := by
    rw [k₃ pg (by decide), g₃ pg (by decide) (by decide) (by decide), y₂pg]
  have y₃beta : y₃.regs beta = radix w := by
    rw [k₃ beta (by decide), g₃ beta (by decide) (by decide) (by decide), y₂beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [k₃ half (by decide), g₃ half (by decide) (by decide) (by decide), y₂half]
  have y₃dd : y₃.regs dd = dim := by
    rw [k₃ dd (by decide), g₃ dd (by decide) (by decide) (by decide), y₂dd]
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by decide), g₃ one (by decide) (by decide) (by decide), y₂one]
  have y₃cI : y₃.regs cI = F₁ := by rw [k₃ cI (by decide), x₃cI]
  wram_exec [hres₃', hfr₃', y₃cI, y₃beta, y₃half]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have hY₄ : VecListAt w x₄.mem (x₄.regs kPY) (colsOf (1 : Matrix (Fin dim) (Fin dim) ℚ)) F₃ := by
    rw [em₄, show x₄.regs kPY = F₁ by subst hx₄; wram_simp, ← InvF.cols_one]
    exact (hV₂'.mono_mem fun c hc => m₃ c (by omega)).mono_cosets (by omega)
  have hB₄ : VecListAt w x₄.mem (x₄.regs kPB) (colsOf (ratMat g.1)) F₃ := by
    rw [em₄, show x₄.regs kPB = F₂ by subst hx₄; wram_simp]
    exact hV₃'
  have hBb : ∀ k l, ((colsOf (ratMat g.1)) k l).num.natAbs ≤ 2 ^ b ∧
      ((colsOf (ratMat g.1)) k l).den ≤ 2 ^ b := fun k l => InvF.cols_bound hb k l
  have hYb : ∀ j l, ((colsOf (1 : Matrix (Fin dim) (Fin dim) ℚ)) j l).num.natAbs ≤ 2 ^ b ∧
      ((colsOf (1 : Matrix (Fin dim) (Fin dim) ℚ)) j l).den ≤ 2 ^ b := by
    intro j l
    rw [← InvF.cols_one]
    refine ⟨?_, ?_⟩
    · rw [Rat.num_intCast]
      exact (InvF.one_entry_le l j).trans Nat.one_le_two_pow
    · rw [Rat.den_intCast]
      exact Nat.one_le_two_pow
  have g₄ : ∀ q : Fin 164, 152 ≤ q.val → q ≠ cG → q ≠ frontier → x₄.regs q = y₃.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ kPB := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ kPY := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ kBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ kHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : q ≠ kFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₄
    wram_simp
  wram_call (CoordsW.exec hw (x₄.comap (natBank (k := 152) (n := 164) (by norm_num)))
      (B := colsOf (ratMat g.1)) (Y := colsOf (1 : Matrix (Fin dim) (Fin dim) ℚ)) (f := F₃)
      (b := b)
      (by show x₄.regs kBeta = radix w; subst hx₄; wram_simp [y₃beta])
      (by show x₄.regs kHalf = w / 2; subst hx₄; wram_simp [y₃half])
      (by show x₄.regs kFr = F₃; subst hx₄; wram_simp)
      hB₄ hY₄ hBb hYb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨-, hsol₄, hlo₄, hres₄, hhi₄, hmem₄, -, -, -, -⟩,
      hout₄⟩
  obtain ⟨P, hP⟩ : ∃ v, y₄.regs kRes = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs kFr = v := ⟨_, rfl⟩
  have hsol₄' : ∀ i : Fin dim, VecAt w y₄.mem (y₄.mem (P + i))
      (fun k : Fin dim => (InvF.invSol g i).getD k 0) F₄ := by
    intro i
    have := hsol₄ i (InvF.invSol g i) (InvF.solution_eq_invSol g i)
    rw [← hP, ← hF₄]
    exact this
  have hlo₄' : F₃ ≤ P := by rw [← hP]; exact hlo₄
  have hres₄' : P + dim ≤ F₄ := by rw [← hP, ← hF₄]; exact hres₄
  have hhi₄' : F₄ ≤ F₃ + CoordsW.alloc dim dim b := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ q : Fin 164, 152 ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q (natBank_ne _ hq)
  have m₄ : ∀ c < F₃, y₄.mem c = y₃.mem c := fun c hc => by rw [hmem₄ c hc, em₄]
  have y₄pg : y₄.regs pg = PG := by
    rw [k₄ pg (by decide), g₄ pg (by decide) (by decide) (by decide), y₃pg]
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by decide), g₄ beta (by decide) (by decide) (by decide), y₃beta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [k₄ half (by decide), g₄ half (by decide) (by decide) (by decide), y₃half]
  have y₄dd : y₄.regs dd = dim := by
    rw [k₄ dd (by decide), g₄ dd (by decide) (by decide) (by decide), y₃dd]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by decide), g₄ one (by decide) (by decide) (by decide), y₃one]
  wram_exec [hP, hF₄, y₄dd]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ q : Fin 164, 152 ≤ q.val → q ≠ sol → q ≠ frontier → x₅.regs q = y₄.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ iPp := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ iDd := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ iFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₅
    wram_simp
  wram_call (IntCheckW.exec hw (x₅.comap (natBank (k := 24) (n := 164) (by norm_num)))
      (d := dim) (s := InvF.invSol g) (f := F₄)
      (by show x₅.regs iFr = F₄; subst hx₅; wram_simp)
      (by show x₅.regs iDd = dim; subst hx₅; wram_simp)
      (by show x₅.regs iPp + dim ≤ F₄; subst hx₅; wram_simp; exact hres₄')
      (by
        intro i
        show VecAt w x₅.mem (x₅.mem (x₅.regs iPp + i)) _ F₄
        rw [em₅, show x₅.regs iPp = P by subst hx₅; wram_simp]
        exact hsol₄' i)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₅ ⟨⟨-, hresA₅, -, hA₅, -, hfr₅, hmem₅, -, -⟩, hout₅⟩
  have hresA₅' : y₅.regs iResA = F₄ := hresA₅
  obtain ⟨F₅, hF₅⟩ : ∃ v, v = F₄ + IntCheckW.alloc dim := ⟨_, rfl⟩
  have hfr₅' : y₅.regs iFr = F₅ := by rw [hF₅]; exact hfr₅
  have hA₅' : IntMatTableAt w y₅.mem F₄ g⁻¹.1 F₅ := by
    rw [← InvF.solNumMat_invSol g, ← hfr₅']; exact hA₅
  have k₅ : ∀ q : Fin 164, 152 ≤ q.val → y₅.regs q = x₅.regs q :=
    fun q hq => hout₅ q (natBank_ne _ (by omega))
  have m₅ : ∀ c < F₄, y₅.mem c = y₄.mem c := fun c hc => by rw [hmem₅ c hc, em₅]
  have y₅pg : y₅.regs pg = PG := by
    rw [k₅ pg (by decide), g₅ pg (by decide) (by decide) (by decide), y₄pg]
  have y₅beta : y₅.regs beta = radix w := by
    rw [k₅ beta (by decide), g₅ beta (by decide) (by decide) (by decide), y₄beta]
  have y₅half : y₅.regs half = w / 2 := by
    rw [k₅ half (by decide), g₅ half (by decide) (by decide) (by decide), y₄half]
  have y₅one : y₅.regs one = 1 := by
    rw [k₅ one (by decide), g₅ one (by decide) (by decide) (by decide), y₄one]
  have hmemall : ∀ c < f, y₅.mem c = x.mem c := fun c hc => by
    rw [m₅ c (by omega), m₄ c (by omega), m₃ c (by omega), m₂ c (by omega), m₁ c hc]
  have f₅1 : Fits w (F₅ + 1) := hfit.of_le (by omega)
  have f₅2 : Fits w (F₅ + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hresA₅', hfr₅', y₅pg, y₅one]
  refine ⟨by unfold time; omega, ⟨by wram_simp; omega, ?_, ?_⟩, by wram_simp; omega,
    by wram_simp, by wram_simp; omega, fun c hc => ?_, ?_, ?_, ?_⟩
  · wram_simp
    refine (hg.mono_mem fun c hc => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmemall c hc]
  · wram_simp
    refine (hA₅'.mono_mem fun c hc => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · wram_simp
    exact hmemall c hc
  · wram_simp [y₅pg, hPG]
  · wram_simp [y₅beta]
  · wram_simp [y₅half]

/-- **The inverse on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 164 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim b f : ℕ} {g : GL (Fin dim) ℤ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hb : ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b) (hfit : Fits w (f + alloc dim b)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim b) ∧
      GLPairAt w y.mem (y.regs (gr res)) g (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) = y.regs (gr res) + 2 ∧
      y.regs (gr frontier) ≤ f + alloc dim b ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr half) = w / 2 ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hbeta hhalf hf hg hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end GLInvW

/-! ### `GLPairsOfW`: a list of matrices with their inverses -/

namespace GLPairsOfW

open TupleTransporterW

/-- Bank register `GLInvW.pg`. -/
abbrev gPg : Fin 178 := 152
/-- Bank register `GLInvW.beta`. -/
abbrev gBeta : Fin 178 := 153
/-- Bank register `GLInvW.half`. -/
abbrev gHalf : Fin 178 := 154
/-- Bank register `GLInvW.frontier`. -/
abbrev gFr : Fin 178 := 155
/-- Bank register `GLInvW.res`. -/
abbrev gRes : Fin 178 := 156
/-- The address of the list `S` (`GLListAt`; preserved). -/
abbrev pl : Fin 178 := 164
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 178 := 165
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 178 := 166
/-- The frontier. -/
abbrev frontier : Fin 178 := 167
/-- The result: the address of the list with inverses (`GLPairListAt`), the initial frontier. -/
abbrev res : Fin 178 := 168
/-- The length of the list. -/
abbrev n : Fin 178 := 169
/-- Loop index. -/
abbrev kk : Fin 178 := 170
/-- Scratch. -/
abbrev t : Fin 178 := 171
/-- Constant one. -/
abbrev one : Fin 178 := 172
/-- The first pointer cell of the input list. -/
abbrev pl1 : Fin 178 := 173
/-- The first pointer cell of the output list. -/
abbrev res1 : Fin 178 := 174
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 178 := 175
/-- The cell being filled with the sentinel. -/
abbrev fl : Fin 178 := 176
/-- The end of the reserved cells. -/
abbrev lim : Fin 178 := 177

/-- Fill the cell `fl` with the sentinel. -/
def fillBody : Code .standard 178 := ram[ *fl ← vv; fl ← fl + one ]

/-- Fill `[fl, lim)` with the sentinel. -/
def fillLoop : Code .standard 178 := .loop (.lt fl lim) fillBody

/-- The sentinel, the length cell and the pointer cells of the output (filled with the sentinel). -/
def setup : Code .standard 178 := ram[
  one ← #1; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one; res ← frontier; n ← *pl; *res ← n; pl1 ← pl + one; res1 ← res + one;
  lim ← res1 + n; frontier ← lim; fl ← res1; ⟪fillLoop⟫; kk ← #0 ]

/-- One element: its inverse (`GLInvW`), and the pointer to the record in the output. -/
def body : Code .standard 178 := ram[
  t ← pl1 + kk; t ← *t; gPg ← t; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪GLInvW.program.rename (natBank (by norm_num))⟫; frontier ← gFr; t ← res1 + kk; *t ← gRes;
  kk ← kk + one ]

/-- All elements. -/
def loop : Code .standard 178 := .loop (.lt kk n) body

/-- **The list with inverses** (refines the identity on `List (GL (Fin d) ℤ)`, from `GLListAt` to
`GLPairListAt`). -/
def program : Code .standard 178 := ram[ ⟪setup⟫; ⟪loop⟫ ]

/-- The instruction bound of one element. -/
def bodyTime (d b : ℕ) : ℕ := GLInvW.time d b + 12

/-- The instruction bound for `s` elements of dimension `d` with entries of absolute value at most
`2^b`. -/
def time (s d b : ℕ) : ℕ := s * (bodyTime d b + 2) + 4 * s + 40

/-- The cells allocated: the output list and the records with the inverses. -/
def alloc (s d b : ℕ) : ℕ := 1 + s + s * GLInvW.alloc d b

/-- The invariant after `k` elements, with `A` the allocation of one call of `GLInvW`. -/
def Inv (w : ℕ) (x : Data 178) {d : ℕ} (S : List (GL (Fin d) ℤ)) (f A : ℕ) (k : ℕ)
    (y : Data 178) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧
    y.regs n = S.length ∧ y.regs one = 1 ∧ y.regs pl1 = x.regs pl + 1 ∧ y.regs res1 = f + 1 ∧
    f + 1 + S.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 1 + S.length + k * A ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = S.length ∧
    (∀ j (hj : j < S.length), j < k →
      GLPairAt w y.mem (y.mem (f + 1 + j)) S[j] (y.regs frontier)) ∧
    ∀ j, k ≤ j → j < S.length → y.mem (f + 1 + j) = 2 ^ w - 1

set_option maxHeartbeats 4000000 in
/-- **One element.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 178} {d b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hS : GLListAt w x.mem (x.regs pl) S f) (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + alloc S.length d b)) (y : Data 178)
    (hy : Inv w x S f (GLInvW.alloc d b) (y.regs kk) y) (hlt : y.regs kk < S.length) :
    ∃ z, ExecWithin w body y z (bodyTime d b) ∧
      Inv w x S f (GLInvW.alloc d b) (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpl, hbeta, hhalf, hres, hn, hone, hpl1, hres1, hlo, hhi, hmem, hlen, hrec, hsent⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hrec
  have hal : alloc S.length d b = 1 + S.length + S.length * GLInvW.alloc d b := rfl
  have hSf := hS.1
  have hkA : (k + 1) * GLInvW.alloc d b ≤ S.length * GLInvW.alloc d b :=
    Nat.mul_le_mul_right _ hlt
  have hkA' : k * GLInvW.alloc d b + GLInvW.alloc d b = (k + 1) * GLInvW.alloc d b := by ring
  have hfF : Fits w (F + GLInvW.alloc d b) := hfit.of_le (by omega)
  have hfpk : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
  have hffk : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hyk : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := hmem _ (by omega)
  have hT : IntMatTableAt w y.mem (x.mem (x.regs pl + 1 + k)) S[k].1 F :=
    ((hS.2.2 k hlt).mono_mem hmem).mono (by omega)
  have hbk : ∀ i j, (S[k].1 i j).natAbs ≤ 2 ^ b := hb _ (List.getElem_mem hlt)
  unfold body
  wram_exec [hpl1, hk, hyk, hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 178, 164 ≤ r.val → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ gPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ gBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ gHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ gFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  wram_call (GLInvW.exec hw (y₁.comap (natBank (k := 164) (n := 178) (by norm_num)))
      (g := S[k]) (b := b) (f := F)
      (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs gHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs gFr = F; subst hy₁; wram_simp [hF])
      (by
        show IntMatTableAt w y₁.mem (y₁.regs gPg) S[k].1 F
        rw [em₁, show y₁.regs gPg = x.mem (x.regs pl + 1 + k) by subst hy₁; wram_simp]
        exact hT)
      hbk hfF)
    renamed (natBank_injective _) with y₂ ⟨⟨hR₂, hlo₂, hfr₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs gFr = v := ⟨_, rfl⟩
  have hR₂' : GLPairAt w y₂.mem R S[k] F₂ := by rw [← hR, ← hF₂]; exact hR₂
  have hlo₂' : F ≤ R := by rw [← hR]; exact hlo₂
  have hfr₂' : F₂ = R + 2 := by rw [← hR, ← hF₂]; exact hfr₂
  have hhi₂' : F₂ ≤ F + GLInvW.alloc d b := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin 178, 164 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂res1 : y₂.regs res1 = f + 1 := by
    rw [k₂ res1 (by decide), g₁ res1 (by decide) (by decide), hres1]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide), g₁ kk (by decide) (by decide), hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), g₁ one (by decide) (by decide), hone]
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have hsk : y₂.mem (f + 1 + k) = 2 ^ w - 1 := by
    rw [m₂ _ (by omega)]; exact hsent k le_rfl hlt
  have fF₂ : Fits w F₂ := hfit.of_le (by omega)
  have keep : ∀ {p : ℕ} {g : GL (Fin d) ℤ}, GLPairAt w y₂.mem p g F₂ →
      GLPairAt w (Function.update y₂.mem (f + 1 + k) R) p g F₂ := fun h =>
    GLPairAt.congr_sent hw fF₂ h fun a ha => by
      rw [Function.update_of_ne (fun e => by subst e; omega)]
  wram_exec [hR, hF₂, y₂res1, y₂kk, y₂one]
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_,
    fun j hj hjk => ?_, fun j hj₁ hj₂ => ?_⟩, by wram_simp [y₂kk]⟩
  · wram_simp
    rw [k₂ pl (by decide), g₁ pl (by decide) (by decide), hpl]
  · wram_simp
    rw [k₂ beta (by decide), g₁ beta (by decide) (by decide), hbeta]
  · wram_simp
    rw [k₂ half (by decide), g₁ half (by decide) (by decide), hhalf]
  · wram_simp
    rw [k₂ res (by decide), g₁ res (by decide) (by decide), hres]
  · wram_simp
    rw [k₂ n (by decide), g₁ n (by decide) (by decide), hn]
  · wram_simp [y₂one]
  · wram_simp
    rw [k₂ pl1 (by decide), g₁ pl1 (by decide) (by decide), hpl1]
  · wram_simp [y₂res1]
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [m₂ c (by omega)]
    exact hmem c hc
  · wram_simp
    rw [m₂ f (by omega)]
    exact hlen
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | hjk'
    · have hne : f + 1 + j ≠ f + 1 + k := by omega
      simp only [Data.write_mem_of_ne hne, Data.set_mem_apply]
      rw [m₂ _ (by omega)]
      refine keep ?_
      exact ((hrec j hj hjk').mono_mem m₂).mono (by omega)
    · subst hjk'
      simp only [Data.write_mem_self]
      exact keep hR₂'
  · wram_simp
    rw [m₂ _ (by omega)]
    exact hsent j (by omega) hj₂

set_option maxHeartbeats 2000000 in
/-- **The setup**: the sentinel, the length cell, and the pointer cells filled with the
sentinel. -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 178) {d b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLListAt w x.mem (x.regs pl) S f) (hfit : Fits w (f + alloc S.length d b)) :
    ∃ y, ExecWithin w setup x y (4 * S.length + 25) ∧
      Inv w x S f (GLInvW.alloc d b) (y.regs kk) y ∧ y.regs kk = 0 := by
  have hal : alloc S.length d b = 1 + S.length + S.length * GLInvW.alloc d b := rfl
  have hSf := hS.1
  have hSlen := hS.2.1
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + alloc S.length d b < 2 ^ w := hfit
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ffn : Fits w (f + 1 + S.length) := hfit.of_le (by omega)
  have fpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold setup
  wram_exec [hsh, hV2, hf, hSlen]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update x.mem f S.length := by subst hy₁; rfl
  have hy₁fl : y₁.regs fl = f + 1 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨-, g₁, g₂, g₃, gsent, gmem, gregs⟩, -⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := fillBody) (N := f + 1 + S.length) (T := 2)
    (fun c y => f + 1 ≤ c ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs lim = f + 1 + S.length ∧
      y.regs one = 1 ∧ (∀ e, f + 1 ≤ e → e < c → y.mem e = 2 ^ w - 1) ∧
      (∀ e, (e < f + 1 ∨ c ≤ e) → y.mem e = y₁.mem e) ∧ ∀ r, r ≠ fl → y.regs r = y₁.regs r)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs fl = c := ⟨_, rfl⟩
      rw [hc] at e₀ e₄ e₅ hlt ⊢
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold fillBody
      wram_exec [hc, e₁, e₃]
      refine ⟨⟨by omega, by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃],
        fun e he₁ he₂ => ?_, fun e he => ?_, fun r hr => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he₂ with he₂ | rfl
        · have : e ≠ c := by omega
          wram_simp
          exact e₄ e he₁ he₂
        · wram_simp
      · have : e ≠ c := by omega
        wram_simp
        exact e₅ e (by omega)
      · rw [Data.set_regs_of_ne hr, Data.write_regs]
        exact e₆ r hr)
    (by rw [hy₁fl]; omega)
    (by
      rw [hy₁fl]
      refine ⟨le_rfl, by subst hy₁; wram_simp, by subst hy₁; wram_simp,
        by subst hy₁; wram_simp, fun e he₁ he₂ => absurd he₂ (by omega),
        fun e _ => rfl, fun r _ => rfl⟩)
  rw [hy₁fl] at hy₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  have r₂ : ∀ q : Fin 178, q ≠ fl → q ≠ kk → y₂.regs q = y₁.regs q := fun q h₁ _ => gregs q h₁
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_,
    fun j _ hj => absurd hj (by wram_simp), fun j _ hj₂ => ?_⟩, by wram_simp⟩
  · wram_simp; rw [r₂ pl (by decide) (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [r₂ beta (by decide) (by decide)]; subst hy₁; wram_simp [hbeta]
  · wram_simp; rw [r₂ half (by decide) (by decide)]; subst hy₁; wram_simp [hhalf]
  · wram_simp; rw [r₂ res (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  · wram_simp; rw [r₂ n (by decide) (by decide)]; subst hy₁; wram_simp [hSlen]
  · wram_simp [g₃]
  · wram_simp; rw [r₂ pl1 (by decide) (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [r₂ res1 (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  · wram_simp; rw [r₂ frontier (by decide) (by decide)]; subst hy₁; wram_simp [hf]; omega
  · wram_simp; rw [r₂ frontier (by decide) (by decide)]; subst hy₁; wram_simp [hf]; omega
  · wram_simp
    rw [gmem c (Or.inl (by omega)), em₁, Function.update_of_ne (by omega)]
  · wram_simp
    rw [gmem f (Or.inl (by omega)), em₁, Function.update_self]
  · wram_simp
    exact gsent _ (by omega) (by omega)

/-- **The list with inverses.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, a list `S` of
elements of `GL_d(ℤ)` at `pl` (`GLListAt`) below the frontier `f`, with entries of absolute value at
most `2^b`, and `f + alloc |S| d b` fitting a word, the program writes at `f` the list `S` with the
inverses (`GLPairListAt`: the length, the pointers to the records of `GLInvW`, which share the
tables of `S`), leaves `f` in `res`, within `time |S| d b` instructions. The pointer cells are
filled with the sentinel `2^w - 1` before the first inversion and each pointer is stored into a
cell still holding it, so every record stays valid (`GLPairAt.congr_sent`; the outputs of the
exact solver inside `GLInvW` are only known to be valid below their frontiers). Memory below `f`
and the registers `pl`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 178) {d b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLListAt w x.mem (x.regs pl) S f) (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + alloc S.length d b)) :
    ∃ y, ExecWithin w program x y (time S.length d b) ∧ y.regs res = f ∧
      GLPairListAt w y.mem f S (y.regs frontier) ∧ f + 1 + S.length ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc S.length d b ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc S.length d b = 1 + S.length + S.length * GLInvW.alloc d b := rfl
  obtain ⟨y₁, hy₁, hI₁, hkk₁⟩ := setup_exec hw x hf hbeta hhalf hS hfit
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, -, -, -, -, glo, ghi, gmem, glen, grec, -⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := n) (body := body)
      (Inv w x S f (GLInvW.alloc d b)) (fun y hy => hy.2.2.2.2.1)
      (body_step hw hS hb hfit) (by rw [hkk₁]; exact Nat.zero_le _) hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.of_execWithin hy₂ ?_
  refine ⟨by unfold time; omega, g₄, ⟨glo, glen, fun k hk => grec k hk hk⟩, glo,
    by rw [hal]; omega, gmem, g₁, g₂, g₃⟩

/-- **The list with inverses on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 178 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {d b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hS : GLListAt w x.mem (x.regs (gr pl)) S f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b) (hfit : Fits w (f + alloc S.length d b)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time S.length d b) ∧ y.regs (gr res) = f ∧
      GLPairListAt w y.mem f S (y.regs (gr frontier)) ∧ f + 1 + S.length ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc S.length d b ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pl) = x.regs (gr pl) ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr half) = w / 2 ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hbeta hhalf hS hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end GLPairsOfW

/-! ### Level F: the words of substituted programs -/

namespace SubstF

open Algorithm

/-- The references of a list of indices: generator `j` refers to the value with index `idx[j]`. -/
def refsOf (idx : List ℕ) : ℕ → Option ℕ := fun j => idx[j]?

/-- `substFrom` of a concatenation. -/
theorem substFrom_append_list (refs : ℕ → Option ℕ) (L : ℕ) :
    ∀ (k₀ : ℕ) (p q : SLP),
      SLP.substFrom refs L k₀ (p ++ q) =
        SLP.substFrom refs L k₀ p ++ SLP.substFrom refs L (k₀ + p.length) q
  | k₀, [], q => by simp [SLP.substFrom]
  | k₀, a :: p, q => by
    rw [List.cons_append, SLP.substFrom, SLP.substFrom, substFrom_append_list refs L (k₀ + 1) p q,
      List.length_cons, List.cons_append, show k₀ + 1 + p.length = k₀ + (p.length + 1) by omega]

/-- `substFrom` of a program with one more instruction. -/
theorem substFrom_append (refs : ℕ → Option ℕ) (L k₀ : ℕ) (p : SLP) (ins : SLPInstr) :
    SLP.substFrom refs L k₀ (p ++ [ins]) =
      SLP.substFrom refs L k₀ p ++ [SLP.substInstr refs L (k₀ + p.length) ins] := by
  rw [substFrom_append_list]
  rfl

/-- The words of the substituted prefix of `k + 1` instructions. -/
theorem slpWords_substFrom_take_succ (refs : ℕ → Option ℕ) (L : ℕ) {P : SLP} {k : ℕ}
    (hk : k < P.length) :
    slpWords (SLP.substFrom refs L 0 (P.take (k + 1))) =
      slpWords (SLP.substFrom refs L 0 (P.take k)) ++ slpInstrWords (SLP.substInstr refs L k P[k]) := by
  rw [List.take_succ_eq_append_getElem hk, substFrom_append, slpWords_append, List.length_take,
    Nat.zero_add, Nat.min_eq_left (by omega)]
  simp only [slpWords, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- A substituted instruction has two or three words. -/
theorem length_slpInstrWords_substInstr_le (refs : ℕ → Option ℕ) (L k : ℕ) (ins : SLPInstr) :
    (slpInstrWords (SLP.substInstr refs L k ins)).length ≤ 3 := by
  cases ins <;> simp [SLP.substInstr, slpInstrWords]

/-- A substituted program has at most three words per instruction. -/
theorem length_slpWords_substFrom_le (refs : ℕ → Option ℕ) (L : ℕ) :
    ∀ (k : ℕ) (P : SLP), (slpWords (SLP.substFrom refs L k P)).length ≤ 3 * P.length
  | _, [] => by simp [SLP.substFrom, slpWords_nil]
  | k, ins :: P => by
    rw [SLP.substFrom, slpWords_cons, List.length_append, List.length_cons]
    have h1 := length_slpInstrWords_substInstr_le refs L k ins
    have h2 := length_slpWords_substFrom_le refs L (k + 1) P
    omega

/-- The words of a prefix of a substituted program are at most those of the program. -/
theorem length_slpWords_substFrom_take_le (refs : ℕ → Option ℕ) (L : ℕ) (P : SLP) (k : ℕ) :
    (slpWords (SLP.substFrom refs L 0 (P.take k))).length ≤
      (slpWords (SLP.substFrom refs L 0 P)).length := by
  conv_rhs => rw [← List.take_append_drop k P]
  rw [substFrom_append_list, slpWords_append, List.length_append]
  omega

end SubstF

/-! ### `SubstW`: appending the words of a substituted program -/

namespace SubstW

open Algorithm SubstF

/-- The address of the next source word. -/
abbrev src : Fin 20 := 0
/-- The address of the next destination word. -/
abbrev dst : Fin 20 := 1
/-- The number of instructions of the source program. -/
abbrev len : Fin 20 := 2
/-- The offset `L` (the number of earlier values). -/
abbrev off : Fin 20 := 3
/-- The address of the array of references. -/
abbrev rp : Fin 20 := 4
/-- The number of references. -/
abbrev nref : Fin 20 := 5
/-- Loop index: the number of instructions done. -/
abbrev kk : Fin 20 := 6
/-- The tag of the current instruction. -/
abbrev tag : Fin 20 := 7
/-- Value scratch. -/
abbrev t : Fin 20 := 8
/-- Value scratch. -/
abbrev a : Fin 20 := 9
/-- The index of the current instruction in the new program. -/
abbrev u : Fin 20 := 10
/-- Constant zero. -/
abbrev zero : Fin 20 := 11
/-- Constant one. -/
abbrev one : Fin 20 := 12
/-- Constant two. -/
abbrev two : Fin 20 := 13
/-- Constant three. -/
abbrev three : Fin 20 := 14

/-- The reference of a generator `j` (in `t`): `idx[j]` if `j` is in range, else `u`. -/
def genRef : Code .standard 20 := ram[ if t < nref then [ a ← rp + t; a ← *a ] else [ a ← u ] ]

/-- Substitute one instruction from `src` into `dst`: `gen j ↦ mul (refs j) u`, `mul a b ↦
mul (L + a) (L + b)`, `inv a ↦ inv (L + a)`, with `u = L + k`. -/
def body : Code .standard 20 := ram[
  tag ← *src;
  if tag = zero then [
    t ← src + one; t ← *t; u ← off + kk; ⟪genRef⟫;
    *dst ← one; t ← dst + one; *t ← a; t ← dst + two; *t ← u;
    src ← src + two; dst ← dst + three ]
  else [
    if tag = one then [
      *dst ← tag; t ← src + one; t ← *t; t ← t + off; a ← dst + one; *a ← t;
      t ← src + two; t ← *t; t ← t + off; a ← dst + two; *a ← t; src ← src + three;
      dst ← dst + three ]
    else [
      *dst ← tag; t ← src + one; t ← *t; t ← t + off; a ← dst + one; *a ← t;
      src ← src + two; dst ← dst + two ] ];
  kk ← kk + one ]

/-- All instructions. -/
def loop : Code .standard 20 := .loop (.lt kk len) body

/-- Write the words of `substFrom (refsOf idx) L 0 P` at `dst`, for the `len` instructions of `P` at
`src`. -/
def program : Code .standard 20 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for `n` instructions. -/
def time (n : ℕ) : ℕ := 24 * n + 8

/-- The words written after `k` instructions. -/
def outW (idx : List ℕ) (L : ℕ) (P : SLP) (k : ℕ) : List ℕ :=
  slpWords (SLP.substFrom (refsOf idx) L 0 (P.take k))

/-- The loop invariant after `k` instructions. -/
def Inv (m₀ : ℕ → ℕ) (idx : List ℕ) (P : SLP) (L S0 D R : ℕ) (k : ℕ) (y : Data 20) : Prop :=
  y.regs src = S0 + (slpWords (P.take k)).length ∧ y.regs dst = D + (outW idx L P k).length ∧
    y.regs len = P.length ∧ y.regs off = L ∧ y.regs rp = R ∧ y.regs nref = idx.length ∧
    y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧
    (∀ j < (outW idx L P k).length, y.mem (D + j) = (outW idx L P k).getD j 0) ∧
    ∀ c, ¬(D ≤ c ∧ c < D + (outW idx L P k).length) → y.mem c = m₀ c

/-- The invariant after `k + 1` instructions, from the invariant after `k` and the effect of the
body on instruction `k`. -/
theorem inv_succ {m₀ : ℕ → ℕ} {idx : List ℕ} {P : SLP} {L S0 D R k n o : ℕ} {ins : SLPInstr}
    {y z : Data 20} (hlt : k < P.length) (hins : P[k] = ins)
    (hn : (slpWords (P.take k)).length = n) (ho : (outW idx L P k).length = o)
    (hy : Inv m₀ idx P L S0 D R k y)
    (zsrc : z.regs src = S0 + n + (slpInstrWords ins).length)
    (zdst : z.regs dst = D + o + (slpInstrWords (SLP.substInstr (refsOf idx) L k ins)).length)
    (zlen : z.regs len = y.regs len) (zoff : z.regs off = y.regs off)
    (zrp : z.regs rp = y.regs rp) (znref : z.regs nref = y.regs nref)
    (z0 : z.regs zero = y.regs zero) (z1 : z.regs one = y.regs one)
    (z2 : z.regs two = y.regs two) (z3 : z.regs three = y.regs three)
    (zV : ∀ l < (slpInstrWords (SLP.substInstr (refsOf idx) L k ins)).length,
      z.mem (D + o + l) = (slpInstrWords (SLP.substInstr (refsOf idx) L k ins)).getD l 0)
    (zout : ∀ c, ¬(D + o ≤ c ∧
      c < D + o + (slpInstrWords (SLP.substInstr (refsOf idx) L k ins)).length) →
      z.mem c = y.mem c) :
    Inv m₀ idx P L S0 D R (k + 1) z := by
  obtain ⟨-, -, hyl, hyo, hyr, hyn, hy0, hy1, hy2, hy3, hpre, hrest⟩ := hy
  have htake : slpWords (P.take (k + 1)) = slpWords (P.take k) ++ slpInstrWords ins := by
    rw [slpWords_take_succ hlt, hins]
  have htake' : outW idx L P (k + 1) =
      outW idx L P k ++ slpInstrWords (SLP.substInstr (refsOf idx) L k ins) := by
    unfold outW
    rw [slpWords_substFrom_take_succ _ _ hlt, hins]
  obtain ⟨h1, h2⟩ := words_prefix_extend (m₀ := m₀) (m := y.mem) (m' := z.mem) (D := D)
    (W := outW idx L P k) (V := slpInstrWords (SLP.substInstr (refsOf idx) L k ins))
    hpre hrest (by rw [ho]; exact zV) (by rw [ho]; exact zout)
  rw [← htake'] at h1 h2
  refine ⟨?_, ?_, by rw [zlen, hyl], by rw [zoff, hyo], by rw [zrp, hyr], by rw [znref, hyn],
    by rw [z0, hy0], by rw [z1, hy1], by rw [z2, hy2], by rw [z3, hy3], h1, h2⟩
  · rw [zsrc, htake, List.length_append, hn]; omega
  · rw [zdst, htake', List.length_append, ho]; omega

set_option maxHeartbeats 1000000 in
/-- **One instruction.** -/
theorem body_step {w : ℕ} {m₀ : ℕ → ℕ} {idx : List ℕ} {P : SLP} {L S0 D R nr : ℕ}
    (hwords : ∀ j < (slpWords P).length, m₀ (S0 + j) = (slpWords P).getD j 0)
    (hsep : S0 + (slpWords P).length ≤ D)
    (hidx : ∀ j < idx.length, m₀ (R + j) = idx.getD j 0) (hRsep : R + idx.length ≤ D)
    (hrefs : SLPRefsLe P nr) (hfo : Fits w (L + nr)) (hfl : Fits w (L + P.length))
    (hfit : Fits w (D + 3 * P.length))
    (y : Data 20) (hy : Inv m₀ idx P L S0 D R (y.regs kk) y) (hlt : y.regs kk < P.length) :
    ∃ z, ExecWithin w body y z 22 ∧ Inv m₀ idx P L S0 D R (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have hy₀ := hy
  obtain ⟨hys, hyd, hyl, hyo, hyr, hyn, hy0, hy1, hy2, hy3, hpre, hrest⟩ := hy
  have hwl := slpWords_take_add_le P hlt
  have hsplit : slpWords P =
      slpWords (P.take k) ++ slpInstrWords P[k] ++ slpWords (P.drop (k + 1)) := by
    rw [← slpWords_take_succ hlt, ← slpWords_append, List.take_append_drop]
  have holt : (outW idx L P k).length +
      (slpInstrWords (SLP.substInstr (refsOf idx) L k P[k])).length ≤ 3 * P.length := by
    have h1 : (outW idx L P (k + 1)).length ≤ 3 * P.length := by
      unfold outW
      exact (length_slpWords_substFrom_take_le _ _ _ _).trans
        (length_slpWords_substFrom_le _ _ _ _)
    unfold outW at h1 ⊢
    rw [slpWords_substFrom_take_succ _ _ hlt, List.length_append] at h1
    exact h1
  have hw : ∀ l < (slpInstrWords P[k]).length,
      y.mem (S0 + (slpWords (P.take k)).length + l) = (slpInstrWords P[k]).getD l 0 := by
    intro l hl
    rw [hrest _ (by omega), show S0 + (slpWords (P.take k)).length + l =
      S0 + ((slpWords (P.take k)).length + l) by omega, hwords _ (by omega), hsplit,
      List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ hl]
  have hmem : P[k] ∈ P := List.getElem_mem hlt
  have hk1 : Fits w (k + 1) := hfl.of_le (by omega)
  have hLk : Fits w (L + k) := hfl.of_le (by omega)
  generalize hn : (slpWords (P.take k)).length = n at hys hwl hw
  generalize hon : (outW idx L P k).length = o at hyd holt hpre hrest
  generalize hins : P[k] = ins at hw hmem hwl holt
  have hrins := hrefs ins hmem
  cases ins with
  | gen i =>
    have htag : y.mem (S0 + n) = 0 := by
      simpa [slpInstrWords] using hw 0 (by simp [slpInstrWords])
    have harg : y.mem (S0 + n + 1) = i := by
      simpa [slpInstrWords] using hw 1 (by simp [slpInstrWords])
    have hwl' : n + 2 ≤ (slpWords P).length := by simpa [slpInstrWords] using hwl
    have holt' : o + 3 ≤ 3 * P.length := by
      simpa [SLP.substInstr, slpInstrWords] using holt
    have f1 : Fits w (S0 + n + 1) := hfit.of_le (by omega)
    have f2 : Fits w (S0 + n + 2) := hfit.of_le (by omega)
    have f3 : Fits w (D + o + 1) := hfit.of_le (by omega)
    have f4 : Fits w (D + o + 2) := hfit.of_le (by omega)
    have f5 : Fits w (D + o + 3) := hfit.of_le (by omega)
    by_cases hi : i < idx.length
    · have hRi : y.mem (R + i) = idx.getD i 0 := by
        rw [hrest _ (by omega)]; exact hidx i hi
      have f6 : Fits w (R + i) := hfit.of_le (by omega)
      unfold body genRef
      wram_exec [hys, hyd, hy0, hy1, hy2, hy3, hyo, hyr, hyn, htag, harg, hi, hRi, hk]
      refine ⟨?_, by wram_simp [hk]⟩
      refine inv_succ hlt hins hn hon hy₀ (by wram_simp; rfl) (by wram_simp; rfl)
        (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
        (by wram_simp) (by wram_simp) (by wram_simp) (fun l hl => ?_) (fun c hc => ?_)
      · simp only [SLP.substInstr, slpInstrWords, List.length_cons, List.length_nil] at hl
        interval_cases l <;> wram_simp <;>
          simp [SLP.substInstr, slpInstrWords, refsOf, List.getElem?_eq_getElem hi]
      · simp only [SLP.substInstr, slpInstrWords, List.length_cons, List.length_nil] at hc
        wram_simp
    · unfold body genRef
      wram_exec [hys, hyd, hy0, hy1, hy2, hy3, hyo, hyr, hyn, htag, harg, hi, hk]
      refine ⟨?_, by wram_simp [hk]⟩
      refine inv_succ hlt hins hn hon hy₀ (by wram_simp; rfl) (by wram_simp; rfl)
        (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
        (by wram_simp) (by wram_simp) (by wram_simp) (fun l hl => ?_) (fun c hc => ?_)
      · simp only [SLP.substInstr, slpInstrWords, List.length_cons, List.length_nil] at hl
        interval_cases l <;> wram_simp <;>
          simp [SLP.substInstr, slpInstrWords, refsOf, List.getElem?_eq_none (by omega : idx.length ≤ i)]
      · simp only [SLP.substInstr, slpInstrWords, List.length_cons, List.length_nil] at hc
        wram_simp
  | mul j l =>
    have htag : y.mem (S0 + n) = 1 := by
      simpa [slpInstrWords] using hw 0 (by simp [slpInstrWords])
    have harg₁ : y.mem (S0 + n + 1) = j := by
      simpa [slpInstrWords] using hw 1 (by simp [slpInstrWords])
    have harg₂ : y.mem (S0 + n + 2) = l := by
      simpa [slpInstrWords] using hw 2 (by simp [slpInstrWords])
    have hj : j ≤ nr := hrins j (by simp [slpInstrRefs])
    have hl : l ≤ nr := hrins l (by simp [slpInstrRefs])
    have hwl' : n + 3 ≤ (slpWords P).length := by simpa [slpInstrWords] using hwl
    have holt' : o + 3 ≤ 3 * P.length := by
      simpa [SLP.substInstr, slpInstrWords] using holt
    have f1 : Fits w (S0 + n + 1) := hfit.of_le (by omega)
    have f2 : Fits w (S0 + n + 2) := hfit.of_le (by omega)
    have f2' : Fits w (S0 + n + 3) := hfit.of_le (by omega)
    have f3 : Fits w (D + o + 1) := hfit.of_le (by omega)
    have f4 : Fits w (D + o + 2) := hfit.of_le (by omega)
    have f4' : Fits w (D + o + 3) := hfit.of_le (by omega)
    have f5 : Fits w (j + L) := hfo.of_le (by omega)
    have f6 : Fits w (l + L) := hfo.of_le (by omega)
    unfold body
    wram_exec [hys, hyd, hy0, hy1, hy2, hy3, hyo, htag, harg₁, harg₂]
    refine ⟨?_, by wram_simp [hk]⟩
    refine inv_succ hlt hins hn hon hy₀ (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by wram_simp) (fun l' hl' => ?_) (fun c hc => ?_)
    · simp only [SLP.substInstr, slpInstrWords, List.length_cons, List.length_nil] at hl'
      interval_cases l' <;> wram_simp <;> simp [SLP.substInstr, slpInstrWords] <;> omega
    · simp only [SLP.substInstr, slpInstrWords, List.length_cons, List.length_nil] at hc
      wram_simp
  | inv j =>
    have htag : y.mem (S0 + n) = 2 := by
      simpa [slpInstrWords] using hw 0 (by simp [slpInstrWords])
    have harg : y.mem (S0 + n + 1) = j := by
      simpa [slpInstrWords] using hw 1 (by simp [slpInstrWords])
    have hj : j ≤ nr := hrins j (by simp [slpInstrRefs])
    have hwl' : n + 2 ≤ (slpWords P).length := by simpa [slpInstrWords] using hwl
    have holt' : o + 2 ≤ 3 * P.length := by
      simpa [SLP.substInstr, slpInstrWords] using holt
    have f1 : Fits w (S0 + n + 1) := hfit.of_le (by omega)
    have f2 : Fits w (S0 + n + 2) := hfit.of_le (by omega)
    have f3 : Fits w (D + o + 1) := hfit.of_le (by omega)
    have f4 : Fits w (D + o + 2) := hfit.of_le (by omega)
    have f5 : Fits w (j + L) := hfo.of_le (by omega)
    unfold body
    wram_exec [hys, hyd, hy0, hy1, hy2, hyo, htag, harg]
    refine ⟨?_, by wram_simp [hk]⟩
    refine inv_succ hlt hins hn hon hy₀ (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by wram_simp) (fun l hl => ?_) (fun c hc => ?_)
    · simp only [SLP.substInstr, slpInstrWords, List.length_cons, List.length_nil] at hl
      interval_cases l <;> wram_simp <;> simp [SLP.substInstr, slpInstrWords]
      omega
    · simp only [SLP.substInstr, slpInstrWords, List.length_cons, List.length_nil] at hc
      wram_simp

/-- **Substitution.** With the `n = |P|` instructions of a program `P` as words at `S0`, the
references `idx` as words at `R` (both below `D`), `n` in `len`, `L` in `off`, `R` in `rp`, `|idx|`
in `nref`, `D` in `dst`, the references of `P` at most `nr` with `L + nr` and `L + n` fitting a word,
`D + 3 n` fitting a word and `w ≥ 2`, the program writes the words of
`substFrom (refsOf idx) L 0 P` (`SLP.substFrom`, as in the shared program of `pstab`) at `D` and
advances `dst` past them, within `24 n + 8` instructions. Memory outside the written words is
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (y : Data 20) {P : SLP} {idx : List ℕ} {L S0 D R nr : ℕ}
    (hsrc : y.regs src = S0) (hdst : y.regs dst = D) (hlen : y.regs len = P.length)
    (hoff : y.regs off = L) (hrp : y.regs rp = R) (hnref : y.regs nref = idx.length)
    (hwords : ∀ j < (slpWords P).length, y.mem (S0 + j) = (slpWords P).getD j 0)
    (hsep : S0 + (slpWords P).length ≤ D)
    (hidx : ∀ j < idx.length, y.mem (R + j) = idx.getD j 0) (hRsep : R + idx.length ≤ D)
    (hrefs : SLPRefsLe P nr) (hfo : Fits w (L + nr)) (hfl : Fits w (L + P.length))
    (hfit : Fits w (D + 3 * P.length)) :
    ∃ z, ExecWithin w program y z (time P.length) ∧
      z.regs dst = D + (slpWords (SLP.substFrom (refsOf idx) L 0 P)).length ∧
      (∀ j < (slpWords (SLP.substFrom (refsOf idx) L 0 P)).length,
        z.mem (D + j) = (slpWords (SLP.substFrom (refsOf idx) L 0 P)).getD j 0) ∧
      ∀ c, ¬(D ≤ c ∧ c < D + (slpWords (SLP.substFrom (refsOf idx) L 0 P)).length) →
        z.mem c = y.mem c := by
  have h3 : Fits w 3 := by
    unfold Fits
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h0 : Fits w 0 := h3.of_le (by omega)
  have h1 : Fits w 1 := h3.of_le (by omega)
  have h2 : Fits w 2 := h3.of_le (by omega)
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁kk : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hP : Inv y.mem idx P L S0 D R (y₁.regs kk) y₁ := by
    rw [hy₁kk]
    subst hy₁
    refine ⟨by wram_simp [hsrc]; rfl, by wram_simp [hdst]; rfl, by wram_simp [hlen],
      by wram_simp [hoff], by wram_simp [hrp], by wram_simp [hnref], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp,
      fun j hj => absurd hj (by simp [outW, SLP.substFrom, slpWords_nil]), fun c _ => rfl⟩
  obtain ⟨z, hz, ⟨-, hzd, -, -, -, -, -, -, -, -, hzpre, hzrest⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := len) (body := body)
      (Inv y.mem idx P L S0 D R) (fun y hy => hy.2.2.1)
      (body_step hwords hsep hidx hRsep hrefs hfo hfl hfit) (by rw [hy₁kk]; exact Nat.zero_le _)
      hP
  rw [hy₁kk] at hz
  unfold outW at hzd hzpre hzrest
  rw [List.take_length] at hzd hzpre hzrest
  subst hy₁
  refine WP.of_execWithin hz ⟨by omega, hzd, hzpre, hzrest⟩

end SubstW

/-! ### Level F: the stabilizer chain with programs, by indices -/

namespace PStabF

open Algorithm Algorithm.PermGroup SubstF

variable {N : ℕ}

/-- `appendGens` with one more entry: the substituted program is appended, and the new generator
records the index of its value. -/
theorem appendGens_append (refs : ℕ → Option ℕ) (P : SLP)
    (xs : List (Equiv.Perm (Fin N) × SLP)) (x : Equiv.Perm (Fin N) × SLP) :
    appendGens refs P (xs ++ [x]) =
      ⟨(appendGens refs P xs).prog ++
          SLP.substFrom refs (appendGens refs P xs).prog.length 0 x.2,
        (appendGens refs P xs).gens ++
          [(x.1, (appendGens refs P xs).prog.length + x.2.length - 1)]⟩ := by
  induction xs generalizing P with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append, appendGens_cons, ih, appendGens_cons]
    rfl

/-- **A level of the chain by indices**: the kept Schreier generators are those at the indices
`pruneIdx` of the list of their permutations. -/
theorem pstabStep_eq (O : MembershipOracle) (st : ChainState N) (β : Fin N) :
    pstabStep O st β = appendGens (refsOf (st.gens.map Prod.snd)) st.prog
      ((pruneIdx O ((schreier st.perms β).map Prod.fst)).map
        fun k => (schreier st.perms β).getD k (1, [])) := by
  rw [pstabStep, pruneBy_eq_map_pruneIdx O Prod.fst _ (1, [])]
  rfl

/-- The program of the initial state: the generators `0, …, |S| - 1`. -/
theorem pstabInit_prog (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) :
    (pstabInit O S).prog = (List.range S.length).map SLPInstr.gen := rfl

/-- The indices of the initial generators are the indices kept by pruning `S`. -/
theorem pstabInit_idx (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) :
    (pstabInit O S).gens.map Prod.snd = pruneIdx O S := by
  show (pruneBy O Prod.fst ((List.range S.length).map fun i => (S.getD i 1, i))).map Prod.snd = _
  rw [pruneBy_eq_map_pruneIdx O Prod.fst _ (1, 0)]
  have hLf : ((List.range S.length).map fun i => (S.getD i 1, i)).map Prod.fst = S := by
    rw [List.map_map]
    exact map_range_getD S
  rw [hLf, List.map_map]
  conv_rhs => rw [← List.map_id (pruneIdx O S)]
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < S.length := lt_of_mem_pruneBy_range O _ hk
  rw [Function.comp_apply, List.getD_eq_getElem _ _ (by simpa using hk')]
  simp

/-- The words of the generator program `gen 0, …, gen (s - 1)` with one more generator. -/
theorem slpWords_range_gen_succ (s : ℕ) :
    slpWords ((List.range (s + 1)).map SLPInstr.gen) =
      slpWords ((List.range s).map SLPInstr.gen) ++ [0, s] := by
  rw [List.range_succ, List.map_append, slpWords_append]
  rfl

/-- The generator program has two words per generator. -/
theorem length_slpWords_range_gen (s : ℕ) :
    (slpWords ((List.range s).map SLPInstr.gen)).length = 2 * s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [slpWords_range_gen_succ, List.length_append, ih]
    simp
    ring

/-- The programs of the transversal refer at most to their own lengths. -/
theorem slpRefsLe_transProg {L : List (Fin N × SLP)} (hL : ∀ x ∈ L, SLPRefsLe x.2 x.2.length)
    (δ : Fin N) : SLPRefsLe (transProg L δ) (transProg L δ).length := by
  unfold transProg
  cases h : L.find? (fun y => decide (y.1 = δ)) with
  | none => exact slpRefsLe_nil _
  | some y => exact hL y (List.mem_of_find?_eq_some h)

/-- The programs of the Schreier generators refer at most to their own lengths. -/
theorem slpRefsLe_schreier (S : List (Equiv.Perm (Fin N))) (β : Fin N) :
    ∀ y ∈ schreier S β, SLPRefsLe y.2 y.2.length := by
  intro y hy
  obtain ⟨x, hx, i, -, rfl⟩ := mem_schreierGens.1 hy
  have hO := slpRefsLe_orbitTransversal S β
  exact slpRefsLe_mul (slpRefsLe_mul (slpRefsLe_inv (slpRefsLe_transProg hO _))
    ((slpRefsLe_gen i).mono (by simp))) (hO x hx)

/-- **The indices of a valid state are in range.** -/
theorem idx_lt_of_valid {S : List (Equiv.Perm (Fin N))} {st : ChainState N} (h : st.Valid S) :
    ∀ i ∈ st.gens.map Prod.snd, i < st.prog.length := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  exact (h x hx).1

/-- The chain through `βs ++ [β]` is one more level. -/
theorem pstabChain_append_singleton (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) (β : Fin N) :
    pstabChain O S (βs ++ [β]) = pstabStep O (pstabChain O S βs) β := by
  rw [pstabChain, List.foldl_append]
  rfl

/-- The programs of the chain only grow: the program after `βs` is a prefix of the program after
`βs ++ γs`. -/
theorem pstabChain_prog_append (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (βs γs : List (Fin N)) : ∃ l, (pstabChain O S (βs ++ γs)).prog = (pstabChain O S βs).prog ++ l := by
  induction γs using List.reverseRecOn with
  | nil => exact ⟨[], by rw [List.append_nil, List.append_nil]⟩
  | append_singleton γs γ ih =>
    obtain ⟨l, hl⟩ := ih
    rw [← List.append_assoc, pstabChain_append_singleton, pstabStep]
    obtain ⟨l', hl'⟩ := appendGens_prog_eq_append
      (fun j => ((pstabChain O S (βs ++ γs)).gens.map Prod.snd)[j]?)
      (pstabChain O S (βs ++ γs)).prog
      (pruneBy O Prod.fst (schreier (pstabChain O S (βs ++ γs)).perms γ))
    exact ⟨l ++ l', by rw [hl', hl, List.append_assoc]⟩

end PStabF

/-! ### States of the chain in memory -/

open Algorithm in
/-- A state of the stabilizer chain at `p`: the cells `p, …, p + 3` hold a pointer to the shared
program (`SLPAt`), a pointer to the current generators (`PermListAt`), a pointer to the word array
of their indices in the program, and the number of words of the program, all below `f`. -/
def StabChainAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {N : ℕ} (st : PermGroup.ChainState N) (f : ℕ) :
    Prop :=
  p + 3 < f ∧ SLPAt m (m p) st.prog f ∧ PermListAt w m (m (p + 1)) st.perms f ∧
    WordsAt m (m (p + 2)) (st.gens.map Prod.snd) f ∧ m (p + 3) = (slpWords st.prog).length

section StabChainFrame

open Algorithm

variable {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {N : ℕ} {st : PermGroup.ChainState N}

/-- **Frame.** A state below `f` stays valid when memory below `f` is unchanged. -/
theorem StabChainAt.mono_mem (h : StabChainAt w m p st f) (hm : ∀ a < f, m' a = m a) :
    StabChainAt w m' p st f := by
  obtain ⟨hp, h1, h2, h3, h4⟩ := h
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · rw [hm p (by omega)]; exact h1.mono_mem hm
  · rw [hm (p + 1) (by omega)]; exact h2.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h3.mono_mem hm
  · rw [hm (p + 3) (by omega), h4]

/-- Raising the bound keeps a state valid. -/
theorem StabChainAt.mono (h : StabChainAt w m p st f) {f' : ℕ} (hf : f ≤ f') :
    StabChainAt w m p st f' :=
  ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.1.mono hf, h.2.2.2.1.mono hf, h.2.2.2.2⟩

/-- The number of generators of a state is the length of its index array. -/
theorem StabChainAt.perms_length (st : PermGroup.ChainState N) :
    st.perms.length = (st.gens.map Prod.snd).length := by
  rw [PermGroup.ChainState.perms, List.length_map, List.length_map]

end StabChainFrame

/-! ### `PStabStepW`: one level of the stabilizer chain with programs -/

namespace PStabStepW

open Algorithm Algorithm.PermGroup SubstF PStabF

variable {O : MembershipOracle}

/-- The bank of `PruneW`: its register `j` is register `110 + j`. -/
def pbank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (110 + OrderW.bk C) :=
  ⟨110 + j.val, by have := j.2; unfold OrderW.bk; omega⟩

/-- The bank of `PruneW` is injective. -/
theorem pbank_injective (C : MembershipCode O) : (pbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [pbank] at this
  exact Fin.ext (by omega)

/-- The bank of `PruneW` is not among the registers below `110`. -/
theorem pbank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (110 + OrderW.bk C))
    (hi : i.val < 110) : pbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [pbank] at this
  omega

/-- The low bank (`SchreierW`, `PermProgToListW`, `ArrayCopy`, `SubstW`): register `j` is register
`j`. -/
abbrev lbank (C : MembershipCode O) {k : ℕ} (hk : k ≤ 76) : Fin k → Fin (110 + OrderW.bk C) :=
  natBank (by unfold OrderW.bk; omega)

section Regs

variable {C : MembershipCode O}

/-- Input: the address of the state (`StabChainAt`; preserved). -/
abbrev ps : Fin (110 + OrderW.bk C) := ⟨76, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (110 + OrderW.bk C) := ⟨77, by omega⟩
/-- Input: the point `β` (preserved). -/
abbrev bp : Fin (110 + OrderW.bk C) := ⟨78, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (110 + OrderW.bk C) := ⟨79, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (110 + OrderW.bk C) := ⟨80, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (110 + OrderW.bk C) := ⟨81, by omega⟩
/-- Output: the address of the new state. -/
abbrev res : Fin (110 + OrderW.bk C) := ⟨82, by omega⟩
/-- The Schreier generators (`PermProgListAt`). -/
abbrev pQ : Fin (110 + OrderW.bk C) := ⟨83, by omega⟩
/-- Their permutations (`PermListAt`). -/
abbrev pC : Fin (110 + OrderW.bk C) := ⟨84, by omega⟩
/-- Their number. -/
abbrev lq : Fin (110 + OrderW.bk C) := ⟨85, by omega⟩
/-- The kept permutations (`PermListAt`). -/
abbrev pK : Fin (110 + OrderW.bk C) := ⟨86, by omega⟩
/-- The kept indices (a word array). -/
abbrev pI : Fin (110 + OrderW.bk C) := ⟨87, by omega⟩
/-- Their number. -/
abbrev nk : Fin (110 + OrderW.bk C) := ⟨88, by omega⟩
/-- The indices of the new generators in the new program (a word array). -/
abbrev ia : Fin (110 + OrderW.bk C) := ⟨89, by omega⟩
/-- The new program (`SLPAt`). -/
abbrev prog : Fin (110 + OrderW.bk C) := ⟨90, by omega⟩
/-- The next word of the new program. -/
abbrev dst : Fin (110 + OrderW.bk C) := ⟨91, by omega⟩
/-- The number of instructions so far. -/
abbrev L : Fin (110 + OrderW.bk C) := ⟨92, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (110 + OrderW.bk C) := ⟨93, by omega⟩
/-- Constant one. -/
abbrev one : Fin (110 + OrderW.bk C) := ⟨94, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (110 + OrderW.bk C) := ⟨95, by omega⟩
/-- Constant two. -/
abbrev two : Fin (110 + OrderW.bk C) := ⟨96, by omega⟩
/-- Constant three. -/
abbrev three : Fin (110 + OrderW.bk C) := ⟨97, by omega⟩
/-- The old program. -/
abbrev pold : Fin (110 + OrderW.bk C) := ⟨98, by omega⟩
/-- The old indices. -/
abbrev rold : Fin (110 + OrderW.bk C) := ⟨99, by omega⟩
/-- The number of old generators. -/
abbrev nold : Fin (110 + OrderW.bk C) := ⟨100, by omega⟩
/-- The number of words of the old program. -/
abbrev wold : Fin (110 + OrderW.bk C) := ⟨101, by omega⟩
/-- Scratch. -/
abbrev t : Fin (110 + OrderW.bk C) := ⟨102, by omega⟩
/-- Scratch. -/
abbrev u : Fin (110 + OrderW.bk C) := ⟨103, by omega⟩
/-- The program of the current kept Schreier generator. -/
abbrev qp : Fin (110 + OrderW.bk C) := ⟨104, by omega⟩
/-- Its length. -/
abbrev ql : Fin (110 + OrderW.bk C) := ⟨105, by omega⟩
/-- Bank register `SchreierW.pg`. -/
abbrev sPg : Fin (110 + OrderW.bk C) := ⟨47, by omega⟩
/-- Bank register `SchreierW.nn`. -/
abbrev sNn : Fin (110 + OrderW.bk C) := ⟨48, by omega⟩
/-- Bank register `SchreierW.bp`. -/
abbrev sBp : Fin (110 + OrderW.bk C) := ⟨49, by omega⟩
/-- Bank register `SchreierW.frontier`. -/
abbrev sFr : Fin (110 + OrderW.bk C) := ⟨50, by omega⟩
/-- Bank register `SchreierW.res`. -/
abbrev sRes : Fin (110 + OrderW.bk C) := ⟨51, by omega⟩
/-- Bank register `PermProgToListW.pa`. -/
abbrev cPa : Fin (110 + OrderW.bk C) := ⟨0, by omega⟩
/-- Bank register `PermProgToListW.frontier`. -/
abbrev cFr : Fin (110 + OrderW.bk C) := ⟨1, by omega⟩
/-- Bank register `PermProgToListW.res`. -/
abbrev cRes : Fin (110 + OrderW.bk C) := ⟨2, by omega⟩
/-- Bank register `ArrayCopy.src`. -/
abbrev aSrc : Fin (110 + OrderW.bk C) := ⟨0, by omega⟩
/-- Bank register `ArrayCopy.dst`. -/
abbrev aDst : Fin (110 + OrderW.bk C) := ⟨1, by omega⟩
/-- Bank register `ArrayCopy.len`. -/
abbrev aLen : Fin (110 + OrderW.bk C) := ⟨2, by omega⟩
/-- Bank register `SubstW.src`. -/
abbrev bSrc : Fin (110 + OrderW.bk C) := ⟨0, by omega⟩
/-- Bank register `SubstW.dst`. -/
abbrev bDst : Fin (110 + OrderW.bk C) := ⟨1, by omega⟩
/-- Bank register `SubstW.len`. -/
abbrev bLen : Fin (110 + OrderW.bk C) := ⟨2, by omega⟩
/-- Bank register `SubstW.off`. -/
abbrev bOff : Fin (110 + OrderW.bk C) := ⟨3, by omega⟩
/-- Bank register `SubstW.rp`. -/
abbrev bRp : Fin (110 + OrderW.bk C) := ⟨4, by omega⟩
/-- Bank register `SubstW.nref`. -/
abbrev bNref : Fin (110 + OrderW.bk C) := ⟨5, by omega⟩
/-- Bank register `PruneW.pl`. -/
abbrev qPl : Fin (110 + OrderW.bk C) := pbank C (PruneW.pl (C := C))
/-- Bank register `PruneW.beta`. -/
abbrev qBeta : Fin (110 + OrderW.bk C) := pbank C (PruneW.beta (C := C))
/-- Bank register `PruneW.half`. -/
abbrev qHalf : Fin (110 + OrderW.bk C) := pbank C (PruneW.half (C := C))
/-- Bank register `PruneW.frontier`. -/
abbrev qFr : Fin (110 + OrderW.bk C) := pbank C (PruneW.frontier (C := C))
/-- Bank register `PruneW.res`. -/
abbrev qRes : Fin (110 + OrderW.bk C) := pbank C (PruneW.res (C := C))

end Regs

/-- The first phase: the Schreier generators of the stabilizer of `β` in the group generated by
the current generators (`SchreierW`), and the list of their permutations (`PermProgToListW`). -/
def front (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; t ← ps + one; t ← *t;
  sPg ← t; sNn ← nn; sBp ← bp; sFr ← frontier;
  ⟪SchreierW.program.rename (lbank C le_rfl)⟫; pQ ← sRes; frontier ← sFr; lq ← *pQ;
  cPa ← pQ; cFr ← frontier; ⟪PermProgToListW.program.rename (lbank C (by norm_num))⟫;
  pC ← cRes; frontier ← cFr ]

/-- The second phase: prune the permutations of the Schreier generators (`PruneW`). -/
def middle (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) := ram[
  qPl ← pC; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪(PruneW.program C).rename (pbank C)⟫; pK ← qRes; frontier ← qFr ]

/-- The third phase: read the old state, reserve the new index array and copy the old program
words (`ArrayCopy`) into the new program block. -/
def prep (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) := ram[
  t ← pK + one; t ← t + lq; nk ← *t; pI ← t + one;
  pold ← *ps; t ← ps + two; rold ← *t; t ← ps + three; wold ← *t; t ← ps + one; t ← *t;
  nold ← *t; L ← *pold; ia ← frontier; prog ← ia + nk;
  aSrc ← pold + one; aDst ← prog + one; aLen ← wold;
  ⟪Cslib.WordRAM.ArrayCopy.program.rename (lbank C (by norm_num))⟫;
  dst ← prog + one; dst ← dst + wold; kk ← #0 ]

/-- One kept Schreier generator: its program substituted at the end of the new program
(`SubstW`), and the index of its value. -/
def appBody (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) := ram[
  t ← pI + kk; t ← *t; t ← t + t; t ← pQ + t; t ← t + two; qp ← *t; ql ← *qp;
  bSrc ← qp + one; bDst ← dst; bLen ← ql; bOff ← L; bRp ← rold; bNref ← nold;
  ⟪SubstW.program.rename (lbank C (by norm_num))⟫; dst ← bDst;
  t ← L + ql; t ← t - one; u ← ia + kk; *u ← t; L ← L + ql; kk ← kk + one ]

/-- All kept Schreier generators. -/
def appLoop (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) :=
  .loop (.lt kk nk) (appBody C)

/-- The last phase: the length of the new program and the record of the new state. -/
def finish (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) := ram[
  *prog ← L; t ← prog + one; u ← dst - t;
  res ← dst; *res ← prog; t ← res + one; *t ← pK; t ← res + two; *t ← ia; t ← res + three;
  *t ← u; frontier ← t + one ]

/-- **One level of the stabilizer chain with programs** (refines `pstabStep`). -/
def program (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) := ram[
  ⟪front C⟫; ⟪middle C⟫; ⟪prep C⟫; ⟪appLoop C⟫; ⟪finish C⟫ ]

/-! #### The first phase -/

/-- The instruction bound of the first phase, for degree `N` and `s` generators. -/
def frontTime (N s : ℕ) : ℕ := SchreierW.time N s + PermProgToListW.time (N * s) + 20

/-- **The state after the first phase** from `y` (frontier `F`, generators `gs`, point `β`). -/
structure FrontPost (C : MembershipCode O) (w : ℕ) {N : ℕ} (gs : List (Equiv.Perm (Fin N)))
    (β : Fin N) (F : ℕ) (y z : Data (110 + OrderW.bk C)) : Prop where
  keep : ∀ i : Fin (110 + OrderW.bk C), 76 ≤ i.val → i.val < 110 → i ≠ t → i ≠ pQ → i ≠ lq →
    i ≠ pC → i ≠ frontier → i ≠ one → i ≠ zero → i ≠ two → i ≠ three → z.regs i = y.regs i
  one_eq : z.regs one = 1
  zero_eq : z.regs zero = 0
  two_eq : z.regs two = 2
  three_eq : z.regs three = 3
  sch : PermProgListAt w z.mem (z.regs pQ) (schreier gs β) (z.regs pC)
  lq_eq : z.regs lq = (schreier gs β).length
  conv : PermListAt w z.mem (z.regs pC) ((schreier gs β).map Prod.fst) (z.regs frontier)
  fr_eq : z.regs frontier = z.regs pC + 1 + (schreier gs β).length
  lo : F ≤ z.regs pQ
  hi : z.regs pC ≤ F + SchreierW.alloc N gs.length
  mem_eq : ∀ c < F, z.mem c = y.mem c

set_option maxHeartbeats 2000000 in
/-- **The first phase.** -/
theorem front_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (110 + OrderW.bk C))
    {N F P0 : ℕ} {gs : List (Equiv.Perm (Fin N))} {β : Fin N} (hF : y.regs frontier = F)
    (hn : y.regs nn = N) (hb : y.regs bp = (β : ℕ)) (hps : y.regs ps = P0)
    (hP0 : P0 + 1 < F) (hgs : PermListAt w y.mem (y.mem (P0 + 1)) gs F)
    (hfit : Fits w (F + SchreierW.alloc N gs.length + 1 + N * gs.length)) :
    ∃ z, ExecWithin w (front C) y z (frontTime N gs.length) ∧ FrontPost C w gs β F y z := by
  have hsN : (schreier gs β).length ≤ N * gs.length := by
    rw [length_schreier]
    exact Nat.mul_le_mul_right _ (length_orbitTransversal_le gs β)
  have hfS : Fits w (F + SchreierW.alloc N gs.length) := hfit.of_le (by omega)
  have h3 : Fits w 3 := by
    unfold Fits
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h0 : Fits w 0 := h3.of_le (by omega)
  have h1 : Fits w 1 := h3.of_le (by omega)
  have h2 : Fits w 2 := h3.of_le (by omega)
  have hfp : Fits w (P0 + 1) := hfit.of_le (by omega)
  unfold front
  wram_exec [hps, hn, hb, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (SchreierW.exec (y₁.comap (lbank C le_rfl)) (N := N) (S := gs) (β := β) (f := F)
      (by show y₁.regs sFr = F; subst hy₁; wram_simp)
      (by show y₁.regs sNn = N; subst hy₁; wram_simp)
      (by show y₁.regs sBp = (β : ℕ); subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs sPg) gs F; rw [em₁]; subst hy₁; wram_simp; exact hgs)
      hfS)
    renamed (natBank_injective _) with z₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hframe₁⟩
  obtain ⟨Q0, hQ0⟩ : ∃ q, z₁.regs sRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', z₁.regs sFr = F' := ⟨_, rfl⟩
  have hout₁' : PermProgListAt w z₁.mem Q0 (schreier gs β) F₁ := by
    rw [← hQ0, ← hF₁]
    exact hout₁
  have hlo₁' : F ≤ Q0 := by rw [← hQ0]; exact hlo₁
  have hhi₁' : F₁ ≤ F + SchreierW.alloc N gs.length := by rw [← hF₁]; exact hhi₁
  have hQF := hout₁'.1
  have hlq : z₁.mem Q0 = (schreier gs β).length := hout₁'.2.1
  have k₁ : ∀ i : Fin (110 + OrderW.bk C), 76 ≤ i.val → z₁.regs i = y₁.regs i :=
    fun i hi => hframe₁ i (natBank_ne _ hi)
  have hfC : Fits w (F₁ + 1 + (schreier gs β).length) := hfit.of_le (by omega)
  wram_exec [hQ0, hF₁, hlq]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (PermProgToListW.exec (y₂.comap (lbank C (by norm_num))) (f := F₁)
      (L := schreier gs β)
      (by show y₂.regs cFr = F₁; subst hy₂; wram_simp)
      (by
        show PermProgListAt w y₂.mem (y₂.regs cPa) (schreier gs β) F₁
        rw [em₂]; subst hy₂; wram_simp; exact hout₁')
      hfC)
    renamed (natBank_injective _) with z₂ ⟨⟨hres₂, hconv₂, hfr₂, hmem₂, -⟩, hframe₂⟩
  have k₂ : ∀ i : Fin (110 + OrderW.bk C), 76 ≤ i.val → z₂.regs i = y₂.regs i :=
    fun i hi => hframe₂ i (natBank_ne _ (by omega))
  have hres₂' : z₂.regs cRes = F₁ := hres₂
  have hfr₂' : z₂.regs cFr = F₁ + 1 + (schreier gs β).length := hfr₂
  have hT : PermProgToListW.time (schreier gs β).length ≤ PermProgToListW.time (N * gs.length) := by
    unfold PermProgToListW.time
    omega
  have z₂pQ : z₂.regs pQ = Q0 := by rw [k₂ pQ (by simp)]; subst hy₂; wram_simp
  have z₂lq : z₂.regs lq = (schreier gs β).length := by rw [k₂ lq (by simp)]; subst hy₂; wram_simp
  have m₂ : ∀ c < F₁, z₂.mem c = z₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  wram_exec [hres₂', hfr₂']
  refine ⟨by unfold frontTime; omega, fun i hi₁ hi₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun c hc => ?_⟩
  · wram_simp
    rw [k₂ i hi₁]
    subst hy₂
    wram_simp
    rw [k₁ i hi₁]
    subst hy₁
    wram_simp
  · wram_simp; rw [k₂ one (by simp)]; subst hy₂; wram_simp; rw [k₁ one (by simp)]
    subst hy₁; wram_simp
  · wram_simp; rw [k₂ zero (by simp)]; subst hy₂; wram_simp; rw [k₁ zero (by simp)]
    subst hy₁; wram_simp
  · wram_simp; rw [k₂ two (by simp)]; subst hy₂; wram_simp; rw [k₁ two (by simp)]
    subst hy₁; wram_simp
  · wram_simp; rw [k₂ three (by simp)]; subst hy₂; wram_simp; rw [k₁ three (by simp)]
    subst hy₁; wram_simp
  · wram_simp
    rw [z₂pQ]
    exact hout₁'.mono_mem m₂
  · wram_simp [z₂lq]
  · wram_simp
    rw [← hfr₂']
    exact hconv₂
  · wram_simp
  · wram_simp [z₂pQ]
    exact hlo₁'
  · wram_simp
    omega
  · wram_simp
    rw [m₂ c (by omega), hmem₁ c hc, em₁]

/-! #### The second phase -/

/-- The input roles of `PruneW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPl (C := C)) ≠ qBeta ∧ (qPl (C := C)) ≠ qHalf ∧ (qPl (C := C)) ≠ qFr ∧
      (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧ (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [pbank] at h

/-- **The state after the second phase** from `z` (frontier `F₂`, permutations `ps'` at `pC`). -/
structure MidPost (C : MembershipCode O) (w : ℕ) {N : ℕ} (ps' : List (Equiv.Perm (Fin N)))
    (F₂ : ℕ) (z u : Data (110 + OrderW.bk C)) : Prop where
  keep : ∀ i : Fin (110 + OrderW.bk C), 76 ≤ i.val → i.val < 110 → i ≠ pK → i ≠ frontier →
    u.regs i = z.regs i
  pK_eq : u.regs pK = F₂
  cur : PermListAt w u.mem F₂ (prune O ps') (u.regs frontier)
  len_eq : u.mem (F₂ + 1 + ps'.length) = (pruneIdx O ps').length
  idx : WordsAt u.mem (F₂ + 2 + ps'.length) (pruneIdx O ps') (u.regs frontier)
  fr_eq : u.regs frontier = F₂ + 2 + 2 * ps'.length
  mem_eq : ∀ c < F₂, u.mem c = z.mem c

/-- **The second phase**: pruning through the membership oracle (`PruneW`). -/
theorem middle_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (z : Data (110 + OrderW.bk C))
    {N F₂ : ℕ} {ps' : List (Equiv.Perm (Fin N))} (hF : z.regs frontier = F₂)
    (hbeta : z.regs beta = radix w) (hhalf : z.regs half = w / 2)
    (hps : PermListAt w z.mem (z.regs pC) ps' F₂)
    (hfit : Fits w (F₂ + PruneW.alloc C N ps'.length)) :
    ∃ u, ExecWithin w (middle C) z u (PruneW.time C N ps'.length + 8) ∧
      MidPost C w ps' F₂ z u := by
  obtain ⟨P1, hP1⟩ : ∃ p, z.regs pC = p := ⟨_, rfl⟩
  rw [hP1] at hps
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := qroles C
  unfold middle
  wram_exec [hP1, hbeta, hhalf, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  wram_call (PruneW.exec C hw (z₁.comap (pbank C)) (N := N) (ps := ps') (f := F₂)
      (by show z₁.regs qFr = F₂; subst hz₁; wram_simp)
      (by show z₁.regs qBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs qHalf = w / 2; subst hz₁; wram_simp)
      (by show PermListAt w z₁.mem (z₁.regs qPl) ps' F₂; rw [em₁]; subst hz₁; wram_simp; exact hps)
      hfit)
    renamed (pbank_injective C) with u₁ ⟨⟨hres₁, hout₁, hlen₁, hidx₁, hfr₁, hmem₁, -, -, -⟩,
      hframe₁⟩
  have k₁ : ∀ i : Fin (110 + OrderW.bk C), i.val < 110 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => pbank_ne C j i hi
  wram_exec [hres₁, hfr₁]
  refine ⟨fun i hi₁ hi₂ h₁ h₂ => ?_, by wram_simp, ?_, ?_, ?_, by wram_simp, fun c hc => ?_⟩
  · wram_simp
    rw [k₁ i hi₂]
    subst hz₁
    wram_simp
  · wram_simp
    rw [← hfr₁]
    exact hout₁
  · wram_simp
    exact hlen₁
  · wram_simp
    rw [← hfr₁]
    exact hidx₁
  · wram_simp
    rw [hmem₁ c hc, em₁]

/-! #### The kept generators and the append loop -/

/-- The kept Schreier generators, by their indices. -/
def keptOf {N : ℕ} (Q : List (Equiv.Perm (Fin N) × SLP)) (K : List ℕ) :
    List (Equiv.Perm (Fin N) × SLP) :=
  K.map fun k => Q.getD k (1, [])

/-- The state of `appendGens` after the first `k` kept generators. -/
def appA {N : ℕ} (st : ChainState N) (Q : List (Equiv.Perm (Fin N) × SLP)) (K : List ℕ)
    (k : ℕ) : ChainState N :=
  appendGens (refsOf (st.gens.map Prod.snd)) st.prog ((keptOf Q K).take k)

/-- One more kept generator. -/
theorem appA_succ {N : ℕ} (st : ChainState N) (Q : List (Equiv.Perm (Fin N) × SLP)) (K : List ℕ)
    {k : ℕ} (hk : k < K.length) :
    appA st Q K (k + 1) =
      ⟨(appA st Q K k).prog ++ SLP.substFrom (refsOf (st.gens.map Prod.snd))
          (appA st Q K k).prog.length 0 (Q.getD K[k] (1, [])).2,
        (appA st Q K k).gens ++ [((Q.getD K[k] (1, [])).1,
          (appA st Q K k).prog.length + (Q.getD K[k] (1, [])).2.length - 1)]⟩ := by
  unfold appA
  have hk' : k < (keptOf Q K).length := by simpa [keptOf] using hk
  rw [List.take_succ_eq_append_getElem hk', appendGens_append]
  simp [keptOf]

/-- No kept generator yet. -/
theorem appA_zero {N : ℕ} (st : ChainState N) (Q : List (Equiv.Perm (Fin N) × SLP))
    (K : List ℕ) : appA st Q K 0 = ⟨st.prog, []⟩ := rfl

/-- All kept generators: the next state of the chain. -/
theorem appA_length (O : MembershipOracle) {N : ℕ} (st : ChainState N) (β : Fin N) :
    appA st (schreier st.perms β) (pruneIdx O ((schreier st.perms β).map Prod.fst))
        (pruneIdx O ((schreier st.perms β).map Prod.fst)).length = pstabStep O st β := by
  unfold appA
  rw [List.take_of_length_le (by simp [keptOf]), pstabStep_eq]
  rfl

/-- The number of generators after `k` kept generators. -/
theorem length_appA_gens {N : ℕ} (st : ChainState N) (Q : List (Equiv.Perm (Fin N) × SLP))
    (K : List ℕ) {k : ℕ} (hk : k ≤ K.length) : (appA st Q K k).gens.length = k := by
  unfold appA
  rw [length_appendGens_gens, List.length_take]
  simp [keptOf]
  omega

/-- The program grows by the kept programs. -/
theorem length_appA_prog {N : ℕ} (st : ChainState N) (Q : List (Equiv.Perm (Fin N) × SLP))
    (K : List ℕ) (k : ℕ) :
    (appA st Q K k).prog.length =
      st.prog.length + (((keptOf Q K).take k).map fun x => x.2.length).sum := by
  unfold appA
  rw [length_appendGens_prog]

/-- The program grows by at most `M` instructions per kept generator. -/
theorem appA_prog_le {N : ℕ} (st : ChainState N) (Q : List (Equiv.Perm (Fin N) × SLP))
    (K : List ℕ) {M : ℕ} (hQ : ∀ y ∈ Q, y.2.length ≤ M) :
    ∀ k, (appA st Q K k).prog.length ≤ st.prog.length + k * M
  | 0 => by simp [appA_zero]
  | k + 1 => by
    have ih := appA_prog_le st Q K hQ k
    rcases Nat.lt_or_ge k K.length with hk | hk
    · rw [appA_succ st Q K hk, List.length_append, SLP.length_substFrom]
      have : (Q.getD K[k] (1, [])).2.length ≤ M := by
        rcases Nat.lt_or_ge K[k] Q.length with h | h
        · rw [List.getD_eq_getElem _ _ h]; exact hQ _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ h]; simp
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have e : appA st Q K (k + 1) = appA st Q K k := by
        unfold appA
        rw [List.take_of_length_le (by simp [keptOf]; omega),
          List.take_of_length_le (by simp [keptOf]; omega)]
      rw [e, Nat.add_mul, Nat.one_mul]
      omega

/-- The words of the program grow by at most `3 M` per kept generator. -/
theorem appA_words_le {N : ℕ} (st : ChainState N) (Q : List (Equiv.Perm (Fin N) × SLP))
    (K : List ℕ) {M : ℕ} (hQ : ∀ y ∈ Q, y.2.length ≤ M) :
    ∀ k, (slpWords (appA st Q K k).prog).length ≤ (slpWords st.prog).length + k * (3 * M)
  | 0 => by simp [appA_zero]
  | k + 1 => by
    have ih := appA_words_le st Q K hQ k
    rcases Nat.lt_or_ge k K.length with hk | hk
    · rw [appA_succ st Q K hk, slpWords_append, List.length_append]
      have h1 := length_slpWords_substFrom_le (refsOf (st.gens.map Prod.snd))
        (appA st Q K k).prog.length 0 (Q.getD K[k] (1, [])).2
      have : (Q.getD K[k] (1, [])).2.length ≤ M := by
        rcases Nat.lt_or_ge K[k] Q.length with h | h
        · rw [List.getD_eq_getElem _ _ h]; exact hQ _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ h]; simp
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have e : appA st Q K (k + 1) = appA st Q K k := by
        unfold appA
        rw [List.take_of_length_le (by simp [keptOf]; omega),
          List.take_of_length_le (by simp [keptOf]; omega)]
      rw [e, Nat.add_mul, Nat.one_mul]
      omega

/-- **The invariant of the append loop** after `k` kept generators, from the state `y₀` at the
start of the loop (memory `m₀` below the index array at `IA`; the new program block at `PR`). -/
structure AppInv (C : MembershipCode O) {N : ℕ} (st : ChainState N)
    (Q : List (Equiv.Perm (Fin N) × SLP)) (K : List ℕ) (IA PR : ℕ) (m₀ : ℕ → ℕ)
    (y₀ : Data (110 + OrderW.bk C)) (k : ℕ) (y : Data (110 + OrderW.bk C)) : Prop where
  keep : ∀ i : Fin (110 + OrderW.bk C), 76 ≤ i.val → i.val < 110 → i ≠ t → i ≠ u → i ≠ qp →
    i ≠ ql → i ≠ dst → i ≠ L → i ≠ kk → y.regs i = y₀.regs i
  kk_eq : y.regs kk = k
  k_le : k ≤ K.length
  L_eq : y.regs L = (appA st Q K k).prog.length
  dst_eq : y.regs dst = PR + 1 + (slpWords (appA st Q K k).prog).length
  words : ∀ j < (slpWords (appA st Q K k).prog).length,
    y.mem (PR + 1 + j) = (slpWords (appA st Q K k).prog).getD j 0
  idx : ∀ j < k, y.mem (IA + j) = ((appA st Q K k).gens.map Prod.snd).getD j 0
  mem_lo : ∀ c < IA, y.mem c = m₀ c

/-- The instruction bound of one kept generator, for degree `N`. -/
def appTime (N : ℕ) : ℕ := SubstW.time (4 * N + 4) + 30

set_option maxHeartbeats 4000000 in
/-- **One kept generator**: its program substituted at the end of the new program (`SubstW`),
and the index of its value. -/
theorem appBody_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {N : ℕ} {st : ChainState N}
    {Q : List (Equiv.Perm (Fin N) × SLP)} {K : List ℕ} {IA PR Q0 I0 R0 : ℕ} {m₀ : ℕ → ℕ}
    {y₀ : Data (110 + OrderW.bk C)}
    (hQ0 : y₀.regs pQ = Q0) (hI0 : y₀.regs pI = I0) (hIA : y₀.regs ia = IA) (hPR : y₀.regs prog = PR) (hR0 : y₀.regs rold = R0)
    (hnold : y₀.regs nold = (st.gens.map Prod.snd).length) (hone : y₀.regs one = 1)
    (htwo : y₀.regs two = 2)
    (hsch : PermProgListAt w m₀ Q0 Q IA) (hK : WordsAt m₀ I0 K IA)
    (hR : WordsAt m₀ R0 (st.gens.map Prod.snd) IA) (hPRIA : IA + K.length = PR)
    (hKlt : ∀ i ∈ K, i < Q.length) (hQlen : ∀ y ∈ Q, y.2.length ≤ 4 * N + 4)
    (hQref : ∀ y ∈ Q, SLPRefsLe y.2 y.2.length)
    (hfit : Fits w (PR + 1 + (slpWords st.prog).length + K.length * (3 * (4 * N + 4)) +
      st.prog.length + K.length * (4 * N + 4)))
    (y : Data (110 + OrderW.bk C)) (hy : AppInv C st Q K IA PR m₀ y₀ (y.regs kk) y)
    (hlt : y.regs kk < K.length) :
    ∃ z, ExecWithin w (appBody C) y z (appTime N) ∧
      AppInv C st Q K IA PR m₀ y₀ (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have kp : ∀ i : Fin (110 + OrderW.bk C), 76 ≤ i.val → i.val < 110 → i ≠ t → i ≠ u →
      i ≠ qp → i ≠ ql → i ≠ dst → i ≠ L → i ≠ kk → y.regs i = y₀.regs i := hy.keep
  have yQ : y.regs pQ = Q0 := by
    rw [kp pQ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hQ0]
  have yI : y.regs pI = I0 := by
    rw [kp pI (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hI0]
  have yIA : y.regs ia = IA := by
    rw [kp ia (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hIA]
  have yR : y.regs rold = R0 := by
    rw [kp rold (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hR0]
  have ynold : y.regs nold = (st.gens.map Prod.snd).length := by
    rw [kp nold (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hnold]
  have yone : y.regs one = 1 := by
    rw [kp one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hone]
  have ytwo : y.regs two = 2 := by
    rw [kp two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), htwo]
  -- the kept index and the program of the kept generator
  have hKk : K[k] < Q.length := hKlt _ (List.getElem_mem hlt)
  have hKf := hK.1
  have hRf := hR.1
  have hQf := hsch.1
  have hmK : y.mem (I0 + k) = K[k] := by
    rw [hy.mem_lo _ (by omega), hK.2 k hlt, List.getD_eq_getElem _ _ hlt]
  set i := K[k] with hi
  have hcell := hsch.2.2 i hKk
  set QP := m₀ (Q0 + 2 + 2 * i) with hQP
  have hP := hcell.2
  have hPf := hP.2.1
  have hqpaddr : Q0 + (i + i) + 2 = Q0 + 2 + 2 * i := by omega
  have hmqp : y.mem (Q0 + (i + i) + 2) = QP := by
    rw [hqpaddr, hy.mem_lo _ (by omega)]
  have hQPlt : QP + 1 + (slpWords Q[i].2).length ≤ IA := hPf
  have hql : y.mem QP = Q[i].2.length := by rw [hy.mem_lo _ (by omega), hP.1]
  have hxi : Q.getD i (1, []) = Q[i] := List.getD_eq_getElem _ _ hKk
  -- sizes
  have hlenx : Q[i].2.length ≤ 4 * N + 4 := hQlen _ (List.getElem_mem hKk)
  have hAk := appA_prog_le st Q K hQlen k
  have hWk := appA_words_le st Q K hQlen k
  have hkK : k * (4 * N + 4) + Q[i].2.length ≤ K.length * (4 * N + 4) := by
    have : (k + 1) * (4 * N + 4) ≤ K.length * (4 * N + 4) := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hkK3 : k * (3 * (4 * N + 4)) + 3 * Q[i].2.length ≤ K.length * (3 * (4 * N + 4)) := by
    have : (k + 1) * (3 * (4 * N + 4)) ≤ K.length * (3 * (4 * N + 4)) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨Lk, hLk⟩ : ∃ v, v = (appA st Q K k).prog.length := ⟨_, rfl⟩
  obtain ⟨Wk, hWk'⟩ : ∃ v, v = (slpWords (appA st Q K k).prog).length := ⟨_, rfl⟩
  rw [← hLk] at hAk
  rw [← hWk'] at hWk
  have yL : y.regs L = Lk := by rw [hy.L_eq, hLk]
  have ydst : y.regs dst = PR + 1 + Wk := by rw [hy.dst_eq, hWk']
  have f₁ : Fits w (I0 + k) := hfit.of_le (by omega)
  have f₂ : Fits w (i + i) := hfit.of_le (by omega)
  have f₃ : Fits w (Q0 + (i + i)) := hfit.of_le (by omega)
  have f₄ : Fits w (Q0 + (i + i) + 2) := hfit.of_le (by omega)
  have f₅ : Fits w (QP + 1) := hfit.of_le (by omega)
  unfold appBody
  wram_exec [yI, hk, hmK, yQ, ytwo, hmqp, hql, ydst, yL, yR, ynold, yone]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (110 + OrderW.bk C), 76 ≤ r.val → r ≠ t → r ≠ qp → r ≠ ql →
      y₁.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ bSrc := fin_ne_of_lt_val (show (0 : ℕ) < r.val by omega)
    have n₂ : r ≠ bDst := fin_ne_of_lt_val (show (1 : ℕ) < r.val by omega)
    have n₃ : r ≠ bLen := fin_ne_of_lt_val (show (2 : ℕ) < r.val by omega)
    have n₄ : r ≠ bOff := fin_ne_of_lt_val (show (3 : ℕ) < r.val by omega)
    have n₅ : r ≠ bRp := fin_ne_of_lt_val (show (4 : ℕ) < r.val by omega)
    have n₆ : r ≠ bNref := fin_ne_of_lt_val (show (5 : ℕ) < r.val by omega)
    subst hy₁
    wram_simp
  have y₁ql : y₁.regs ql = Q[i].2.length := by subst hy₁; wram_simp
  have hwordsP : ∀ j < (slpWords Q[i].2).length,
      y₁.mem (QP + 1 + j) = (slpWords Q[i].2).getD j 0 := by
    intro j hj
    rw [em₁, hy.mem_lo _ (by omega)]
    exact hP.2.2 j hj
  have hidxR : ∀ j < (st.gens.map Prod.snd).length,
      y₁.mem (R0 + j) = (st.gens.map Prod.snd).getD j 0 := by
    intro j hj
    rw [em₁, hy.mem_lo _ (by omega)]
    exact hR.2 j hj
  wram_call (SubstW.exec hw (y₁.comap (lbank C (by norm_num))) (P := Q[i].2)
      (idx := st.gens.map Prod.snd) (L := Lk) (S0 := QP + 1) (D := PR + 1 + Wk) (R := R0)
      (nr := Q[i].2.length)
      (by show y₁.regs bSrc = QP + 1; subst hy₁; wram_simp)
      (by show y₁.regs bDst = PR + 1 + Wk; subst hy₁; wram_simp)
      (by show y₁.regs bLen = Q[i].2.length; subst hy₁; wram_simp)
      (by show y₁.regs bOff = Lk; subst hy₁; wram_simp)
      (by show y₁.regs bRp = R0; subst hy₁; wram_simp)
      (by show y₁.regs bNref = (st.gens.map Prod.snd).length; subst hy₁; wram_simp)
      hwordsP (by omega) hidxR (by omega) (hQref _ (List.getElem_mem hKk))
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hdst₂, hw₂, hout₂⟩, hframe₂⟩
  set sub := SLP.substFrom (refsOf (st.gens.map Prod.snd)) Lk 0 Q[i].2 with hsub
  obtain ⟨V, hV⟩ : ∃ v, v = (slpWords sub).length := ⟨_, rfl⟩
  have hdst₂' : y₂.regs bDst = PR + 1 + Wk + V := by rw [hV]; exact hdst₂
  have hw₂' : ∀ j < V, y₂.mem (PR + 1 + Wk + j) = (slpWords sub).getD j 0 := by
    rw [hV]; exact hw₂
  have hout₂' : ∀ c, ¬(PR + 1 + Wk ≤ c ∧ c < PR + 1 + Wk + V) → y₂.mem c = y₁.mem c := by
    rw [hV]; exact hout₂
  have hVle : V ≤ 3 * Q[i].2.length := by
    rw [hV, hsub]; exact length_slpWords_substFrom_le _ _ _ _
  have k₂ : ∀ r : Fin (110 + OrderW.bk C), 76 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hframe₂ r (natBank_ne _ (by omega))
  have y₂L : y₂.regs L = Lk := by
    rw [k₂ L (by simp), g₁ L (by simp) (by simp) (by simp) (by simp), yL]
  have y₂ql : y₂.regs ql = Q[i].2.length := by rw [k₂ ql (by simp), y₁ql]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp), g₁ one (by simp) (by simp) (by simp) (by simp), yone]
  have y₂ia : y₂.regs ia = IA := by
    rw [k₂ ia (by simp), g₁ ia (by simp) (by simp) (by simp) (by simp), yIA]
  have y₂kk : y₂.regs kk = k := by
    rw [k₂ kk (by simp), g₁ kk (by simp) (by simp) (by simp) (by simp), hk]
  have m₂ : ∀ c, c < PR + 1 + Wk → y₂.mem c = y.mem c := fun c hc => by
    rw [hout₂' c (by omega), em₁]
  have fL : Fits w (Lk + Q[i].2.length) := hfit.of_le (by omega)
  have fL1 : Fits w (Lk + Q[i].2.length - 1) := hfit.of_le (by omega)
  have fI : Fits w (IA + k) := hfit.of_le (by omega)
  have fk : Fits w (k + 1) := hfit.of_le (by omega)
  have hsucc := appA_succ st Q K hlt
  rw [hxi, ← hLk] at hsucc
  have hlenA : (appA st Q K k).gens.length = k := length_appA_gens st Q K (by omega)
  have hprog1 : (appA st Q K (k + 1)).prog = (appA st Q K k).prog ++ sub := by
    rw [hsucc]
  have hgens1 : (appA st Q K (k + 1)).gens = (appA st Q K k).gens ++
      [(Q[i].1, Lk + Q[i].2.length - 1)] := by
    rw [hsucc]
  have hW1 : (slpWords (appA st Q K (k + 1)).prog).length = Wk + V := by
    rw [hprog1, slpWords_append, List.length_append, ← hWk', hV]
  have hL1 : (appA st Q K (k + 1)).prog.length = Lk + Q[i].2.length := by
    rw [hprog1, List.length_append, ← hLk, hsub, SLP.length_substFrom]
  wram_exec [hdst₂', y₂L, y₂ql, y₂one, y₂ia, y₂kk]
  refine ⟨by unfold appTime SubstW.time; omega, ⟨fun r hr₁ hr₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, ?_,
    by omega, ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun c hc => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₂ r hr₁, g₁ r hr₁ h₁ h₃ h₄]
    exact kp r hr₁ hr₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · wram_simp
  · wram_simp
    rw [hL1]
  · wram_simp
    rw [hW1]
    omega
  · rw [hW1] at hj
    wram_simp
    rcases Nat.lt_or_ge j Wk with hjW | hjW
    · rw [m₂ _ (by omega), hy.words j (by omega), hprog1, slpWords_append,
        List.getD_append _ _ _ _ (by omega)]
    · have e := hw₂' (j - Wk) (by omega)
      rw [show PR + 1 + Wk + (j - Wk) = PR + 1 + j by omega] at e
      rw [e, hprog1, slpWords_append, List.getD_append_right _ _ _ _ (by omega), ← hWk']
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | rfl
    · rw [Data.write_mem_of_ne (by omega)]
      simp only [Data.set_mem_apply]
      rw [m₂ _ (by omega), hy.idx j hjk, hgens1,
        List.map_append, List.getD_append _ _ _ _ (by simp [hlenA]; omega)]
    · rw [Data.write_mem_self, hgens1, List.map_append,
        List.getD_append_right _ _ _ _ (by simp [hlenA])]
      simp [hlenA]
  · wram_simp
    rw [m₂ _ (by omega)]
    exact hy.mem_lo c hc

/-! #### The third phase -/

/-- The instruction bound of the third phase, for an old program of `W` words. -/
def prepTime (W : ℕ) : ℕ := 7 * W + 40

set_option maxHeartbeats 4000000 in
/-- **The third phase**: the kept indices, the old state, the new index array and program block
(the old program words copied by `ArrayCopy`); the invariant of the append loop holds with no
kept generator done. -/
theorem prep_exec (C : MembershipCode O) {w : ℕ} (u : Data (110 + OrderW.bk C)) {N f P0 F₂ : ℕ}
    {st : ChainState N} {Q : List (Equiv.Perm (Fin N) × SLP)} {K : List ℕ}
    (hpK : u.regs pK = F₂) (hlq : u.regs lq = Q.length) (hps : u.regs ps = P0)
    (hfr : u.regs frontier = F₂ + 2 + 2 * Q.length) (hone : u.regs one = 1)
    (htwo : u.regs two = 2) (hthree : u.regs three = 3)
    (hlenK : u.mem (F₂ + 1 + Q.length) = K.length) (hKQ : K.length ≤ Q.length)
    (hst : StabChainAt w u.mem P0 st f) (hfF : f ≤ F₂)
    (hfit : Fits w (F₂ + 2 + 2 * Q.length + K.length + 1 + (slpWords st.prog).length)) :
    ∃ y₀, ExecWithin w (prep C) u y₀ (prepTime (slpWords st.prog).length) ∧
      AppInv C st Q K (F₂ + 2 + 2 * Q.length) (F₂ + 2 + 2 * Q.length + K.length) y₀.mem y₀ 0 y₀ ∧
      y₀.regs pI = F₂ + 2 + Q.length ∧ y₀.regs nk = K.length ∧
      y₀.regs ia = F₂ + 2 + 2 * Q.length ∧ y₀.regs prog = F₂ + 2 + 2 * Q.length + K.length ∧
      y₀.regs rold = u.mem (P0 + 2) ∧ y₀.regs nold = (st.gens.map Prod.snd).length ∧
      (∀ c < F₂ + 2 + 2 * Q.length + K.length + 1, y₀.mem c = u.mem c) ∧
      ∀ i : Fin (110 + OrderW.bk C), 76 ≤ i.val → i.val < 110 → i ≠ t → i ≠ nk → i ≠ pI →
        i ≠ pold → i ≠ rold → i ≠ wold → i ≠ nold → i ≠ L → i ≠ ia → i ≠ prog → i ≠ dst →
        i ≠ kk → y₀.regs i = u.regs i := by
  obtain ⟨hP0, hprog, hperms, hidx, hwc⟩ := hst
  obtain ⟨OP, hOP⟩ : ∃ v, u.mem P0 = v := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ v, v = (slpWords st.prog).length := ⟨_, rfl⟩
  rw [hOP] at hprog
  rw [← hW] at hwc hfit ⊢
  have hprogf := hprog.2.1
  have hpermsf := hperms.1
  have hplen : u.mem (u.mem (P0 + 1)) = (st.gens.map Prod.snd).length := by
    rw [hperms.2.1, StabChainAt.perms_length]
  have hL : u.mem OP = st.prog.length := hprog.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fq : Fits w (F₂ + 1 + Q.length) := hfit.of_le (by omega)
  have fq1 : Fits w (F₂ + 1 + Q.length + 1) := hfit.of_le (by omega)
  have fp2 : Fits w (P0 + 2) := hfit.of_le (by omega)
  have fp3 : Fits w (P0 + 3) := hfit.of_le (by omega)
  have fp1 : Fits w (P0 + 1) := hfit.of_le (by omega)
  have fpr : Fits w (F₂ + 2 + 2 * Q.length + K.length) := hfit.of_le (by omega)
  have fpr1 : Fits w (F₂ + 2 + 2 * Q.length + K.length + 1) := hfit.of_le (by omega)
  have fop1 : Fits w (OP + 1) := hfit.of_le (by omega)
  have fdst : Fits w (F₂ + 2 + 2 * Q.length + K.length + 1 + W) := hfit
  unfold prep
  wram_exec [hpK, hone, hlq, hlenK, hps, hOP, htwo, hthree, hwc, hplen, hL, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = u.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (110 + OrderW.bk C), 76 ≤ r.val → r ≠ t → r ≠ nk → r ≠ pI → r ≠ pold →
      r ≠ rold → r ≠ wold → r ≠ nold → r ≠ L → r ≠ ia → r ≠ prog → y₁.regs r = u.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    have n₁ : r ≠ aSrc := fin_ne_of_lt_val (show (0 : ℕ) < r.val by omega)
    have n₂ : r ≠ aDst := fin_ne_of_lt_val (show (1 : ℕ) < r.val by omega)
    have n₃ : r ≠ aLen := fin_ne_of_lt_val (show (2 : ℕ) < r.val by omega)
    subst hy₁
    wram_simp
  wram_call (Cslib.WordRAM.ArrayCopy.exec (y₁.comap (lbank C (by norm_num))) h1
      (by show Fits w (y₁.regs aSrc + y₁.regs aLen); subst hy₁; wram_simp; exact hfit.of_le (by omega))
      (by show Fits w (y₁.regs aDst + y₁.regs aLen); subst hy₁; wram_simp; exact fdst)
      (by show y₁.regs aSrc + y₁.regs aLen ≤ y₁.regs aDst; subst hy₁; wram_simp; omega))
    renamed (natBank_injective _) with y₂ ⟨⟨hmem₂, -, -, -⟩, hframe₂⟩
  have hsrc : y₁.regs aSrc = OP + 1 := by subst hy₁; wram_simp
  have hdstR : y₁.regs aDst = F₂ + 2 + 2 * Q.length + K.length + 1 := by subst hy₁; wram_simp
  have hlenR : y₁.regs aLen = W := by subst hy₁; wram_simp
  have hmem₂' : y₂.mem = Cslib.WordRAM.ArrayCopy.copyPrefix y₁.mem (OP + 1)
      (F₂ + 2 + 2 * Q.length + K.length + 1) W := by
    rw [hmem₂]
    show Cslib.WordRAM.ArrayCopy.copyPrefix y₁.mem (y₁.regs aSrc) (y₁.regs aDst) (y₁.regs aLen) = _
    rw [hsrc, hdstR, hlenR]
  have k₂ : ∀ r : Fin (110 + OrderW.bk C), 76 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hframe₂ r (natBank_ne _ (by omega))
  have y₂prog : y₂.regs prog = F₂ + 2 + 2 * Q.length + K.length := by
    rw [k₂ prog (by simp)]; subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp), g₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have y₂wold : y₂.regs wold = W := by rw [k₂ wold (by simp)]; subst hy₁; wram_simp
  have m₂lo : ∀ c < F₂ + 2 + 2 * Q.length + K.length + 1, y₂.mem c = u.mem c := fun c hc => by
    rw [hmem₂', Cslib.WordRAM.ArrayCopy.copyPrefix_outside (by omega), em₁]
  have hlenR' : y₁.regs (lbank C (by norm_num) Cslib.WordRAM.ArrayCopy.len) = W := hlenR
  wram_exec [y₂prog, y₂one, y₂wold]
  refine ⟨by unfold prepTime; omega, ⟨fun i _ _ _ _ _ _ _ _ _ => rfl, by wram_simp, Nat.zero_le _, ?_, ?_,
    fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero _), fun c _ => rfl⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, fun c hc => ?_, fun i hi₁ hi₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_⟩
  · wram_simp
    rw [k₂ L (by simp)]
    subst hy₁
    wram_simp
    rfl
  · wram_simp
    rw [appA_zero, ← hW]
  · simp only [appA_zero] at hj ⊢
    rw [← hW] at hj
    wram_simp
    rw [hmem₂', Cslib.WordRAM.ArrayCopy.copyPrefix_read hj, em₁]
    exact hprog.2.2 j (by rw [← hW]; exact hj)
  · wram_simp; rw [k₂ pI (by simp)]; subst hy₁; wram_simp; omega
  · wram_simp; rw [k₂ nk (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ ia (by simp)]; subst hy₁; wram_simp
  · wram_simp [y₂prog]
  · wram_simp; rw [k₂ rold (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ nold (by simp)]; subst hy₁; wram_simp
  · wram_simp
    exact m₂lo c hc
  · wram_simp
    rw [k₂ i hi₁, g₁ i hi₁ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀]

/-! #### The composition -/

/-- A cell outside five updated cells. -/
theorem update5_of_ne {m : ℕ → ℕ} {a₁ a₂ a₃ a₄ a₅ v₁ v₂ v₃ v₄ v₅ x : ℕ} (h₁ : x ≠ a₁)
    (h₂ : x ≠ a₂) (h₃ : x ≠ a₃) (h₄ : x ≠ a₄) (h₅ : x ≠ a₅) :
    Function.update (Function.update (Function.update (Function.update
      (Function.update m a₁ v₁) a₂ v₂) a₃ v₃) a₄ v₄) a₅ v₅ x = m x := by
  rw [Function.update_of_ne h₅, Function.update_of_ne h₄, Function.update_of_ne h₃,
    Function.update_of_ne h₂, Function.update_of_ne h₁]

/-- The first of five updated cells. -/
theorem update5_first {m : ℕ → ℕ} {a₁ a₂ a₃ a₄ a₅ v₁ v₂ v₃ v₄ v₅ : ℕ} (h₂ : a₁ ≠ a₂)
    (h₃ : a₁ ≠ a₃) (h₄ : a₁ ≠ a₄) (h₅ : a₁ ≠ a₅) :
    Function.update (Function.update (Function.update (Function.update
      (Function.update m a₁ v₁) a₂ v₂) a₃ v₃) a₄ v₄) a₅ v₅ a₁ = v₁ := by
  rw [Function.update_of_ne h₅, Function.update_of_ne h₄, Function.update_of_ne h₃,
    Function.update_of_ne h₂, Function.update_self]

/-- **The instruction bound of one level**, for degree `N`, `s` current generators and an old
program of `W` words: the Schreier generators (`SchreierW`, `PermProgToListW`), the pruning
(`PruneW`, one membership call per Schreier generator), the copy of the old program, and one
substitution (`SubstW`) per kept generator (at most `N s` of them, of at most `4 N + 4`
instructions each). -/
def time (C : MembershipCode O) (N s W : ℕ) : ℕ :=
  frontTime N s + PruneW.time C N (N * s) + prepTime W + N * s * (appTime N + 2) + 40

/-- **The cells allocated by one level.** -/
def alloc (C : MembershipCode O) (N s W : ℕ) : ℕ :=
  SchreierW.alloc N s + (1 + N * s) + PruneW.alloc C N (N * s) + N * s + 1 + 2 * W +
    N * s * (4 * (4 * N + 4)) + 5

set_option maxHeartbeats 16000000 in
/-- **One level of the stabilizer chain with programs** (refines `pstabStep` exactly). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, a state `st` of the chain at the address in `ps`
(`StabChainAt`) below the frontier `f`, the degree `N` in `nn`, a point `β` in `bp`, and
`f + alloc C N |st.perms| W` fitting a word (`W` the number of words of the shared program), the
program computes the Schreier generators of the stabilizer of `β` (`SchreierW`), prunes their
permutations through the membership code (`PruneW`), copies the shared program and appends the
substituted programs of the kept generators (`SubstW`, as in `appendGens`), and writes the record
of `pstabStep O st β` at the address left in `res`, four cells below the final frontier, within
`time C N |st.perms| W` instructions. Memory below `f` and the input registers are unchanged. No
reserved cell is written after the oracle calls (all arrays are allocated after `PruneW`). -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (110 + OrderW.bk C))
    {N f P0 : ℕ} {st : ChainState N} {β : Fin N}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hb : x.regs bp = (β : ℕ))
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hps : x.regs ps = P0)
    (hst : StabChainAt w x.mem P0 st f)
    (hfit : Fits w (f + alloc C N st.perms.length (slpWords st.prog).length)) :
    ∃ y, ExecWithin w (program C) x y (time C N st.perms.length (slpWords st.prog).length) ∧
      StabChainAt w y.mem (y.regs res) (pstabStep O st β) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier = y.regs res + 4 ∧
      y.regs frontier ≤ f + alloc C N st.perms.length (slpWords st.prog).length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs ps = P0 ∧ y.regs nn = N ∧ y.regs bp = (β : ℕ) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨s, hs⟩ : ∃ v, v = st.perms.length := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ v, v = (slpWords st.prog).length := ⟨_, rfl⟩
  rw [← hs, ← hW] at hfit ⊢
  obtain ⟨Q, hQ⟩ : ∃ v, v = schreier st.perms β := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ v, v = pruneIdx O (Q.map Prod.fst) := ⟨_, rfl⟩
  have hQs : Q.length ≤ N * s := by
    rw [hQ, hs, length_schreier]
    exact Nat.mul_le_mul_right _ (length_orbitTransversal_le _ β)
  have hKQ : K.length ≤ Q.length := by
    rw [hK]
    have := (sublist_pruneBy O (fun j => (Q.map Prod.fst).getD j 1)
      (List.range (Q.map Prod.fst).length)).length_le
    rw [List.length_range] at this
    exact this.trans (le_of_eq (List.length_map _))
  have hKlt : ∀ i ∈ K, i < Q.length := fun i hi => by
    rw [hK] at hi
    have := lt_of_mem_pruneBy_range O _ hi
    rwa [List.length_map] at this
  have hQlen : ∀ y ∈ Q, y.2.length ≤ 4 * N + 4 := fun y hy => by
    rw [hQ] at hy; exact length_prog_schreier_le _ β y hy
  have hQref : ∀ y ∈ Q, SLPRefsLe y.2 y.2.length := fun y hy => by
    rw [hQ] at hy; exact slpRefsLe_schreier _ β y hy
  have hal : alloc C N s W = SchreierW.alloc N s + (1 + N * s) + PruneW.alloc C N (N * s) +
      N * s + 1 + 2 * W + N * s * (4 * (4 * N + 4)) + 5 := rfl
  have hPA := OrderW.prune_alloc_mono C N (show Q.length ≤ N * s from hQs)
  have hPT := OrderW.prune_time_mono C N (show Q.length ≤ N * s from hQs)
  have hPA0 : 2 + 2 * Q.length ≤ PruneW.alloc C N Q.length := by unfold PruneW.alloc; omega
  have hWst : st.prog.length ≤ W := by
    have := length_le_slpWords st.prog
    omega
  have hKM : K.length * (4 * N + 4) ≤ N * s * (4 * N + 4) := Nat.mul_le_mul_right _ (by omega)
  have hKM3 : K.length * (3 * (4 * N + 4)) ≤ N * s * (3 * (4 * N + 4)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hNsM : N * s * (3 * (4 * N + 4)) + N * s * (4 * N + 4) = N * s * (4 * (4 * N + 4)) := by
    ring
  obtain ⟨hP0, hprog, hperms, hidx, hwc⟩ := hst
  -- the first phase
  obtain ⟨z₁, hz₁, hp₁⟩ := front_exec C hw x (gs := st.perms) (β := β) hf hn hb hps (by omega)
    hperms (hfit.of_le (by rw [← hs]; omega))
  rw [← hs] at hz₁
  obtain ⟨Q0, hQ0⟩ : ∃ v, z₁.regs pQ = v := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ v, z₁.regs pC = v := ⟨_, rfl⟩
  have hsch₁ : PermProgListAt w z₁.mem Q0 Q PC := by rw [← hQ0, ← hPC, hQ]; exact hp₁.sch
  have hQ0f := hsch₁.1
  have hlo₁ : f ≤ Q0 := by rw [← hQ0]; exact hp₁.lo
  have hhi₁ : PC ≤ f + SchreierW.alloc N s := by rw [← hPC, hs]; exact hp₁.hi
  have hfr₁ : z₁.regs frontier = PC + 1 + Q.length := by rw [← hPC, hQ]; exact hp₁.fr_eq
  obtain ⟨F₂, hF₂⟩ : ∃ v, v = PC + 1 + Q.length := ⟨_, rfl⟩
  have hconv : PermListAt w z₁.mem (z₁.regs pC) (Q.map Prod.fst) F₂ := by
    rw [hF₂, ← hfr₁, hQ]; exact hp₁.conv
  have kp₁ := hp₁.keep
  have z₁beta : z₁.regs beta = radix w := by
    rw [kp₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), hbeta]
  have z₁half : z₁.regs half = w / 2 := by
    rw [kp₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), hhalf]
  -- the second phase
  obtain ⟨u₂, hu₂, hp₂⟩ := middle_exec C hw z₁ (N := N) (F₂ := F₂) (by rw [hfr₁, hF₂]) z₁beta
    z₁half hconv (hfit.of_le (by rw [List.length_map]; omega))
  have kp₂ := hp₂.keep
  have hlen₂ : u₂.mem (F₂ + 1 + Q.length) = K.length := by
    have := hp₂.len_eq; rwa [List.length_map, ← hK] at this
  have hfr₂ : u₂.regs frontier = F₂ + 2 + 2 * Q.length := by
    have := hp₂.fr_eq; rwa [List.length_map] at this
  have hidx₂ : WordsAt u₂.mem (F₂ + 2 + Q.length) K (u₂.regs frontier) := by
    have := hp₂.idx; rwa [List.length_map, ← hK] at this
  have u₂lq : u₂.regs lq = Q.length := by
    rw [kp₂ lq (by simp) (by simp) (by simp) (by simp), hp₁.lq_eq, hQ]
  have u₂ps : u₂.regs ps = P0 := by
    rw [kp₂ ps (by simp) (by simp) (by simp) (by simp), kp₁ ps (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hps]
  have u₂one : u₂.regs one = 1 := by
    rw [kp₂ one (by simp) (by simp) (by simp) (by simp), hp₁.one_eq]
  have u₂two : u₂.regs two = 2 := by
    rw [kp₂ two (by simp) (by simp) (by simp) (by simp), hp₁.two_eq]
  have u₂three : u₂.regs three = 3 := by
    rw [kp₂ three (by simp) (by simp) (by simp) (by simp), hp₁.three_eq]
  have u₂pQ : u₂.regs pQ = Q0 := by rw [kp₂ pQ (by simp) (by simp) (by simp) (by simp), hQ0]
  have m₂ : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [hp₂.mem_eq c (by omega), hp₁.mem_eq c hc]
  have hst₂ : StabChainAt w u₂.mem P0 st f :=
    StabChainAt.mono_mem ⟨hP0, hprog, hperms, hidx, hwc⟩ m₂
  -- the third phase
  obtain ⟨y₀, hy₀, hI₀, hy₀pI, hy₀nk, hy₀ia, hy₀prog, hy₀rold, hy₀nold, hm₀, hk₀⟩ :=
    prep_exec C u₂ (st := st) (Q := Q) (K := K) hp₂.pK_eq u₂lq u₂ps hfr₂ u₂one u₂two
      u₂three hlen₂ hKQ hst₂ (by omega) (hfit.of_le (by rw [← hW]; omega))
  rw [← hW] at hy₀
  obtain ⟨IA, hIA⟩ : ∃ v, v = F₂ + 2 + 2 * Q.length := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ v, v = IA + K.length := ⟨_, rfl⟩
  rw [← hIA, ← hPR] at hI₀
  rw [← hIA] at hy₀ia
  rw [← hIA, ← hPR] at hy₀prog
  have hy₀pQ : y₀.regs pQ = Q0 := by
    rw [hk₀ pQ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), u₂pQ]
  have hy₀one : y₀.regs one = 1 := by
    rw [hk₀ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), u₂one]
  have hy₀two : y₀.regs two = 2 := by
    rw [hk₀ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), u₂two]
  have hm₀' : ∀ c < IA, y₀.mem c = u₂.mem c := fun c hc => hm₀ c (by omega)
  have hschm : PermProgListAt w y₀.mem Q0 Q IA := by
    refine (hsch₁.mono_mem fun c hc => ?_).mono (by omega)
    rw [hm₀' c (by omega), hp₂.mem_eq c (by omega)]
  have hKm : WordsAt y₀.mem (F₂ + 2 + Q.length) K IA := by
    have h := hidx₂
    rw [hfr₂, ← hIA] at h
    exact h.mono_mem hm₀'
  have hRm : WordsAt y₀.mem (u₂.mem (P0 + 2)) (st.gens.map Prod.snd) IA := by
    have h := hst₂.2.2.2.1
    refine (h.mono_mem fun c hc => hm₀' c (by omega)).mono (by omega)
  -- the loop
  obtain ⟨y₄, hy₄, hI₄, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := nk)
    (body := appBody C) (N := K.length) (T := appTime N)
    (AppInv C st Q K IA PR y₀.mem y₀)
    (fun y hy => by
      rw [hy.keep nk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), hy₀nk])
    (fun y hy hlt => appBody_step C hw hy₀pQ hy₀pI hy₀ia hy₀prog hy₀rold hy₀nold hy₀one hy₀two
      hschm hKm hRm hPR.symm hKlt hQlen hQref
      (hfit.of_le (by rw [hPR, hIA, hF₂]; omega)) y hy hlt)
    (by rw [hI₀.kk_eq]; exact Nat.zero_le _) (by rw [hI₀.kk_eq]; exact hI₀)
  rw [hI₀.kk_eq, Nat.sub_zero] at hy₄
  -- the output
  have hA : appA st Q K K.length = pstabStep O st β := by
    rw [hK, hQ]; exact appA_length O st β
  have kp₄ := hI₄.keep
  have hk4 : ∀ i : Fin (110 + OrderW.bk C), 76 ≤ i.val → i.val < 110 → i ≠ t → i ≠ u →
      i ≠ qp → i ≠ ql → i ≠ dst → i ≠ L → i ≠ kk → i ≠ nk → i ≠ pI → i ≠ pold → i ≠ rold →
      i ≠ wold → i ≠ nold → i ≠ ia → i ≠ prog → i ≠ pK → i ≠ frontier → i ≠ pQ → i ≠ lq →
      i ≠ pC → i ≠ one → i ≠ zero → i ≠ two → i ≠ three → y₄.regs i = x.regs i := by
    intro i hi₁ hi₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀
      h₂₁ h₂₂ h₂₃ h₂₄
    rw [kp₄ i hi₁ hi₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇, hk₀ i hi₁ hi₂ h₁ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₆ h₁₄ h₁₅
      h₅ h₇, kp₂ i hi₁ hi₂ h₁₆ h₁₇, kp₁ i hi₁ hi₂ h₁ h₁₈ h₁₉ h₂₀ h₁₇ h₂₁ h₂₂ h₂₃ h₂₄]
  have y₄prog : y₄.regs prog = PR := by
    rw [kp₄ prog (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hy₀prog]
  have y₄ia : y₄.regs ia = IA := by
    rw [kp₄ ia (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hy₀ia]
  have y₄one : y₄.regs one = 1 := by
    rw [kp₄ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hy₀one]
  have y₄two : y₄.regs two = 2 := by
    rw [kp₄ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hy₀two]
  have y₄three : y₄.regs three = 3 := by
    rw [kp₄ three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hk₀ three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), u₂three]
  have y₄pK : y₄.regs pK = F₂ := by
    rw [kp₄ pK (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hk₀ pK (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hp₂.pK_eq]
  obtain ⟨W', hW'⟩ : ∃ v, v = (slpWords (pstabStep O st β).prog).length := ⟨_, rfl⟩
  have y₄L : y₄.regs L = (pstabStep O st β).prog.length := by rw [hI₄.L_eq, hA]
  have y₄dst : y₄.regs dst = PR + 1 + W' := by rw [hI₄.dst_eq, hA, hW']
  have hW'le : W' ≤ W + K.length * (3 * (4 * N + 4)) := by
    have := appA_words_le st Q K hQlen K.length
    rw [hA, ← hW', ← hW] at this
    exact this
  have hgl : ((pstabStep O st β).gens.map Prod.snd).length = K.length := by
    rw [List.length_map, ← hA, length_appA_gens st Q K le_rfl]
  have m₄ : ∀ c < IA, y₄.mem c = u₂.mem c := fun c hc => by rw [hI₄.mem_lo c hc, hm₀' c hc]
  have hcur : PermListAt w y₄.mem F₂ (pstabStep O st β).perms IA := by
    rw [perms_pstabStep_eq_prune, ← hQ]
    have h := hp₂.cur
    rw [hfr₂, ← hIA] at h
    exact h.mono_mem m₄
  have fR : Fits w (PR + 1 + W' + 3 + 1) := hfit.of_le (by rw [hPR, hIA, hF₂]; omega)
  have fR1 : Fits w (PR + 1) := fR.of_le (by omega)
  have fR2 : Fits w (PR + 1 + W' + 1) := fR.of_le (by omega)
  have fR3 : Fits w (PR + 1 + W' + 2) := fR.of_le (by omega)
  have fR4 : Fits w (PR + 1 + W' + 3) := fR.of_le (by omega)
  have fW : Fits w (PR + 1 + W' - (PR + 1)) := fR.of_le (by omega)
  have hKT : K.length * (appTime N + 2) ≤ N * s * (appTime N + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hPT' : PruneW.time C N (Q.map Prod.fst).length ≤ PruneW.time C N (N * s) := by
    rw [List.length_map]; exact hPT
  unfold program
  wram_exec
  refine WP.of_execWithin hz₁ ?_
  refine WP.seq (WP.of_execWithin hu₂ ?_)
  refine WP.seq (WP.of_execWithin hy₀ ?_)
  refine WP.seq (WP.of_execWithin hy₄ ?_)
  unfold finish
  wram_exec [y₄prog, y₄L, y₄dst, y₄one, y₄two, y₄three, y₄pK, y₄ia]
  refine ⟨by unfold time; omega, ⟨by wram_simp; omega, ?_, ?_, ?_,
    ?_⟩, ?_, by wram_simp, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    refine ⟨?_, ⟨by omega, fun j hj => ?_⟩⟩
    · rw [update5_first (by omega) (by omega) (by omega) (by omega)]
    · rw [← hW'] at hj
      have e := hI₄.words j (by rw [hA, ← hW']; exact hj)
      rw [hA] at e
      rw [update5_of_ne (by omega) (by omega) (by omega) (by omega) (by omega), e]
  · wram_simp
    refine (hcur.mono_mem fun c hc => ?_).mono (by omega)
    rw [update5_of_ne (by omega) (by omega) (by omega) (by omega) (by omega)]
  · wram_simp
    refine ⟨by rw [hgl]; omega, fun j hj => ?_⟩
    rw [hgl] at hj
    have e := hI₄.idx j hj
    rw [hA] at e
    rw [update5_of_ne (by omega) (by omega) (by omega) (by omega) (by omega), e]
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hPR, hIA, hF₂] at fR ⊢
    omega
  · wram_simp
    rw [m₄ c (by omega), m₂ c hc]
  · wram_simp
    rw [hk4 ps (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hps]
  · wram_simp
    rw [hk4 nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hn]
  · wram_simp
    rw [hk4 bp (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hb]
  · wram_simp
    rw [hk4 beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hbeta]
  · wram_simp
    rw [hk4 half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hhalf]

end PStabStepW

/-! ### `PStabInitW`: the initial state of the stabilizer chain -/

namespace PStabInitW

open Algorithm Algorithm.PermGroup PStabF
open PStabStepW (ps beta half frontier res pK pI lq prog kk one zero two three t u pbank
  pbank_injective pbank_ne qPl qBeta qHalf qFr qRes qroles)

/-- A cell outside four updated cells. -/
theorem update4_of_ne {m : ℕ → ℕ} {a₁ a₂ a₃ a₄ v₁ v₂ v₃ v₄ x : ℕ} (h₁ : x ≠ a₁) (h₂ : x ≠ a₂)
    (h₃ : x ≠ a₃) (h₄ : x ≠ a₄) :
    Function.update (Function.update (Function.update (Function.update m a₁ v₁) a₂ v₂) a₃ v₃)
      a₄ v₄ x = m x := by
  rw [Function.update_of_ne h₄, Function.update_of_ne h₃, Function.update_of_ne h₂,
    Function.update_of_ne h₁]

variable {O : MembershipOracle}

/-- One generator instruction `gen kk`: the words `0, kk` at `prog + 1 + 2 kk`. -/
def genBody (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) := ram[
  t ← kk + kk; t ← prog + t; t ← t + one; *t ← zero; t ← t + one; *t ← kk; kk ← kk + one ]

/-- The generator instructions `gen 0, …, gen (s - 1)`. -/
def genLoop (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) :=
  .loop (.lt kk lq) (genBody C)

/-- **The initial state of the chain** (refines `pstabInit`): the pruned input generators and
their indices (`PruneW`), the program `gen 0, …, gen (|S| - 1)`, and the record of the state. -/
def program (C : MembershipCode O) : Code .standard (110 + OrderW.bk C) := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3;
  qPl ← ps; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪(PruneW.program C).rename (pbank C)⟫;
  pK ← qRes; frontier ← qFr; lq ← *ps; t ← pK + one; t ← t + lq; pI ← t + one;
  prog ← frontier; *prog ← lq; kk ← #0; ⟪genLoop C⟫;
  t ← lq + lq; u ← prog + one; res ← u + t;
  *res ← prog; t ← res + one; *t ← pK; t ← res + two; *t ← pI; t ← res + three; u ← lq + lq;
  *t ← u; frontier ← t + one ]

/-- The instruction bound, for degree `N` and `s` generators. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ := PruneW.time C N s + 9 * s + 50

/-- The cells allocated, for degree `N` and `s` generators. -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ := PruneW.alloc C N s + 2 * s + 5

/-- The invariant of the generator loop after `i` generators, from the state `y₀` at its start
(memory `m₀`, the program block at `PR`). -/
def GenInv {C : MembershipCode O} (m₀ : ℕ → ℕ) (PR : ℕ) (y₀ : Data (110 + OrderW.bk C)) (i : ℕ)
    (y : Data (110 + OrderW.bk C)) : Prop :=
  (∀ r : Fin (110 + OrderW.bk C), r ≠ t → r ≠ kk → y.regs r = y₀.regs r) ∧ y.regs kk = i ∧
    (∀ j < 2 * i, y.mem (PR + 1 + j) = (slpWords ((List.range i).map SLPInstr.gen)).getD j 0) ∧
    ∀ c, c < PR + 1 → y.mem c = m₀ c

/-- **One generator instruction.** -/
theorem genBody_step (C : MembershipCode O) {w : ℕ} {m₀ : ℕ → ℕ} {PR s : ℕ}
    {y₀ : Data (110 + OrderW.bk C)} (hPR : y₀.regs prog = PR) (hone : y₀.regs one = 1)
    (hzero : y₀.regs zero = 0) (hfit : Fits w (PR + 1 + 2 * s)) (y : Data (110 + OrderW.bk C))
    (hy : GenInv m₀ PR y₀ (y.regs kk) y) (hlt : y.regs kk < s) :
    ∃ z, ExecWithin w (genBody C) y z 7 ∧ GenInv m₀ PR y₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs kk = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hreg, hkk, hw, hlo⟩ := hy
  have yPR : y.regs prog = PR := by rw [hreg prog (by simp) (by simp), hPR]
  have yone : y.regs one = 1 := by rw [hreg one (by simp) (by simp), hone]
  have yzero : y.regs zero = 0 := by rw [hreg zero (by simp) (by simp), hzero]
  have f₁ : Fits w (i + i) := hfit.of_le (by omega)
  have f₂ : Fits w (PR + (i + i)) := hfit.of_le (by omega)
  have f₃ : Fits w (PR + (i + i) + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (PR + (i + i) + 1 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (i + 1) := hfit.of_le (by omega)
  have hsucc := slpWords_range_gen_succ i
  have hlen := length_slpWords_range_gen i
  unfold genBody
  wram_exec [hi, yPR, yone, yzero]
  refine ⟨⟨fun r h₁ h₂ => ?_, by wram_simp, fun j hj => ?_, fun c hc => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hreg r h₁ h₂
  · rw [hsucc]
    rcases Nat.lt_or_ge j (2 * i) with hj' | hj'
    · have n₁ : PR + 1 + j ≠ PR + (i + i) + 1 + 1 := by omega
      have n₂ : PR + 1 + j ≠ PR + (i + i) + 1 := by omega
      simp only [Data.write_mem_of_ne n₁, Data.write_mem_of_ne n₂, Data.set_mem_apply]
      rw [hw j hj', List.getD_append _ _ _ _ (by omega)]
    · rcases (show j = 2 * i ∨ j = 2 * i + 1 by omega) with hj2 | hj2
      · subst hj2
        have n₁ : PR + 1 + 2 * i ≠ PR + (i + i) + 1 + 1 := by omega
        have e : PR + 1 + 2 * i = PR + (i + i) + 1 := by omega
        simp only [Data.write_mem_of_ne n₁, Data.set_mem_apply]
        rw [e, Data.write_mem_self, List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen]
      · subst hj2
        have e : PR + 1 + (2 * i + 1) = PR + (i + i) + 1 + 1 := by omega
        rw [e]
        simp only [Data.set_mem_apply, Data.write_mem_self]
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen]
  · have n₁ : c ≠ PR + (i + i) + 1 + 1 := by omega
    have n₂ : c ≠ PR + (i + i) + 1 := by omega
    simp only [Data.write_mem_of_ne n₁, Data.write_mem_of_ne n₂, Data.set_mem_apply]
    exact hlo c hc

/-- **The initial state of the chain** (refines `pstabInit` exactly). For `w ≥ 2`, the radix in
`beta`, `w / 2` in `half`, generators `S` of degree `N` at `ps` (`PermListAt`) below the frontier
`f`, and `f + alloc C N |S|` fitting a word, the program prunes `S` through the membership code
(`PruneW`: the kept permutations `prune O S` and their indices `pruneIdx O S`), writes the
program `gen 0, …, gen (|S| - 1)`, and the record of `pstabInit O S` at the address left in `res`,
four cells below the final frontier, within `time C N |S|` instructions. Memory below `f` and the
registers `ps`, `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (110 + OrderW.bk C))
    {N f : ℕ} {S : List (Equiv.Perm (Fin N))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs ps) S f) (hfit : Fits w (f + alloc C N S.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N S.length) ∧
      StabChainAt w y.mem (y.regs res) (pstabInit O S) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier = y.regs res + 4 ∧
      y.regs frontier ≤ f + alloc C N S.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs ps = x.regs ps ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs ps = v := ⟨_, rfl⟩
  rw [hP] at hS
  have hSf := hS.1
  have hSlen := hS.2.1
  obtain ⟨s, hs⟩ : ∃ v, v = S.length := ⟨_, rfl⟩
  rw [← hs] at hSf hSlen
  rw [← hs] at hfit ⊢
  have hal : alloc C N s = PruneW.alloc C N s + 2 * s + 5 := rfl
  have hPA0 : 2 + 2 * s ≤ PruneW.alloc C N s := by unfold PruneW.alloc; omega
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := qroles C
  have h3 : Fits w 3 := by
    unfold Fits
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h0 : Fits w 0 := h3.of_le (by omega)
  have h1 : Fits w 1 := h3.of_le (by omega)
  have h2 : Fits w 2 := h3.of_le (by omega)
  unfold program
  wram_exec [hP, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PruneW.exec C hw (x₁.comap (pbank C)) (N := N) (ps := S) (f := f)
      (by show x₁.regs qFr = f; subst hx₁; wram_simp)
      (by show x₁.regs qBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs qHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs qPl) S f; rw [em₁]; subst hx₁; wram_simp; exact hS)
      (hfit.of_le (by rw [← hs]; omega)))
    renamed (pbank_injective C) with u₁ ⟨⟨hres₁, hout₁, hlen₁, hidx₁, hfr₁, hmem₁, -, -, -⟩,
      hframe₁⟩
  rw [← hs] at hfr₁ hidx₁ hlen₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, v = f + 2 + 2 * s := ⟨_, rfl⟩
  have hfr₁' : u₁.regs qFr = F₁ := by rw [hF₁]; exact hfr₁
  have hout₁' : PermListAt w u₁.mem f (prune O S) F₁ := by rw [← hfr₁']; exact hout₁
  have hidx₁' : WordsAt u₁.mem (f + 2 + s) (pruneIdx O S) F₁ := by rw [← hfr₁']; exact hidx₁
  have k₁ : ∀ i : Fin (110 + OrderW.bk C), i.val < 110 → u₁.regs i = x₁.regs i :=
    fun i hi => hframe₁ i fun j => pbank_ne C j i hi
  have u₁ps : u₁.regs ps = P := by rw [k₁ ps (by simp)]; subst hx₁; wram_simp [hP]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hx₁; wram_simp
  have hmP : u₁.mem P = s := by rw [hmem₁ P (by omega), em₁, hSlen]
  have f₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (f + 1 + s) := hfit.of_le (by omega)
  have f₃ : Fits w (f + 1 + s + 1) := hfit.of_le (by omega)
  wram_exec [hres₁, hfr₁', u₁ps, hmP, u₁one]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀kk : y₀.regs kk = 0 := by subst hy₀; wram_simp
  have y₀prog : y₀.regs prog = F₁ := by subst hy₀; wram_simp
  have y₀lq : y₀.regs lq = s := by subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp [u₁one]
  have y₀zero : y₀.regs zero = 0 := by
    subst hy₀; wram_simp; rw [k₁ zero (by simp)]; subst hx₁; wram_simp
  have y₀mem : y₀.mem = Function.update u₁.mem F₁ s := by subst hy₀; rfl
  have hGI : GenInv y₀.mem F₁ y₀ (y₀.regs kk) y₀ := by
    rw [y₀kk]
    exact ⟨fun _ _ _ => rfl, y₀kk, fun j hj => absurd hj (by omega), fun _ _ => rfl⟩
  obtain ⟨y₁, hy₁, hG₁, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := lq)
    (body := genBody C) (N := s) (T := 7) (GenInv y₀.mem F₁ y₀)
    (fun y hy => by rw [hy.1 lq (by simp) (by simp), y₀lq])
    (genBody_step C y₀prog y₀one y₀zero (hfit.of_le (by omega)))
    (by rw [y₀kk]; exact Nat.zero_le _) hGI
  rw [y₀kk, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hreg₁, -, hw₁, hlo₁⟩ := hG₁
  have y₁lq : y₁.regs lq = s := by rw [hreg₁ lq (by simp) (by simp), y₀lq]
  have y₁prog : y₁.regs prog = F₁ := by rw [hreg₁ prog (by simp) (by simp), y₀prog]
  have y₁one : y₁.regs one = 1 := by rw [hreg₁ one (by simp) (by simp), y₀one]
  have y₁two : y₁.regs two = 2 := by
    rw [hreg₁ two (by simp) (by simp)]; subst hy₀; wram_simp; rw [k₁ two (by simp)]
    subst hx₁; wram_simp
  have y₁three : y₁.regs three = 3 := by
    rw [hreg₁ three (by simp) (by simp)]; subst hy₀; wram_simp; rw [k₁ three (by simp)]
    subst hx₁; wram_simp
  have y₁pK : y₁.regs pK = f := by
    rw [hreg₁ pK (by simp) (by simp)]; subst hy₀; wram_simp [hres₁]
  have y₁pI : y₁.regs pI = f + 1 + s + 1 := by
    rw [hreg₁ pI (by simp) (by simp)]; subst hy₀; wram_simp
  have m₁ : ∀ c < F₁, y₁.mem c = u₁.mem c := fun c hc => by
    rw [hlo₁ c (by omega), y₀mem, Function.update_of_ne (by omega)]
  have hmF : y₁.mem F₁ = s := by rw [hlo₁ F₁ (by omega), y₀mem, Function.update_self]
  have fR : Fits w (F₁ + 1 + (s + s) + 3 + 1) := hfit.of_le (by omega)
  have fs : Fits w (s + s) := fR.of_le (by omega)
  have fR1 : Fits w (F₁ + 1) := fR.of_le (by omega)
  have fR2 : Fits w (F₁ + 1 + (s + s) + 1) := fR.of_le (by omega)
  have fR3 : Fits w (F₁ + 1 + (s + s) + 2) := fR.of_le (by omega)
  have fR4 : Fits w (F₁ + 1 + (s + s) + 3) := fR.of_le (by omega)
  have fR0 : Fits w (F₁ + 1 + (s + s)) := fR.of_le (by omega)
  have hlenW := length_slpWords_range_gen s
  have hPT : PruneW.time C N S.length = PruneW.time C N s := by rw [hs]
  wram_exec [y₁lq, y₁prog, y₁one, y₁two, y₁three, y₁pK, y₁pI]
  refine ⟨by unfold time; omega, ⟨by wram_simp; omega, ⟨?_, ?_, fun j hj => ?_⟩, ?_, ?_, ?_⟩,
    by wram_simp; omega, by wram_simp, by wram_simp; omega, fun c hc => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hmF, pstabInit_prog, List.length_map, List.length_range, hs]
  · rw [pstabInit_prog, ← hs, hlenW]
    wram_simp
    omega
  · rw [pstabInit_prog, ← hs, hlenW] at hj
    rw [pstabInit_prog, ← hs]
    wram_simp
    rw [hw₁ j hj]
  · wram_simp
    rw [perms_pstabInit_eq_prune]
    refine (hout₁'.mono_mem fun c hc => ?_).mono (by omega)
    rw [update4_of_ne (by omega) (by omega) (by omega) (by omega), m₁ c hc]
  · wram_simp
    rw [pstabInit_idx]
    refine ⟨by have := hidx₁'.1; omega, fun j hj => ?_⟩
    have hlt := hidx₁'.1
    rw [update4_of_ne (by omega) (by omega) (by omega) (by omega), m₁ _ (by omega)]
    have e := hidx₁'.2 j hj
    rw [show f + 1 + s + 1 + j = f + 2 + s + j by omega, e]
  · wram_simp
    rw [pstabInit_prog, ← hs, hlenW]
    omega
  · wram_simp
    rw [m₁ c (by omega), hmem₁ c hc, em₁]
  · wram_simp
    rw [hreg₁ ps (by simp) (by simp)]
    subst hy₀
    wram_simp [u₁ps, hP]
  · wram_simp
    rw [hreg₁ beta (by simp) (by simp)]
    subst hy₀
    wram_simp
    rw [k₁ beta (by simp)]
    subst hx₁
    wram_simp [hbeta]
  · wram_simp
    rw [hreg₁ half (by simp) (by simp)]
    subst hy₀
    wram_simp
    rw [k₁ half (by simp)]
    subst hx₁
    wram_simp [hhalf]

end PStabInitW

/-! ### Level F: the outputs of Lemma 9 through the shared program of the chain -/

namespace RemRadF

open Algorithm Algorithm.PermGroup Algorithm.RadicalRemoval PStabF

section Values

variable {Γ : Type*} [Group Γ] {N : ℕ}

/-- The permutations of `pstab` are the generators of the last state of the chain. -/
theorem map_fst_pstab (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) : (pstab O Sc βs).map Prod.fst = (pstabChain O Sc βs).perms := by
  simp only [pstab, List.map_map, ChainState.perms]
  rfl

/-- **`stabGensAt` through the values of the shared program**: the generator recorded with index
`i` has the value with index `i` of the shared program of the chain (`SLP.eval_take`). -/
theorem stabGensAt_eq (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) :
    stabGensAt O S f pts = ((pstabChain O (S.map f) pts).gens.map Prod.snd).map
      fun i => (SLP.values S (pstabChain O (S.map f) pts).prog).getD i 1 := by
  simp only [stabGensAt, pstab, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  exact SLP.eval_take S _ ((PermGroup.valid_pstabChain O (S.map f) pts) x hx).1

/-- **The generators at an earlier level**, through the values of the shared program of the whole
chain (the earlier programs are prefixes, `pstabChain_prog_append`). -/
theorem stabGensAt_take_eq (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) (k : ℕ) :
    stabGensAt O S f (pts.take k) = ((pstabChain O (S.map f) (pts.take k)).gens.map Prod.snd).map
      fun i => (SLP.values S (pstabChain O (S.map f) pts).prog).getD i 1 := by
  rw [stabGensAt_eq]
  obtain ⟨l, hl⟩ := pstabChain_prog_append O (S.map f) (pts.take k) (pts.drop k)
  rw [List.take_append_drop] at hl
  refine List.map_congr_left fun i hi => ?_
  have hlt := idx_lt_of_valid (PermGroup.valid_pstabChain O (S.map f) (pts.take k)) i hi
  rw [hl, SLP.getD_values_append S _ l hlt]

/-- **The coset representatives along the chain, as values**: `cosetProgs` evaluated on `S`, with
the orbit programs evaluated on the generators of the pointwise stabilizers (`eval_subst`). -/
def repsFrom (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N)) :
    List (Fin N) → List (Fin N) → List Γ
  | _, [] => [1]
  | done, p :: rest =>
    (orbitTransversal ((pstab O (S.map f) done).map Prod.fst) p).flatMap fun x =>
      (repsFrom O S f (done ++ [p]) rest).map fun t => SLP.eval (stabGensAt O S f done) x.2 * t

/-- `cosetProgs` evaluated on `S` is `repsFrom`. -/
theorem map_eval_cosetProgs (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (rest : List (Fin N)) :
    ∀ done : List (Fin N), (cosetProgs O (S.map f) done rest).map (SLP.eval S) =
      repsFrom O S f done rest := by
  induction rest with
  | nil => intro done; simp [cosetProgs, repsFrom]
  | cons p rest ih =>
    intro done
    simp only [cosetProgs, repsFrom, List.map_flatMap]
    congr 1
    funext x
    rw [← ih (done ++ [p])]
    simp only [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, SLP.eval_mul, SLP.eval_subst, List.map_map]
    rfl

/-- **The left transversal of Lemma 9 as values**: `cosetReps = repsFrom [] pts`. -/
theorem cosetReps_eq (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) : cosetReps O S f pts = repsFrom O S f [] pts :=
  map_eval_cosetProgs O S f pts []

/-- **One level of the representatives**, for the split `pts = pts.take k ++ pts.drop k`. -/
theorem repsFrom_take (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) {k : ℕ} (hk : k < pts.length) :
    repsFrom O S f (pts.take k) (pts.drop k) =
      (orbitTransversal (pstabChain O (S.map f) (pts.take k)).perms pts[k]).flatMap fun x =>
        (repsFrom O S f (pts.take (k + 1)) (pts.drop (k + 1))).map fun t =>
          SLP.eval (stabGensAt O S f (pts.take k)) x.2 * t := by
  rw [List.drop_eq_getElem_cons hk, repsFrom, List.take_succ_eq_append_getElem hk,
    map_fst_pstab]

/-- The representatives after the last point. -/
theorem repsFrom_length (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) : repsFrom O S f (pts.take pts.length) (pts.drop pts.length) = [1] := by
  rw [List.drop_length]
  rfl

/-- The computed generators lie in `⟨S⟩`. -/
theorem stabGensAt_mem (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) : ∀ g ∈ stabGensAt O S f pts, g ∈ Subgroup.closure {x | x ∈ S} := by
  intro g hg
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
  exact SLP.eval_mem_closure S x.2

/-- The group generated by the computed generators lies in `⟨S⟩`. -/
theorem closure_stabGensAt_le (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) :
    Subgroup.closure {x | x ∈ stabGensAt O S f pts} ≤ Subgroup.closure {x | x ∈ S} :=
  (Subgroup.closure_le _).2 fun g hg => stabGensAt_mem O S f pts g hg

/-- The representatives lie in `⟨S⟩`. -/
theorem repsFrom_mem (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (rest : List (Fin N)) : ∀ done : List (Fin N), ∀ g ∈ repsFrom O S f done rest,
      g ∈ Subgroup.closure {x | x ∈ S} := by
  induction rest with
  | nil =>
    intro done g hg
    simp only [repsFrom, List.mem_singleton] at hg
    rw [hg]
    exact Subgroup.one_mem _
  | cons p rest ih =>
    intro done g hg
    simp only [repsFrom, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨x, -, t, ht, rfl⟩ := hg
    exact Subgroup.mul_mem _ (closure_stabGensAt_le O S f done (SLP.eval_mem_closure _ x.2))
      (ih (done ++ [p]) t ht)

end Values

/-! #### Sizes of the chain -/

section Sizes

variable {N : ℕ}

/-- The generators of every state of the chain are pruned, hence at most `N²`. -/
theorem length_perms_pstabChain_le (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) : (pstabChain O S βs).perms.length ≤ N * N := by
  induction βs using List.reverseRecOn with
  | nil => rw [pstabChain, List.foldl_nil, perms_pstabInit_eq_prune]; exact length_prune_le_sq O S
  | append_singleton βs β _ =>
    rw [pstabChain_append_singleton, perms_pstabStep_eq_prune]
    exact length_prune_le_sq O _

/-- One level adds at most `N |gens| · 3 (4 N + 4)` words to the shared program. -/
theorem words_pstabStep_le (O : MembershipOracle) (st : ChainState N) (β : Fin N) :
    (slpWords (pstabStep O st β).prog).length ≤
      (slpWords st.prog).length + N * st.perms.length * (3 * (4 * N + 4)) := by
  have h := PStabStepW.appA_words_le st (schreier st.perms β)
    (pruneIdx O ((schreier st.perms β).map Prod.fst)) (M := 4 * N + 4)
    (fun y hy => length_prog_schreier_le _ β y hy)
    (pruneIdx O ((schreier st.perms β).map Prod.fst)).length
  rw [PStabStepW.appA_length] at h
  have hK : (pruneIdx O ((schreier st.perms β).map Prod.fst)).length ≤ N * st.perms.length := by
    have h1 := (sublist_pruneBy O (fun j => ((schreier st.perms β).map Prod.fst).getD j 1)
      (List.range ((schreier st.perms β).map Prod.fst).length)).length_le
    have h2 : (List.range ((schreier st.perms β).map Prod.fst).length).length ≤
        N * st.perms.length := by
      rw [List.length_range, List.length_map, length_schreier]
      exact Nat.mul_le_mul_right _ (length_orbitTransversal_le _ β)
    exact h1.trans h2
  exact h.trans (by gcongr)

/-- The words of the shared program after the chain through `βs`. -/
theorem words_pstabChain_le (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) :
    (slpWords (pstabChain O S βs).prog).length ≤
      2 * S.length + βs.length * (N * (N * N) * (3 * (4 * N + 4))) := by
  induction βs using List.reverseRecOn with
  | nil =>
    rw [pstabChain, List.foldl_nil, pstabInit_prog, length_slpWords_range_gen]
    simp
  | append_singleton βs β ih =>
    rw [pstabChain_append_singleton]
    have h1 := words_pstabStep_le O (pstabChain O S βs) β
    have h2 := length_perms_pstabChain_le O S βs
    have h3 : N * (pstabChain O S βs).perms.length * (3 * (4 * N + 4)) ≤
        N * (N * N) * (3 * (4 * N + 4)) := by gcongr
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    omega

end Sizes

end RemRadF

/-! ### `PStabW`: the stabilizer chain with programs through a list of points -/

namespace PStabStepW

open Algorithm

variable {O : MembershipOracle}

/-- `PStabStepW.time` is monotone in the number of generators and of words. -/
theorem time_mono (C : MembershipCode O) (N : ℕ) {s s' W W' : ℕ} (hs : s ≤ s') (hW : W ≤ W') :
    time C N s W ≤ time C N s' W' := by
  unfold time frontTime prepTime
  have h1 := OrderW.schreier_time_mono N hs
  have h2 := OrderW.prune_time_mono C N (Nat.mul_le_mul_left N hs)
  have h3 : PermProgToListW.time (N * s) ≤ PermProgToListW.time (N * s') := by
    unfold PermProgToListW.time; gcongr
  have h4 : N * s * (appTime N + 2) ≤ N * s' * (appTime N + 2) := by gcongr
  omega

/-- `PStabStepW.alloc` is monotone in the number of generators and of words. -/
theorem alloc_mono (C : MembershipCode O) (N : ℕ) {s s' W W' : ℕ} (hs : s ≤ s') (hW : W ≤ W') :
    alloc C N s W ≤ alloc C N s' W' := by
  unfold alloc
  have h1 := OrderW.schreier_alloc_mono N hs
  have h2 := OrderW.prune_alloc_mono C N (Nat.mul_le_mul_left N hs)
  have h3 : N * s ≤ N * s' := Nat.mul_le_mul_left N hs
  have h4 : N * s * (4 * (4 * N + 4)) ≤ N * s' * (4 * (4 * N + 4)) := by gcongr
  omega

end PStabStepW

namespace PStabW

open Algorithm Algorithm.PermGroup PStabF

variable {O : MembershipOracle}

/-- The bank of the chain routines: register `j` of `PStabInitW`/`PStabStepW` is register
`16 + j`. -/
def sbank (C : MembershipCode O) (j : Fin (110 + OrderW.bk C)) :
    Fin (16 + (110 + OrderW.bk C)) :=
  ⟨16 + j.val, by omega⟩

/-- The bank is injective. -/
theorem sbank_injective (C : MembershipCode O) : (sbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [sbank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers. -/
theorem sbank_ne (C : MembershipCode O) (j : Fin (110 + OrderW.bk C))
    (i : Fin (16 + (110 + OrderW.bk C))) (hi : i.val < 16) : sbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [sbank] at this
  omega

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `S` (`PermListAt`; preserved). -/
abbrev pS : Fin (16 + (110 + OrderW.bk C)) := ⟨0, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (16 + (110 + OrderW.bk C)) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + (110 + OrderW.bk C)) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + (110 + OrderW.bk C)) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + (110 + OrderW.bk C)) := ⟨4, by omega⟩
/-- Output: the address of the last state. -/
abbrev res : Fin (16 + (110 + OrderW.bk C)) := ⟨5, by omega⟩
/-- Input: the address of the points (a word array; preserved). -/
abbrev pts : Fin (16 + (110 + OrderW.bk C)) := ⟨6, by omega⟩
/-- Input: the number of points (preserved). -/
abbrev np : Fin (16 + (110 + OrderW.bk C)) := ⟨7, by omega⟩
/-- Loop index. -/
abbrev ii : Fin (16 + (110 + OrderW.bk C)) := ⟨8, by omega⟩
/-- The address of the current state. -/
abbrev cur : Fin (16 + (110 + OrderW.bk C)) := ⟨9, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + (110 + OrderW.bk C)) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + (110 + OrderW.bk C)) := ⟨11, by omega⟩
/-- Bank register `PStabStepW.ps` (`= sbank C PStabStepW.ps`). -/
abbrev bPs : Fin (16 + (110 + OrderW.bk C)) := ⟨92, by omega⟩
/-- Bank register `PStabStepW.nn`. -/
abbrev bNn : Fin (16 + (110 + OrderW.bk C)) := ⟨93, by omega⟩
/-- Bank register `PStabStepW.bp`. -/
abbrev bBp : Fin (16 + (110 + OrderW.bk C)) := ⟨94, by omega⟩
/-- Bank register `PStabStepW.beta`. -/
abbrev bBeta : Fin (16 + (110 + OrderW.bk C)) := ⟨95, by omega⟩
/-- Bank register `PStabStepW.half`. -/
abbrev bHalf : Fin (16 + (110 + OrderW.bk C)) := ⟨96, by omega⟩
/-- Bank register `PStabStepW.frontier`. -/
abbrev bFr : Fin (16 + (110 + OrderW.bk C)) := ⟨97, by omega⟩
/-- Bank register `PStabStepW.res`. -/
abbrev bRes : Fin (16 + (110 + OrderW.bk C)) := ⟨98, by omega⟩

end Regs

/-- One point: one level of the chain (`PStabStepW`). -/
def stepBody (C : MembershipCode O) : Code .standard (16 + (110 + OrderW.bk C)) := ram[
  t ← pts + ii; t ← *t; bPs ← cur; bNn ← nn; bBp ← t; bBeta ← beta; bHalf ← half;
  bFr ← frontier; ⟪(PStabStepW.program C).rename (sbank C)⟫; cur ← bRes; frontier ← bFr;
  ii ← ii + one ]

/-- All points. -/
def loop (C : MembershipCode O) : Code .standard (16 + (110 + OrderW.bk C)) :=
  .loop (.lt ii np) (stepBody C)

/-- **The stabilizer chain with programs** (refines `pstabChain`, hence `pstab`): the initial state
(`PStabInitW`), then one level per point (`PStabStepW`). -/
def program (C : MembershipCode O) : Code .standard (16 + (110 + OrderW.bk C)) := ram[
  one ← #1; bPs ← pS; bBeta ← beta; bHalf ← half; bFr ← frontier;
  ⟪(PStabInitW.program C).rename (sbank C)⟫; cur ← bRes; frontier ← bFr; ii ← #0; ⟪loop C⟫;
  res ← cur ]

/-- The bound on the words of the shared program, for `s` input generators, `np` points and
degree `N` (`words_pstabChain_le`). -/
def wordBound (N s np : ℕ) : ℕ := 2 * s + np * (N * (N * N) * (3 * (4 * N + 4)))

/-- The instruction bound of one level, at the worst sizes (`N²` generators,
`length_perms_pstabChain_le`). -/
def stepTime (C : MembershipCode O) (N s np : ℕ) : ℕ :=
  PStabStepW.time C N (N * N) (wordBound N s np) + 14

/-- **The instruction bound** for degree `N`, `s` input generators and `np` points. -/
def time (C : MembershipCode O) (N s np : ℕ) : ℕ :=
  PStabInitW.time C N s + np * (stepTime C N s np + 2) + 20

/-- **The cells allocated** for degree `N`, `s` input generators and `np` points. -/
def alloc (C : MembershipCode O) (N s np : ℕ) : ℕ :=
  PStabInitW.alloc C N s + np * PStabStepW.alloc C N (N * N) (wordBound N s np)

/-- The invariant of the levels after `j` points. -/
structure LoopInv (C : MembershipCode O) (w : ℕ) (x : Data (16 + (110 + OrderW.bk C))) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (βs : List (Fin N)) (f A₀ A P : ℕ) (j : ℕ)
    (y : Data (16 + (110 + OrderW.bk C))) : Prop where
  keep : ∀ i : Fin (16 + (110 + OrderW.bk C)), i.val < 16 → i ≠ t → i ≠ cur → i ≠ frontier →
    i ≠ ii → i ≠ one → y.regs i = x.regs i
  one_eq : y.regs one = 1
  ii_eq : y.regs ii = j
  j_le : j ≤ βs.length
  st : StabChainAt w y.mem (y.regs cur) (pstabChain O S (βs.take j)) (y.regs frontier)
  lo : f ≤ y.regs cur
  hi : y.regs frontier ≤ f + A₀ + j * A
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **One level** at the point with index `j < |βs|`. -/
theorem stepBody_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    {x : Data (16 + (110 + OrderW.bk C))} {N f P : ℕ} {S : List (Equiv.Perm (Fin N))}
    {βs : List (Fin N)} (hnn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hpts : x.regs pts = P)
    (hP : WordsAt x.mem P (βs.map Fin.val) f)
    (hfit : Fits w (f + alloc C N S.length βs.length))
    (y : Data (16 + (110 + OrderW.bk C)))
    (hy : LoopInv C w x S βs f (PStabInitW.alloc C N S.length)
      (PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length)) P (y.regs ii) y)
    (hj : y.regs ii < βs.length) :
    ∃ z, ExecWithin w (stepBody C) y z (stepTime C N S.length βs.length) ∧
      LoopInv C w x S βs f (PStabInitW.alloc C N S.length)
        (PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length)) P (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hjj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hjj] at hy hj ⊢
  have kp := hy.keep
  have ypts : y.regs pts = P := by
    rw [kp pts (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpts]
  have ynn : y.regs nn = N := by
    rw [kp nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnn]
  have ybeta : y.regs beta = radix w := by
    rw [kp beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have yhalf : y.regs half = w / 2 := by
    rw [kp half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Cu, hCu⟩ : ∃ v, y.regs cur = v := ⟨_, rfl⟩
  have hst := hy.st
  rw [hF, hCu] at hst
  have hCuF := hst.1
  have hlo := hy.lo
  rw [hCu] at hlo
  have hhi := hy.hi
  rw [hF] at hhi
  have hPf := hP.1
  rw [List.length_map] at hPf
  have hPj : y.mem (P + j) = (βs[j] : ℕ) := by
    rw [hy.mem_lt _ (by omega), hP.2 j (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  -- sizes
  have hsN := RemRadF.length_perms_pstabChain_le O S (βs.take j)
  have hWb : (slpWords (pstabChain O S (βs.take j)).prog).length ≤
      wordBound N S.length βs.length := by
    have := RemRadF.words_pstabChain_le O S (βs.take j)
    unfold wordBound
    have h2 : (βs.take j).length * (N * (N * N) * (3 * (4 * N + 4))) ≤
        βs.length * (N * (N * N) * (3 * (4 * N + 4))) :=
      Nat.mul_le_mul_right _ (by simp)
    omega
  have hTm := PStabStepW.time_mono C N hsN hWb
  have hAm := PStabStepW.alloc_mono C N hsN hWb
  have hal : alloc C N S.length βs.length = PStabInitW.alloc C N S.length +
      βs.length * PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length) := rfl
  have hjA : (j + 1) * PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length) ≤
      βs.length * PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length) :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hjA
  have f₁ : Fits w (P + j) := hfit.of_le (by omega)
  have f₂ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold stepBody
  wram_exec [ypts, hjj, hPj, hCu, ynn, ybeta, yhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (16 + (110 + OrderW.bk C)), r.val < 16 → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ bPs := Fin.ne_of_val_ne (by show r.val ≠ 92; omega)
    have n₂ : r ≠ bNn := Fin.ne_of_val_ne (by show r.val ≠ 93; omega)
    have n₃ : r ≠ bBp := Fin.ne_of_val_ne (by show r.val ≠ 94; omega)
    have n₄ : r ≠ bBeta := Fin.ne_of_val_ne (by show r.val ≠ 95; omega)
    have n₅ : r ≠ bHalf := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₆ : r ≠ bFr := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    subst hy₁
    wram_simp
  wram_call (PStabStepW.exec C hw (y₁.comap (sbank C)) (N := N) (f := F) (P0 := Cu)
      (st := pstabChain O S (βs.take j)) (β := βs[j])
      (by show y₁.regs bFr = F; subst hy₁; wram_simp)
      (by show y₁.regs bNn = N; subst hy₁; wram_simp)
      (by show y₁.regs bBp = (βs[j] : ℕ); subst hy₁; wram_simp)
      (by show y₁.regs bBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs bHalf = w / 2; subst hy₁; wram_simp)
      (by show y₁.regs bPs = Cu; subst hy₁; wram_simp)
      (by show StabChainAt w y₁.mem Cu _ F; rw [em₁]; exact hst)
      (hfit.of_le (by omega)))
    renamed (sbank_injective C) with y₂ ⟨⟨hst₂, hlo₂, hfr₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs bRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs bFr = v := ⟨_, rfl⟩
  have hst₂' : StabChainAt w y₂.mem R (pstabStep O (pstabChain O S (βs.take j)) βs[j]) F₂ := by
    rw [← hR, ← hF₂]; exact hst₂
  have hlo₂' : F ≤ R := by rw [← hR]; exact hlo₂
  have hhi₂' : F₂ ≤ F + PStabStepW.alloc C N (pstabChain O S (βs.take j)).perms.length
      (slpWords (pstabChain O S (βs.take j)).prog).length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (16 + (110 + OrderW.bk C)), r.val < 16 → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r fun q => sbank_ne C q r hr
  have y₂ii : y₂.regs ii = j := by rw [k₂ ii (by simp), g₁ ii (by simp) (by simp), hjj]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), g₁ one (by simp) (by simp), hy.one_eq]
  have hchain : pstabStep O (pstabChain O S (βs.take j)) βs[j] = pstabChain O S (βs.take (j + 1)) := by
    rw [List.take_succ_eq_append_getElem hj, pstabChain_append_singleton]
  rw [hchain] at hst₂'
  have hexp : (j + 1) * PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length) =
      j * PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length) +
        PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length) := by ring
  wram_exec [hR, hF₂, y₂ii, y₂one]
  refine ⟨by unfold stepTime; omega, ⟨fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp [y₂one],
    by wram_simp, by omega, ?_, ?_, ?_, fun c hc => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₂ i hi, g₁ i hi h₁]
    exact kp i hi h₁ h₂ h₃ h₄ h₅
  · wram_simp
    exact hst₂'
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hmem₂ c (by omega), em₁]
    exact hy.mem_lt c hc

set_option maxHeartbeats 4000000 in
/-- **The stabilizer chain with programs** (refines `pstabChain` exactly, hence `pstab`: the
generators of `pstab O S βs` are those of the last state, each with the prefix of the shared program
up to its index). For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators `S` of degree `N` at
`pS` (`PermListAt`), the points `βs` at `pts` (a word array, `|βs|` in `np`), all below the frontier
`f`, `N` in `nn`, and `f + alloc C N |S| |βs|` fitting a word, the program computes the initial state
(`PStabInitW`) and one level per point (`PStabStepW`), and leaves the record of
`pstabChain O S βs` (`StabChainAt`) at the address in `res`, within `time C N |S| |βs|`
instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + (110 + OrderW.bk C)))
    {N f P : ℕ} {S : List (Equiv.Perm (Fin N))} {βs : List (Fin N)}
    (hf : x.regs frontier = f) (hnn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hpts : x.regs pts = P) (hnp : x.regs np = βs.length)
    (hP : WordsAt x.mem P (βs.map Fin.val) f)
    (hfit : Fits w (f + alloc C N S.length βs.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N S.length βs.length) ∧
      StabChainAt w y.mem (y.regs res) (pstabChain O S βs) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C N S.length βs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pS = x.regs pS ∧ y.regs nn = N ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pts = P ∧
      y.regs np = βs.length := by
  have hal : alloc C N S.length βs.length = PStabInitW.alloc C N S.length +
      βs.length * PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (16 + (110 + OrderW.bk C)), r.val < 16 → r ≠ one → x₁.regs r = x.regs r := by
    intro r hr h₁
    have n₁ : r ≠ bPs := Fin.ne_of_val_ne (by show r.val ≠ 92; omega)
    have n₄ : r ≠ bBeta := Fin.ne_of_val_ne (by show r.val ≠ 95; omega)
    have n₅ : r ≠ bHalf := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₆ : r ≠ bFr := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    subst hx₁
    wram_simp
  wram_call (PStabInitW.exec C hw (x₁.comap (sbank C)) (N := N) (f := f) (S := S)
      (by show x₁.regs bFr = f; subst hx₁; wram_simp)
      (by show x₁.regs bBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs bHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs bPs) S f; rw [em₁]; subst hx₁; wram_simp; exact hS)
      (hfit.of_le (by omega)))
    renamed (sbank_injective C) with y₁ ⟨⟨hst₁, hlo₁, hfr₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ v, y₁.regs bRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs bFr = v := ⟨_, rfl⟩
  have k₁ : ∀ r : Fin (16 + (110 + OrderW.bk C)), r.val < 16 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => sbank_ne C q r hr
  have hhi₁' : F₁ ≤ f + PStabInitW.alloc C N S.length := by rw [← hF₁]; exact hhi₁
  wram_exec [hR, hF₁]
  refine WP.name fun y₀ hy₀ => ?_
  have hii₀ : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have hI₀ : LoopInv C w x S βs f (PStabInitW.alloc C N S.length)
      (PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length)) P (y₀.regs ii) y₀ := by
    rw [hii₀]
    refine ⟨fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, ?_, hii₀, Nat.zero_le _, ?_, ?_, ?_, fun c hc => ?_⟩
    · subst hy₀
      wram_simp
      rw [k₁ i hi, g₁ i hi h₅]
    · subst hy₀; wram_simp; rw [k₁ one (by simp)]; subst hx₁; wram_simp
    · subst hy₀; wram_simp
      rw [List.take_zero, pstabChain, List.foldl_nil, ← hR, ← hF₁]
      exact hst₁
    · subst hy₀; wram_simp; rw [← hR]; exact hlo₁
    · subst hy₀; wram_simp; omega
    · subst hy₀; wram_simp; rw [hmem₁ c hc, em₁]
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := np)
    (body := stepBody C) (N := βs.length) (T := stepTime C N S.length βs.length)
    (LoopInv C w x S βs f (PStabInitW.alloc C N S.length)
      (PStabStepW.alloc C N (N * N) (wordBound N S.length βs.length)) P)
    (fun y hy => by
      rw [hy.keep np (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnp])
    (fun y hy hlt => stepBody_exec C hw hnn hbeta hhalf hpts hP hfit y hy hlt)
    (by rw [hii₀]; exact Nat.zero_le _) hI₀
  rw [hii₀, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have kp := hI₂.keep
  wram_exec
  refine ⟨by unfold time; omega, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    have h := hI₂.st
    rw [List.take_length] at h
    exact h
  · wram_simp; exact hI₂.lo
  · wram_simp; have := hI₂.hi; omega
  · wram_simp; exact hI₂.mem_lt c hc
  · wram_simp; rw [kp pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  · wram_simp; rw [kp nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnn]
  · wram_simp; rw [kp beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  · wram_simp; rw [kp half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  · wram_simp; rw [kp pts (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpts]
  · wram_simp; rw [kp np (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnp]

/-- **`pstab` from the output of `PStabW`**: the generators of the pointwise stabilizer with their
programs are read off the last state of the chain (each program is the prefix of the shared program
up to the recorded index). -/
theorem pstab_eq_state (O : MembershipOracle) {N : ℕ} (S : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) :
    pstab O S βs = (pstabChain O S βs).gens.map
      fun x => (x.1, (pstabChain O S βs).prog.take (x.2 + 1)) := rfl

end PStabW

/-! ### Reading values of the shared program, and rows of products -/

section KeepSent

open TupleTransporterW

variable {w : ℕ} {m m' : ℕ → ℕ} {p F f d : ℕ} {g : GL (Fin d) ℤ}

/-- **Footprint below a bound.** A record below `F ≤ f` (with `F` fitting a word) stays valid when
every cell below `f` that does not hold the sentinel `2^w - 1` is unchanged. -/
theorem GLPairAt.keep_sent (hw : 2 ≤ w) (hF : Fits w F) (h : GLPairAt w m p g F) (hFf : F ≤ f)
    (hm : ∀ c < f, m c < 2 ^ w - 1 → m' c = m c) : GLPairAt w m' p g F := by
  have h₁ : GLPairAt w (fun a => if a < f then m' a else m a) p g F :=
    GLPairAt.congr_sent hw hF h fun a ha => by
      by_cases hc : a < f
      · simp only [hc, ite_true]; exact hm a hc ha
      · simp only [hc, ite_false]
  exact h₁.mono_mem fun a ha => by simp only [show a < f by omega, ite_true]

end KeepSent

/-! #### `GatherW`: the values with given indices -/

namespace GatherW

open TupleTransporterW

/-- The values (`GLPairListAt`; preserved). -/
abbrev pv : Fin 16 := 0
/-- The indices (a word array; preserved). -/
abbrev pi : Fin 16 := 1
/-- The number of indices (preserved). -/
abbrev n : Fin 16 := 2
/-- The frontier. -/
abbrev frontier : Fin 16 := 3
/-- The result: the address of the list, the initial frontier. -/
abbrev res : Fin 16 := 4
/-- Loop index. -/
abbrev kk : Fin 16 := 5
/-- Scratch. -/
abbrev t : Fin 16 := 6
/-- Scratch. -/
abbrev a : Fin 16 := 7
/-- Constant one. -/
abbrev one : Fin 16 := 8
/-- The first pointer cell of the output. -/
abbrev res1 : Fin 16 := 9

/-- One index: the pointer to the value with that index. -/
def body : Code .standard 16 := ram[
  t ← pi + kk; t ← *t; a ← pv + one; a ← a + t; a ← *a; t ← res1 + kk; *t ← a; kk ← kk + one ]

/-- All indices. -/
def loop : Code .standard 16 := .loop (.lt kk n) body

/-- **The values with the given indices** (refines `l.map fun i => V.getD i 1`, sharing the
records). -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; *res ← n; res1 ← res + one; frontier ← res1 + n; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for `n` indices. -/
def time (n : ℕ) : ℕ := 10 * n + 10

/-- The invariant after `k` indices. -/
def Inv {d : ℕ} (_V : List (GL (Fin d) ℤ)) (l : List ℕ) (m₀ : ℕ → ℕ) (f PV PI : ℕ) (k : ℕ)
    (y : Data 16) : Prop :=
  y.regs pv = PV ∧ y.regs pi = PI ∧ y.regs n = l.length ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs res1 = f + 1 ∧ y.regs frontier = f + 1 + l.length ∧
    y.mem f = l.length ∧ (∀ c < f, y.mem c = m₀ c) ∧
    ∀ j < k, y.mem (f + 1 + j) = m₀ (PV + 1 + l.getD j 0)

/-- **The values with the given indices.** With values `V` at `pv` (`GLPairListAt`) and indices
`l` at `pi` (a word array, `|l|` in `n`), all below the frontier `f`, every index below `|V|`, and
`f + 1 + |l|` fitting a word, the program writes the list `l.map fun i => V.getD i 1` at `f`
(`GLPairListAt`, sharing the records of `V`), within `10 |l| + 10` instructions; the frontier ends
at `f + 1 + |l|`. Memory below `f` and the registers `pv`, `pi`, `n` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {d f : ℕ} {V : List (GL (Fin d) ℤ)} {l : List ℕ}
    (hf : x.regs frontier = f) (hV : GLPairListAt w x.mem (x.regs pv) V f)
    (hl : WordsAt x.mem (x.regs pi) l f) (hn : x.regs n = l.length)
    (hlt : ∀ i ∈ l, i < V.length) (hfit : Fits w (f + 1 + l.length)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧ y.regs res = f ∧
      GLPairListAt w y.mem f (l.map fun i => V.getD i 1) (y.regs frontier) ∧
      y.regs frontier = f + 1 + l.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pv = x.regs pv ∧ y.regs pi = x.regs pi ∧ y.regs n = l.length := by
  obtain ⟨PV, hPV⟩ : ∃ v, x.regs pv = v := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ v, x.regs pi = v := ⟨_, rfl⟩
  rw [hPV] at hV
  rw [hPI] at hl
  have hVf := hV.1
  have hlf := hl.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv V l x.mem f PV PI (y₁.regs kk) y₁ := by
    rw [hkk₁]
    subst hy₁
    refine ⟨by wram_simp [hPV], by wram_simp [hPI], by wram_simp [hn], by wram_simp [hf],
      by wram_simp, by wram_simp [hf], by wram_simp [hf], ?_, fun c hc => ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · simp only [Data.set_mem_apply, Data.write_mem_self]
    · simp only [Data.set_mem_apply, Data.write_mem_of_ne (show c ≠ f by omega)]
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, -, -, g₇, glen, gmem, gcell⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := kk) (limit := n) (body := body) (N := l.length)
      (T := 8) (Inv V l x.mem f PV PI)
      (fun y hy => hy.2.2.1)
      (fun y hy hlt' => by
        obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
        rw [hk] at hy hlt' ⊢
        obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := hy
        have hlk : l.getD k 0 < V.length := by
          rw [List.getD_eq_getElem _ _ hlt']; exact hlt _ (List.getElem_mem hlt')
        have hmI : y.mem (PI + k) = l.getD k 0 := by
          rw [e₉ _ (by omega), hl.2 k hlt']
        have hmV : y.mem (PV + 1 + l.getD k 0) = x.mem (PV + 1 + l.getD k 0) :=
          e₉ _ (by omega)
        have f₁ : Fits w (PI + k) := hfit.of_le (by omega)
        have f₂ : Fits w (PV + 1) := hfit.of_le (by omega)
        have f₃ : Fits w (PV + 1 + l.getD k 0) := hfit.of_le (by omega)
        have f₄ : Fits w (f + 1 + k) := hfit.of_le (by omega)
        have f₅ : Fits w (k + 1) := hfit.of_le (by omega)
        unfold body
        wram_exec [e₁, e₂, e₅, e₆, hk, hmI, hmV]
        refine ⟨⟨by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃], by wram_simp [e₄],
          by wram_simp [e₅], by wram_simp [e₆], by wram_simp [e₇], ?_, fun c hc => ?_,
          fun j hj => ?_⟩, by wram_simp⟩
        · simp only [Data.set_mem_apply, Data.write_mem_of_ne (show f ≠ f + 1 + k by omega)]
          exact e₈
        · simp only [Data.set_mem_apply, Data.write_mem_of_ne (show c ≠ f + 1 + k by omega)]
          exact e₉ c hc
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
          · simp only [Data.set_mem_apply,
              Data.write_mem_of_ne (show f + 1 + j ≠ f + 1 + k by omega)]
            exact e₁₀ j hj'
          · simp only [Data.set_mem_apply, Data.write_mem_self])
      (by rw [hkk₁]; exact Nat.zero_le _) hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, g₄, ⟨?_, ?_, fun k hk => ?_⟩, g₇,
    gmem, by rw [g₁, hPV], by rw [g₂, hPI], g₃⟩
  · rw [g₇, List.length_map]
  · rw [glen, List.length_map]
  · rw [List.length_map] at hk
    have hlk : l[k] < V.length := hlt _ (List.getElem_mem hk)
    rw [gcell k hk, List.getElem_map, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hlk,
      g₇]
    exact ((hV.2.2 _ hlk).mono_mem gmem).mono (by omega)

/-- **The values with the given indices on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 16 → Fin r) (hgr : gr.Injective) (x : Data r)
    {d f : ℕ} {V : List (GL (Fin d) ℤ)} {l : List ℕ}
    (hf : x.regs (gr frontier) = f) (hV : GLPairListAt w x.mem (x.regs (gr pv)) V f)
    (hl : WordsAt x.mem (x.regs (gr pi)) l f) (hn : x.regs (gr n) = l.length)
    (hlt : ∀ i ∈ l, i < V.length) (hfit : Fits w (f + 1 + l.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time l.length) ∧ y.regs (gr res) = f ∧
      GLPairListAt w y.mem f (l.map fun i => V.getD i 1) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + 1 + l.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pv) = x.regs (gr pv) ∧ y.regs (gr pi) = x.regs (gr pi) ∧
      y.regs (gr n) = l.length ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hV hl hn hlt hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end GatherW

/-! #### `MulRowW`: a row of products -/

namespace MulRowW

open TupleTransporterW

/-- Bank register `GLMulW.pa`. -/
abbrev gPa : Fin 84 := 65
/-- Bank register `GLMulW.pb`. -/
abbrev gPb : Fin 84 := 66
/-- Bank register `GLMulW.beta`. -/
abbrev gBeta : Fin 84 := 67
/-- Bank register `GLMulW.frontier`. -/
abbrev gFr : Fin 84 := 68
/-- Bank register `GLMulW.res`. -/
abbrev gRes : Fin 84 := 69
/-- The record of `v` (`GLPairAt`; preserved). -/
abbrev pv : Fin 84 := 74
/-- The list `L'` (`GLPairListAt`; preserved). -/
abbrev pl : Fin 84 := 75
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 84 := 76
/-- The frontier. -/
abbrev frontier : Fin 84 := 77
/-- The first cell of the row (preserved). -/
abbrev base : Fin 84 := 78
/-- The length of `L'` (preserved). -/
abbrev n2 : Fin 84 := 79
/-- Loop index. -/
abbrev jj : Fin 84 := 80
/-- Scratch. -/
abbrev a : Fin 84 := 81
/-- Constant one. -/
abbrev one : Fin 84 := 82
/-- The first pointer cell of `L'`. -/
abbrev pl1 : Fin 84 := 83

/-- One product `v · L'[jj]` (`GLMulW`), its record stored at `base + jj`. -/
def body : Code .standard 84 := ram[
  a ← pl1 + jj; a ← *a; gPa ← pv; gPb ← a; gBeta ← beta; gFr ← frontier;
  ⟪GLMulW.program.rename (natBank (by norm_num))⟫; frontier ← gFr; a ← base + jj; *a ← gRes;
  jj ← jj + one ]

/-- All products. -/
def loop : Code .standard 84 := .loop (.lt jj n2) body

/-- **A row of products** `v · L'[j]`, stored at `base + j`. -/
def program : Code .standard 84 := ram[ one ← #1; pl1 ← pl + one; jj ← #0; ⟪loop⟫ ]

/-- The instruction bound of one product. -/
def bodyTime (d L : ℕ) : ℕ := GLMulW.time d L + 12

/-- The instruction bound for `n` products. -/
def time (n d L : ℕ) : ℕ := n * (bodyTime d L + 2) + 6

/-- The cells allocated for `n` products. -/
def alloc (n d L : ℕ) : ℕ := n * GLMulW.alloc d L

/-- The invariant after `k` products. -/
def Inv (w : ℕ) (x : Data 84) {d : ℕ} (v : GL (Fin d) ℤ) (Lp : List (GL (Fin d) ℤ))
    (f B L : ℕ) (k : ℕ) (y : Data 84) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧ y.regs base = B ∧
    y.regs n2 = Lp.length ∧ y.regs one = 1 ∧ y.regs pl1 = x.regs pl + 1 ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + k * GLMulW.alloc d L ∧
    (∀ j (hj : j < Lp.length), j < k →
      GLPairAt w y.mem (y.mem (B + j)) (v * Lp[j]) (y.regs frontier)) ∧
    (∀ j, k ≤ j → j < Lp.length → y.mem (B + j) = 2 ^ w - 1) ∧
    (∀ c < f, x.mem c < 2 ^ w - 1 → y.mem c = x.mem c) ∧
    ∀ c < f, (c < B ∨ B + Lp.length ≤ c) → y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **One product.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 84} {d L f B : ℕ} {v : GL (Fin d) ℤ}
    {Lp : List (GL (Fin d) ℤ)} (hv : GLPairAt w x.mem (x.regs pv) v f)
    (hLp : GLPairListAt w x.mem (x.regs pl) Lp f) (hB : B + Lp.length ≤ f)
    (hLv : ∀ r c, digitLen w (v.1 r c).natAbs ≤ L ∧ digitLen w (v⁻¹.1 r c).natAbs ≤ L)
    (hLL : ∀ t ∈ Lp, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc Lp.length d L)) (y : Data 84)
    (hy : Inv w x v Lp f B L (y.regs jj) y) (hlt : y.regs jj < Lp.length) :
    ∃ z, ExecWithin w body y z (bodyTime d L) ∧ Inv w x v Lp f B L (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs jj = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpv, hpl, hbeta, hbase, hn2, hone, hpl1, hlo, hhi, hrec, hsent, hns, hout⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hrec
  have hal : alloc Lp.length d L = Lp.length * GLMulW.alloc d L := rfl
  have hkA : (k + 1) * GLMulW.alloc d L ≤ Lp.length * GLMulW.alloc d L :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hkA
  have hFfit : Fits w F := hfit.of_le (by omega)
  have hfit₂ : Fits w (F + GLMulW.alloc d L) := hfit.of_le (by omega)
  have hLpf := hLp.1
  have hvf := hv.1
  have hFw : F < 2 ^ w := hFfit
  -- the record of `L'[k]` and of `v`, unchanged since the cells below `f` that do not hold the
  -- sentinel are unchanged
  have hcell : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := by
    have hP := hLp.2.2 k hlt
    exact hns _ (by omega) (by have := hP.1; omega)
  have hLk : GLPairAt w y.mem (x.mem (x.regs pl + 1 + k)) Lp[k] F :=
    ((GLPairAt.keep_sent hw (hfit.of_le (by omega)) (hLp.2.2 k hlt) le_rfl hns).mono
      (by omega))
  have hv' : GLPairAt w y.mem (x.regs pv) v F :=
    ((GLPairAt.keep_sent hw (hfit.of_le (by omega)) hv le_rfl hns).mono (by omega))
  have hfk : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
  have hfB : Fits w (B + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hsk : y.mem (B + k) = 2 ^ w - 1 := hsent k le_rfl hlt
  unfold body
  wram_exec [hpl1, hk, hcell, hpv, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 84, 74 ≤ r.val → r ≠ a → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ gPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ gPb := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ gBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ gFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  wram_call (GLMulW.exec hw (y₁.comap (natBank (k := 74) (n := 84) (by norm_num)))
      (dim := d) (L := L) (f := F) (g := v) (h := Lp[k])
      (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs gFr = F; subst hy₁; wram_simp)
      (by show GLPairAt w y₁.mem (y₁.regs gPa) v F
          rw [em₁, show y₁.regs gPa = x.regs pv by subst hy₁; wram_simp]; exact hv')
      (by show GLPairAt w y₁.mem (y₁.regs gPb) Lp[k] F
          rw [em₁, show y₁.regs gPb = x.mem (x.regs pl + 1 + k) by subst hy₁; wram_simp]
          exact hLk)
      (fun r c => (hLv r c).1) (fun r c => (hLv r c).2)
      (fun r c => (hLL _ (List.getElem_mem hlt) r c).1)
      (fun r c => (hLL _ (List.getElem_mem hlt) r c).2) hfit₂)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs gRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs gFr = v := ⟨_, rfl⟩
  have hR₂' : ∀ m' : ℕ → ℕ, (∀ c, F ≤ c → c < F₂ → m' c = y₂.mem c) →
      GLPairAt w m' F (v * Lp[k]) F₂ := by rw [← hF₂]; exact hR₂
  have hlo₂' : F + 2 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + GLMulW.alloc d L := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin 84, 74 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂base : y₂.regs base = B := by rw [k₂ base (by decide), g₁ base (by decide) (by decide), hbase]
  have y₂jj : y₂.regs jj = k := by rw [k₂ jj (by decide), g₁ jj (by decide) (by decide), hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), g₁ one (by decide) (by decide), hone]
  have hsk₂ : y₂.mem (B + k) = 2 ^ w - 1 := by rw [m₂ _ (by omega), hsk]
  have fF₂ : Fits w F₂ := hfit.of_le (by omega)
  have keep : ∀ {p : ℕ} {g : GL (Fin d) ℤ}, GLPairAt w y₂.mem p g F₂ →
      GLPairAt w (Function.update y₂.mem (B + k) F) p g F₂ := fun h =>
    GLPairAt.congr_sent hw fF₂ h fun a ha => by
      rw [Function.update_of_ne (fun e => by subst e; omega)]
  have hexp : (k + 1) * GLMulW.alloc d L = k * GLMulW.alloc d L + GLMulW.alloc d L := by ring
  wram_exec [hres₂', hF₂, y₂base, y₂jj, y₂one]
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun j hj hjk => ?_, fun j hj₁ hj₂ => ?_, fun c hc hcs => ?_,
    fun c hc hcB => ?_⟩, by wram_simp [y₂jj]⟩
  · wram_simp; rw [k₂ pv (by decide), g₁ pv (by decide) (by decide), hpv]
  · wram_simp; rw [k₂ pl (by decide), g₁ pl (by decide) (by decide), hpl]
  · wram_simp; rw [k₂ beta (by decide), g₁ beta (by decide) (by decide), hbeta]
  · wram_simp [y₂base]
  · wram_simp; rw [k₂ n2 (by decide), g₁ n2 (by decide) (by decide), hn2]
  · wram_simp [y₂one]
  · wram_simp; rw [k₂ pl1 (by decide), g₁ pl1 (by decide) (by decide), hpl1]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | rfl
    · have hne : B + j ≠ B + k := by omega
      simp only [Data.write_mem, Data.set_mem, Data.set_regs, Function.update_of_ne hne]
      rw [m₂ _ (by omega)]
      refine keep ?_
      exact ((hrec j hj hjk').mono_mem m₂).mono (by omega)
    · simp only [Data.write_mem, Data.set_mem, Function.update_self]
      wram_simp
      exact hR₂' _ fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _
  · have hne : B + j ≠ B + k := by omega
    simp only [Data.write_mem, Data.set_mem, Function.update_of_ne hne]
    rw [m₂ _ (by omega)]
    exact hsent j (by omega) hj₂
  · have hne : c ≠ B + k := by
      rintro rfl
      have := hns _ hc hcs
      omega
    simp only [Data.write_mem, Data.set_mem, Function.update_of_ne hne]
    rw [m₂ _ (by omega)]
    exact hns c hc hcs
  · have hne : c ≠ B + k := by omega
    simp only [Data.write_mem, Data.set_mem, Function.update_of_ne hne]
    rw [m₂ _ (by omega)]
    exact hout c hc hcB

set_option maxHeartbeats 2000000 in
/-- **A row of products.** For `w ≥ 2`, the radix in `beta`, `v` at `pv` (`GLPairAt`) and a list
`L'` at `pl` (`GLPairListAt`), both below the frontier `f`, a row of `|L'|` cells at `base`
(below `f`) holding the sentinel `2^w - 1`, digit bounds `L` for the entries of `v`, `v⁻¹` and of
the elements of `L'` and their inverses, and `f + alloc |L'| d L` fitting a word, the program
computes the products `v · L'[j]` (`GLMulW`) and stores the address of the record of each at
`base + j`, within `time |L'| d L` instructions. Below `f`, only the row changes, and only cells
holding the sentinel change (so every representation valid below `f` stays valid,
`GLPairAt.keep_sent`). The input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 84) {d L f B : ℕ} {v : GL (Fin d) ℤ}
    {Lp : List (GL (Fin d) ℤ)} (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hbase : x.regs base = B) (hn2 : x.regs n2 = Lp.length)
    (hv : GLPairAt w x.mem (x.regs pv) v f) (hLp : GLPairListAt w x.mem (x.regs pl) Lp f)
    (hB : B + Lp.length ≤ f) (hsent : ∀ j < Lp.length, x.mem (B + j) = 2 ^ w - 1)
    (hLv : ∀ r c, digitLen w (v.1 r c).natAbs ≤ L ∧ digitLen w (v⁻¹.1 r c).natAbs ≤ L)
    (hLL : ∀ t ∈ Lp, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc Lp.length d L)) :
    ∃ y, ExecWithin w program x y (time Lp.length d L) ∧
      (∀ j (hj : j < Lp.length), GLPairAt w y.mem (y.mem (B + j)) (v * Lp[j]) (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Lp.length d L ∧
      (∀ c < f, x.mem c < 2 ^ w - 1 → y.mem c = x.mem c) ∧
      (∀ c < f, (c < B ∨ B + Lp.length ≤ c) → y.mem c = x.mem c) ∧
      y.regs pv = x.regs pv ∧ y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧
      y.regs base = B ∧ y.regs n2 = Lp.length := by
  have hal : alloc Lp.length d L = Lp.length * GLMulW.alloc d L := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hLpf := hLp.1
  have hfpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hjj₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x v Lp f B L (y₁.regs jj) y₁ := by
    rw [hjj₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hbase],
      by wram_simp [hn2], by wram_simp, by wram_simp, by wram_simp [hf]; omega,
      by wram_simp [hf]; omega, fun j _ hj => absurd hj (Nat.not_lt_zero _),
      fun j _ hj => by wram_simp; exact hsent j hj, fun c _ _ => by wram_simp,
      fun c _ _ => by wram_simp⟩
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, g₅, -, -, glo, ghi, grec, -, gns, gout⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := jj) (limit := n2) (body := body) (N := Lp.length)
      (T := bodyTime d L) (Inv w x v Lp f B L) (fun y hy => hy.2.2.2.2.1)
      (body_step hw hv hLp hB hLv hLL hfit) (by rw [hjj₁]; exact Nat.zero_le _) hI₁
  rw [hjj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, fun j hj => grec j hj hj, glo,
    by rw [hal]; omega, gns, gout, g₁, g₂, g₃, g₄, g₅⟩

/-- **A row of products on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 84 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {d L f B : ℕ} {v : GL (Fin d) ℤ} {Lp : List (GL (Fin d) ℤ)}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hbase : x.regs (gr base) = B) (hn2 : x.regs (gr n2) = Lp.length)
    (hv : GLPairAt w x.mem (x.regs (gr pv)) v f)
    (hLp : GLPairListAt w x.mem (x.regs (gr pl)) Lp f)
    (hB : B + Lp.length ≤ f) (hsent : ∀ j < Lp.length, x.mem (B + j) = 2 ^ w - 1)
    (hLv : ∀ r c, digitLen w (v.1 r c).natAbs ≤ L ∧ digitLen w (v⁻¹.1 r c).natAbs ≤ L)
    (hLL : ∀ t ∈ Lp, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc Lp.length d L)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time Lp.length d L) ∧
      (∀ j (hj : j < Lp.length), GLPairAt w y.mem (y.mem (B + j)) (v * Lp[j])
        (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc Lp.length d L ∧
      (∀ c < f, x.mem c < 2 ^ w - 1 → y.mem c = x.mem c) ∧
      (∀ c < f, (c < B ∨ B + Lp.length ≤ c) → y.mem c = x.mem c) ∧
      y.regs (gr pv) = x.regs (gr pv) ∧ y.regs (gr pl) = x.regs (gr pl) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr base) = B ∧ y.regs (gr n2) = Lp.length ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hbeta hbase hn2 hv hLp hB hsent hLv hLL
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end MulRowW

/-! #### `TransLevelW`: one level of the transversal -/

namespace TransLevelW

open Algorithm Algorithm.PermGroup TupleTransporterW

/-- Bank register `OrbitTransversalW.pg`. -/
abbrev oPg : Fin 120 := 20
/-- Bank register `OrbitTransversalW.nn`. -/
abbrev oNn : Fin 120 := 21
/-- Bank register `OrbitTransversalW.bp`. -/
abbrev oBp : Fin 120 := 22
/-- Bank register `OrbitTransversalW.frontier`. -/
abbrev oFr : Fin 120 := 23
/-- Bank register `OrbitTransversalW.res`. -/
abbrev oRes : Fin 120 := 24
/-- Bank register `SLPEvalGLW.pg`. -/
abbrev ePg : Fin 120 := 74
/-- Bank register `SLPEvalGLW.pp`. -/
abbrev ePp : Fin 120 := 75
/-- Bank register `SLPEvalGLW.dd`. -/
abbrev eDd : Fin 120 := 76
/-- Bank register `SLPEvalGLW.beta`. -/
abbrev eBeta : Fin 120 := 77
/-- Bank register `SLPEvalGLW.frontier`. -/
abbrev eFr : Fin 120 := 78
/-- Bank register `SLPEvalGLW.res`. -/
abbrev eRes : Fin 120 := 79
/-- Bank register `MulRowW.pv`. -/
abbrev mPv : Fin 120 := 74
/-- Bank register `MulRowW.pl`. -/
abbrev mPl : Fin 120 := 75
/-- Bank register `MulRowW.beta`. -/
abbrev mBeta : Fin 120 := 76
/-- Bank register `MulRowW.frontier`. -/
abbrev mFr : Fin 120 := 77
/-- Bank register `MulRowW.base`. -/
abbrev mBase : Fin 120 := 78
/-- Bank register `MulRowW.n2`. -/
abbrev mN2 : Fin 120 := 79
/-- The permutations of the generators of the stabilizer (`PermListAt`; preserved). -/
abbrev pp : Fin 120 := 98
/-- The degree `N` (preserved). -/
abbrev nn : Fin 120 := 99
/-- The point (preserved). -/
abbrev bp : Fin 120 := 100
/-- The generators of the stabilizer with inverses (`GLPairListAt`; preserved). -/
abbrev pg : Fin 120 := 101
/-- The dimension (preserved). -/
abbrev dd : Fin 120 := 102
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 120 := 103
/-- The representatives of the next level (`GLPairListAt`; preserved). -/
abbrev pl : Fin 120 := 104
/-- The frontier. -/
abbrev frontier : Fin 120 := 105
/-- The result: the address of the list of representatives. -/
abbrev res : Fin 120 := 106
/-- The orbit list. -/
abbrev orb : Fin 120 := 107
/-- The length of the orbit. -/
abbrev n1 : Fin 120 := 108
/-- The number of representatives of the next level. -/
abbrev n2 : Fin 120 := 109
/-- The first pointer cell of the result. -/
abbrev out1 : Fin 120 := 110
/-- Loop index over the orbit. -/
abbrev ee : Fin 120 := 111
/-- The value of the current orbit program. -/
abbrev v : Fin 120 := 112
/-- Scratch. -/
abbrev t : Fin 120 := 113
/-- Scratch. -/
abbrev a : Fin 120 := 114
/-- Constant one. -/
abbrev one : Fin 120 := 115
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 120 := 116
/-- The cell being filled with the sentinel. -/
abbrev fl : Fin 120 := 117
/-- The end of the reserved cells. -/
abbrev lim : Fin 120 := 118
/-- The first cell of the current row. -/
abbrev base : Fin 120 := 119

/-- Fill the cell `fl` with the sentinel. -/
def fillBody : Code .standard 120 := ram[ *fl ← vv; fl ← fl + one ]

/-- Fill `[fl, lim)` with the sentinel. -/
def fillLoop : Code .standard 120 := .loop (.lt fl lim) fillBody

/-- The sentinel, the orbit (`OrbitTransversalW`), and the output list (its length, and its
pointer cells filled with the sentinel). -/
def setup : Code .standard 120 := ram[
  one ← #1; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one;
  oPg ← pp; oNn ← nn; oBp ← bp; oFr ← frontier;
  ⟪OrbitTransversalW.program.rename (natBank (by norm_num))⟫; orb ← oRes; frontier ← oFr;
  n1 ← *orb; n2 ← *pl; t ← n1 * n2; res ← frontier; *res ← t; out1 ← res + one;
  lim ← out1 + t; frontier ← lim; fl ← out1; ⟪fillLoop⟫; ee ← #0 ]

/-- One orbit entry: the value of its program on the generators of the stabilizer
(`SLPEvalGLW`), then the row of its products with the representatives of the next level
(`MulRowW`). -/
def entry : Code .standard 120 := ram[
  a ← ee + ee; a ← a + ee; a ← orb + a; a ← a + one; a ← a + one; t ← *a;
  ePg ← pg; ePp ← t; eDd ← dd; eBeta ← beta; eFr ← frontier;
  ⟪SLPEvalGLW.program.rename (natBank (by norm_num))⟫; v ← eRes; frontier ← eFr;
  base ← ee * n2; base ← out1 + base;
  mPv ← v; mPl ← pl; mBeta ← beta; mFr ← frontier; mBase ← base; mN2 ← n2;
  ⟪MulRowW.program.rename (natBank (by norm_num))⟫; frontier ← mFr; ee ← ee + one ]

/-- All orbit entries. -/
def loop : Code .standard 120 := .loop (.lt ee n1) entry

/-- **One level of the transversal** (refines one level of `RemRadF.repsFrom`): the list
`orbitTransversal ps β` flat-mapped to the products `SLP.eval H x.2 * t` with the representatives
`t` of the next level. -/
def program : Code .standard 120 := ram[ ⟪setup⟫; ⟪loop⟫ ]

/-- The instruction bound of one orbit entry, for degree `N`, dimension `d`, digit bound `L` and
`n` representatives of the next level (orbit programs have at most `2N` instructions). -/
def entryTime (N d L n : ℕ) : ℕ := SLPEvalGLW.time d L (2 * N) + MulRowW.time n d L + 30

/-- The cells allocated by one orbit entry. -/
def entryAlloc (N d L n : ℕ) : ℕ := SLPEvalGLW.alloc d L (2 * N) + MulRowW.alloc n d L

/-- **The instruction bound** for degree `N`, `s` generators, dimension `d`, digit bound `L` and
`n` representatives of the next level. -/
def time (N s d L n : ℕ) : ℕ :=
  OrbitTransversalW.time N s + 4 * (N * n) + N * (entryTime N d L n + 2) + 50

/-- **The cells allocated.** -/
def alloc (N d L n : ℕ) : ℕ := OrbitTransversalW.alloc N + 1 + N * n + N * entryAlloc N d L n

/-- The result of one level: the products `SLP.eval H x.2 * t`. -/
def levelOf {N d : ℕ} (H : List (GL (Fin d) ℤ)) (O : List (Fin N × SLP))
    (Lp : List (GL (Fin d) ℤ)) : List (GL (Fin d) ℤ) :=
  O.flatMap fun x => Lp.map fun t => SLP.eval H x.2 * t

/-- The entries of a level. -/
theorem getElem_levelOf {N d : ℕ} (H : List (GL (Fin d) ℤ)) (O : List (Fin N × SLP))
    (Lp : List (GL (Fin d) ℤ)) {e j : ℕ} (he : e < O.length) (hj : j < Lp.length) :
    ∃ h, (levelOf H O Lp)[e * Lp.length + j]'h = SLP.eval H O[e].2 * Lp[j] := by
  have hl : ∀ x ∈ O, ((fun x : Fin N × SLP => Lp.map fun t => SLP.eval H x.2 * t) x).length =
      Lp.length := fun x _ => List.length_map _
  have hlen : (levelOf H O Lp).length = O.length * Lp.length :=
    RadicalRemoval.length_flatMap_const hl
  have hi : e * Lp.length + j < (levelOf H O Lp).length := by
    rw [hlen]
    have : (e + 1) * Lp.length ≤ O.length * Lp.length := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨h₁, h₂, e₁⟩ := RadicalF.getElem_flatMap_const O hl _ hi
  have hd : (e * Lp.length + j) / Lp.length = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (e * Lp.length + j) % Lp.length = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  refine ⟨hi, ?_⟩
  unfold levelOf
  rw [e₁]
  simp only [hd, hm, List.getElem_map]

/-- The length of a level. -/
theorem length_levelOf {N d : ℕ} (H : List (GL (Fin d) ℤ)) (O : List (Fin N × SLP))
    (Lp : List (GL (Fin d) ℤ)) : (levelOf H O Lp).length = O.length * Lp.length :=
  RadicalRemoval.length_flatMap_const fun _ _ => List.length_map _

/-- **The state after the setup** from `x`. -/
structure SetupPost (w : ℕ) (x : Data 120) {N d : ℕ} (ps : List (Equiv.Perm (Fin N))) (β : Fin N)
    (Lp : List (GL (Fin d) ℤ)) (f RES : ℕ) (y : Data 120) : Prop where
  keep : ∀ i : Fin 120, 98 ≤ i.val → i.val ≤ 104 → y.regs i = x.regs i
  orb_eq : y.regs orb = f
  res_eq : y.regs res = RES
  n1_eq : y.regs n1 = (orbitTransversal ps β).length
  n2_eq : y.regs n2 = Lp.length
  out1_eq : y.regs out1 = RES + 1
  fr_eq : y.regs frontier = RES + 1 + (orbitTransversal ps β).length * Lp.length
  one_eq : y.regs one = 1
  ee_eq : y.regs ee = 0
  orbit : OrbitListAt w y.mem f ps (orbitTransversal ps β) RES
  len : y.mem RES = (orbitTransversal ps β).length * Lp.length
  sent : ∀ j < (orbitTransversal ps β).length * Lp.length, y.mem (RES + 1 + j) = 2 ^ w - 1
  mem_lt : ∀ c < f, y.mem c = x.mem c
  lo : f + 1 + 4 * N ≤ RES
  hi : RES ≤ f + OrbitTransversalW.alloc N

set_option maxHeartbeats 4000000 in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {N d f : ℕ}
    {ps : List (Equiv.Perm (Fin N))} {β : Fin N} {Lp : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hb : x.regs bp = (β : ℕ))
    (hps : PermListAt w x.mem (x.regs pp) ps f) (hLp : GLPairListAt w x.mem (x.regs pl) Lp f)
    (hfit : Fits w (f + OrbitTransversalW.alloc N + 1 + N * Lp.length)) :
    ∃ y, ExecWithin w setup x y
        (OrbitTransversalW.time N ps.length + 4 * (N * Lp.length) + 40) ∧
      ∃ RES, SetupPost w x ps β Lp f RES y := by
  have hOl := length_orbitTransversal_le ps β
  have hn1n2 : (orbitTransversal ps β).length * Lp.length ≤ N * Lp.length :=
    Nat.mul_le_mul_right _ hOl
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + OrbitTransversalW.alloc N + 1 + N * Lp.length < 2 ^ w := hfit
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold setup
  wram_exec [hsh, hV2, hn, hb, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (OrbitTransversalW.exec (x₁.comap (natBank (k := 47) (n := 120) (by norm_num)))
      (N := N) (S := ps) (β := β) (f := f)
      (by show x₁.regs oFr = f; subst hx₁; wram_simp)
      (by show x₁.regs oNn = N; subst hx₁; wram_simp)
      (by show x₁.regs oBp = (β : ℕ); subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs oPg) ps f; rw [em₁]; subst hx₁; wram_simp; exact hps)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hO₁, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs oRes = f := hres₁
  obtain ⟨RES, hRES⟩ : ∃ v, y₁.regs oFr = v := ⟨_, rfl⟩
  have hO₁' : OrbitListAt w y₁.mem f ps (orbitTransversal ps β) RES := by
    rw [← hRES]; exact hO₁
  have hlo₁' : f + 1 + 4 * N ≤ RES := by rw [← hRES]; exact hlo₁
  have hhi₁' : RES ≤ f + OrbitTransversalW.alloc N := by rw [← hRES]; exact hhi₁
  have k₁ : ∀ i : Fin 120, 47 ≤ i.val → y₁.regs i = x₁.regs i :=
    fun i hi => hout₁ i (natBank_ne _ hi)
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hplv : y₁.regs pl = x.regs pl := by rw [k₁ pl (by decide)]; subst hx₁; wram_simp
  have hn1 : y₁.mem f = (orbitTransversal ps β).length := hO₁'.2.1
  have hLf := hLp.1
  have hn2 : y₁.mem (x.regs pl) = Lp.length := by rw [m₁ _ (by omega), hLp.2.1]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp
  have y₁vv : y₁.regs vv = 2 ^ w - 1 := by rw [k₁ vv (by decide)]; subst hx₁; wram_simp
  set T := (orbitTransversal ps β).length * Lp.length with hT
  have fR : Fits w (RES + 1 + T) := hfit.of_le (by omega)
  have fR1 : Fits w (RES + 1) := hfit.of_le (by omega)
  have fT : Fits w T := hfit.of_le (by omega)
  wram_exec [hres₁', hRES, hn1, hplv, hn2, y₁one]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = Function.update y₁.mem RES T := by subst hy₂; rfl
  have hy₂fl : y₂.regs fl = RES + 1 := by subst hy₂; wram_simp
  obtain ⟨y₃, hy₃, ⟨-, g₁, g₂, g₃, gsent, gmem, gregs⟩, -⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := fillBody) (N := RES + 1 + T) (T := 2)
    (fun c y => RES + 1 ≤ c ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs lim = RES + 1 + T ∧
      y.regs one = 1 ∧ (∀ e, RES + 1 ≤ e → e < c → y.mem e = 2 ^ w - 1) ∧
      (∀ e, (e < RES + 1 ∨ c ≤ e) → y.mem e = y₂.mem e) ∧ ∀ r, r ≠ fl → y.regs r = y₂.regs r)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs fl = c := ⟨_, rfl⟩
      rw [hc] at e₀ e₄ e₅ hlt ⊢
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold fillBody
      wram_exec [hc, e₁, e₃]
      refine ⟨⟨by omega, by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃],
        fun e he₁ he₂ => ?_, fun e he => ?_, fun r hr => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he₂ with he₂ | rfl
        · have : e ≠ c := by omega
          wram_simp
          exact e₄ e he₁ he₂
        · wram_simp
      · have : e ≠ c := by omega
        wram_simp
        exact e₅ e (by omega)
      · rw [Data.set_regs_of_ne hr, Data.write_regs]
        exact e₆ r hr)
    (by rw [hy₂fl]; omega)
    (by
      rw [hy₂fl]
      refine ⟨le_rfl, by subst hy₂; wram_simp [y₁vv], by subst hy₂; wram_simp [hT],
        by subst hy₂; wram_simp [y₁one], fun e he₁ he₂ => absurd he₂ (by omega),
        fun e _ => rfl, fun r _ => rfl⟩)
  rw [hy₂fl] at hy₃
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  have r₃ : ∀ q : Fin 120, q ≠ fl → q ≠ ee → y₃.regs q = y₂.regs q := fun q h₁ _ => gregs q h₁
  refine ⟨RES, ⟨fun i hi₁ hi₂ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, ?_, ?_,
    fun j hj => ?_, fun c hc => ?_, hlo₁', hhi₁'⟩⟩
  · have n₁ : i ≠ fl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ ee := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [r₃ i n₁ n₂]
    subst hy₂
    have n₃ : i ≠ orb := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : i ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : i ≠ n1 := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : i ≠ n2 := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : i ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : i ≠ res := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : i ≠ out1 := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : i ≠ lim := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [k₁ i (by omega)]
    subst hx₁
    have n₁₁ : i ≠ oPg := Fin.ne_of_val_ne (by simp; omega)
    have n₁₂ : i ≠ oNn := Fin.ne_of_val_ne (by simp; omega)
    have n₁₃ : i ≠ oBp := Fin.ne_of_val_ne (by simp; omega)
    have n₁₄ : i ≠ oFr := Fin.ne_of_val_ne (by simp; omega)
    have n₁₅ : i ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₁₆ : i ≠ vv := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  · wram_simp; rw [r₃ orb (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ res (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ n1 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ n2 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ out1 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ frontier (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp [g₃]
  · wram_simp
    refine hO₁'.mono_mem fun c hc => ?_
    rw [gmem c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega)]
  · wram_simp
    rw [gmem RES (Or.inl (by omega)), em₂, Function.update_self]
  · wram_simp
    exact gsent _ (by omega) (by omega)
  · wram_simp
    rw [gmem c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega), m₁ c hc]

/-- **The invariant of the orbit loop** after `e` orbit entries, from the state `y₀` after the
setup (memory `m₀` below `RES + 1`, the output list at `RES`, its end `LIM`). -/
structure EntInv (w : ℕ) {N d : ℕ} (H : List (GL (Fin d) ℤ)) (O : List (Fin N × SLP))
    (Lp : List (GL (Fin d) ℤ)) (m₀ : ℕ → ℕ) (RES LIM A : ℕ) (y₀ : Data 120) (e : ℕ)
    (y : Data 120) : Prop where
  keep : ∀ i : Fin 120, 98 ≤ i.val → i ≠ t → i ≠ a → i ≠ v → i ≠ base → i ≠ frontier →
    i ≠ ee → y.regs i = y₀.regs i
  ee_eq : y.regs ee = e
  e_le : e ≤ O.length
  lo : LIM ≤ y.regs frontier
  hi : y.regs frontier ≤ LIM + e * A
  mem_lo : ∀ c < RES + 1, y.mem c = m₀ c
  recs : ∀ j (hj : j < (levelOf H O Lp).length), j < e * Lp.length →
    GLPairAt w y.mem (y.mem (RES + 1 + j)) (levelOf H O Lp)[j] (y.regs frontier)
  sent : ∀ j, e * Lp.length ≤ j → j < O.length * Lp.length → y.mem (RES + 1 + j) = 2 ^ w - 1

set_option maxHeartbeats 8000000 in
/-- **One orbit entry.** -/
theorem entry_step {w : ℕ} (hw : 2 ≤ w) {N d L f RES PG PL : ℕ}
    {ps : List (Equiv.Perm (Fin N))} {β : Fin N} {H Lp : List (GL (Fin d) ℤ)}
    {m₀ : ℕ → ℕ} {y₀ : Data 120}
    (hpg : y₀.regs pg = PG) (hdd : y₀.regs dd = d) (hbeta : y₀.regs beta = radix w)
    (hpl : y₀.regs pl = PL) (horb : y₀.regs orb = f) (hn2 : y₀.regs n2 = Lp.length)
    (hout1 : y₀.regs out1 = RES + 1) (hone : y₀.regs one = 1)
    (hH : GLPairListAt w m₀ PG H f) (hLp : GLPairListAt w m₀ PL Lp f)
    (hO : OrbitListAt w m₀ f ps (orbitTransversal ps β) RES)
    (hLH : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLL : ∀ t ∈ Lp, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (RES + 1 + (orbitTransversal ps β).length * Lp.length +
      N * entryAlloc N d L Lp.length))
    (y : Data 120)
    (hy : EntInv w H (orbitTransversal ps β) Lp m₀ RES
      (RES + 1 + (orbitTransversal ps β).length * Lp.length) (entryAlloc N d L Lp.length) y₀
      (y.regs ee) y)
    (hlt : y.regs ee < (orbitTransversal ps β).length) :
    ∃ z, ExecWithin w entry y z (entryTime N d L Lp.length) ∧
      EntInv w H (orbitTransversal ps β) Lp m₀ RES
        (RES + 1 + (orbitTransversal ps β).length * Lp.length) (entryAlloc N d L Lp.length) y₀
        (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  set O := orbitTransversal ps β with hOdef
  obtain ⟨LIM, hLIM⟩ : ∃ v, v = RES + 1 + O.length * Lp.length := ⟨_, rfl⟩
  rw [← hLIM] at hy hfit ⊢
  have kp := hy.keep
  have ypg : y.regs pg = PG := by
    rw [kp pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpg]
  have ydd : y.regs dd = d := by
    rw [kp dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hdd]
  have ybeta : y.regs beta = radix w := by
    rw [kp beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  have ypl : y.regs pl = PL := by
    rw [kp pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpl]
  have yorb : y.regs orb = f := by
    rw [kp orb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), horb]
  have yn2 : y.regs n2 = Lp.length := by
    rw [kp n2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hn2]
  have yout1 : y.regs out1 = RES + 1 := by
    rw [kp out1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hout1]
  have yone : y.regs one = 1 := by
    rw [kp one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hone]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  rw [hF] at hlo hhi
  have hOf := hO.1
  have hHf := hH.1
  have hLpf := hLp.1
  have hcell := hO.2.2 e hlt
  obtain ⟨P, hP⟩ : ∃ v, m₀ (f + 2 + 3 * e) = v := ⟨_, rfl⟩
  have hSLP : SLPAt m₀ P O[e].2 RES := by rw [← hP]; exact hcell.2.1
  have hPf := hSLP.2.1
  have hmP : y.mem (f + (e + e + e) + 1 + 1) = P := by
    rw [show f + (e + e + e) + 1 + 1 = f + 2 + 3 * e by omega, hy.mem_lo _ (by omega), hP]
  have hlenP : O[e].2.length ≤ 2 * N := length_prog_orbitTransversal_le ps β _ (List.getElem_mem hlt)
  have hEA : entryAlloc N d L Lp.length = SLPEvalGLW.alloc d L (2 * N) +
      MulRowW.alloc Lp.length d L := rfl
  have hSA : SLPEvalGLW.alloc d L O[e].2.length ≤ SLPEvalGLW.alloc d L (2 * N) := by
    unfold SLPEvalGLW.alloc
    have : O[e].2.length * GLMulW.alloc d L ≤ 2 * N * GLMulW.alloc d L :=
      Nat.mul_le_mul_right _ hlenP
    omega
  have hST : SLPEvalGLW.time d L O[e].2.length ≤ SLPEvalGLW.time d L (2 * N) := by
    unfold SLPEvalGLW.time
    have : O[e].2.length * (SLPEvalGLW.bodyTime d L + 2) ≤
        2 * N * (SLPEvalGLW.bodyTime d L + 2) := Nat.mul_le_mul_right _ hlenP
    omega
  have hON : O.length ≤ N := length_orbitTransversal_le ps β
  have heA : (e + 1) * entryAlloc N d L Lp.length ≤ N * entryAlloc N d L Lp.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp : (e + 1) * entryAlloc N d L Lp.length =
      e * entryAlloc N d L Lp.length + entryAlloc N d L Lp.length := by ring
  have hen2 : (e + 1) * Lp.length ≤ O.length * Lp.length := Nat.mul_le_mul_right _ hlt
  have hexp2 : (e + 1) * Lp.length = e * Lp.length + Lp.length := by ring
  have f₁ : Fits w (e + e) := hfit.of_le (by omega)
  have f₂ : Fits w (e + e + e) := hfit.of_le (by omega)
  have f₃ : Fits w (f + (e + e + e)) := hfit.of_le (by omega)
  have f₄ : Fits w (f + (e + e + e) + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (f + (e + e + e) + 1 + 1) := hfit.of_le (by omega)
  unfold entry
  wram_exec [he, yorb, yone, hmP, ypg, ydd, ybeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 120, 98 ≤ r.val → r ≠ a → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ ePg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ ePp := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ eDd := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ eBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  have hH₁ : GLPairListAt w y₁.mem PG H F :=
    (hH.mono_mem fun c hc => by rw [em₁, hy.mem_lo c (by omega)]).mono (by omega)
  have hSLP₁ : SLPAt y₁.mem P O[e].2 F :=
    (hSLP.mono_mem fun c hc => by rw [em₁, hy.mem_lo c (by omega)]).mono (by omega)
  wram_call (SLPEvalGLW.exec hw (y₁.comap (natBank (k := 98) (n := 120) (by norm_num)))
      (dim := d) (L := L) (S := H) (P := O[e].2) (f := F)
      (by show y₁.regs eFr = F; subst hy₁; wram_simp)
      (by show y₁.regs eDd = d; subst hy₁; wram_simp)
      (by show y₁.regs eBeta = radix w; subst hy₁; wram_simp)
      (by show GLPairListAt w y₁.mem (y₁.regs ePg) H F
          rw [show y₁.regs ePg = PG by subst hy₁; wram_simp]; exact hH₁)
      (by show SLPAt y₁.mem (y₁.regs ePp) O[e].2 F
          rw [show y₁.regs ePp = P by subst hy₁; wram_simp]; exact hSLP₁)
      hLH (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hval₂, -, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨V, hV⟩ : ∃ v, y₂.regs eRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs eFr = v := ⟨_, rfl⟩
  have hval₂' : GLPairAt w y₂.mem V (SLP.eval H O[e].2) F₂ := by rw [← hV, ← hF₂]; exact hval₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + SLPEvalGLW.alloc d L O[e].2.length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin 120, 98 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂ee : y₂.regs ee = e := by rw [k₂ ee (by decide), g₁ ee (by decide) (by decide) (by decide), he]
  have y₂n2 : y₂.regs n2 = Lp.length := by
    rw [k₂ n2 (by decide), g₁ n2 (by decide) (by decide) (by decide), yn2]
  have y₂out1 : y₂.regs out1 = RES + 1 := by
    rw [k₂ out1 (by decide), g₁ out1 (by decide) (by decide) (by decide), yout1]
  have y₂pl : y₂.regs pl = PL := by
    rw [k₂ pl (by decide), g₁ pl (by decide) (by decide) (by decide), ypl]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide), g₁ beta (by decide) (by decide) (by decide), ybeta]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide), g₁ one (by decide) (by decide) (by decide), yone]
  have f₆ : Fits w (e * Lp.length) := hfit.of_le (by omega)
  have f₇ : Fits w (RES + 1 + e * Lp.length) := hfit.of_le (by omega)
  wram_exec [hV, hF₂, y₂ee, y₂n2, y₂out1, y₂pl, y₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 120, 98 ≤ r.val → r ≠ v → r ≠ base → r ≠ frontier →
      y₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ mPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ mPl := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ mBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ mFr := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ mBase := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ mN2 := Fin.ne_of_val_ne (by simp; omega)
    subst hy₃
    wram_simp
  have hvmem : SLP.eval H O[e].2 ∈ Subgroup.closure {u | u ∈ H} := SLP.eval_mem_closure H _
  have hLv : ∀ r c, digitLen w ((SLP.eval H O[e].2).1 r c).natAbs ≤ L ∧
      digitLen w ((SLP.eval H O[e].2)⁻¹.1 r c).natAbs ≤ L := fun r c =>
    ⟨hLH _ hvmem r c, hLH _ (Subgroup.inv_mem _ hvmem) r c⟩
  have hLp₃ : GLPairListAt w y₃.mem PL Lp F₂ := by
    refine (hLp.mono_mem fun c hc => ?_).mono (by omega)
    rw [em₃, m₂ c (by omega), hy.mem_lo c (by omega)]
  have hsent₃ : ∀ j < Lp.length, y₃.mem (RES + 1 + e * Lp.length + j) = 2 ^ w - 1 := by
    intro j hj
    rw [em₃, m₂ _ (by omega), show RES + 1 + e * Lp.length + j = RES + 1 + (e * Lp.length + j)
      by omega]
    exact hy.sent _ (by omega) (by omega)
  have hMA : MulRowW.alloc Lp.length d L ≤ entryAlloc N d L Lp.length := by rw [hEA]; omega
  wram_call (MulRowW.exec hw (y₃.comap (natBank (k := 84) (n := 120) (by norm_num)))
      (d := d) (L := L) (f := F₂) (B := RES + 1 + e * Lp.length) (v := SLP.eval H O[e].2)
      (Lp := Lp)
      (by show y₃.regs mFr = F₂; subst hy₃; wram_simp)
      (by show y₃.regs mBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs mBase = RES + 1 + e * Lp.length; subst hy₃; wram_simp)
      (by show y₃.regs mN2 = Lp.length; subst hy₃; wram_simp)
      (by show GLPairAt w y₃.mem (y₃.regs mPv) _ F₂
          rw [em₃, show y₃.regs mPv = V by subst hy₃; wram_simp]; exact hval₂')
      (by show GLPairListAt w y₃.mem (y₃.regs mPl) Lp F₂
          rw [show y₃.regs mPl = PL by subst hy₃; wram_simp]; exact hLp₃)
      (by omega) hsent₃ hLv hLL (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hrow₄, hlo₄, hhi₄, hns₄, hout₄, -, -, -, -, -⟩,
      hframe₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs mFr = v := ⟨_, rfl⟩
  have hrow₄' : ∀ j (hj : j < Lp.length), GLPairAt w y₄.mem (y₄.mem (RES + 1 + e * Lp.length + j))
      (SLP.eval H O[e].2 * Lp[j]) F₄ := by rw [← hF₄]; exact hrow₄
  have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₂ + MulRowW.alloc Lp.length d L := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ r : Fin 120, 98 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hframe₄ r (natBank_ne _ (by omega))
  have y₄ee : y₄.regs ee = e := by
    rw [k₄ ee (by decide), g₃ ee (by decide) (by decide) (by decide) (by decide), y₂ee]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by decide), g₃ one (by decide) (by decide) (by decide) (by decide), y₂one]
  have f₈ : Fits w (e + 1) := hfit.of_le (by omega)
  have fF₄ : Fits w F₄ := hfit.of_le (by omega)
  wram_exec [hF₄, y₄ee, y₄one]
  have hlen := length_levelOf H O Lp
  refine ⟨by unfold entryTime; omega, ⟨fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp,
    by omega, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, fun j hj hje => ?_,
    fun j hj₁ hj₂ => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₄ i hi, g₃ i hi h₃ h₄ h₅, k₂ i hi, g₁ i hi h₂ h₁]
    exact kp i hi h₁ h₂ h₃ h₄ h₅ h₆
  · wram_simp
    rw [hout₄ c (by omega) (Or.inl (by omega)), em₃, m₂ c (by omega)]
    exact hy.mem_lo c hc
  · wram_simp
    rcases Nat.lt_or_ge j (e * Lp.length) with hj' | hj'
    · -- an earlier row
      have hc : y₄.mem (RES + 1 + j) = y.mem (RES + 1 + j) := by
        rw [hout₄ _ (by omega) (Or.inl (by omega)), em₃, m₂ _ (by omega)]
      rw [hc]
      have h₀ := hy.recs j hj hj'
      rw [hF] at h₀
      have h₁ : GLPairAt w y₃.mem (y.mem (RES + 1 + j)) (levelOf H O Lp)[j] F₂ :=
        (h₀.mono_mem fun c hc => by rw [em₃, m₂ c hc]).mono hlo₂'
      exact (GLPairAt.keep_sent hw (hfit.of_le (by omega)) h₁ le_rfl hns₄).mono hlo₄'
    · -- the new row
      obtain ⟨j', rfl⟩ : ∃ j', j = e * Lp.length + j' := ⟨j - e * Lp.length, by omega⟩
      have hj'' : j' < Lp.length := by omega
      obtain ⟨hidx, hget⟩ := getElem_levelOf H O Lp hlt hj''
      rw [show RES + 1 + (e * Lp.length + j') = RES + 1 + e * Lp.length + j' by omega, hget]
      exact hrow₄' j' hj''
  · wram_simp
    rw [hout₄ _ (by omega) (Or.inr (by omega)), em₃, m₂ _ (by omega)]
    exact hy.sent j (by omega) hj₂


set_option maxHeartbeats 4000000 in
/-- **One level of the transversal.** For `w ≥ 2`, the radix in `beta`, permutations `ps` of degree
`N` at `pp` (`PermListAt`), generators `H` with inverses at `pg` and a list `L'` with inverses at
`pl` (`GLPairListAt`), all below the frontier `f`, a point `β` in `bp`, the dimension `d` in `dd`, a
digit bound `L` for the entries of every element of `⟨H⟩` and of the elements of `L'` and their
inverses, and `f + alloc N d L |L'|` fitting a word, the program computes the orbit list
`orbitTransversal ps β` (`OrbitTransversalW`) and writes at the address left in `res` the list
`levelOf H (orbitTransversal ps β) L'` of the products `SLP.eval H x.2 * t` (`GLPairListAt`; the
values by `SLPEvalGLW`, the products by `MulRowW`), within `time N |ps| d L |L'|` instructions. The
pointer cells of the result are filled with the sentinel first and each is written once. Memory
below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {N d L f : ℕ}
    {ps : List (Equiv.Perm (Fin N))} {β : Fin N} {H Lp : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hb : x.regs bp = (β : ℕ))
    (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hps : PermListAt w x.mem (x.regs pp) ps f) (hH : GLPairListAt w x.mem (x.regs pg) H f)
    (hLp : GLPairListAt w x.mem (x.regs pl) Lp f)
    (hLH : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLL : ∀ t ∈ Lp, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc N d L Lp.length)) :
    ∃ y, ExecWithin w program x y (time N ps.length d L Lp.length) ∧
      GLPairListAt w y.mem (y.regs res) (levelOf H (orbitTransversal ps β) Lp) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc N d L Lp.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pp = x.regs pp ∧ y.regs nn = N ∧
      y.regs bp = (β : ℕ) ∧ y.regs pg = x.regs pg ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
      y.regs pl = x.regs pl := by
  have hal : alloc N d L Lp.length = OrbitTransversalW.alloc N + 1 + N * Lp.length +
      N * entryAlloc N d L Lp.length := rfl
  obtain ⟨y₀, hy₀, RES, hS⟩ := setup_exec hw x hf hn hb hps hLp (hfit.of_le (by omega))
  have hON : (orbitTransversal ps β).length ≤ N := length_orbitTransversal_le ps β
  have hONL : (orbitTransversal ps β).length * Lp.length ≤ N * Lp.length :=
    Nat.mul_le_mul_right _ hON
  have hlo := hS.lo
  have hhi := hS.hi
  have hk : ∀ i : Fin 120, 98 ≤ i.val → i.val ≤ 104 → y₀.regs i = x.regs i := hS.keep
  have hH₀ : GLPairListAt w y₀.mem (x.regs pg) H f := hH.mono_mem hS.mem_lt
  have hLp₀ : GLPairListAt w y₀.mem (x.regs pl) Lp f := hLp.mono_mem hS.mem_lt
  have hI₀ : EntInv w H (orbitTransversal ps β) Lp y₀.mem RES
      (RES + 1 + (orbitTransversal ps β).length * Lp.length) (entryAlloc N d L Lp.length) y₀
      (y₀.regs ee) y₀ := by
    rw [hS.ee_eq]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, hS.ee_eq, Nat.zero_le _, by rw [hS.fr_eq],
      by rw [hS.fr_eq]; omega, fun _ _ => rfl, fun j _ hj => absurd hj (by simp),
      fun j _ hj => hS.sent j hj⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := ee) (limit := n1)
    (body := entry) (N := (orbitTransversal ps β).length) (T := entryTime N d L Lp.length)
    (EntInv w H (orbitTransversal ps β) Lp y₀.mem RES
      (RES + 1 + (orbitTransversal ps β).length * Lp.length) (entryAlloc N d L Lp.length) y₀)
    (fun y hy => by
      rw [hy.keep n1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hS.n1_eq])
    (fun y hy hlt => entry_step hw (hk pg (by decide) (by decide)) (by rw [hk dd (by decide)
      (by decide), hdd]) (by rw [hk beta (by decide) (by decide), hbeta])
      (hk pl (by decide) (by decide)) hS.orb_eq hS.n2_eq hS.out1_eq hS.one_eq hH₀ hLp₀
      hS.orbit hLH hLL (hfit.of_le (by omega)) y hy hlt)
    (by rw [hS.ee_eq]; exact Nat.zero_le _) hI₀
  rw [hS.ee_eq, Nat.sub_zero] at hy₁
  have kp := hI₁.keep
  have hlen := length_levelOf H (orbitTransversal ps β) Lp
  have hNE : (orbitTransversal ps β).length * entryAlloc N d L Lp.length ≤
      N * entryAlloc N d L Lp.length := Nat.mul_le_mul_right _ hON
  have hNT : (orbitTransversal ps β).length * (entryTime N d L Lp.length + 2) ≤
      N * (entryTime N d L Lp.length + 2) := Nat.mul_le_mul_right _ hON
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.of_execWithin hy₁ ?_
  have y₁res : y₁.regs res = RES := by
    rw [kp res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hS.res_eq]
  refine ⟨by unfold time; omega, ⟨?_, ?_, fun j hj => ?_⟩, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [y₁res, hlen]; have := hI₁.lo; omega
  · rw [y₁res, hI₁.mem_lo RES (by omega), hS.len, hlen]
  · rw [y₁res]
    exact hI₁.recs j hj (by rw [hlen] at hj; exact hj)
  · rw [y₁res]; omega
  · have := hI₁.hi; omega
  · rw [hI₁.mem_lo c (by omega), hS.mem_lt c hc]
  · rw [kp pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk pp (by decide) (by decide)]
  · rw [kp nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk nn (by decide) (by decide), hn]
  · rw [kp bp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk bp (by decide) (by decide), hb]
  · rw [kp pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk pg (by decide) (by decide)]
  · rw [kp dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk dd (by decide) (by decide), hdd]
  · rw [kp beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk beta (by decide) (by decide), hbeta]
  · rw [kp pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk pl (by decide) (by decide)]

/-- **One level of the transversal on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 120 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {N d L f : ℕ} {ps : List (Equiv.Perm (Fin N))} {β : Fin N}
    {H Lp : List (GL (Fin d) ℤ)}
    (hf : x.regs (gr frontier) = f) (hn : x.regs (gr nn) = N) (hb : x.regs (gr bp) = (β : ℕ))
    (hdd : x.regs (gr dd) = d) (hbeta : x.regs (gr beta) = radix w)
    (hps : PermListAt w x.mem (x.regs (gr pp)) ps f)
    (hH : GLPairListAt w x.mem (x.regs (gr pg)) H f)
    (hLp : GLPairListAt w x.mem (x.regs (gr pl)) Lp f)
    (hLH : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLL : ∀ t ∈ Lp, ∀ r c, digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc N d L Lp.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time N ps.length d L Lp.length) ∧
      GLPairListAt w y.mem (y.regs (gr res)) (levelOf H (orbitTransversal ps β) Lp)
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc N d L Lp.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pp) = x.regs (gr pp) ∧ y.regs (gr nn) = N ∧
      y.regs (gr bp) = (β : ℕ) ∧ y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr dd) = d ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr pl) = x.regs (gr pl) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hn hb hdd hbeta hps hH hLp hLH hLL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end TransLevelW

/-! ### Sizes and monotonicity for the output phase -/

namespace RemRadF

open Algorithm Algorithm.PermGroup

variable {Γ : Type*} [Group Γ] {N : ℕ}

/-- The representatives after the points `rest` number at most `N ^ |rest|`. -/
theorem length_repsFrom_le (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (rest : List (Fin N)) : ∀ done : List (Fin N), (repsFrom O S f done rest).length ≤
      N ^ rest.length := by
  induction rest with
  | nil => intro done; simp [repsFrom]
  | cons p rest ih =>
    intro done
    rw [repsFrom, RadicalRemoval.length_flatMap_const
      (c := (repsFrom O S f (done ++ [p]) rest).length) fun x _ => List.length_map _]
    have h1 := length_orbitTransversal_le ((pstab O (S.map f) done).map Prod.fst) p
    have h2 := ih (done ++ [p])
    calc _ ≤ N * N ^ rest.length := Nat.mul_le_mul h1 h2
      _ = N ^ (p :: rest).length := by rw [List.length_cons, pow_succ]; ring

end RemRadF

namespace PStabW

variable {O : Algorithm.MembershipOracle}

/-- `wordBound` is monotone in the number of points. -/
theorem wordBound_mono (N s : ℕ) {np np' : ℕ} (h : np ≤ np') :
    wordBound N s np ≤ wordBound N s np' := by
  unfold wordBound; gcongr

/-- `PStabW.time` is monotone in the number of points. -/
theorem time_mono (C : MembershipCode O) (N s : ℕ) {np np' : ℕ} (h : np ≤ np') :
    time C N s np ≤ time C N s np' := by
  unfold time stepTime
  have := PStabStepW.time_mono C N (le_refl (N * N)) (wordBound_mono N s h)
  gcongr

/-- `PStabW.alloc` is monotone in the number of points. -/
theorem alloc_mono (C : MembershipCode O) (N s : ℕ) {np np' : ℕ} (h : np ≤ np') :
    alloc C N s np ≤ alloc C N s np' := by
  unfold alloc
  have := PStabStepW.alloc_mono C N (le_refl (N * N)) (wordBound_mono N s h)
  gcongr

end PStabW

namespace TransLevelW

/-- `TransLevelW.time` is monotone in the number of generators and of representatives. -/
theorem time_mono {N s s' d L n n' : ℕ} (hs : s ≤ s') (hn : n ≤ n') :
    time N s d L n ≤ time N s' d L n' := by
  unfold time entryTime MulRowW.time OrbitTransversalW.time
  gcongr

/-- `TransLevelW.alloc` is monotone in the number of representatives. -/
theorem alloc_mono {N d L n n' : ℕ} (hn : n ≤ n') : alloc N d L n ≤ alloc N d L n' := by
  unfold alloc entryAlloc MulRowW.alloc
  gcongr

end TransLevelW

/-! ### `ChainRepsW`: `stabGensAt` and `cosetReps` on the word RAM -/

namespace ChainRepsW

open Algorithm Algorithm.PermGroup Algorithm.RadicalRemoval TupleTransporterW PStabF

variable {O : MembershipOracle}

/-- The bank of the routines: register `j` is register `32 + j`. -/
def rbank (C : MembershipCode O) {k : ℕ} (hk : k ≤ 178 + OrderW.bk C) (j : Fin k) :
    Fin (32 + (178 + OrderW.bk C)) :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem rbank_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ 178 + OrderW.bk C) :
    (rbank C hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [rbank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers. -/
theorem rbank_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ 178 + OrderW.bk C) (j : Fin k)
    (i : Fin (32 + (178 + OrderW.bk C))) (hi : i.val < 32) : rbank C hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [rbank] at this
  omega

theorem h₁ (C : MembershipCode O) : 16 + (110 + OrderW.bk C) ≤ 178 + OrderW.bk C := by omega
theorem h₂ (C : MembershipCode O) : 178 ≤ 178 + OrderW.bk C := by omega
theorem h₃ (C : MembershipCode O) : 98 ≤ 178 + OrderW.bk C := by omega
theorem h₄ (C : MembershipCode O) : 16 ≤ 178 + OrderW.bk C := by omega
theorem h₅ (C : MembershipCode O) : 120 ≤ 178 + OrderW.bk C := by omega

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `S` (`GLListAt`; preserved). -/
abbrev pS : Fin (32 + (178 + OrderW.bk C)) := ⟨0, by omega⟩
/-- Input: their images `S.map f` (`PermListAt`; preserved). -/
abbrev pSc : Fin (32 + (178 + OrderW.bk C)) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (32 + (178 + OrderW.bk C)) := ⟨2, by omega⟩
/-- Input: the points (a word array; preserved). -/
abbrev pts : Fin (32 + (178 + OrderW.bk C)) := ⟨3, by omega⟩
/-- Input: the number of points (preserved). -/
abbrev np : Fin (32 + (178 + OrderW.bk C)) := ⟨4, by omega⟩
/-- Input: the dimension (preserved). -/
abbrev dd : Fin (32 + (178 + OrderW.bk C)) := ⟨5, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (178 + OrderW.bk C)) := ⟨6, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (178 + OrderW.bk C)) := ⟨7, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (178 + OrderW.bk C)) := ⟨8, by omega⟩
/-- Output: the generators of the pointwise stabilizer (`GLPairListAt`). -/
abbrev resH : Fin (32 + (178 + OrderW.bk C)) := ⟨9, by omega⟩
/-- Output: the coset representatives (`GLPairListAt`). -/
abbrev resT : Fin (32 + (178 + OrderW.bk C)) := ⟨10, by omega⟩
/-- The generators with inverses. -/
abbrev pSP : Fin (32 + (178 + OrderW.bk C)) := ⟨11, by omega⟩
/-- The last state of the chain. -/
abbrev stF : Fin (32 + (178 + OrderW.bk C)) := ⟨12, by omega⟩
/-- The values of the shared program. -/
abbrev pV : Fin (32 + (178 + OrderW.bk C)) := ⟨13, by omega⟩
/-- The representatives of the current level. -/
abbrev pL : Fin (32 + (178 + OrderW.bk C)) := ⟨14, by omega⟩
/-- Loop index. -/
abbrev ii : Fin (32 + (178 + OrderW.bk C)) := ⟨15, by omega⟩
/-- The current level `np - 1 - ii`. -/
abbrev kk : Fin (32 + (178 + OrderW.bk C)) := ⟨16, by omega⟩
/-- The state of the current level. -/
abbrev st : Fin (32 + (178 + OrderW.bk C)) := ⟨17, by omega⟩
/-- The generators of the current level. -/
abbrev pK : Fin (32 + (178 + OrderW.bk C)) := ⟨18, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + (178 + OrderW.bk C)) := ⟨19, by omega⟩
/-- Scratch. -/
abbrev a : Fin (32 + (178 + OrderW.bk C)) := ⟨20, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (178 + OrderW.bk C)) := ⟨21, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + (178 + OrderW.bk C)) := ⟨22, by omega⟩
/-- Bank register `PStabW.pS`. -/
abbrev cPS : Fin (32 + (178 + OrderW.bk C)) := ⟨32, by omega⟩
/-- Bank register `PStabW.nn`. -/
abbrev cNn : Fin (32 + (178 + OrderW.bk C)) := ⟨33, by omega⟩
/-- Bank register `PStabW.beta`. -/
abbrev cBeta : Fin (32 + (178 + OrderW.bk C)) := ⟨34, by omega⟩
/-- Bank register `PStabW.half`. -/
abbrev cHalf : Fin (32 + (178 + OrderW.bk C)) := ⟨35, by omega⟩
/-- Bank register `PStabW.frontier`. -/
abbrev cFr : Fin (32 + (178 + OrderW.bk C)) := ⟨36, by omega⟩
/-- Bank register `PStabW.res`. -/
abbrev cRes : Fin (32 + (178 + OrderW.bk C)) := ⟨37, by omega⟩
/-- Bank register `PStabW.pts`. -/
abbrev cPts : Fin (32 + (178 + OrderW.bk C)) := ⟨38, by omega⟩
/-- Bank register `PStabW.np`. -/
abbrev cNp : Fin (32 + (178 + OrderW.bk C)) := ⟨39, by omega⟩
/-- Bank register `GLPairsOfW.pl`. -/
abbrev gPl : Fin (32 + (178 + OrderW.bk C)) := ⟨196, by omega⟩
/-- Bank register `GLPairsOfW.beta`. -/
abbrev gBeta : Fin (32 + (178 + OrderW.bk C)) := ⟨197, by omega⟩
/-- Bank register `GLPairsOfW.half`. -/
abbrev gHalf : Fin (32 + (178 + OrderW.bk C)) := ⟨198, by omega⟩
/-- Bank register `GLPairsOfW.frontier`. -/
abbrev gFr : Fin (32 + (178 + OrderW.bk C)) := ⟨199, by omega⟩
/-- Bank register `GLPairsOfW.res`. -/
abbrev gRes : Fin (32 + (178 + OrderW.bk C)) := ⟨200, by omega⟩
/-- Bank register `SLPEvalGLW.pg`. -/
abbrev ePg : Fin (32 + (178 + OrderW.bk C)) := ⟨106, by omega⟩
/-- Bank register `SLPEvalGLW.pp`. -/
abbrev ePp : Fin (32 + (178 + OrderW.bk C)) := ⟨107, by omega⟩
/-- Bank register `SLPEvalGLW.dd`. -/
abbrev eDd : Fin (32 + (178 + OrderW.bk C)) := ⟨108, by omega⟩
/-- Bank register `SLPEvalGLW.beta`. -/
abbrev eBeta : Fin (32 + (178 + OrderW.bk C)) := ⟨109, by omega⟩
/-- Bank register `SLPEvalGLW.frontier`. -/
abbrev eFr : Fin (32 + (178 + OrderW.bk C)) := ⟨110, by omega⟩
/-- Bank register `SLPEvalGLW.resv`. -/
abbrev eResv : Fin (32 + (178 + OrderW.bk C)) := ⟨112, by omega⟩
/-- Bank register `GatherW.pv`. -/
abbrev hPv : Fin (32 + (178 + OrderW.bk C)) := ⟨32, by omega⟩
/-- Bank register `GatherW.pi`. -/
abbrev hPi : Fin (32 + (178 + OrderW.bk C)) := ⟨33, by omega⟩
/-- Bank register `GatherW.n`. -/
abbrev hN : Fin (32 + (178 + OrderW.bk C)) := ⟨34, by omega⟩
/-- Bank register `GatherW.frontier`. -/
abbrev hFr : Fin (32 + (178 + OrderW.bk C)) := ⟨35, by omega⟩
/-- Bank register `GatherW.res`. -/
abbrev hRes : Fin (32 + (178 + OrderW.bk C)) := ⟨36, by omega⟩
/-- Bank register `GLOneW.dd`. -/
abbrev oDd : Fin (32 + (178 + OrderW.bk C)) := ⟨32, by omega⟩
/-- Bank register `GLOneW.frontier`. -/
abbrev oFr : Fin (32 + (178 + OrderW.bk C)) := ⟨33, by omega⟩
/-- Bank register `GLOneW.res`. -/
abbrev oRes : Fin (32 + (178 + OrderW.bk C)) := ⟨34, by omega⟩
/-- Bank register `TransLevelW.pp`. -/
abbrev lPp : Fin (32 + (178 + OrderW.bk C)) := ⟨130, by omega⟩
/-- Bank register `TransLevelW.nn`. -/
abbrev lNn : Fin (32 + (178 + OrderW.bk C)) := ⟨131, by omega⟩
/-- Bank register `TransLevelW.bp`. -/
abbrev lBp : Fin (32 + (178 + OrderW.bk C)) := ⟨132, by omega⟩
/-- Bank register `TransLevelW.pg`. -/
abbrev lPg : Fin (32 + (178 + OrderW.bk C)) := ⟨133, by omega⟩
/-- Bank register `TransLevelW.dd`. -/
abbrev lDd : Fin (32 + (178 + OrderW.bk C)) := ⟨134, by omega⟩
/-- Bank register `TransLevelW.beta`. -/
abbrev lBeta : Fin (32 + (178 + OrderW.bk C)) := ⟨135, by omega⟩
/-- Bank register `TransLevelW.pl`. -/
abbrev lPl : Fin (32 + (178 + OrderW.bk C)) := ⟨136, by omega⟩
/-- Bank register `TransLevelW.frontier`. -/
abbrev lFr : Fin (32 + (178 + OrderW.bk C)) := ⟨137, by omega⟩
/-- Bank register `TransLevelW.res`. -/
abbrev lRes : Fin (32 + (178 + OrderW.bk C)) := ⟨138, by omega⟩

end Regs

/-- The front: the chain through all points (`PStabW`), the generators with inverses
(`GLPairsOfW`), the values of the shared program (`SLPEvalGLW`), the generators of the pointwise
stabilizer (`GatherW`), and the list `[1]` (`GLOneW`). -/
def front (C : MembershipCode O) : Code .standard (32 + (178 + OrderW.bk C)) := ram[
  one ← #1; two ← #2;
  cPS ← pSc; cNn ← nn; cBeta ← beta; cHalf ← half; cFr ← frontier; cPts ← pts; cNp ← np;
  ⟪(PStabW.program C).rename (rbank C (h₁ C))⟫; stF ← cRes; frontier ← cFr;
  gPl ← pS; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪GLPairsOfW.program.rename (rbank C (h₂ C))⟫; pSP ← gRes; frontier ← gFr;
  t ← *stF; ePg ← pSP; ePp ← t; eDd ← dd; eBeta ← beta; eFr ← frontier;
  ⟪SLPEvalGLW.program.rename (rbank C (h₃ C))⟫; pV ← eResv; frontier ← eFr;
  t ← stF + two; t ← *t; a ← stF + one; a ← *a; a ← *a;
  hPv ← pV; hPi ← t; hN ← a; hFr ← frontier; ⟪GatherW.program.rename (rbank C (h₄ C))⟫;
  resH ← hRes; frontier ← hFr;
  oDd ← dd; oFr ← frontier; ⟪GLOneW.program.rename (rbank C (h₄ C))⟫; t ← oRes;
  frontier ← oFr; pL ← frontier; *pL ← one; a ← pL + one; *a ← t; frontier ← a + one;
  ii ← #0 ]

/-- One level `k = np - 1 - ii`, from the last to the first: the chain through the first `k`
points (`PStabW`), its generators (`GatherW`), and the level of the transversal
(`TransLevelW`). -/
def level (C : MembershipCode O) : Code .standard (32 + (178 + OrderW.bk C)) := ram[
  kk ← np - ii; kk ← kk - one;
  cPS ← pSc; cNn ← nn; cBeta ← beta; cHalf ← half; cFr ← frontier; cPts ← pts; cNp ← kk;
  ⟪(PStabW.program C).rename (rbank C (h₁ C))⟫; st ← cRes; frontier ← cFr;
  t ← st + two; t ← *t; a ← st + one; a ← *a; a ← *a;
  hPv ← pV; hPi ← t; hN ← a; hFr ← frontier; ⟪GatherW.program.rename (rbank C (h₄ C))⟫;
  pK ← hRes; frontier ← hFr;
  a ← st + one; a ← *a; t ← pts + kk; t ← *t;
  lPp ← a; lNn ← nn; lBp ← t; lPg ← pK; lDd ← dd; lBeta ← beta; lPl ← pL; lFr ← frontier;
  ⟪TransLevelW.program.rename (rbank C (h₅ C))⟫; pL ← lRes; frontier ← lFr; ii ← ii + one ]

/-- All levels. -/
def loop (C : MembershipCode O) : Code .standard (32 + (178 + OrderW.bk C)) :=
  .loop (.lt ii np) (level C)

/-- **The generators of the pointwise stabilizer and the coset representatives** (refines
`stabGensAt O S f pts` and `cosetReps O S f pts` exactly). -/
def program (C : MembershipCode O) : Code .standard (32 + (178 + OrderW.bk C)) := ram[
  ⟪front C⟫; ⟪loop C⟫; resT ← pL ]

/-- The instruction bound of one level, for degree `N`, dimension `d`, digit bound `L`, `s`
generators and `np` points. -/
def levelTime (C : MembershipCode O) (N d L s np : ℕ) : ℕ :=
  PStabW.time C N s np + GatherW.time (N * N) +
    TransLevelW.time N (N * N) d L ((N + 1) ^ np) + 60

/-- The cells allocated by one level. -/
def levelAlloc (C : MembershipCode O) (N d L s np : ℕ) : ℕ :=
  PStabW.alloc C N s np + (1 + N * N) + TransLevelW.alloc N d L ((N + 1) ^ np)

/-- **The instruction bound**, for degree `N`, dimension `d`, digit bound `L`, entries of the
generators within `2^b`, `s` generators and `np` points. -/
def time (C : MembershipCode O) (N d L b s np : ℕ) : ℕ :=
  PStabW.time C N s np + GLPairsOfW.time s d b + SLPEvalGLW.time d L (PStabW.wordBound N s np) +
    GatherW.time (N * N) + GLOneW.time d + np * (levelTime C N d L s np + 2) + 100

/-- **The cells allocated.** -/
def alloc (C : MembershipCode O) (N d L b s np : ℕ) : ℕ :=
  PStabW.alloc C N s np + GLPairsOfW.alloc s d b + SLPEvalGLW.alloc d L (PStabW.wordBound N s np) +
    (1 + N * N) + GLOneW.alloc d + 2 + np * levelAlloc C N d L s np

/-- A prefix of a word array. -/
theorem wordsAt_take {m : ℕ → ℕ} {p f : ℕ} {l : List ℕ} (h : WordsAt m p l f) (k : ℕ) :
    WordsAt m p (l.take k) f := by
  refine ⟨by have := h.1; simp; omega, fun c hc => ?_⟩
  rw [List.length_take] at hc
  rw [h.2 c (by omega), List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]

/-- The cells allocated by the front. -/
def frontAlloc (C : MembershipCode O) (N d L b s np : ℕ) : ℕ :=
  PStabW.alloc C N s np + GLPairsOfW.alloc s d b + SLPEvalGLW.alloc d L (PStabW.wordBound N s np) +
    (1 + N * N) + GLOneW.alloc d + 2

/-- **The state after the front** from `x` (initial frontier `f`). -/
structure FrontPost (C : MembershipCode O) (w : ℕ) (x : Data (32 + (178 + OrderW.bk C)))
    {N d : ℕ} (S : List (GL (Fin d) ℤ)) (fa : GL (Fin d) ℤ → Equiv.Perm (Fin N))
    (pts' : List (Fin N)) (L b f : ℕ) (y : Data (32 + (178 + OrderW.bk C))) : Prop where
  keep : ∀ i : Fin (32 + (178 + OrderW.bk C)), i.val < 8 → y.regs i = x.regs i
  one_eq : y.regs one = 1
  two_eq : y.regs two = 2
  ii_eq : y.regs ii = 0
  vals : GLPairListAt w y.mem (y.regs pV)
    (SLP.values S (pstabChain O (S.map fa) pts').prog) (y.regs frontier)
  gens : GLPairListAt w y.mem (y.regs resH) (stabGensAt O S fa pts') (y.regs frontier)
  one_list : GLPairListAt w y.mem (y.regs pL) [(1 : GL (Fin d) ℤ)] (y.regs frontier)
  resH_ge : f ≤ y.regs resH
  pL_ge : f ≤ y.regs pL
  lo : f ≤ y.regs frontier
  hi : y.regs frontier ≤ f + frontAlloc C N d L b S.length pts'.length
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 16000000 in
/-- **The front.** -/
theorem front_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (178 + OrderW.bk C))) {N d L b f P : ℕ} {S : List (GL (Fin d) ℤ)}
    {fa : GL (Fin d) ℤ → Equiv.Perm (Fin N)} {pts' : List (Fin N)}
    (hf : x.regs frontier = f) (hnn : x.regs nn = N) (hdd : x.regs dd = d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLListAt w x.mem (x.regs pS) S f) (hSc : PermListAt w x.mem (x.regs pSc) (S.map fa) f)
    (hpts : x.regs pts = P) (hnp : x.regs np = pts'.length)
    (hP : WordsAt x.mem P (pts'.map Fin.val) f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + frontAlloc C N d L b S.length pts'.length)) :
    ∃ y, ExecWithin w (front C) x y
        (PStabW.time C N S.length pts'.length + GLPairsOfW.time S.length d b +
          SLPEvalGLW.time d L (PStabW.wordBound N S.length pts'.length) +
          GatherW.time (N * N) + GLOneW.time d + 60) ∧
      FrontPost C w x S fa pts' L b f y := by
  have hal : frontAlloc C N d L b S.length pts'.length = PStabW.alloc C N S.length pts'.length +
      GLPairsOfW.alloc S.length d b +
      SLPEvalGLW.alloc d L (PStabW.wordBound N S.length pts'.length) + (1 + N * N) +
      GLOneW.alloc d + 2 := rfl
  have hScl : (S.map fa).length = S.length := List.length_map _
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h1 : Fits w 1 := h2.of_le (by omega)
  unfold front
  wram_exec [hf, hnn, hbeta, hhalf, hpts, hnp]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ one → r ≠ two →
      x₁.regs r = x.regs r := by
    intro r hr h₁' h₂'
    have n₁ : r ≠ cPS := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ cNn := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ cBeta := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ cHalf := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    have n₅ : r ≠ cFr := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₆ : r ≠ cPts := Fin.ne_of_val_ne (by show r.val ≠ 38; omega)
    have n₇ : r ≠ cNp := Fin.ne_of_val_ne (by show r.val ≠ 39; omega)
    subst hx₁
    wram_simp
  -- the chain through all points
  wram_call (PStabW.exec C hw (x₁.comap (rbank C (h₁ C))) (N := N) (f := f) (P := P)
      (S := S.map fa) (βs := pts')
      (by show x₁.regs cFr = f; subst hx₁; wram_simp)
      (by show x₁.regs cNn = N; subst hx₁; wram_simp)
      (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs cPS) (S.map fa) f
          rw [em₁, show x₁.regs cPS = x.regs pSc by subst hx₁; wram_simp]; exact hSc)
      (by show x₁.regs cPts = P; subst hx₁; wram_simp)
      (by show x₁.regs cNp = pts'.length; subst hx₁; wram_simp)
      (by show WordsAt x₁.mem P _ f; rw [em₁]; exact hP)
      (hfit.of_le (by rw [hScl]; omega)))
    renamed (rbank_injective C (h₁ C)) with y₁ ⟨⟨hst₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩,
      hout₁⟩
  obtain ⟨SF, hSF⟩ : ∃ v, y₁.regs cRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFr = v := ⟨_, rfl⟩
  have hst₁' : StabChainAt w y₁.mem SF (pstabChain O (S.map fa) pts') F₁ := by
    rw [← hSF, ← hF₁]; exact hst₁
  have hlo₁' : f ≤ SF := by rw [← hSF]; exact hlo₁
  have hhi₁' : F₁ ≤ f + PStabW.alloc C N S.length pts'.length := by
    rw [← hF₁, ← hScl]; exact hhi₁
  have k₁ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rbank_ne C (h₁ C) q r hr
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hSF3 := hst₁'.1
  have y₁pS : y₁.regs pS = x.regs pS := by
    rw [k₁ pS (by simp), g₁ pS (by simp) (by simp) (by simp)]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by simp), g₁ beta (by simp) (by simp) (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by simp), g₁ half (by simp) (by simp) (by simp), hhalf]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by simp), g₁ dd (by simp) (by simp) (by simp), hdd]
  wram_exec [hSF, hF₁, y₁pS, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ stF → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁' h₂'
    have n₁ : r ≠ gPl := Fin.ne_of_val_ne (by show r.val ≠ 196; omega)
    have n₂ : r ≠ gBeta := Fin.ne_of_val_ne (by show r.val ≠ 197; omega)
    have n₃ : r ≠ gHalf := Fin.ne_of_val_ne (by show r.val ≠ 198; omega)
    have n₄ : r ≠ gFr := Fin.ne_of_val_ne (by show r.val ≠ 199; omega)
    subst hx₂
    wram_simp
  -- the generators with inverses
  wram_call (GLPairsOfW.exec hw (x₂.comap (rbank C (h₂ C))) (d := d) (b := b) (f := F₁) (S := S)
      (by show x₂.regs gFr = F₁; subst hx₂; wram_simp)
      (by show x₂.regs gBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs gHalf = w / 2; subst hx₂; wram_simp)
      (by show GLListAt w x₂.mem (x₂.regs gPl) S F₁
          rw [em₂, show x₂.regs gPl = x.regs pS by subst hx₂; wram_simp]
          exact (hS.mono_mem m₁).mono (by omega))
      hb (hfit.of_le (by omega)))
    renamed (rbank_injective C (h₂ C)) with y₂ ⟨⟨hres₂, hSP₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs gRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs gFr = v := ⟨_, rfl⟩
  have hSP₂' : GLPairListAt w y₂.mem F₁ S F₂ := by rw [← hF₂]; exact hSP₂
  have hlo₂' : F₁ + 1 + S.length ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + GLPairsOfW.alloc S.length d b := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => rbank_ne C (h₂ C) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have y₂stF : y₂.regs stF = SF := by rw [k₂ stF (by simp)]; subst hx₂; wram_simp
  have y₂dd : y₂.regs dd = d := by
    rw [k₂ dd (by simp), g₂ dd (by simp) (by simp) (by simp), y₁dd]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp), g₂ beta (by simp) (by simp) (by simp), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by simp), g₂ half (by simp) (by simp) (by simp), y₁half]
  -- the program of the last state, and its length
  have hprog := hst₁'.2.1
  have hprogf := hprog.2.1
  have hplen : (pstabChain O (S.map fa) pts').prog.length ≤
      PStabW.wordBound N S.length pts'.length := by
    have h1' := length_le_slpWords (pstabChain O (S.map fa) pts').prog
    have h2' := RemRadF.words_pstabChain_le O (S.map fa) pts'
    unfold PStabW.wordBound
    rw [hScl] at h2'
    omega
  have hSA : SLPEvalGLW.alloc d L (pstabChain O (S.map fa) pts').prog.length ≤
      SLPEvalGLW.alloc d L (PStabW.wordBound N S.length pts'.length) := by
    unfold SLPEvalGLW.alloc
    have := Nat.mul_le_mul_right (GLMulW.alloc d L) hplen
    omega
  have hST : SLPEvalGLW.time d L (pstabChain O (S.map fa) pts').prog.length ≤
      SLPEvalGLW.time d L (PStabW.wordBound N S.length pts'.length) := by
    unfold SLPEvalGLW.time
    have := Nat.mul_le_mul_right (SLPEvalGLW.bodyTime d L + 2) hplen
    omega
  have hmSF : y₂.mem SF = y₁.mem SF := m₂ SF (by omega)
  wram_exec [hres₂', hF₂, y₂stF, hmSF, y₂dd, y₂beta]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ pSP → r ≠ frontier →
      r ≠ t → x₃.regs r = y₂.regs r := by
    intro r hr h₁' h₂' h₃'
    have n₁ : r ≠ ePg := Fin.ne_of_val_ne (by show r.val ≠ 106; omega)
    have n₂ : r ≠ ePp := Fin.ne_of_val_ne (by show r.val ≠ 107; omega)
    have n₃ : r ≠ eDd := Fin.ne_of_val_ne (by show r.val ≠ 108; omega)
    have n₄ : r ≠ eBeta := Fin.ne_of_val_ne (by show r.val ≠ 109; omega)
    have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by show r.val ≠ 110; omega)
    subst hx₃
    wram_simp
  -- the values of the shared program
  wram_call (SLPEvalGLW.exec hw (x₃.comap (rbank C (h₃ C))) (dim := d) (L := L) (S := S)
      (P := (pstabChain O (S.map fa) pts').prog) (f := F₂)
      (by show x₃.regs eFr = F₂; subst hx₃; wram_simp)
      (by show x₃.regs eDd = d; subst hx₃; wram_simp)
      (by show x₃.regs eBeta = radix w; subst hx₃; wram_simp)
      (by show GLPairListAt w x₃.mem (x₃.regs ePg) S F₂
          rw [em₃, show x₃.regs ePg = F₁ by subst hx₃; wram_simp]; exact hSP₂')
      (by show SLPAt x₃.mem (x₃.regs ePp) _ F₂
          rw [em₃, show x₃.regs ePp = y₁.mem SF by subst hx₃; wram_simp]
          exact (hprog.mono_mem fun c hc => m₂ c (by omega)).mono (by omega))
      hL (hfit.of_le (by omega)))
    renamed (rbank_injective C (h₃ C)) with y₃ ⟨⟨-, hV₃, hlo₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨PV, hPV⟩ : ∃ v, y₃.regs eResv = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs eFr = v := ⟨_, rfl⟩
  have hV₃' : GLPairListAt w y₃.mem PV (SLP.values S (pstabChain O (S.map fa) pts').prog) F₃ := by
    rw [← hPV, ← hF₃]; exact hV₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + SLPEvalGLW.alloc d L (pstabChain O (S.map fa) pts').prog.length := by
    rw [← hF₃]; exact hhi₃
  have k₃ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r fun q => rbank_ne C (h₃ C) q r hr
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have m₁₃ : ∀ c < F₁, y₃.mem c = y₁.mem c := fun c hc => by rw [m₃ c (by omega), m₂ c hc]
  have y₃stF : y₃.regs stF = SF := by
    rw [k₃ stF (by simp), g₃ stF (by simp) (by simp) (by simp) (by simp), y₂stF]
  have y₃two : y₃.regs two = 2 := by
    rw [k₃ two (by simp), g₃ two (by simp) (by simp) (by simp) (by simp), k₂ two (by simp),
      g₂ two (by simp) (by simp) (by simp), k₁ two (by simp)]
    subst hx₁; wram_simp
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by simp), g₃ one (by simp) (by simp) (by simp) (by simp), k₂ one (by simp),
      g₂ one (by simp) (by simp) (by simp), k₁ one (by simp)]
    subst hx₁; wram_simp
  have y₃dd : y₃.regs dd = d := by
    rw [k₃ dd (by simp), g₃ dd (by simp) (by simp) (by simp) (by simp), y₂dd]
  -- the indices of the last state, and the number of its generators
  have hidx := hst₁'.2.2.2.1
  have hperms := hst₁'.2.2.1
  have hmIdx : y₃.mem (SF + 2) = y₁.mem (SF + 2) := m₁₃ _ (by omega)
  have hmP1 : y₃.mem (SF + 1) = y₁.mem (SF + 1) := m₁₃ _ (by omega)
  have hpf := hperms.1
  have hmLen : y₃.mem (y₁.mem (SF + 1)) =
      ((pstabChain O (S.map fa) pts').gens.map Prod.snd).length := by
    rw [m₁₃ _ (by omega), hperms.2.1, StabChainAt.perms_length]
  have hgl : ((pstabChain O (S.map fa) pts').gens.map Prod.snd).length ≤ N * N := by
    rw [← StabChainAt.perms_length]; exact RemRadF.length_perms_pstabChain_le O _ pts'
  have fs1 : Fits w (SF + 1) := hfit.of_le (by omega)
  have fs2 : Fits w (SF + 2) := hfit.of_le (by omega)
  wram_exec [hPV, hF₃, y₃stF, y₃two, y₃one, hmIdx, hmP1, hmLen]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have g₄ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ pV → r ≠ frontier →
      r ≠ t → r ≠ a → x₄.regs r = y₃.regs r := by
    intro r hr h₁' h₂' h₃' h₄'
    have n₁ : r ≠ hPv := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ hPi := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ hN := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ hFr := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    subst hx₄
    wram_simp
  have hlt : ∀ i ∈ (pstabChain O (S.map fa) pts').gens.map Prod.snd,
      i < (SLP.values S (pstabChain O (S.map fa) pts').prog).length := fun i hi => by
    rw [slpValues_length]
    exact idx_lt_of_valid (PermGroup.valid_pstabChain O (S.map fa) pts') i hi
  -- the generators of the pointwise stabilizer
  wram_call (GatherW.exec (x₄.comap (rbank C (h₄ C))) (d := d) (f := F₃)
      (V := SLP.values S (pstabChain O (S.map fa) pts').prog)
      (l := (pstabChain O (S.map fa) pts').gens.map Prod.snd)
      (by show x₄.regs hFr = F₃; subst hx₄; wram_simp)
      (by show GLPairListAt w x₄.mem (x₄.regs hPv) _ F₃
          rw [em₄, show x₄.regs hPv = PV by subst hx₄; wram_simp]; exact hV₃')
      (by show WordsAt x₄.mem (x₄.regs hPi) _ F₃
          rw [em₄, show x₄.regs hPi = y₁.mem (SF + 2) by subst hx₄; wram_simp]
          exact (hidx.mono_mem fun c hc => m₁₃ c (by omega)).mono (by omega))
      (by show x₄.regs hN = _; subst hx₄; wram_simp)
      hlt (hfit.of_le (by omega)))
    renamed (rbank_injective C (h₄ C)) with y₄ ⟨⟨hres₄, hH₄, hfr₄, hmem₄, -, -, -⟩, hout₄⟩
  have hres₄' : y₄.regs hRes = F₃ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, v = F₃ + 1 + ((pstabChain O (S.map fa) pts').gens.map Prod.snd).length :=
    ⟨_, rfl⟩
  have hfr₄' : y₄.regs hFr = F₄ := by rw [hF₄]; exact hfr₄
  have hH₄' : GLPairListAt w y₄.mem F₃ (stabGensAt O S fa pts') F₄ := by
    rw [RemRadF.stabGensAt_eq, ← hfr₄']; exact hH₄
  have k₄ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → y₄.regs r = x₄.regs r :=
    fun r hr => hout₄ r fun q => rbank_ne C (h₄ C) q r hr
  have m₄ : ∀ c < F₃, y₄.mem c = y₃.mem c := fun c hc => by rw [hmem₄ c hc, em₄]
  have y₄dd : y₄.regs dd = d := by
    rw [k₄ dd (by simp), g₄ dd (by simp) (by simp) (by simp) (by simp) (by simp), y₃dd]
  wram_exec [hres₄', hfr₄', y₄dd]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ resH → r ≠ frontier →
      x₅.regs r = y₄.regs r := by
    intro r hr h₁' h₂'
    have n₁ : r ≠ oDd := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ oFr := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    subst hx₅
    wram_simp
  -- the identity
  wram_call (GLOneW.exec hw (x₅.comap (rbank C (h₄ C))) (dim := d) (f := F₄)
      (by show x₅.regs oDd = d; subst hx₅; wram_simp)
      (by show x₅.regs oFr = F₄; subst hx₅; wram_simp)
      (hfit.of_le (by omega)))
    renamed (rbank_injective C (h₄ C)) with y₅ ⟨⟨hres₅, hI₅, hfr₅, hmem₅, -⟩, hout₅⟩
  have hres₅' : y₅.regs oRes = F₄ := hres₅
  obtain ⟨F₅, hF₅⟩ : ∃ v, v = F₄ + GLOneW.alloc d := ⟨_, rfl⟩
  have hfr₅' : y₅.regs oFr = F₅ := by rw [hF₅]; exact hfr₅
  have hI₅' : ∀ m' : ℕ → ℕ, (∀ c, F₄ ≤ c → c < F₅ → m' c = y₅.mem c) →
      GLPairAt w m' F₄ (1 : GL (Fin d) ℤ) F₅ := by rw [hF₅]; exact hI₅
  have k₅ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → y₅.regs r = x₅.regs r :=
    fun r hr => hout₅ r fun q => rbank_ne C (h₄ C) q r hr
  have m₅ : ∀ c < F₄, y₅.mem c = y₄.mem c := fun c hc => by rw [hmem₅ c hc, em₅]
  have y₅one : y₅.regs one = 1 := by
    rw [k₅ one (by simp), g₅ one (by simp) (by simp) (by simp), k₄ one (by simp),
      g₄ one (by simp) (by simp) (by simp) (by simp) (by simp), y₃one]
  have fF5 : Fits w (F₅ + 1 + 1) := hfit.of_le (by omega)
  have fF5' : Fits w (F₅ + 1) := hfit.of_le (by omega)
  wram_exec [hres₅', hfr₅', y₅one]
  -- all memory below `F₄` is unchanged since the respective phases
  have hfin : ∀ c, c < F₅ → (Function.update (Function.update y₅.mem F₅ 1) (F₅ + 1) F₄) c =
      y₅.mem c := fun c hc => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hPT : PStabW.time C N (S.map fa).length pts'.length = PStabW.time C N S.length pts'.length :=
    by rw [hScl]
  have hGT : GatherW.time ((pstabChain O (S.map fa) pts').gens.map Prod.snd).length ≤
      GatherW.time (N * N) := by unfold GatherW.time; omega
  refine ⟨by omega, ⟨fun i hi => ?_, ?_, ?_, by wram_simp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₅ i (by omega), g₅ i (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), k₄ i (by omega),
      g₄ i (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      k₃ i (by omega), g₃ i (by omega) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      k₂ i (by omega), g₂ i (by omega) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)), k₁ i (by omega),
      g₁ i (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
  · wram_simp [y₅one]
  · wram_simp
    rw [k₅ two (by simp), g₅ two (by simp) (by simp) (by simp), k₄ two (by simp),
      g₄ two (by simp) (by simp) (by simp) (by simp) (by simp), y₃two]
  · wram_simp
    rw [k₅ pV (by simp), g₅ pV (by simp) (by simp) (by simp), k₄ pV (by simp)]
    subst hx₄
    wram_simp
    refine (hV₃'.mono_mem fun c hc => ?_).mono (by omega)
    rw [hfin c (by omega), m₅ c (by omega), m₄ c hc]
  · wram_simp
    rw [k₅ resH (by simp)]
    subst hx₅
    wram_simp
    refine (hH₄'.mono_mem fun c hc => ?_).mono (by omega)
    rw [hfin c (by omega), m₅ c hc]
  · wram_simp
    refine ⟨by simp, by rw [Function.update_of_ne (by omega), Function.update_self]; rfl,
      fun k hk => ?_⟩
    simp only [List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [show F₅ + 1 + 0 = F₅ + 1 by omega, Function.update_self]
    refine (hI₅' _ fun c hc₁ hc₂ => ?_).mono (by omega)
    exact hfin c hc₂
  · wram_simp
    rw [k₅ resH (by simp)]
    subst hx₅
    wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hal]
    omega
  · wram_simp
    rw [m₅ c (by omega), m₄ c (by omega), m₃ c (by omega), m₂ c (by omega)]
    exact m₁ c hc

/-- **The invariant of the levels** after `i` levels (the representatives after the first
`|pts| - i` points), from the state `y₀` after the front (frontier `F₀`). -/
structure LvInv (C : MembershipCode O) (w : ℕ) {N d : ℕ} (S : List (GL (Fin d) ℤ))
    (fa : GL (Fin d) ℤ → Equiv.Perm (Fin N)) (pts' : List (Fin N)) (f F₀ A : ℕ)
    (y₀ : Data (32 + (178 + OrderW.bk C))) (i : ℕ) (y : Data (32 + (178 + OrderW.bk C))) :
    Prop where
  keep : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ kk → r ≠ st → r ≠ pK → r ≠ t →
    r ≠ a → r ≠ pL → r ≠ frontier → r ≠ ii → y.regs r = y₀.regs r
  ii_eq : y.regs ii = i
  i_le : i ≤ pts'.length
  reps : GLPairListAt w y.mem (y.regs pL) (RemRadF.repsFrom O S fa
    (pts'.take (pts'.length - i)) (pts'.drop (pts'.length - i))) (y.regs frontier)
  pL_ge : f ≤ y.regs pL
  lo : F₀ ≤ y.regs frontier
  hi : y.regs frontier ≤ F₀ + i * A
  mem_lo : ∀ c < F₀, y.mem c = y₀.mem c

set_option maxHeartbeats 16000000 in
/-- **One level.** -/
theorem level_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {N d L f F₀ P PV : ℕ}
    {S : List (GL (Fin d) ℤ)} {fa : GL (Fin d) ℤ → Equiv.Perm (Fin N)} {pts' : List (Fin N)}
    {y₀ : Data (32 + (178 + OrderW.bk C))}
    (hpSc : PermListAt w y₀.mem (y₀.regs pSc) (S.map fa) f) (hnn : y₀.regs nn = N)
    (hpts : y₀.regs pts = P) (hnp : y₀.regs np = pts'.length)
    (hP : WordsAt y₀.mem P (pts'.map Fin.val) f) (hdd : y₀.regs dd = d)
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hpV : y₀.regs pV = PV)
    (hV : GLPairListAt w y₀.mem PV (SLP.values S (pstabChain O (S.map fa) pts').prog) F₀)
    (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2) (hfF₀ : f ≤ F₀)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (F₀ + pts'.length * levelAlloc C N d L S.length pts'.length))
    (y : Data (32 + (178 + OrderW.bk C)))
    (hy : LvInv C w S fa pts' f F₀ (levelAlloc C N d L S.length pts'.length) y₀ (y.regs ii) y)
    (hlt : y.regs ii < pts'.length) :
    ∃ z, ExecWithin w (level C) y z (levelTime C N d L S.length pts'.length) ∧
      LvInv C w S fa pts' f F₀ (levelAlloc C N d L S.length pts'.length) y₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = pts'.length - 1 - i := ⟨_, rfl⟩
  have hkl : k < pts'.length := by omega
  have hk1 : pts'.length - i = k + 1 := by omega
  have hk2 : pts'.length - (i + 1) = k := by omega
  have kp := hy.keep
  have yr : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ kk → r ≠ st → r ≠ pK →
      r ≠ t → r ≠ a → r ≠ pL → r ≠ frontier → r ≠ ii → y.regs r = y₀.regs r := kp
  have ypSc : y.regs pSc = y₀.regs pSc := yr pSc (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have ynn : y.regs nn = N := by rw [yr nn (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), hnn]
  have ypts : y.regs pts = P := by rw [yr pts (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), hpts]
  have ynp : y.regs np = pts'.length := by rw [yr np (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp), hnp]
  have ydd : y.regs dd = d := by rw [yr dd (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), hdd]
  have ybeta : y.regs beta = radix w := by rw [yr beta (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have yhalf : y.regs half = w / 2 := by rw [yr half (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  have ypV : y.regs pV = PV := by rw [yr pV (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), hpV]
  have yone : y.regs one = 1 := by rw [yr one (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), hone]
  have ytwo : y.regs two = 2 := by rw [yr two (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), htwo]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ v, y.regs pL = v := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  rw [hF] at hlo hhi
  have hreps := hy.reps
  rw [hF, hPL, hk1] at hreps
  have hPLf : f ≤ PL := by rw [← hPL]; exact hy.pL_ge
  have hScl : (S.map fa).length = S.length := List.length_map _
  have hLA : levelAlloc C N d L S.length pts'.length = PStabW.alloc C N S.length pts'.length +
      (1 + N * N) + TransLevelW.alloc N d L ((N + 1) ^ pts'.length) := rfl
  have hiA : (i + 1) * levelAlloc C N d L S.length pts'.length ≤
      pts'.length * levelAlloc C N d L S.length pts'.length := Nat.mul_le_mul_right _ hlt
  have hexp : (i + 1) * levelAlloc C N d L S.length pts'.length =
      i * levelAlloc C N d L S.length pts'.length + levelAlloc C N d L S.length pts'.length := by
    ring
  have hPf := hP.1
  rw [List.length_map] at hPf
  have hpScf := hpSc.1
  have fnp : Fits w (pts'.length - i) := hfit.of_le (by omega)
  have fnp1 : Fits w (pts'.length - i - 1) := hfit.of_le (by omega)
  unfold level
  wram_exec [ynp, hi, ypSc, ynn, ybeta, yhalf, hF, ypts]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ kk → x₁.regs r = y.regs r := by
    intro r hr h₁'
    have n₁ : r ≠ cPS := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ cNn := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ cBeta := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ cHalf := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    have n₅ : r ≠ cFr := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₆ : r ≠ cPts := Fin.ne_of_val_ne (by show r.val ≠ 38; omega)
    have n₇ : r ≠ cNp := Fin.ne_of_val_ne (by show r.val ≠ 39; omega)
    subst hx₁
    wram_simp
  have hx₁kk : x₁.regs kk = k := by subst hx₁; wram_simp; omega
  have hmlo : ∀ c < f, y.mem c = y₀.mem c := fun c hc => hy.mem_lo c (by omega)
  have hAm := PStabW.alloc_mono C N S.length (show k ≤ pts'.length by omega)
  have hTm := PStabW.time_mono C N S.length (show k ≤ pts'.length by omega)
  -- the chain through the first `k` points
  wram_call (PStabW.exec C hw (x₁.comap (rbank C (h₁ C))) (N := N) (f := F) (P := P)
      (S := S.map fa) (βs := pts'.take k)
      (by show x₁.regs cFr = F; subst hx₁; wram_simp)
      (by show x₁.regs cNn = N; subst hx₁; wram_simp)
      (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs cPS) (S.map fa) F
          rw [em₁, show x₁.regs cPS = y₀.regs pSc by subst hx₁; wram_simp]
          exact (hpSc.mono_mem hmlo).mono (by omega))
      (by show x₁.regs cPts = P; subst hx₁; wram_simp)
      (by show x₁.regs cNp = (pts'.take k).length
          rw [List.length_take, Nat.min_eq_left (by omega)]; subst hx₁; wram_simp; omega)
      (by show WordsAt x₁.mem P _ F
          have hmt : (pts'.take k).map Fin.val = (pts'.map Fin.val).take k := by simp
          rw [em₁, hmt]
          exact ((wordsAt_take hP k).mono_mem hmlo).mono (by omega))
      (hfit.of_le (by rw [hScl, List.length_take, Nat.min_eq_left (by omega)]; omega)))
    renamed (rbank_injective C (h₁ C)) with y₁ ⟨⟨hst₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩,
      hout₁⟩
  rw [List.length_take, Nat.min_eq_left (by omega : k ≤ pts'.length)] at hhi₁
  obtain ⟨SK, hSK⟩ : ∃ v, y₁.regs cRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFr = v := ⟨_, rfl⟩
  have hst₁' : StabChainAt w y₁.mem SK (pstabChain O (S.map fa) (pts'.take k)) F₁ := by
    rw [← hSK, ← hF₁]; exact hst₁
  have hlo₁' : F ≤ SK := by rw [← hSK]; exact hlo₁
  have hhi₁' : F₁ ≤ F + PStabW.alloc C N S.length k := by rw [← hF₁, ← hScl]; exact hhi₁
  have k₁ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rbank_ne C (h₁ C) q r hr
  have m₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hSK3 := hst₁'.1
  have hidx := hst₁'.2.2.2.1
  have hperms := hst₁'.2.2.1
  have hpf := hperms.1
  have hgl : ((pstabChain O (S.map fa) (pts'.take k)).gens.map Prod.snd).length ≤ N * N := by
    rw [← StabChainAt.perms_length]; exact RemRadF.length_perms_pstabChain_le O _ _
  have hmLen : y₁.mem (y₁.mem (SK + 1)) =
      ((pstabChain O (S.map fa) (pts'.take k)).gens.map Prod.snd).length := by
    rw [hperms.2.1, StabChainAt.perms_length]
  have y₁pV : y₁.regs pV = PV := by rw [k₁ pV (by simp), g₁ pV (by simp) (by simp), ypV]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by simp), g₁ two (by simp) (by simp), ytwo]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), g₁ one (by simp) (by simp), yone]
  have fs1 : Fits w (SK + 1) := hfit.of_le (by omega)
  have fs2 : Fits w (SK + 2) := hfit.of_le (by omega)
  wram_exec [hSK, hF₁, y₁two, y₁one, hmLen, y₁pV]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ st → r ≠ frontier →
      r ≠ t → r ≠ a → x₂.regs r = y₁.regs r := by
    intro r hr h₁' h₂' h₃' h₄'
    have n₁ : r ≠ hPv := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ hPi := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ hN := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ hFr := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    subst hx₂
    wram_simp
  have hlt' : ∀ j ∈ (pstabChain O (S.map fa) (pts'.take k)).gens.map Prod.snd,
      j < (SLP.values S (pstabChain O (S.map fa) pts').prog).length := fun j hj => by
    rw [slpValues_length]
    have h1' := idx_lt_of_valid (PermGroup.valid_pstabChain O (S.map fa) (pts'.take k)) j hj
    obtain ⟨l, hl⟩ := pstabChain_prog_append O (S.map fa) (pts'.take k) (pts'.drop k)
    rw [List.take_append_drop] at hl
    rw [hl, List.length_append]
    omega
  have hVF₁ : GLPairListAt w x₂.mem PV (SLP.values S (pstabChain O (S.map fa) pts').prog) F₁ := by
    rw [em₂]
    refine (hV.mono_mem fun c hc => ?_).mono (by omega)
    rw [m₁ c (by omega), hy.mem_lo c hc]
  -- the generators of the level
  wram_call (GatherW.exec (x₂.comap (rbank C (h₄ C))) (d := d) (f := F₁)
      (V := SLP.values S (pstabChain O (S.map fa) pts').prog)
      (l := (pstabChain O (S.map fa) (pts'.take k)).gens.map Prod.snd)
      (by show x₂.regs hFr = F₁; subst hx₂; wram_simp)
      (by show GLPairListAt w x₂.mem (x₂.regs hPv) _ F₁
          rw [show x₂.regs hPv = PV by subst hx₂; wram_simp]; exact hVF₁)
      (by show WordsAt x₂.mem (x₂.regs hPi) _ F₁
          rw [em₂, show x₂.regs hPi = y₁.mem (SK + 2) by subst hx₂; wram_simp]
          exact hidx)
      (by show x₂.regs hN = _; subst hx₂; wram_simp)
      hlt' (hfit.of_le (by omega)))
    renamed (rbank_injective C (h₄ C)) with y₂ ⟨⟨hres₂, hK₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs hRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v,
      v = F₁ + 1 + ((pstabChain O (S.map fa) (pts'.take k)).gens.map Prod.snd).length := ⟨_, rfl⟩
  have hfr₂' : y₂.regs hFr = F₂ := by rw [hF₂]; exact hfr₂
  have hK₂' : GLPairListAt w y₂.mem F₁ (stabGensAt O S fa (pts'.take k)) F₂ := by
    rw [RemRadF.stabGensAt_take_eq, ← hfr₂']; exact hK₂
  have k₂ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => rbank_ne C (h₄ C) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have y₂st : y₂.regs st = SK := by rw [k₂ st (by simp)]; subst hx₂; wram_simp
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp), g₂ one (by simp) (by simp) (by simp) (by simp) (by simp), y₁one]
  have y₂kk : y₂.regs kk = k := by
    rw [k₂ kk (by simp), g₂ kk (by simp) (by simp) (by simp) (by simp) (by simp), k₁ kk (by simp),
      hx₁kk]
  have y₂pts : y₂.regs pts = P := by
    rw [k₂ pts (by simp), g₂ pts (by simp) (by simp) (by simp) (by simp) (by simp),
      k₁ pts (by simp), g₁ pts (by simp) (by simp), ypts]
  have hmP1 : y₂.mem (SK + 1) = y₁.mem (SK + 1) := m₂ _ (by omega)
  have hmPk : y₂.mem (P + k) = (pts'[k] : ℕ) := by
    rw [m₂ _ (by omega), m₁ _ (by omega), hy.mem_lo _ (by omega), hP.2 k (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  have fpk : Fits w (P + k) := hfit.of_le (by omega)
  wram_exec [hres₂', hfr₂', y₂st, y₂one, hmP1, y₂kk, y₂pts, hmPk]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → r ≠ pK → r ≠ frontier →
      r ≠ t → r ≠ a → x₃.regs r = y₂.regs r := by
    intro r hr h₁' h₂' h₃' h₄'
    have n₁ : r ≠ lPp := Fin.ne_of_val_ne (by show r.val ≠ 130; omega)
    have n₂ : r ≠ lNn := Fin.ne_of_val_ne (by show r.val ≠ 131; omega)
    have n₃ : r ≠ lBp := Fin.ne_of_val_ne (by show r.val ≠ 132; omega)
    have n₄ : r ≠ lPg := Fin.ne_of_val_ne (by show r.val ≠ 133; omega)
    have n₅ : r ≠ lDd := Fin.ne_of_val_ne (by show r.val ≠ 134; omega)
    have n₆ : r ≠ lBeta := Fin.ne_of_val_ne (by show r.val ≠ 135; omega)
    have n₇ : r ≠ lPl := Fin.ne_of_val_ne (by show r.val ≠ 136; omega)
    have n₈ : r ≠ lFr := Fin.ne_of_val_ne (by show r.val ≠ 137; omega)
    subst hx₃
    wram_simp
  have hLH : ∀ g ∈ Subgroup.closure {u | u ∈ stabGensAt O S fa (pts'.take k)}, ∀ r c,
      digitLen w (g.1 r c).natAbs ≤ L := fun g hg =>
    hL g (RemRadF.closure_stabGensAt_le O S fa _ hg)
  have hLL : ∀ t ∈ RemRadF.repsFrom O S fa (pts'.take (k + 1)) (pts'.drop (k + 1)), ∀ r c,
      digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L := fun t ht r c =>
    have hm := RemRadF.repsFrom_mem O S fa _ _ t ht
    ⟨hL t hm r c, hL _ (Subgroup.inv_mem _ hm) r c⟩
  have hRl : (RemRadF.repsFrom O S fa (pts'.take (k + 1)) (pts'.drop (k + 1))).length ≤
      (N + 1) ^ pts'.length := by
    have h1' := RemRadF.length_repsFrom_le O S fa (pts'.drop (k + 1)) (pts'.take (k + 1))
    have h2' : N ^ (pts'.drop (k + 1)).length ≤ (N + 1) ^ (pts'.drop (k + 1)).length :=
      Nat.pow_le_pow_left (by omega) _
    have h3' : (N + 1) ^ (pts'.drop (k + 1)).length ≤ (N + 1) ^ pts'.length :=
      Nat.pow_le_pow_right (by omega) (by simp)
    omega
  have hTA := TransLevelW.alloc_mono (N := N) (d := d) (L := L) hRl
  have hTT := TransLevelW.time_mono (N := N) (d := d) (L := L)
    (show (pstabChain O (S.map fa) (pts'.take k)).perms.length ≤ N * N from
      RemRadF.length_perms_pstabChain_le O _ _) hRl
  have hRL₃ : GLPairListAt w x₃.mem PL
      (RemRadF.repsFrom O S fa (pts'.take (k + 1)) (pts'.drop (k + 1))) F₂ := by
    rw [em₃]
    refine (hreps.mono_mem fun c hc => ?_).mono (by omega)
    rw [m₂ c (by omega), m₁ c hc]
  have x₃pl : x₃.regs lPl = PL := by
    subst hx₃; wram_simp
    rw [k₂ pL (by simp), g₂ pL (by simp) (by simp) (by simp) (by simp) (by simp),
      k₁ pL (by simp), g₁ pL (by simp) (by simp), hPL]
  -- the level of the transversal
  wram_call (TransLevelW.exec hw (x₃.comap (rbank C (h₅ C))) (N := N) (d := d) (L := L)
      (f := F₂) (ps := (pstabChain O (S.map fa) (pts'.take k)).perms) (β := pts'[k])
      (H := stabGensAt O S fa (pts'.take k))
      (Lp := RemRadF.repsFrom O S fa (pts'.take (k + 1)) (pts'.drop (k + 1)))
      (by show x₃.regs lFr = F₂; subst hx₃; wram_simp)
      (by show x₃.regs lNn = N; subst hx₃; wram_simp
          rw [k₂ nn (by simp), g₂ nn (by simp) (by simp) (by simp) (by simp) (by simp),
            k₁ nn (by simp), g₁ nn (by simp) (by simp), ynn])
      (by show x₃.regs lBp = (pts'[k] : ℕ); subst hx₃; wram_simp)
      (by show x₃.regs lDd = d; subst hx₃; wram_simp
          rw [k₂ dd (by simp), g₂ dd (by simp) (by simp) (by simp) (by simp) (by simp),
            k₁ dd (by simp), g₁ dd (by simp) (by simp), ydd])
      (by show x₃.regs lBeta = radix w; subst hx₃; wram_simp
          rw [k₂ beta (by simp), g₂ beta (by simp) (by simp) (by simp) (by simp) (by simp),
            k₁ beta (by simp), g₁ beta (by simp) (by simp), ybeta])
      (by show PermListAt w x₃.mem (x₃.regs lPp) _ F₂
          rw [em₃, show x₃.regs lPp = y₁.mem (SK + 1) by subst hx₃; wram_simp]
          exact (hperms.mono_mem fun c hc => m₂ c hc).mono (by omega))
      (by show GLPairListAt w x₃.mem (x₃.regs lPg) _ F₂
          rw [em₃, show x₃.regs lPg = F₁ by subst hx₃; wram_simp]; exact hK₂')
      (by show GLPairListAt w x₃.mem (x₃.regs lPl) _ F₂
          rw [x₃pl]; exact hRL₃)
      hLH hLL (hfit.of_le (by omega)))
    renamed (rbank_injective C (h₅ C)) with y₃ ⟨⟨hR₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, -⟩,
      hout₃⟩
  obtain ⟨R, hR⟩ : ∃ v, y₃.regs lRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs lFr = v := ⟨_, rfl⟩
  have hR₃' : GLPairListAt w y₃.mem R (RemRadF.repsFrom O S fa (pts'.take k) (pts'.drop k)) F₃ := by
    rw [RemRadF.repsFrom_take O S fa pts' hkl, ← hR, ← hF₃]; exact hR₃
  have hlo₃' : F₂ ≤ R := by rw [← hR]; exact hlo₃
  have hRF₃ := hR₃'.1
  have hhi₃' : F₃ ≤ F₂ + TransLevelW.alloc N d L
      (RemRadF.repsFrom O S fa (pts'.take (k + 1)) (pts'.drop (k + 1))).length := by
    rw [← hF₃]; exact hhi₃
  have k₃ : ∀ r : Fin (32 + (178 + OrderW.bk C)), r.val < 32 → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r fun q => rbank_ne C (h₅ C) q r hr
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have y₃ii : y₃.regs ii = i := by
    rw [k₃ ii (by simp), g₃ ii (by simp) (by simp) (by simp) (by simp) (by simp),
      k₂ ii (by simp), g₂ ii (by simp) (by simp) (by simp) (by simp) (by simp), k₁ ii (by simp),
      g₁ ii (by simp) (by simp), hi]
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by simp), g₃ one (by simp) (by simp) (by simp) (by simp) (by simp), y₂one]
  have fi1 : Fits w (i + 1) := hfit.of_le (by omega)
  have hGT : GatherW.time ((pstabChain O (S.map fa) (pts'.take k)).gens.map Prod.snd).length ≤
      GatherW.time (N * N) := by unfold GatherW.time; omega
  have hPT : PStabW.time C N (S.map fa).length (pts'.take k).length ≤
      PStabW.time C N S.length pts'.length := by
    rw [hScl, List.length_take, Nat.min_eq_left (by omega)]; exact hTm
  wram_exec [hR, hF₃, y₃ii, y₃one]
  refine ⟨by unfold levelTime; omega, ⟨fun r hr h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈' => ?_,
    by wram_simp, by omega, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₃ r hr, g₃ r hr h₃' h₇' h₄' h₅', k₂ r hr, g₂ r hr h₂' h₇' h₄' h₅', k₁ r hr,
      g₁ r hr h₁']
    exact kp r hr h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈'
  · wram_simp
    rw [hk2]
    exact hR₃'
  · wram_simp
    omega
  · wram_simp
    rw [m₃ c (by omega), m₂ c (by omega), m₁ c (by omega)]
    exact hy.mem_lo c hc

set_option maxHeartbeats 8000000 in
/-- **The generators of the pointwise stabilizer and the coset representatives** (refines
`stabGensAt O S f pts` and `cosetReps O S f pts` exactly, for any map `f` to permutations of
`Fin N`). For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the generators `S` of `GL_d(ℤ)`
at `pS` (`GLListAt`), their images `S.map f` at `pSc` (`PermListAt`), the points at `pts` (a word
array, their number in `np`), all below the frontier `f`, `N` in `nn`, `d` in `dd`, entries of the
generators within `2^b`, a digit bound `L` for the entries of every element of `⟨S⟩`, and
`f + alloc C N d L b |S| |pts|` fitting a word, the program writes `stabGensAt O S f pts` at the
address left in `resH` and `cosetReps O S f pts` at the address left in `resT` (`GLPairListAt`,
matrices with inverses), within `time C N d L b |S| |pts|` instructions. Memory below `f` and the
input registers are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + (178 + OrderW.bk C)))
    {N d L b f P : ℕ} {S : List (GL (Fin d) ℤ)} {fa : GL (Fin d) ℤ → Equiv.Perm (Fin N)}
    {pts' : List (Fin N)}
    (hf : x.regs frontier = f) (hnn : x.regs nn = N) (hdd : x.regs dd = d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLListAt w x.mem (x.regs pS) S f) (hSc : PermListAt w x.mem (x.regs pSc) (S.map fa) f)
    (hpts : x.regs pts = P) (hnp : x.regs np = pts'.length)
    (hP : WordsAt x.mem P (pts'.map Fin.val) f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C N d L b S.length pts'.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N d L b S.length pts'.length) ∧
      GLPairListAt w y.mem (y.regs resH) (stabGensAt O S fa pts') (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resT) (cosetReps O S fa pts') (y.regs frontier) ∧
      f ≤ y.regs resH ∧ f ≤ y.regs resT ∧
      y.regs frontier ≤ f + alloc C N d L b S.length pts'.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + (178 + OrderW.bk C)), i.val < 8 → y.regs i = x.regs i := by
  have hal : alloc C N d L b S.length pts'.length = frontAlloc C N d L b S.length pts'.length +
      pts'.length * levelAlloc C N d L S.length pts'.length := rfl
  obtain ⟨y₀, hy₀, hp₀⟩ := front_exec C hw x hf hnn hdd hbeta hhalf hS hSc hpts hnp hP hb hL
    (hfit.of_le (by omega))
  obtain ⟨F₀, hF₀⟩ : ∃ v, y₀.regs frontier = v := ⟨_, rfl⟩
  have kp₀ := hp₀.keep
  have hV₀ := hp₀.vals
  rw [hF₀] at hV₀
  have hlo₀ := hp₀.lo
  have hhi₀ := hp₀.hi
  rw [hF₀] at hlo₀ hhi₀
  have hI₀ : LvInv C w S fa pts' f F₀ (levelAlloc C N d L S.length pts'.length) y₀
      (y₀.regs ii) y₀ := by
    rw [hp₀.ii_eq]
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, hp₀.ii_eq, Nat.zero_le _, ?_, hp₀.pL_ge,
      by rw [hF₀], by rw [hF₀]; omega, fun _ _ => rfl⟩
    rw [Nat.sub_zero, RemRadF.repsFrom_length]
    exact hp₀.one_list
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := np)
    (body := level C) (N := pts'.length) (T := levelTime C N d L S.length pts'.length)
    (LvInv C w S fa pts' f F₀ (levelAlloc C N d L S.length pts'.length) y₀)
    (fun y hy => by
      rw [hy.keep np (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), kp₀ np (by simp), hnp])
    (fun y hy hlt => level_step C hw (by rw [kp₀ pSc (by simp)]; exact hSc.mono_mem hp₀.mem_lt)
      (by rw [kp₀ nn (by simp), hnn]) (by rw [kp₀ pts (by simp), hpts])
      (by rw [kp₀ np (by simp), hnp]) (hP.mono_mem hp₀.mem_lt)
      (by rw [kp₀ dd (by simp), hdd]) (by rw [kp₀ beta (by simp), hbeta])
      (by rw [kp₀ half (by simp), hhalf]) rfl hV₀ hp₀.one_eq hp₀.two_eq hlo₀ hL
      (hfit.of_le (by omega)) y hy hlt)
    (by rw [hp₀.ii_eq]; exact Nat.zero_le _) hI₀
  rw [hp₀.ii_eq, Nat.sub_zero] at hy₁
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  wram_exec
  have kp₁ := hI₁.keep
  have hreps := hI₁.reps
  rw [Nat.sub_self, List.take_zero, List.drop_zero, ← RemRadF.cosetReps_eq] at hreps
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun i hi => ?_⟩
  · wram_simp
    rw [kp₁ resH (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    have h := hp₀.gens
    rw [hF₀] at h
    exact (h.mono_mem hI₁.mem_lo).mono hI₁.lo
  · wram_simp
    exact hreps
  · wram_simp
    rw [kp₁ resH (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    exact hp₀.resH_ge
  · wram_simp
    exact hI₁.pL_ge
  · wram_simp
    have := hI₁.hi
    rw [hal]
    omega
  · wram_simp
    rw [hI₁.mem_lo c (by omega), hp₀.mem_lt c hc]
  · wram_simp
    rw [kp₁ i (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)), kp₀ i hi]

end ChainRepsW

end RadicalRemovalW

end SingleExponentialLIP.WordRAM
