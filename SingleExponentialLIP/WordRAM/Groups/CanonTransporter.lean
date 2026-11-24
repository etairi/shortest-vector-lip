import SingleExponentialLIP.WordRAM.Groups.TupleTransporter3
import SingleExponentialLIP.Algorithm.CanonTransporter

/-!
# Corollary 1, inner step, on the word RAM: conversions, orbit classes, labeling cosets, encoding

Word-RAM (Level W) counterpart of the first half of `Algorithm/CanonTransporter.lean`, the inner
step of the proof of **Corollary 1** (Section 4 of the paper): the transporter `J_{X→Y}` of two
record sets in a group `J = ⟨gens⟩ ≤ GL_d(ℤ)` acting faithfully on `Ω = Fin m`, computed by
canonical labeling ([SW19]). Every routine refines the Level-F function exactly (same output), in
the conventions of `docs/BIGNUM_BRIEF.md` (nothing written below the initial frontier, new data in
`[f, frontier)`, outputs may share input data below `f`), with explicit `time` and `alloc`.

## Representation

* Records `(c, z)`: `CanonTransW.RecordAt` (the color, then a pointer to the tuple as a
  `VecListAt`), lists of records `CanonTransW.RecordListAt` (the same bodies as `ShellCoW.RecordAt`,
  `ShellCoW.RecordListAt`, which this module may not import; reconcile when integrating).
* The generators of `J` are given twice, with inverses (`GLPairListAt`, for Lemma 11 and
  `SLPEvalGLW`) and as matrices (`GLListAt`, for `MatMemW`); the identity of `GL_d(ℤ)` with its
  inverse is an input (`GLPairAt`, computed once by `GLOneW`).
* Labeling cosets and encoded objects: `HFObjAt` (`WordRAM/OracleContracts.lean`).
* Index positions of records (`EncodeW.iposOf`: class index, color) as word pairs
  (`EncodeW.PairsAt`).

## Programs (each with `exec` and `exec_rename`)

* `ToPermJW` (`32 + (C.r + 52)` registers; `MatMemW`, then `SLPEvalPerm` or `PermOne`): `toPermJ`;
  `time C s d L m = MatMemW.time C s d L + SLPEvalPerm.time m (citedPolyBound C.c (3^d + s)) +
  PermOne.time m + 20`.
* `ToMatJW` (`32 + (C.r + 98)`; one call of the membership code, then `SLPEvalGLW` or `GLOneW`):
  `toMatJ`; `time C s m d L = citedPolyBound C.c (m + s) +
  SLPEvalGLW.time d L (citedPolyBound C.c (m + s)) + GLOneW.time d + 20`.
* `SameOrbitW` (`32 + TT`, `TT = 32 + (32 + (32 + (32 + (C.r + 178))))`; one `TupleTransW` call with
  `a = 1`): the flag `sameOrbit`; `time C d b s k = TupleTransW.time C d b (tupL d b) (s + 2 d²) k + 12`.
* `ClassRepW` (`32 + TT`): `classRep O Q gens (R.map Prod.snd) z`, as its index
  `T.findIdx (sameOrbit O Q gens z)` and the address of the representative tuple;
  `time C d b s k N = N (TupleTransW.time … k + 32) + 12`, `alloc = N · SameOrbitW.alloc C d b s k`.
* `LabelCosetW` (`32 + TT`; `TupleTransW`, then `ToPermJW` on the representative and on each of
  the at most `s + 2 d²` generators, `PermOne` in the empty case): the coset node of
  `labelCosetOf`; `time C d b s k m = TupleTransW.time … k + (S + 1)(ToPermJW.time C s d (isoL d b) m
  + 30) + PermOne.time m + 70` with `S = s + 2 d²`.
* `EncodeW` (`64 + (32 + TT)`; phases `front`, `mid`, `back`): `encodeIn O Q gens perms R X` for
  `X ⊆ R`. The index positions of the records of `R` and `X` (`idxPhase`, `ClassRepW`), the
  distinct positions (`dedupPhase`, `List.dedup` read from the left as `dedupSteps`), the atoms
  (`atomPhase`, `LabelCosetW`), the cell nodes of size `|X| + 2` (`cellLoop`), the distinguished
  coset node `λ ∘ ρ(J)` and the tuple node (`slotLoop`); `time = frontTime + midTime + backTime + 3`
  with `frontTime = (nR + nX)(ClassRepW.time C d b s K nR + 32) + 40`,
  `midTime = nR (14 nR + 22) + nX (LabelCosetW.time C d b s K m + 37) + 20`,
  `backTime = nR (18 nX + 24) + PermOne.time m + 40`, for `nR = |R|`, `nX = |X|` and tuples of at
  most `K` vectors.

All bounds are explicit compositions of the costs of `TupleTransW`, `MatMemW`, `SLPEvalPerm`,
`SLPEvalGLW` and the membership contract, hence polynomial in the record-set sizes, `m`, `d`, `3^d`,
`2^d`, `b`, the generator counts and `citedPolyBound C.c`.

## The hazard of cited outputs

Outputs of the membership code (programs) and of `TupleTransW` are consumed before any write into a
reserved cell. The two arrays reserved before routines that call the membership code (the
generator list of a labeling coset in `LabelCosetW`, the atom pointers in `EncodeW`) are filled
with the sentinel `2^w − 1` first; structures built before a write into such a cell survive it by
the footprint lemmas `permAt_congr_sent`, `permListAt_congr_sent`, `hfObjAt_congr_sent` (every cell
of a structure below a fitting frontier holds a value below the sentinel). All other nodes are
allocated after the calls whose outputs they hold, or at addresses computed in advance (the cell
nodes have fixed size `|X| + 2`).

## Level F

* `EncodeW.encodeIn_eq`: for `X ⊆ R`, under the hypotheses of Lemma 11, the encoding through index
  positions (positions of `R` = images of the distinct index positions, `posOf_eq_iff`,
  `classRep_eq_iff`; `dedup_map_of_injOn`); `EncodeW.atomOf_eq`; `dedupSteps_length`.
* `CanonTransW.mem_closure_of_tupleTransporter`, `length_le_of_tupleTransporter` (the outputs of
  Lemma 11 in `1 · ⟨gens⟩`).

## Not yet at Level W

`relabelObj`, `objEqTest`/`cosetEqTest` and `jTransporterF` (the canonization through
`CanonLabelingCode`, the comparison of canonical forms and the conversion back with `ToMatJW`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Monotonicity of the costs of the permutation routines -/

namespace CanonTransW

/-- `SLPEvalPerm.time` is monotone in the program length. -/
theorem slpEvalPerm_time_mono (N : ℕ) {L L' : ℕ} (h : L ≤ L') :
    SLPEvalPerm.time N L ≤ SLPEvalPerm.time N L' := by
  unfold SLPEvalPerm.time
  have := Nat.mul_le_mul_right (SLPEvalPerm.bodyTime N + 2) h
  omega

/-- `SLPEvalPerm.alloc` is monotone in the program length. -/
theorem slpEvalPerm_alloc_mono (N : ℕ) {L L' : ℕ} (h : L ≤ L') :
    SLPEvalPerm.alloc N L ≤ SLPEvalPerm.alloc N L' := by
  unfold SLPEvalPerm.alloc
  have := Nat.mul_le_mul_right (N + 1) h
  omega

/-- `1 < 2^w` for `w ≥ 2`. -/
theorem fits_one_of_two_le {w : ℕ} (hw : 2 ≤ w) : Fits w 1 := by
  unfold Fits
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The length of a program returned by `matMem` is within the membership contract's bound. -/
theorem length_le_of_matMem {O : Algorithm.MembershipOracle} (C : MembershipCode O) {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ} {P : Algorithm.SLP}
    (h : Algorithm.matMem O S g = some P) :
    P.length ≤ citedPolyBound C.c (3 ^ d + S.length) := by
  have := C.run_size _ _ P (by rw [← matMem_eq_run]; exact h)
  rwa [PruneW.permListsSize_singleton, List.length_map] at this

end CanonTransW

/-! ### Matrix to permutation: `toPermJ` -/

namespace ToPermJW

open Algorithm Algorithm.CanonTransporter

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the matrix generators `gens` (`GLListAt`; preserved). -/
abbrev pl : Fin (32 + (C.r + 52)) := ⟨0, by omega⟩
/-- The address of the matrix `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin (32 + (C.r + 52)) := ⟨1, by omega⟩
/-- The address of the permutation generators `perms` (`PermListAt`; preserved). -/
abbrev pp : Fin (32 + (C.r + 52)) := ⟨2, by omega⟩
/-- The degree `m` of the permutations (preserved). -/
abbrev nn : Fin (32 + (C.r + 52)) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (C.r + 52)) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (C.r + 52)) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (C.r + 52)) := ⟨6, by omega⟩
/-- Output: the address of `toPermJ O gens perms g` (`PermAt`). -/
abbrev res : Fin (32 + (C.r + 52)) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (C.r + 52)) := ⟨8, by omega⟩

/-- The bank of `MatMemW`. -/
abbrev mbank (C : MembershipCode O) : Fin (C.r + 52) → Fin (32 + (C.r + 52)) :=
  TwoAdicStepW.bank le_rfl
/-- Bank register `MatMemW.pl`. -/
abbrev mPl : Fin (32 + (C.r + 52)) := ⟨32 + (C.r + 42), by omega⟩
/-- Bank register `MatMemW.pg`. -/
abbrev mPg : Fin (32 + (C.r + 52)) := ⟨32 + (C.r + 43), by omega⟩
/-- Bank register `MatMemW.beta`. -/
abbrev mBeta : Fin (32 + (C.r + 52)) := ⟨32 + (C.r + 44), by omega⟩
/-- Bank register `MatMemW.half`. -/
abbrev mHalf : Fin (32 + (C.r + 52)) := ⟨32 + (C.r + 45), by omega⟩
/-- Bank register `MatMemW.frontier`. -/
abbrev mFr : Fin (32 + (C.r + 52)) := ⟨32 + (C.r + 46), by omega⟩
/-- Bank register `MatMemW.flag`. -/
abbrev mFlag : Fin (32 + (C.r + 52)) := ⟨32 + (C.r + 47), by omega⟩
/-- Bank register `MatMemW.res`. -/
abbrev mRes : Fin (32 + (C.r + 52)) := ⟨32 + (C.r + 48), by omega⟩

/-- The bank of `SLPEvalPerm`. -/
abbrev ebank (C : MembershipCode O) : Fin 34 → Fin (32 + (C.r + 52)) :=
  TwoAdicStepW.bank (by omega)
/-- Bank register `SLPEvalPerm.pg`. -/
abbrev ePg : Fin (32 + (C.r + 52)) := ⟨32 + 12, by omega⟩
/-- Bank register `SLPEvalPerm.pp`. -/
abbrev ePp : Fin (32 + (C.r + 52)) := ⟨32 + 13, by omega⟩
/-- Bank register `SLPEvalPerm.nn`. -/
abbrev eNn : Fin (32 + (C.r + 52)) := ⟨32 + 14, by omega⟩
/-- Bank register `SLPEvalPerm.frontier`. -/
abbrev eFr : Fin (32 + (C.r + 52)) := ⟨32 + 15, by omega⟩
/-- Bank register `SLPEvalPerm.res`. -/
abbrev eRes : Fin (32 + (C.r + 52)) := ⟨32 + 16, by omega⟩

/-- The bank of `PermOne`. -/
abbrev obank (C : MembershipCode O) : Fin 12 → Fin (32 + (C.r + 52)) :=
  TwoAdicStepW.bank (by omega)
/-- Bank register `PermOne.frontier`. -/
abbrev oFr : Fin (32 + (C.r + 52)) := ⟨32 + 2, by omega⟩
/-- Bank register `PermOne.res`. -/
abbrev oRes : Fin (32 + (C.r + 52)) := ⟨32 + 3, by omega⟩
/-- Bank register `PermOne.n`. -/
abbrev oN : Fin (32 + (C.r + 52)) := ⟨32 + 4, by omega⟩

/-- **`toPermJ`**: constructive membership of `g` in `⟨gens⟩` (`MatMemW`, one call of the
membership code on `M/3M`), then the program evaluated on `perms` (`SLPEvalPerm`), or the identity
(`PermOne`) if there is no program. -/
def program (C : MembershipCode O) : Code .standard (32 + (C.r + 52)) := ram[
  one ← #1; mPl ← pl; mPg ← pg; mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪(MatMemW.program C).rename (mbank C)⟫;
  frontier ← mFr;
  if mFlag = one then [
    ePg ← pp; ePp ← mRes; eNn ← nn; eFr ← frontier;
    ⟪SLPEvalPerm.program.rename (ebank C)⟫;
    res ← eRes; frontier ← eFr ]
  else [
    oFr ← frontier; oN ← nn;
    ⟪PermOne.program.rename (obank C)⟫;
    res ← oRes; frontier ← oFr ] ]

/-- The instruction bound for `s` generators of dimension `d` with entries of at most `L` digits
and permutations of degree `m`: the membership test, and the evaluation of a program of at most
`(C.c (3^d + s + 1))^C.c` instructions or the identity. -/
def time (C : MembershipCode O) (s d L m : ℕ) : ℕ :=
  MatMemW.time C s d L + SLPEvalPerm.time m (citedPolyBound C.c (3 ^ d + s)) + PermOne.time m + 20

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (s d m : ℕ) : ℕ :=
  MatMemW.alloc C s d + SLPEvalPerm.alloc m (citedPolyBound C.c (3 ^ d + s)) + PermOne.alloc m

/-- **Matrix to permutation on the word RAM** (refines `toPermJ`, the conversion of Lemma 10). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, matrix generators `gens` at `pl` (`GLListAt`), a
matrix `g` at `pg` (`IntMatTableAt`) and permutations `perms` of degree `m` at `pp`
(`PermListAt`), below the frontier `f`, `m` in `nn`, matrix entries of at most `L` digits, and
`f + alloc C |gens| d m` fitting a word, the program leaves in `res` the address of
`toPermJ O gens perms g` (`PermAt`; it may share an entry of `perms`), within
`time C |gens| d L m` instructions. New cells lie in `[f, frontier)`, memory below `f` and the
registers `pl`, `pg`, `pp`, `nn`, `beta`, `half` (those below `6`) are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + (C.r + 52)))
    {d m : ℕ} {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))}
    {g : GL (Fin d) ℤ} {f L : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hgens : GLListAt w x.mem (x.regs pl) gens f) (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hperms : PermListAt w x.mem (x.regs pp) perms f) (hn : x.regs nn = m)
    (hL : ∀ h ∈ gens, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hgL : ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc C gens.length d m)) :
    ∃ y, ExecWithin w (program C) x y (time C gens.length d L m) ∧
      PermAt w y.mem (y.regs res) (toPermJ O gens perms g) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C gens.length d m ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (C.r + 52)), r.val < 6 → y.regs r = x.regs r := by
  have hal : alloc C gens.length d m = MatMemW.alloc C gens.length d +
      SLPEvalPerm.alloc m (citedPolyBound C.c (3 ^ d + gens.length)) + PermOne.alloc m := rfl
  have hti : time C gens.length d L m = MatMemW.time C gens.length d L +
      SLPEvalPerm.time m (citedPolyBound C.c (3 ^ d + gens.length)) + PermOne.time m + 20 := rfl
  have h1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (C.r + 52)), r.val < 8 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ mPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ mPg := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ mBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ mHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ mFr := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  obtain ⟨y₁, hy₁, hfl₁, hlo₁, hhi₁, hmem₁, -, -, -, -, hout₁⟩ :=
    MatMemW.exec_rename C (mbank C) (TwoAdicStepW.bank_injective _) hw x₁ (S := gens) (g := g)
      (f := f) (L := L)
      (by show x₁.regs mBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs mHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs mFr = f; subst hx₁; wram_simp [hf])
      (by show GLListAt w x₁.mem (x₁.regs mPl) gens f
          rw [em₁, show x₁.regs mPl = x.regs pl by subst hx₁; wram_simp]; exact hgens)
      (by show IntMatTableAt w x₁.mem (x₁.regs mPg) g.1 f
          rw [em₁, show x₁.regs mPg = x.regs pg by subst hx₁; wram_simp]; exact hg)
      hL hgL (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hy₁ ?_
  have k₁ : ∀ r : Fin (32 + (C.r + 52)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun k => TwoAdicStepW.bank_ne _ k hr
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs mFr = F := ⟨_, rfl⟩
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + MatMemW.alloc C gens.length d := hF₁ ▸ hhi₁
  have y₁one : y₁.regs one = 1 := (k₁ one (by simp)).trans x₁one
  have y₁own : ∀ r : Fin (32 + (C.r + 52)), r.val < 8 → y₁.regs r = x.regs r :=
    fun r hr => (k₁ r (by omega)).trans (g₁ r hr)
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  cases hmm : matMem O gens g with
  | none =>
    have hfl : y₁.regs mFlag = 0 := by
      have := hfl₁
      rw [hmm] at this
      exact this
    wram_exec [hfl, y₁one, hF₁]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin (32 + (C.r + 52)), r.val < 6 → x₂.regs r = x.regs r := by
      intro r hr
      have n₁ : r ≠ oFr := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ oN := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      rw [← y₁own r (by omega)]
      subst hx₂
      wram_simp
    obtain ⟨y₂, hy₂, hres₂, hP₂, hhi₂, hmem₂, -, hout₂⟩ :=
      PermOne.exec_rename (obank C) (TwoAdicStepW.bank_injective _) x₂ (N := m) (f := F₁)
        (by show x₂.regs oFr = F₁; subst hx₂; wram_simp [hF₁])
        (by show x₂.regs oN = m; subst hx₂; wram_simp; rw [y₁own nn (by simp), hn])
        (hfit.of_le (by rw [hal]; omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ r : Fin (32 + (C.r + 52)), r.val < 32 → y₂.regs r = x₂.regs r :=
      fun r hr => hout₂ r fun k => TwoAdicStepW.bank_ne _ k hr
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs oFr = F := ⟨_, rfl⟩
    have hres₂' : y₂.regs oRes = F₁ := hres₂
    have hP₂' : PermAt w y₂.mem F₁ (1 : Equiv.Perm (Fin m)) F₂ := hF₂ ▸ hP₂
    have hhi₂' : F₂ ≤ F₁ + PermOne.alloc m := hF₂ ▸ hhi₂
    have hlo₂ : F₁ ≤ F₂ := by have := hP₂'.1; omega
    wram_exec [hres₂', hF₂]
    refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
      fun c hc => ?_, fun r hr => ?_⟩
    · wram_simp
      rw [toPermJ, hmm]
      exact hP₂'
    · wram_simp
      rw [hmem₂ c (by omega), em₂, hm₁ c hc]
    · have n₁ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [k₂ r (by omega), g₂ r hr]
  | some P =>
    have hfl : y₁.regs mFlag = 1 ∧ SLPAt y₁.mem (y₁.regs mRes) P F₁ := by
      have := hfl₁
      rw [hmm] at this
      exact ⟨this.1, hF₁ ▸ this.2⟩
    have hPlen := CanonTransW.length_le_of_matMem C hmm
    wram_exec [hfl.1, y₁one, hF₁]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin (32 + (C.r + 52)), r.val < 6 → x₂.regs r = x.regs r := by
      intro r hr
      have n₁ : r ≠ ePg := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ ePp := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ eNn := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ eFr := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      rw [← y₁own r (by omega)]
      subst hx₂
      wram_simp
    have hperms₁ : PermListAt w x₂.mem (x₂.regs ePg) perms F₁ := by
      have e : x₂.regs ePg = x.regs pp := by
        subst hx₂; wram_simp; rw [y₁own pp (by simp)]
      rw [e, em₂]
      exact (hperms.mono_mem hm₁).mono hlo₁'
    have hP₁ : SLPAt x₂.mem (x₂.regs ePp) P F₁ := by
      have e : x₂.regs ePp = y₁.regs mRes := by subst hx₂; wram_simp
      rw [e, em₂]
      exact hfl.2
    obtain ⟨y₂, hy₂, hP₂, -, hlo₂, hhi₂, hmem₂, -, -, -, hout₂⟩ :=
      SLPEvalPerm.exec_rename (ebank C) (TwoAdicStepW.bank_injective _) hw x₂ (N := m)
        (S := perms) (P := P) (f := F₁)
        (by show x₂.regs eFr = F₁; subst hx₂; wram_simp [hF₁])
        (by show x₂.regs eNn = m; subst hx₂; wram_simp; rw [y₁own nn (by simp), hn])
        hperms₁ hP₁
        (hfit.of_le (by
          have := CanonTransW.slpEvalPerm_alloc_mono m hPlen
          rw [hal]; omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ r : Fin (32 + (C.r + 52)), r.val < 32 → y₂.regs r = x₂.regs r :=
      fun r hr => hout₂ r fun k => TwoAdicStepW.bank_ne _ k hr
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs eFr = F := ⟨_, rfl⟩
    have hP₂' : PermAt w y₂.mem (y₂.regs eRes) (SLP.eval perms P) F₂ := hF₂ ▸ hP₂
    have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
    have hhi₂' : F₂ ≤ F₁ + SLPEvalPerm.alloc m P.length := hF₂ ▸ hhi₂
    have hta := CanonTransW.slpEvalPerm_time_mono m hPlen
    have haa := CanonTransW.slpEvalPerm_alloc_mono m hPlen
    wram_exec [hF₂]
    refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
      fun c hc => ?_, fun r hr => ?_⟩
    · wram_simp
      rw [show toPermJ O gens perms g = SLP.eval perms P by unfold toPermJ; rw [hmm]]
      exact hP₂'
    · wram_simp
      rw [hmem₂ c (by omega), em₂, hm₁ c hc]
    · have n₁ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [k₂ r (by omega), g₂ r hr]

/-- **`toPermJ` on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (32 + (C.r + 52)) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r')
    {d m : ℕ} {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))}
    {g : GL (Fin d) ℤ} {f L : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f)
    (hgens : GLListAt w x.mem (x.regs (gr pl)) gens f)
    (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hperms : PermListAt w x.mem (x.regs (gr pp)) perms f) (hn : x.regs (gr nn) = m)
    (hL : ∀ h ∈ gens, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hgL : ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc C gens.length d m)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C gens.length d L m) ∧
      PermAt w y.mem (y.regs (gr res)) (toPermJ O gens perms g) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C gens.length d m ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (C.r + 52)), r.val < 6 → y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hbeta hhalf hf hgens hg hperms hn hL hgL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end ToPermJW

/-! ### Permutation to matrix: `toMatJ` -/

namespace CanonTransW

/-- `SLPEvalGLW.time` is monotone in the program length. -/
theorem slpEvalGL_time_mono (d L : ℕ) {n n' : ℕ} (h : n ≤ n') :
    SLPEvalGLW.time d L n ≤ SLPEvalGLW.time d L n' := by
  unfold SLPEvalGLW.time
  have := Nat.mul_le_mul_right (SLPEvalGLW.bodyTime d L + 2) h
  omega

/-- `SLPEvalGLW.alloc` is monotone in the program length. -/
theorem slpEvalGL_alloc_mono (d L : ℕ) {n n' : ℕ} (h : n ≤ n') :
    SLPEvalGLW.alloc d L n ≤ SLPEvalGLW.alloc d L n' := by
  unfold SLPEvalGLW.alloc
  have := Nat.mul_le_mul_right (GLMulW.alloc d L) h
  omega

end CanonTransW

namespace ToMatJW

open Algorithm Algorithm.CanonTransporter TupleTransporterW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the permutation generators `perms` (`PermListAt`; preserved). -/
abbrev pp : Fin (32 + (C.r + 98)) := ⟨0, by omega⟩
/-- The address of the permutation `π` (`PermAt`; preserved). -/
abbrev pg : Fin (32 + (C.r + 98)) := ⟨1, by omega⟩
/-- The address of the matrix generators `gens` with inverses (`GLPairListAt`; preserved). -/
abbrev ph : Fin (32 + (C.r + 98)) := ⟨2, by omega⟩
/-- The dimension `d` (preserved). -/
abbrev dd : Fin (32 + (C.r + 98)) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (C.r + 98)) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (C.r + 98)) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (C.r + 98)) := ⟨6, by omega⟩
/-- Output: the address of `toMatJ O gens perms π` with its inverse (`GLPairAt`). -/
abbrev res : Fin (32 + (C.r + 98)) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (C.r + 98)) := ⟨8, by omega⟩
/-- The membership flag. -/
abbrev flag : Fin (32 + (C.r + 98)) := ⟨9, by omega⟩
/-- The address of the program. -/
abbrev t : Fin (32 + (C.r + 98)) := ⟨10, by omega⟩

/-- The bank of the membership code. -/
abbrev obank (C : MembershipCode O) : Fin C.r → Fin (32 + (C.r + 98)) :=
  TwoAdicStepW.bank (by omega)
/-- The oracle's generators register. -/
abbrev opS : Fin (32 + (C.r + 98)) := obank C C.pS
/-- The oracle's element register. -/
abbrev opg : Fin (32 + (C.r + 98)) := obank C C.pg
/-- The oracle's radix register. -/
abbrev obeta : Fin (32 + (C.r + 98)) := obank C C.beta
/-- The oracle's half-width register. -/
abbrev ohalf : Fin (32 + (C.r + 98)) := obank C C.half
/-- The oracle's frontier register. -/
abbrev ofr : Fin (32 + (C.r + 98)) := obank C C.frontier
/-- The oracle's flag register. -/
abbrev oflag : Fin (32 + (C.r + 98)) := obank C C.flag
/-- The oracle's result register. -/
abbrev ores : Fin (32 + (C.r + 98)) := obank C C.res

/-- The bank of `SLPEvalGLW`. -/
abbrev ebank (C : MembershipCode O) : Fin 98 → Fin (32 + (C.r + 98)) :=
  TwoAdicStepW.bank (by omega)
/-- Bank register `SLPEvalGLW.pg`. -/
abbrev ePg : Fin (32 + (C.r + 98)) := ⟨32 + 74, by omega⟩
/-- Bank register `SLPEvalGLW.pp`. -/
abbrev ePp : Fin (32 + (C.r + 98)) := ⟨32 + 75, by omega⟩
/-- Bank register `SLPEvalGLW.dd`. -/
abbrev eDd : Fin (32 + (C.r + 98)) := ⟨32 + 76, by omega⟩
/-- Bank register `SLPEvalGLW.beta`. -/
abbrev eBeta : Fin (32 + (C.r + 98)) := ⟨32 + 77, by omega⟩
/-- Bank register `SLPEvalGLW.frontier`. -/
abbrev eFr : Fin (32 + (C.r + 98)) := ⟨32 + 78, by omega⟩
/-- Bank register `SLPEvalGLW.res`. -/
abbrev eRes : Fin (32 + (C.r + 98)) := ⟨32 + 79, by omega⟩

/-- The bank of `GLOneW`. -/
abbrev gbank (C : MembershipCode O) : Fin 16 → Fin (32 + (C.r + 98)) :=
  TwoAdicStepW.bank (by omega)
/-- Bank register `GLOneW.dd`. -/
abbrev gDd : Fin (32 + (C.r + 98)) := ⟨32 + 0, by omega⟩
/-- Bank register `GLOneW.frontier`. -/
abbrev gFr : Fin (32 + (C.r + 98)) := ⟨32 + 1, by omega⟩
/-- Bank register `GLOneW.res`. -/
abbrev gRes : Fin (32 + (C.r + 98)) := ⟨32 + 2, by omega⟩

/-- **`toMatJ`**: one call of the membership code on `perms` and `π`; then the returned program
evaluated on the matrix generators (`SLPEvalGLW`), or the identity (`GLOneW`) if there is none. -/
def program (C : MembershipCode O) : Code .standard (32 + (C.r + 98)) := ram[
  one ← #1; opS ← pp; opg ← pg; obeta ← beta; ohalf ← half; ofr ← frontier;
  ⟪C.code.rename (obank C)⟫;
  flag ← oflag; t ← ores; frontier ← ofr;
  if flag = one then [
    ePg ← ph; ePp ← t; eDd ← dd; eBeta ← beta; eFr ← frontier;
    ⟪SLPEvalGLW.program.rename (ebank C)⟫;
    res ← eRes; frontier ← eFr ]
  else [
    gDd ← dd; gFr ← frontier;
    ⟪GLOneW.program.rename (gbank C)⟫;
    res ← gRes; frontier ← gFr ] ]

/-- The instruction bound for `s` permutation generators of degree `m`, dimension `d` and a digit
bound `L` on the elements of `⟨gens⟩`: one membership call, and the evaluation of a program of at
most `(C.c (m + s + 1))^C.c` instructions or the identity. -/
def time (C : MembershipCode O) (s m d L : ℕ) : ℕ :=
  citedPolyBound C.c (m + s) + SLPEvalGLW.time d L (citedPolyBound C.c (m + s)) +
    GLOneW.time d + 20

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (s m d L : ℕ) : ℕ :=
  citedPolyBound C.c (m + s) + SLPEvalGLW.alloc d L (citedPolyBound C.c (m + s)) +
    GLOneW.alloc d

/-- The oracle's role registers are distinct in the bank. -/
theorem roles_ne (C : MembershipCode O) :
    opS (C := C) ≠ opg ∧ opS (C := C) ≠ obeta ∧ opS (C := C) ≠ ohalf ∧ opS (C := C) ≠ ofr ∧
      opg (C := C) ≠ obeta ∧ opg (C := C) ≠ ohalf ∧ opg (C := C) ≠ ofr ∧
      obeta (C := C) ≠ ohalf ∧ obeta (C := C) ≠ ofr ∧ ohalf (C := C) ≠ ofr := by
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -, -⟩, ⟨n23, n24, n25, -, -⟩, ⟨n34, n35, -, -⟩,
    ⟨n45, -, -⟩, -, -⟩ := hnd
  have inj := TwoAdicStepW.bank_injective (M := C.r + 98) (k := C.r) (by omega)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- Own registers are outside the oracle's bank. -/
theorem own_ne_obank (C : MembershipCode O) {r : Fin (32 + (C.r + 98))} (hr : r.val < 32)
    (k : Fin C.r) : r ≠ obank C k :=
  fun h => TwoAdicStepW.bank_ne _ k hr h.symm

/-- **Permutation to matrix on the word RAM** (refines `toMatJ`, the conversion of Lemma 10).
For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, permutations `perms` of degree `m` at `pp`
(`PermListAt`), a permutation `π` at `pg` (`PermAt`) and the matrix generators `gens` with their
inverses at `ph` (`GLPairListAt`), below the frontier `f`, `d` in `dd`, a digit bound `L` on the
entries of all elements of `⟨gens⟩`, and `f + alloc C |perms| m d L` fitting a word, the program
leaves in `res` the address of `toMatJ O gens perms π` with its inverse (`GLPairAt`), within
`time C |perms| m d L` instructions: one call of the membership code, then `SLPEvalGLW` or
`GLOneW`. New cells lie in `[f, frontier)`, memory below `f` and the registers `pp`, `pg`, `ph`,
`dd`, `beta`, `half` (those below `6`) are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + (C.r + 98)))
    {d m : ℕ} {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))}
    {π : Equiv.Perm (Fin m)} {f L : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hperms : PermListAt w x.mem (x.regs pp) perms f) (hπ : PermAt w x.mem (x.regs pg) π f)
    (hgens : GLPairListAt w x.mem (x.regs ph) gens f) (hd : x.regs dd = d)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C perms.length m d L)) :
    ∃ y, ExecWithin w (program C) x y (time C perms.length m d L) ∧
      GLPairAt w y.mem (y.regs res) (toMatJ O gens perms π) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C perms.length m d L ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (C.r + 98)), r.val < 6 → y.regs r = x.regs r := by
  have hal : alloc C perms.length m d L = citedPolyBound C.c (m + perms.length) +
      SLPEvalGLW.alloc d L (citedPolyBound C.c (m + perms.length)) + GLOneW.alloc d := rfl
  have hti : time C perms.length m d L = citedPolyBound C.c (m + perms.length) +
      SLPEvalGLW.time d L (citedPolyBound C.c (m + perms.length)) + GLOneW.time d + 20 := rfl
  have h1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  have hsz : permListsSize [perms] = m + perms.length := PruneW.permListsSize_singleton perms
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ := roles_ne C
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (C.r + 98)), r.val < 8 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ := own_ne_obank C (r := r) (by omega) C.pS
    have n₂ := own_ne_obank C (r := r) (by omega) C.pg
    have n₃ := own_ne_obank C (r := r) (by omega) C.beta
    have n₄ := own_ne_obank C (r := r) (by omega) C.half
    have n₅ := own_ne_obank C (r := r) (by omega) C.frontier
    have n₆ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  have x₁one : x₁.regs one = 1 := by
    have n₁ := own_ne_obank C (r := one) (by simp) C.pS
    have n₂ := own_ne_obank C (r := one) (by simp) C.pg
    have n₃ := own_ne_obank C (r := one) (by simp) C.beta
    have n₄ := own_ne_obank C (r := one) (by simp) C.half
    have n₅ := own_ne_obank C (r := one) (by simp) C.frontier
    subst hx₁
    wram_simp
  have hS₁ : PermListAt w x₁.mem (x₁.regs opS) perms f := by
    have e : x₁.regs opS = x.regs pp := by
      subst hx₁; wram_simp [d12, d13, d14, d15]
    rw [e, em₁]; exact hperms
  have hπ₁ : PermAt w x₁.mem (x₁.regs opg) π f := by
    have e : x₁.regs opg = x.regs pg := by
      subst hx₁; wram_simp [d23, d24, d25]
    rw [e, em₁]; exact hπ
  obtain ⟨y₁, hy₁, hout₁, hlo₁, hhi₁, hmem₁, -, hframe₁⟩ :=
    C.exec_rename (TwoAdicStepW.bank_injective (M := C.r + 98) (k := C.r) (by omega)) x₁
      (σ := π) hw
      (by subst hx₁; wram_simp [d34, d35, hbeta])
      (by subst hx₁; wram_simp [d45, hhalf])
      (by subst hx₁; wram_simp [hf]) hS₁ hπ₁
      (hfit.of_le (by rw [hsz, hal]; omega))
  rw [hsz] at hy₁ hhi₁
  refine WP.of_execWithin hy₁ ?_
  simp only [Data.comap_regs, Data.comap_mem] at hout₁
  have k₁ : ∀ r : Fin (32 + (C.r + 98)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun k => TwoAdicStepW.bank_ne _ k hr
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs ofr = F := ⟨_, rfl⟩
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + citedPolyBound C.c (m + perms.length) := hF₁ ▸ hhi₁
  have y₁one : y₁.regs one = 1 := (k₁ one (by simp)).trans x₁one
  have y₁own : ∀ r : Fin (32 + (C.r + 98)), r.val < 8 → y₁.regs r = x.regs r :=
    fun r hr => (k₁ r (by omega)).trans (g₁ r hr)
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  cases hrun : O.run perms π with
  | none =>
    have hfl : y₁.regs oflag = 0 := by
      have := hout₁
      rw [hrun] at this
      exact this
    wram_exec [hfl, y₁one, hF₁]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin (32 + (C.r + 98)), r.val < 6 → x₂.regs r = x.regs r := by
      intro r hr
      have n₁ : r ≠ gDd := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ gFr := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ flag := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
      rw [← y₁own r (by omega)]
      subst hx₂
      wram_simp
    obtain ⟨y₂, hy₂, hres₂, hP₂, hfr₂, hmem₂, -, hout₂⟩ :=
      GLOneW.exec_rename (gbank C) (TwoAdicStepW.bank_injective _) hw x₂ (dim := d) (f := F₁)
        (by show x₂.regs gDd = d; subst hx₂; wram_simp; rw [y₁own dd (by simp), hd])
        (by show x₂.regs gFr = F₁; subst hx₂; wram_simp [hF₁])
        (hfit.of_le (by rw [hal]; omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ r : Fin (32 + (C.r + 98)), r.val < 32 → y₂.regs r = x₂.regs r :=
      fun r hr => hout₂ r fun k => TwoAdicStepW.bank_ne _ k hr
    have hres₂' : y₂.regs gRes = F₁ := hres₂
    have hfr₂' : y₂.regs gFr = F₁ + GLOneW.alloc d := hfr₂
    have hP₂' : GLPairAt w y₂.mem F₁ (1 : GL (Fin d) ℤ) (F₁ + GLOneW.alloc d) :=
      hP₂ y₂.mem fun _ _ _ => rfl
    wram_exec [hres₂', hfr₂']
    refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
      fun c hc => ?_, fun r hr => ?_⟩
    · wram_simp
      rw [show toMatJ O gens perms π = 1 by unfold toMatJ; rw [hrun]]
      exact hP₂'
    · wram_simp
      rw [hmem₂ c (by omega), em₂, hm₁ c hc]
    · have n₁ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [k₂ r (by omega), g₂ r hr]
  | some P =>
    have hfl : y₁.regs oflag = 1 ∧ SLPAt y₁.mem (y₁.regs ores) P F₁ := by
      have := hout₁
      rw [hrun] at this
      exact ⟨this.1, hF₁ ▸ this.2⟩
    have hPlen : P.length ≤ citedPolyBound C.c (m + perms.length) := by
      have := C.run_size perms π P hrun
      rwa [hsz] at this
    wram_exec [hfl.1, y₁one, hF₁]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin (32 + (C.r + 98)), r.val < 6 → x₂.regs r = x.regs r := by
      intro r hr
      have n₁ : r ≠ ePg := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ ePp := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ eDd := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ eBeta := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : r ≠ flag := Fin.ne_of_val_ne (by simp; omega)
      have n₈ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
      rw [← y₁own r (by omega)]
      subst hx₂
      wram_simp
    have hgens₁ : GLPairListAt w x₂.mem (x₂.regs ePg) gens F₁ := by
      have e : x₂.regs ePg = x.regs ph := by
        subst hx₂; wram_simp; rw [y₁own ph (by simp)]
      rw [e, em₂]
      exact (hgens.mono_mem hm₁).mono hlo₁'
    have hP₁ : SLPAt x₂.mem (x₂.regs ePp) P F₁ := by
      have e : x₂.regs ePp = y₁.regs ores := by subst hx₂; wram_simp
      rw [e, em₂]
      exact hfl.2
    obtain ⟨y₂, hy₂, hP₂, -, hlo₂, hhi₂, hmem₂, -, -, -, -, hout₂⟩ :=
      SLPEvalGLW.exec_rename (ebank C) (TwoAdicStepW.bank_injective _) hw x₂ (dim := d) (L := L)
        (S := gens) (P := P) (f := F₁)
        (by show x₂.regs eFr = F₁; subst hx₂; wram_simp [hF₁])
        (by show x₂.regs eDd = d; subst hx₂; wram_simp; rw [y₁own dd (by simp), hd])
        (by show x₂.regs eBeta = radix w; subst hx₂; wram_simp; rw [y₁own beta (by simp), hbeta])
        hgens₁ hP₁ hL
        (hfit.of_le (by
          have := CanonTransW.slpEvalGL_alloc_mono d L hPlen
          rw [hal]; omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ r : Fin (32 + (C.r + 98)), r.val < 32 → y₂.regs r = x₂.regs r :=
      fun r hr => hout₂ r fun k => TwoAdicStepW.bank_ne _ k hr
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs eFr = F := ⟨_, rfl⟩
    have hP₂' : GLPairAt w y₂.mem (y₂.regs eRes) (SLP.eval gens P) F₂ := hF₂ ▸ hP₂
    have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
    have hhi₂' : F₂ ≤ F₁ + SLPEvalGLW.alloc d L P.length := hF₂ ▸ hhi₂
    have hta := CanonTransW.slpEvalGL_time_mono d L hPlen
    have haa := CanonTransW.slpEvalGL_alloc_mono d L hPlen
    wram_exec [hF₂]
    refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
      fun c hc => ?_, fun r hr => ?_⟩
    · wram_simp
      rw [show toMatJ O gens perms π = SLP.eval gens P by unfold toMatJ; rw [hrun]]
      exact hP₂'
    · wram_simp
      rw [hmem₂ c (by omega), em₂, hm₁ c hc]
    · have n₁ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [k₂ r (by omega), g₂ r hr]

/-- **`toMatJ` on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (32 + (C.r + 98)) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r')
    {d m : ℕ} {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))}
    {π : Equiv.Perm (Fin m)} {f L : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f)
    (hperms : PermListAt w x.mem (x.regs (gr pp)) perms f)
    (hπ : PermAt w x.mem (x.regs (gr pg)) π f)
    (hgens : GLPairListAt w x.mem (x.regs (gr ph)) gens f) (hd : x.regs (gr dd) = d)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C perms.length m d L)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C perms.length m d L) ∧
      GLPairAt w y.mem (y.regs (gr res)) (toMatJ O gens perms π) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C perms.length m d L ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (C.r + 98)), r.val < 6 → y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hbeta hhalf hf hperms hπ hgens hd hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end ToMatJW

/-! ### Records -/

namespace CanonTransW

open Algorithm

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ} {d : ℕ}

/-- **A record** `(c, [x₁, …, x_k])` (a colored ordered tuple of rational vectors) at `q`: the
color `c` in the cell `q` and a pointer to the list of its vectors (`VecListAt`) in the cell
`q + 1`, all below `f`. (The same body as `ShellCoW.RecordAt`.) -/
def RecordAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {d : ℕ} (r : Record d) (f : ℕ) : Prop :=
  q + 1 < f ∧ m q = r.1 ∧ VecListAt w m (m (q + 1)) r.2.get f

/-- **A list of records** at `p`: the cell `p` holds the length and the cell `p + 1 + i` a
pointer to the record `L[i]` (`RecordAt`), all below `f`. (The same body as
`ShellCoW.RecordListAt`.) -/
def RecordListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {d : ℕ} (L : List (Record d)) (f : ℕ) : Prop :=
  p + L.length < f ∧ m p = L.length ∧
    ∀ (i : ℕ) (hi : i < L.length), RecordAt w m (m (p + 1 + i)) L[i] f

/-- **Frame.** A record below `f` stays valid when memory below `f` is unchanged. -/
theorem RecordAt.mono_mem {q : ℕ} {r : Record d} (h : RecordAt w m q r f)
    (hm : ∀ a < f, m' a = m a) : RecordAt w m' q r f := by
  obtain ⟨hq, hc, hv⟩ := h
  exact ⟨hq, by rw [hm q (by omega), hc], by rw [hm (q + 1) hq]; exact hv.mono_mem hm⟩

/-- Raising the bound keeps a record valid. -/
theorem RecordAt.mono {q : ℕ} {r : Record d} (h : RecordAt w m q r f) {f' : ℕ} (hf : f ≤ f') :
    RecordAt w m q r f' := by
  obtain ⟨hq, hc, hv, hk, hl, hV⟩ := h
  exact ⟨by omega, hc, by omega, hk, hl, fun j => RatVec.vecAt_mono (hV j) hf⟩

/-- **Frame.** A list of records below `f` stays valid when memory below `f` is unchanged. -/
theorem RecordListAt.mono_mem {p : ℕ} {L : List (Record d)} (h : RecordListAt w m p L f)
    (hm : ∀ a < f, m' a = m a) : RecordListAt w m' p L f := by
  obtain ⟨hp, hlen, hL⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hlen], fun i hi => ?_⟩
  rw [hm (p + 1 + i) (by omega)]
  exact (hL i hi).mono_mem hm

/-- Raising the bound keeps a list of records valid. -/
theorem RecordListAt.mono {p : ℕ} {L : List (Record d)} (h : RecordListAt w m p L f) {f' : ℕ}
    (hf : f ≤ f') : RecordListAt w m p L f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- Raising the bound keeps a list of vectors valid. -/
theorem vecListAt_mono {p n k : ℕ} {V : Fin n → Fin k → ℚ} (h : VecListAt w m p V f) {f' : ℕ}
    (hf : f ≤ f') : VecListAt w m p V f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun j => RatVec.vecAt_mono (h.2.2.2 j) hf⟩

/-- The tuple of the record `L[i]`, through the pointers. -/
theorem RecordListAt.tuple {p : ℕ} {L : List (Record d)} (h : RecordListAt w m p L f) {i : ℕ}
    (hi : i < L.length) : VecListAt w m (m (m (p + 1 + i) + 1)) (L[i].2).get f :=
  (h.2.2 i hi).2.2

/-- The color of the record `L[i]`, through the pointer. -/
theorem RecordListAt.color {p : ℕ} {L : List (Record d)} (h : RecordListAt w m p L f) {i : ℕ}
    (hi : i < L.length) : m (m (p + 1 + i)) = L[i].1 :=
  (h.2.2 i hi).2.1

/-- The record pointers lie below `f`. -/
theorem RecordListAt.ptr_lt {p : ℕ} {L : List (Record d)} (h : RecordListAt w m p L f) {i : ℕ}
    (hi : i < L.length) : m (p + 1 + i) + 1 < f :=
  (h.2.2 i hi).1

end CanonTransW

/-! ### The pairwise orbit test: `sameOrbit` -/

namespace SameOrbitW

open Algorithm Algorithm.CanonTransporter TupleTransporterW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the rows of `Q` (`VecListAt`; preserved). -/
abbrev pq : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨0, by omega⟩
/-- The address of the identity with its inverse (`GLPairAt`; preserved). -/
abbrev pone : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨1, by omega⟩
/-- The address of the generators with inverses (`GLPairListAt`; preserved). -/
abbrev ph : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨2, by omega⟩
/-- The address of the first tuple (`VecListAt`; preserved). -/
abbrev pz : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨3, by omega⟩
/-- The address of the second tuple (`VecListAt`; preserved). -/
abbrev pz' : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨7, by omega⟩
/-- Output: `1` if the tuples lie in one `J`-orbit, `0` otherwise. -/
abbrev flag : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨8, by omega⟩

/-- The bank of `TupleTransW`. -/
abbrev tbank (C : MembershipCode O) :
    Fin (32 + (32 + (32 + (32 + (C.r + 178))))) →
      Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) :=
  TwoAdicStepW.bank le_rfl
/-- Bank register `TupleTransW.pq`. -/
abbrev tPq : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨32, by omega⟩
/-- Bank register `TupleTransW.pa`. -/
abbrev tPa : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨33, by omega⟩
/-- Bank register `TupleTransW.ph`. -/
abbrev tPh : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨34, by omega⟩
/-- Bank register `TupleTransW.pxs`. -/
abbrev tPx : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨35, by omega⟩
/-- Bank register `TupleTransW.pys`. -/
abbrev tPy : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨36, by omega⟩
/-- Bank register `TupleTransW.beta`. -/
abbrev tBeta : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨37, by omega⟩
/-- Bank register `TupleTransW.half`. -/
abbrev tHalf : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨38, by omega⟩
/-- Bank register `TupleTransW.frontier`. -/
abbrev tFr : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨39, by omega⟩
/-- Bank register `TupleTransW.ok`. -/
abbrev tOk : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨40, by omega⟩

/-- **`sameOrbit`**: Lemma 11 (`TupleTransW`) from `z` to `z'` in the coset `1 · ⟨gens⟩`. -/
def program (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ram[
  tPq ← pq; tPa ← pone; tPh ← ph; tPx ← pz; tPy ← pz'; tBeta ← beta; tHalf ← half;
  tFr ← frontier;
  ⟪(TupleTransW.program C).rename (tbank C)⟫;
  flag ← tOk; frontier ← tFr ]

/-- The cells used by one transporter computation: `TupleTransW` at the digit bound `tupL d b`
and generator bound `s + 2 d²`, for tuples of length `k`. -/
def alloc (C : MembershipCode O) (d b s k : ℕ) : ℕ :=
  TupleTransW.alloc C d b (TupleTransW.tupL d b) (s + 2 * (d * d)) k

/-- The instruction bound. -/
def time (C : MembershipCode O) (d b s k : ℕ) : ℕ :=
  TupleTransW.time C d b (TupleTransW.tupL d b) (s + 2 * (d * d)) k + 12

/-- `sameOrbit` is the success of the transporter computation. -/
theorem sameOrbit_eq (O : MembershipOracle) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (z z' : List (Fin d → ℚ)) :
    sameOrbit O Q gens z z' = (tupleTransporter O Q 1 gens z z').isSome :=
  rfl

set_option maxRecDepth 4000 in
/-- **The pairwise orbit test on the word RAM** (refines `sameOrbit`, through Lemma 11). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the rows of a positive definite `Q` at `pq`, the
identity with its inverse at `pone`, generators `gens` (`Q`-isometries) with inverses at `ph` and
tuples `z`, `z'` at `pz`, `pz'`, below the frontier `f`, numerators and denominators of the entries
of `Q`, `z`, `z'` at most `2^b`, and `f + alloc C d b |gens| |z|` fitting a word, the program sets
`flag` to `1` if `sameOrbit O Q gens z z'` and to `0` otherwise, within `time C d b |gens| |z|`
instructions. Memory below `f` and the registers below `7` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {d b f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {z z' : List (Fin d → ℚ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hone : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgens : GLPairListAt w x.mem (x.regs ph) gens f)
    (hz : VecListAt w x.mem (x.regs pz) z.get f) (hz' : VecListAt w x.mem (x.regs pz') z'.get f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbz : ∀ v ∈ z, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbz' : ∀ v ∈ z', ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C d b gens.length z.length)) :
    ∃ y, ExecWithin w (program C) x y (time C d b gens.length z.length) ∧
      y.regs flag = (sameOrbit O Q gens z z').toNat ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C d b gens.length z.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 7 → y.regs r = x.regs r := by
  have hal : alloc C d b gens.length z.length =
      TupleTransW.alloc C d b (TupleTransW.tupL d b) (gens.length + 2 * (d * d)) z.length := rfl
  have hti : time C d b gens.length z.length =
      TupleTransW.time C d b (TupleTransW.tupL d b) (gens.length + 2 * (d * d)) z.length + 12 :=
    rfl
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 →
      x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ tPq := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ tPa := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ tPh := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ tPx := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ tPy := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ tBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ tHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ tFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, ⟨hout₁, hlo₁, hhi₁, hmem₁, -⟩, hframe₁⟩ :=
    ExecWithin.rename_post (TwoAdicStepW.bank_injective le_rfl)
      (TupleTransW.exec_isometry C hw (x₁.comap (tbank C)) (dim := d) (b := b) (f := f) (Q := Q)
        (a := 1) (H := gens) (xs := z) (ys := z')
        (by show x₁.regs tFr = f; subst hx₁; wram_simp [hf])
        (by show x₁.regs tBeta = radix w; subst hx₁; wram_simp [hbeta])
        (by show x₁.regs tHalf = w / 2; subst hx₁; wram_simp [hhalf])
        (by show VecListAt w x₁.mem (x₁.regs tPq) Q f
            rw [em₁]; subst hx₁; wram_simp; exact hQ)
        (by show GLPairAt w x₁.mem (x₁.regs tPa) (1 : GL (Fin d) ℤ) f
            rw [em₁]; subst hx₁; wram_simp; exact hone)
        (by show GLPairListAt w x₁.mem (x₁.regs tPh) gens f
            rw [em₁]; subst hx₁; wram_simp; exact hgens)
        (by show VecListAt w x₁.mem (x₁.regs tPx) z.get f
            rw [em₁]; subst hx₁; wram_simp; exact hz)
        (by show VecListAt w x₁.mem (x₁.regs tPy) z'.get f
            rw [em₁]; subst hx₁; wram_simp; exact hz')
        hQpd (isQIsometry_one' Q) hgQ hbQ hbz hbz' (hfit.of_le (by rw [hal])))
  refine WP.of_execWithin hy₁ ?_
  simp only [Data.comap_regs, Data.comap_mem] at hout₁ hlo₁ hhi₁ hmem₁
  have k₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 →
      y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun k => TwoAdicStepW.bank_ne _ k hr
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs tFr = F := ⟨_, rfl⟩
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + alloc C d b gens.length z.length := by rw [hal, ← hF₁]; exact hhi₁
  have hok : y₁.regs tOk = (sameOrbit O Q gens z z').toNat := by
    rw [sameOrbit_eq]
    cases ht : tupleTransporter O Q 1 gens z z' with
    | none =>
      have := hout₁
      rw [ht] at this
      exact this
    | some p =>
      have := hout₁
      rw [ht] at this
      exact this.1
  wram_exec [hok, hF₁]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, fun r hr => ?_⟩
  · wram_simp
  · wram_simp
    rw [hmem₁ c hc, em₁]
  · have n₁ : r ≠ flag := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [k₁ r (by omega), g₁ r (by omega)]

set_option maxRecDepth 4000 in
/-- **The pairwise orbit test on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ}
    (gr : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) → Fin r') (hgr : gr.Injective)
    (hw : 2 ≤ w) (x : Data r') {d b f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {z z' : List (Fin d → ℚ)}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hQ : VecListAt w x.mem (x.regs (gr pq)) Q f)
    (hone : GLPairAt w x.mem (x.regs (gr pone)) (1 : GL (Fin d) ℤ) f)
    (hgens : GLPairListAt w x.mem (x.regs (gr ph)) gens f)
    (hz : VecListAt w x.mem (x.regs (gr pz)) z.get f)
    (hz' : VecListAt w x.mem (x.regs (gr pz')) z'.get f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbz : ∀ v ∈ z, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbz' : ∀ v ∈ z', ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C d b gens.length z.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C d b gens.length z.length) ∧
      y.regs (gr flag) = (sameOrbit O Q gens z z').toNat ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C d b gens.length z.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 7 →
        y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hbeta hhalf hf hQ hone hgens hz hz' hQpd hgQ hbQ hbz hbz' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end SameOrbitW

/-! ### Class representatives: `classRep` -/

namespace ClassRepW

open Algorithm Algorithm.CanonTransporter TupleTransporterW CanonTransW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the rows of `Q` (`VecListAt`; preserved). -/
abbrev pq : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨0, by omega⟩
/-- The address of the identity with its inverse (`GLPairAt`; preserved). -/
abbrev pone : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨1, by omega⟩
/-- The address of the generators with inverses (`GLPairListAt`; preserved). -/
abbrev ph : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨2, by omega⟩
/-- The address of the records `R` (`RecordListAt`; preserved); `T = R.map Prod.snd`. -/
abbrev pR : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨3, by omega⟩
/-- The address of the tuple `z` (`VecListAt`; preserved). -/
abbrev pz : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨7, by omega⟩
/-- Output: the index `T.findIdx (sameOrbit O Q gens z)` of the representative. -/
abbrev idx : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨8, by omega⟩
/-- Output: the address of the representative `classRep O Q gens T z` (`VecListAt`). -/
abbrev res : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨9, by omega⟩
/-- `1` once the representative is found. -/
abbrev found : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨10, by omega⟩
/-- The loop index. -/
abbrev i : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨11, by omega⟩
/-- The number of records. -/
abbrev n : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨12, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨13, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨14, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨15, by omega⟩
/-- The address of the current tuple. -/
abbrev u : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨16, by omega⟩

/-- The bank of `TupleTransW`. -/
abbrev tbank (C : MembershipCode O) :
    Fin (32 + (32 + (32 + (32 + (C.r + 178))))) →
      Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) :=
  TwoAdicStepW.bank le_rfl
/-- Bank register `TupleTransW.pq`. -/
abbrev tPq : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨32, by omega⟩
/-- Bank register `TupleTransW.pa`. -/
abbrev tPa : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨33, by omega⟩
/-- Bank register `TupleTransW.ph`. -/
abbrev tPh : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨34, by omega⟩
/-- Bank register `TupleTransW.pxs`. -/
abbrev tPx : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨35, by omega⟩
/-- Bank register `TupleTransW.pys`. -/
abbrev tPy : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨36, by omega⟩
/-- Bank register `TupleTransW.beta`. -/
abbrev tBeta : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨37, by omega⟩
/-- Bank register `TupleTransW.half`. -/
abbrev tHalf : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨38, by omega⟩
/-- Bank register `TupleTransW.frontier`. -/
abbrev tFr : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨39, by omega⟩
/-- Bank register `TupleTransW.ok`. -/
abbrev tOk : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨40, by omega⟩

/-- Record `i`: while no representative is found, test `sameOrbit z T[i]` (`TupleTransW`) and
record the first success. -/
def body (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ram[
  if found = zero then [
    t ← pR + one; t ← t + i; t ← *t; t ← t + one; u ← *t;
    tPq ← pq; tPa ← pone; tPh ← ph; tPx ← pz; tPy ← u; tBeta ← beta; tHalf ← half;
    tFr ← frontier;
    ⟪(TupleTransW.program C).rename (tbank C)⟫;
    frontier ← tFr;
    if tOk = one then [ found ← one; idx ← i; res ← u ] else [ t ← t ] ]
  else [ t ← t ];
  i ← i + one ]

/-- All records. -/
def loop (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) :=
  .loop (.lt i n) (body C)

/-- **`classRep`**: the first record tuple in the orbit of `z`, or `z`. -/
def program (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ram[
  one ← #1; zero ← #0; found ← #0; i ← #0; n ← *pR; idx ← n; res ← pz; ⟪loop C⟫ ]

/-- The instruction bound of one record. -/
def bodyTime (C : MembershipCode O) (d b s k : ℕ) : ℕ :=
  TupleTransW.time C d b (TupleTransW.tupL d b) (s + 2 * (d * d)) k + 30

/-- The instruction bound for `N` records, `s` generators and `|z| = k`. -/
def time (C : MembershipCode O) (d b s k N : ℕ) : ℕ := N * (bodyTime C d b s k + 2) + 12

/-- The cells used: one transporter computation per record. -/
def alloc (C : MembershipCode O) (d b s k N : ℕ) : ℕ := N * SameOrbitW.alloc C d b s k

/-- The loop invariant after `j` records. -/
def Inv (C : MembershipCode O) (_w : ℕ)
    (x₀ : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ)) (R : List (Record d))
    (z : List (Fin d → ℚ)) (f A j : ℕ)
    (y : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) : Prop :=
  (∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 7 →
      y.regs r = x₀.regs r) ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs n = R.length ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + j * A ∧ (∀ c < f, y.mem c = x₀.mem c) ∧
    ((y.regs found = 1 ∧ y.regs idx < j ∧ ∃ hi : y.regs idx < R.length,
        sameOrbit O Q gens z R[y.regs idx].2 = true ∧
        (∀ k (hk : k < R.length), k < y.regs idx → sameOrbit O Q gens z R[k].2 = false) ∧
        y.regs res = x₀.mem (x₀.mem (x₀.regs pR + 1 + y.regs idx) + 1)) ∨
      (y.regs found = 0 ∧ (∀ k (hk : k < R.length), k < j → sameOrbit O Q gens z R[k].2 = false) ∧
        y.regs idx = R.length ∧ y.regs res = x₀.regs pz))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- One record. -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x₀ : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {d b f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {R : List (Record d)}
    {z : List (Fin d → ℚ)}
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hQ : VecListAt w x₀.mem (x₀.regs pq) Q f)
    (hone : GLPairAt w x₀.mem (x₀.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgens : GLPairListAt w x₀.mem (x₀.regs ph) gens f)
    (hR : RecordListAt w x₀.mem (x₀.regs pR) R f)
    (hz : VecListAt w x₀.mem (x₀.regs pz) z.get f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbz : ∀ v ∈ z, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C d b gens.length z.length R.length))
    (y : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))
    (hy : Inv C w x₀ Q gens R z f (SameOrbitW.alloc C d b gens.length z.length) (y.regs i) y)
    (hlt : y.regs i < R.length) :
    ∃ y', ExecWithin w (body C) y y' (bodyTime C d b gens.length z.length) ∧
      Inv C w x₀ Q gens R z f (SameOrbitW.alloc C d b gens.length z.length) (y.regs i + 1) y' ∧
      y'.regs i = y.regs i + 1 := by
  set A := SameOrbitW.alloc C d b gens.length z.length with hA
  have hal : alloc C d b gens.length z.length R.length = R.length * A := rfl
  obtain ⟨hreg, hone₁, hzero₁, hn₁, hlo, hhi, hmem, hcase⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hhi hcase hlt ⊢
  have hjA : (j + 1) * A ≤ R.length * A := Nat.mul_le_mul_right A (by omega)
  have hjA' : (j + 1) * A = j * A + A := by rw [Nat.succ_mul]
  have hRf := hR.1
  have h1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  rcases hcase with ⟨hfd, hidx, hrest⟩ | ⟨hfd, hnone, hidx, hres⟩
  · -- already found: skip
    have hfj : Fits w (j + 1) := hfit.of_le (by omega)
    unfold body
    wram_exec [hfd, hzero₁, hj, hone₁]
    refine ⟨by unfold bodyTime; omega, ?_, by wram_simp⟩
    refine ⟨fun r hr => ?_, by wram_simp [hone₁], by wram_simp [hzero₁], by wram_simp [hn₁],
      by wram_simp; omega, by wram_simp; rw [hjA']; omega, fun c hc => by wram_simp [hmem c hc],
      Or.inl ⟨by wram_simp [hfd], by wram_simp; omega, ?_⟩⟩
    · have n₁ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ i := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      exact hreg r hr
    · obtain ⟨hi', hso, hprev, hres⟩ := hrest
      have e₁ : (((y.set t (y.regs t)).set i (j + 1)).regs idx) = y.regs idx := by wram_simp
      have e₂ : (((y.set t (y.regs t)).set i (j + 1)).regs res) = y.regs res := by wram_simp
      rw [e₁, e₂]
      exact ⟨hi', hso, hprev, hres⟩
  · -- not found yet: test record `j`
    have hpR : y.regs pR = x₀.regs pR := hreg pR (by simp)
    have hrec : y.mem (x₀.regs pR + 1 + j) = x₀.mem (x₀.regs pR + 1 + j) := hmem _ (by omega)
    have hrecf := hR.ptr_lt hlt
    have htup : y.mem (x₀.mem (x₀.regs pR + 1 + j) + 1) =
        x₀.mem (x₀.mem (x₀.regs pR + 1 + j) + 1) := hmem _ hrecf
    have f1 : Fits w (x₀.regs pR + 1) := hfit.of_le (by omega)
    have f2 : Fits w (x₀.regs pR + 1 + j) := hfit.of_le (by omega)
    have f3 : Fits w (x₀.mem (x₀.regs pR + 1 + j) + 1) := hfit.of_le (by omega)
    have hfj : Fits w (j + 1) := hfit.of_le (by omega)
    set U := x₀.mem (x₀.mem (x₀.regs pR + 1 + j) + 1) with hU
    unfold body
    wram_exec [hfd, hzero₁, hpR, hone₁, hj, hrec, htup]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
    have g₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ t →
        r ≠ u → x₁.regs r = y.regs r := by
      intro r hr h₁ h₂
      have n₁ : r ≠ tPq := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ tPa := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ tPh := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ tPx := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ tPy := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ tBeta := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : r ≠ tHalf := Fin.ne_of_val_ne (by simp; omega)
      have n₈ : r ≠ tFr := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁
      wram_simp
    have x₁u : x₁.regs u = U := by subst hx₁; wram_simp
    have hmF : ∀ c < f, x₁.mem c = x₀.mem c := fun c hc => by rw [em₁, hmem c hc]
    have hRj : VecListAt w x₀.mem U (R[j].2).get f := hR.tuple hlt
    have hbj : ∀ v ∈ R[j].2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b :=
      hbR _ (List.getElem_mem hlt)
    obtain ⟨y₁, hy₁, ⟨hout₁, hlo₁, hhi₁, hmem₁, -⟩, hframe₁⟩ :=
      ExecWithin.rename_post (TwoAdicStepW.bank_injective le_rfl)
        (TupleTransW.exec_isometry C hw (x₁.comap (tbank C)) (dim := d) (b := b)
          (f := y.regs frontier) (Q := Q) (a := 1) (H := gens) (xs := z) (ys := R[j].2)
          (by show x₁.regs tFr = y.regs frontier; subst hx₁; wram_simp)
          (by show x₁.regs tBeta = radix w; subst hx₁; wram_simp [hreg beta (by simp), hbeta])
          (by show x₁.regs tHalf = w / 2; subst hx₁; wram_simp [hreg half (by simp), hhalf])
          (by show VecListAt w x₁.mem (x₁.regs tPq) Q (y.regs frontier)
              rw [em₁]; subst hx₁; wram_simp
              rw [hreg pq (by simp)]; exact CanonTransW.vecListAt_mono (hQ.mono_mem hmem) hlo)
          (by show GLPairAt w x₁.mem (x₁.regs tPa) (1 : GL (Fin d) ℤ) (y.regs frontier)
              rw [em₁]; subst hx₁; wram_simp
              rw [hreg pone (by simp)]; exact (hone.mono_mem hmem).mono hlo)
          (by show GLPairListAt w x₁.mem (x₁.regs tPh) gens (y.regs frontier)
              rw [em₁]; subst hx₁; wram_simp
              rw [hreg ph (by simp)]; exact (hgens.mono_mem hmem).mono hlo)
          (by show VecListAt w x₁.mem (x₁.regs tPx) z.get (y.regs frontier)
              rw [em₁]; subst hx₁; wram_simp
              rw [hreg pz (by simp)]; exact CanonTransW.vecListAt_mono (hz.mono_mem hmem) hlo)
          (by show VecListAt w x₁.mem (x₁.regs tPy) (R[j].2).get (y.regs frontier)
              rw [em₁]; subst hx₁; wram_simp
              exact CanonTransW.vecListAt_mono (hRj.mono_mem hmem) hlo)
          hQpd (isQIsometry_one' Q) hgQ hbQ hbz hbj
          (hfit.of_le (by rw [hal]; show y.regs frontier + A ≤ _; omega)))
    refine WP.of_execWithin hy₁ ?_
    simp only [Data.comap_regs, Data.comap_mem] at hout₁ hlo₁ hhi₁ hmem₁
    have k₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 →
        y₁.regs r = x₁.regs r :=
      fun r hr => hframe₁ r fun k => TwoAdicStepW.bank_ne _ k hr
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs tFr = F := ⟨_, rfl⟩
    have hlo₁' : y.regs frontier ≤ F₁ := hF₁ ▸ hlo₁
    have hhi₁' : F₁ ≤ y.regs frontier + A := by rw [hA, SameOrbitW.alloc, ← hF₁]; exact hhi₁
    have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), g₁ one (by simp) (by simp) (by simp), hone₁]
    have y₁i : y₁.regs i = j := by rw [k₁ i (by simp), g₁ i (by simp) (by simp) (by simp), hj]
    have y₁u : y₁.regs u = U := by rw [k₁ u (by simp), x₁u]
    have hti : bodyTime C d b gens.length z.length =
        TupleTransW.time C d b (TupleTransW.tupL d b) (gens.length + 2 * (d * d)) z.length + 30 :=
      rfl
    have y₁own : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ t →
        r ≠ u → y₁.regs r = y.regs r := fun r hr h₁ h₂ => (k₁ r hr).trans (g₁ r hr h₁ h₂)
    have hm₁ : ∀ c < f, y₁.mem c = x₀.mem c := fun c hc => by
      rw [hmem₁ c (by omega), hmF c hc]
    cases ht : tupleTransporter O Q 1 gens z R[j].2 with
    | none =>
      have hok : y₁.regs tOk = 0 := by
        have := hout₁
        rw [ht] at this
        exact this
      have hso : sameOrbit O Q gens z R[j].2 = false := by rw [SameOrbitW.sameOrbit_eq, ht]; rfl
      wram_exec [hok, y₁one, hF₁, y₁i]
      refine ⟨?_, by wram_simp⟩
      refine ⟨fun r hr => ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; rw [hjA']; omega,
        fun c hc => by wram_simp [hm₁ c hc], Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · have n₁ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
        have n₂ : r ≠ i := Fin.ne_of_val_ne (by simp; omega)
        have n₃ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
        wram_simp
        rw [y₁own r (by omega) (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega)), hreg r hr]
      · wram_simp
        rw [y₁own one (by simp) (by simp) (by simp), hone₁]
      · wram_simp
        rw [y₁own zero (by simp) (by simp) (by simp), hzero₁]
      · wram_simp
        rw [y₁own n (by simp) (by simp) (by simp), hn₁]
      · wram_simp
        rw [y₁own found (by simp) (by simp) (by simp), hfd]
      · intro k hk hkj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with hkj | rfl
        · exact hnone k hk hkj
        · exact hso
      · wram_simp
        rw [y₁own idx (by simp) (by simp) (by simp), hidx]
      · wram_simp
        rw [y₁own res (by simp) (by simp) (by simp), hres]
    | some p =>
      have hok : y₁.regs tOk = 1 := by
        have := hout₁
        rw [ht] at this
        exact this.1
      have hso : sameOrbit O Q gens z R[j].2 = true := by rw [SameOrbitW.sameOrbit_eq, ht]; rfl
      wram_exec [hok, y₁one, hF₁, y₁i, y₁u]
      refine ⟨?_, by wram_simp⟩
      refine ⟨fun r hr => ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; rw [hjA']; omega,
        fun c hc => by wram_simp [hm₁ c hc], Or.inl ⟨by wram_simp, by wram_simp; omega, ?_⟩⟩
      · have n₁ : r ≠ found := Fin.ne_of_val_ne (by simp; omega)
        have n₂ : r ≠ idx := Fin.ne_of_val_ne (by simp; omega)
        have n₃ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
        have n₄ : r ≠ i := Fin.ne_of_val_ne (by simp; omega)
        have n₅ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
        wram_simp
        rw [y₁own r (by omega) (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega)), hreg r hr]
      · wram_simp
        rw [y₁own one (by simp) (by simp) (by simp), hone₁]
      · wram_simp
        rw [y₁own zero (by simp) (by simp) (by simp), hzero₁]
      · wram_simp
        rw [y₁own n (by simp) (by simp) (by simp), hn₁]
      · have e : (((((y₁.set frontier F₁).set found 1).set idx j).set res U).set i (j + 1)).regs idx
            = j := by wram_simp
        rw [e]
        refine ⟨hlt, hso, fun k hk hkj => hnone k hk hkj, ?_⟩
        wram_simp
        exact hU

set_option maxRecDepth 4000 in
/-- **Class representatives on the word RAM** (refines `classRep`, with `T = R.map Prod.snd`).
For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the rows of a positive definite `Q` at `pq`,
the identity with its inverse at `pone`, generators `gens` (`Q`-isometries) with inverses at `ph`,
records `R` at `pR` (`RecordListAt`) and a tuple `z` at `pz`, below the frontier `f`, numerators
and denominators of the entries of `Q`, `z` and the tuples of `R` at most `2^b`, and
`f + alloc C d b |gens| |z| |R|` fitting a word, the program tests `sameOrbit z T[i]` for
`i = 0, 1, …` until the first success (`TupleTransW` each time) and leaves in `idx` the index
`T.findIdx (sameOrbit O Q gens z)` and in `res` the address of `classRep O Q gens T z` (the tuple of
the record `R[idx]`, or `z`), within `time C d b |gens| |z| |R|` instructions. Memory below `f`
and the registers below `7` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {d b f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {R : List (Record d)}
    {z : List (Fin d → ℚ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hone : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgens : GLPairListAt w x.mem (x.regs ph) gens f)
    (hR : RecordListAt w x.mem (x.regs pR) R f)
    (hz : VecListAt w x.mem (x.regs pz) z.get f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbz : ∀ v ∈ z, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C d b gens.length z.length R.length)) :
    ∃ y, ExecWithin w (program C) x y (time C d b gens.length z.length R.length) ∧
      y.regs idx = (R.map Prod.snd).findIdx (sameOrbit O Q gens z) ∧
      VecListAt w y.mem (y.regs res) (classRep O Q gens (R.map Prod.snd) z).get f ∧
      (y.regs idx < R.length → y.regs res = x.mem (x.mem (x.regs pR + 1 + y.regs idx) + 1)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C d b gens.length z.length R.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 7 → y.regs r = x.regs r := by
  set A := SameOrbitW.alloc C d b gens.length z.length with hA
  have hal : alloc C d b gens.length z.length R.length = R.length * A := rfl
  have h1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  have hRf := hR.1
  have hRl : x.mem (x.regs pR) = R.length := hR.2.1
  have fl : Fits w R.length := hfit.of_le (by omega)
  unfold program
  wram_exec [hRl]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hfr₀ : y₁.regs frontier = f := by subst hy₁; wram_simp [hf]
  have hI₁ : Inv C w y₁ Q gens R z f A (y₁.regs i) y₁ := by
    rw [hy₁i]
    refine ⟨fun r _ => rfl, by subst hy₁; wram_simp, by subst hy₁; wram_simp,
      by subst hy₁; wram_simp, by rw [hfr₀], by rw [hfr₀]; omega,
      fun c _ => rfl, Or.inr ⟨by subst hy₁; wram_simp, fun k _ hk => absurd hk (Nat.not_lt_zero k),
        by subst hy₁; wram_simp, by subst hy₁; wram_simp⟩⟩
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have r₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 8 →
      y₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ found := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ i := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ n := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ idx := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  have hfr₁ : y₁.regs frontier = f := (r₁ frontier (by simp)).trans hf
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := i) (limit := n) (N := R.length)
    (body := body C) (T := bodyTime C d b gens.length z.length)
    (fun j y => Inv C w y₁ Q gens R z f A j y) (fun y hy => hy.2.2.2.1)
    (fun y hy hlt => body_step C hw y₁ (by rw [r₁ beta (by simp)]; exact hbeta)
      (by rw [r₁ half (by simp)]; exact hhalf) (by rw [em₁, r₁ pq (by simp)]; exact hQ)
      (by rw [em₁, r₁ pone (by simp)]; exact hone) (by rw [em₁, r₁ ph (by simp)]; exact hgens)
      (by rw [em₁, r₁ pR (by simp)]; exact hR) (by rw [em₁, r₁ pz (by simp)]; exact hz)
      hQpd hgQ hbQ hbz hbR hfit y hy hlt)
    (by rw [hy₁i]; exact Nat.zero_le _) hI₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hreg₂, -, -, -, hlo₂, hhi₂, hmem₂, hcase₂⟩ := hI₂
  have hm₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have hpR₂ : y₁.regs pR = x.regs pR := r₁ pR (by simp)
  refine ⟨by unfold time; omega, ?_⟩
  have hmapl : (R.map Prod.snd).length = R.length := List.length_map _
  rcases hcase₂ with ⟨-, hidxl, hil, hso, hprev, hres⟩ | ⟨-, hnone, hidx, hres⟩
  · have hfi : (R.map Prod.snd).findIdx (sameOrbit O Q gens z) = y₂.regs idx := by
      rw [List.findIdx_eq (by rw [hmapl]; exact hil)]
      refine ⟨by rw [List.getElem_map]; exact hso, fun k hk => ?_⟩
      rw [List.getElem_map]
      exact hprev k (by omega) hk
    have hcr : classRep O Q gens (R.map Prod.snd) z = R[y₂.regs idx].2 := by
      unfold classRep
      rw [List.find?_eq_getElem?_findIdx, hfi, List.getElem?_eq_getElem (by rw [hmapl]; exact hil),
        Option.getD_some, List.getElem_map]
    refine ⟨hfi.symm, ?_, fun _ => by rw [hres, em₁, hpR₂], hlo₂, by rw [hal]; omega,
      hm₂, fun r hr => by rw [hreg₂ r hr, r₁ r (by omega)]⟩
    rw [hcr, hres, em₁, hpR₂]
    exact (hR.tuple hil).mono_mem hm₂
  · have hfi : (R.map Prod.snd).findIdx (sameOrbit O Q gens z) = R.length := by
      rw [← hmapl, List.findIdx_eq_length]
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
      rw [List.getElem_map]
      exact hnone k (by rw [hmapl] at hk; exact hk) (by rw [hmapl] at hk; exact hk)
    have hcr : classRep O Q gens (R.map Prod.snd) z = z := by
      unfold classRep
      rw [List.find?_eq_getElem?_findIdx, hfi, ← hmapl, List.getElem?_eq_none (le_refl _),
        Option.getD_none]
    refine ⟨by rw [hidx, hfi], ?_, fun h => absurd h (by omega), hlo₂, by rw [hal]; omega,
      hm₂, fun r hr => by rw [hreg₂ r hr, r₁ r (by omega)]⟩
    rw [hcr, hres, r₁ pz (by simp)]
    exact hz.mono_mem hm₂

set_option maxRecDepth 4000 in
/-- **Class representatives on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ}
    (gr : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) → Fin r') (hgr : gr.Injective)
    (hw : 2 ≤ w) (x : Data r') {d b f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {R : List (Record d)}
    {z : List (Fin d → ℚ)}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hQ : VecListAt w x.mem (x.regs (gr pq)) Q f)
    (hone : GLPairAt w x.mem (x.regs (gr pone)) (1 : GL (Fin d) ℤ) f)
    (hgens : GLPairListAt w x.mem (x.regs (gr ph)) gens f)
    (hR : RecordListAt w x.mem (x.regs (gr pR)) R f)
    (hz : VecListAt w x.mem (x.regs (gr pz)) z.get f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbz : ∀ v ∈ z, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C d b gens.length z.length R.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C d b gens.length z.length R.length) ∧
      y.regs (gr idx) = (R.map Prod.snd).findIdx (sameOrbit O Q gens z) ∧
      VecListAt w y.mem (y.regs (gr res)) (classRep O Q gens (R.map Prod.snd) z).get f ∧
      (y.regs (gr idx) < R.length →
        y.regs (gr res) = x.mem (x.mem (x.regs (gr pR) + 1 + y.regs (gr idx)) + 1)) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc C d b gens.length z.length R.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 7 →
        y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hbeta hhalf hf hQ hone hgens hR hz hQpd hgQ hbQ hbz hbR hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ClassRepW

/-! ### Sentinel-filled reservations and Level-F glue for the labeling cosets -/

namespace CanonTransW

open Algorithm Algorithm.CanonTransporter Pointwise

/-- Write the value of `v` at the next reserved cell `base + k`. -/
def fillBody {r : ℕ} (t base k v one : Fin r) : Code .standard r :=
  ram[ t ← base + k; *t ← v; k ← k + one ]

/-- Write the value of `v` at the reserved cells `base + k`, `k < n`. -/
def fill {r : ℕ} (t base k n v one : Fin r) : Code .standard r :=
  .loop (.lt k n) (fillBody t base k v one)

/-- **Filling reserved cells** (on any register file): the cells `D + i`, `i < len`, receive the
value of `v`; other cells and the registers other than `t`, `k` are unchanged. -/
theorem fill_exec {r w : ℕ} {t base k n v one : Fin r}
    (h₁ : t ≠ base) (h₂ : t ≠ k) (h₃ : t ≠ n) (h₄ : t ≠ v) (h₅ : t ≠ one)
    (h₆ : k ≠ base) (h₇ : k ≠ n) (h₈ : k ≠ v) (h₉ : k ≠ one)
    (y : Data r) {D len V : ℕ} (hd : y.regs base = D) (hv : y.regs v = V) (hn : y.regs n = len)
    (h1 : y.regs one = 1) (hk : y.regs k = 0) (hfit : Fits w (D + len)) :
    ∃ z, ExecWithin w (fill t base k n v one) y z (5 * len + 2) ∧
      (∀ i < len, z.mem (D + i) = V) ∧ (∀ a, (a < D ∨ D + len ≤ a) → z.mem a = y.mem a) ∧
      (∀ q, q ≠ t → q ≠ k → z.regs q = y.regs q) ∧ z.regs k = len := by
  have hbody : ∀ z : Data r, ((∀ i < z.regs k, z.mem (D + i) = V) ∧
      (∀ a, (a < D ∨ D + z.regs k ≤ a) → z.mem a = y.mem a) ∧
      ∀ q, q ≠ t → q ≠ k → z.regs q = y.regs q) → z.regs k < len →
      ∃ z', ExecWithin w (fillBody t base k v one) z z' 3 ∧
        ((∀ i < z.regs k + 1, z'.mem (D + i) = V) ∧
          (∀ a, (a < D ∨ D + (z.regs k + 1) ≤ a) → z'.mem a = y.mem a) ∧
          ∀ q, q ≠ t → q ≠ k → z'.regs q = y.regs q) ∧
        z'.regs k = z.regs k + 1 := by
    intro z hz hlt
    obtain ⟨hcp, hout, hregs⟩ := hz
    obtain ⟨j, hj⟩ : ∃ j, z.regs k = j := ⟨_, rfl⟩
    rw [hj] at hcp hout hlt ⊢
    have zd : z.regs base = D := (hregs base h₁.symm h₆.symm).trans hd
    have zv : z.regs v = V := (hregs v h₄.symm h₈.symm).trans hv
    have z1 : z.regs one = 1 := (hregs one h₅.symm h₉.symm).trans h1
    have f1 : Fits w (D + j) := hfit.of_le (by omega)
    have f2 : Fits w (j + 1) := hfit.of_le (by omega)
    unfold fillBody
    wram_exec [zd, hj, zv, z1, h₂, h₄.symm, h₅.symm, h₂.symm]
    refine ⟨⟨fun i hi => ?_, fun a ha => ?_, fun q hq₁ hq₂ => ?_⟩, by wram_simp [h₂.symm]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · wram_simp
        exact hcp i hi
      · wram_simp
    · wram_simp
      exact hout a (by omega)
    · wram_simp [hq₁, hq₂]
      exact hregs q hq₁ hq₂
  obtain ⟨z, hz, ⟨hcp, hout, hregs⟩, hzk⟩ := ExecWithin.loop_count (index := k) (limit := n)
    (body := fillBody t base k v one) (N := len) (T := 3)
    (fun j z => (∀ i < j, z.mem (D + i) = V) ∧
      (∀ a, (a < D ∨ D + j ≤ a) → z.mem a = y.mem a) ∧
      ∀ q, q ≠ t → q ≠ k → z.regs q = y.regs q)
    (fun z hz => (hz.2.2 n h₃.symm h₇.symm).trans hn) hbody
    (by rw [hk]; exact Nat.zero_le _)
    ⟨fun i hi => absurd hi (by rw [hk]; omega), fun a _ => rfl, fun q _ _ => rfl⟩
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by omega), hcp, hout, hregs, hzk⟩

/-- A write over a cell holding the sentinel `2^w - 1` keeps every cell holding a smaller value. -/
theorem update_of_sent {w : ℕ} {m : ℕ → ℕ} {c v : ℕ} (hc : m c = 2 ^ w - 1) :
    ∀ a, m a < 2 ^ w - 1 → Function.update m c v a = m a := fun a ha =>
  Function.update_of_ne (fun h => by rw [h, hc] at ha; omega) _ _

/-- **Footprint.** Every cell of a permutation below a fitting `F` holds a value below the
sentinel `2^w - 1`, so changing only cells holding at least the sentinel keeps it. -/
theorem permAt_congr_sent {w : ℕ} {m m' : ℕ → ℕ} {p F N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hF : Fits w F) (h : PermAt w m p σ F) (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) :
    PermAt w m' p σ F := by
  obtain ⟨hp, hN, hσ⟩ := h
  have hFw : F < 2 ^ w := hF
  refine ⟨hp, by rw [hm p (by rw [hN]; omega), hN], fun i => ?_⟩
  have hi : m (p + 1 + i) < 2 ^ w - 1 := by rw [hσ i]; have := (σ i).2; omega
  rw [hm _ hi, hσ i]

/-- **Footprint.** The same for a list of permutations. -/
theorem permListAt_congr_sent {w : ℕ} {m m' : ℕ → ℕ} {q F N : ℕ}
    {l : List (Equiv.Perm (Fin N))} (hF : Fits w F) (h : PermListAt w m q l F)
    (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : PermListAt w m' q l F := by
  obtain ⟨hq, hlen, hl⟩ := h
  have hFw : F < 2 ^ w := hF
  refine ⟨hq, by rw [hm q (by rw [hlen]; omega), hlen], fun k hk => ?_⟩
  have hP := hl k hk
  have hlt : m (q + 1 + k) < 2 ^ w - 1 := by have := hP.lt; omega
  rw [hm _ hlt]
  exact permAt_congr_sent hF hP hm

/-- The elements returned by `tupleTransporter` in `1 · ⟨gens⟩` lie in `⟨gens⟩`. -/
theorem mem_closure_of_tupleTransporter {O : MembershipOracle} {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {gens : List (GL (Fin d) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {z z₀ : List (Fin d → ℚ)}
    {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (hp : tupleTransporter O Q 1 gens z z₀ = some (a, H)) :
    a ∈ closureList gens ∧ ∀ x ∈ H, x ∈ closureList gens := by
  have hset := tupleTransporter_eq_some O hQ (isQIsometry_one' Q) hgens hp
  rw [one_smul] at hset
  have hmem : ∀ u, u ∈ a • (Subgroup.closure {x | x ∈ H} : Set (GL (Fin d) ℤ)) ↔
      u ∈ closureList gens ∧ tupAct u z = z₀ := by
    intro u
    rw [← hset]
    rfl
  have ha := (hmem a).1 (TwoAdic.mem_smul_closure_self a H)
  refine ⟨ha.1, fun x hx => ?_⟩
  have h1 := ((hmem (a * x)).1 (Set.smul_mem_smul_set (Subgroup.subset_closure hx))).1
  have h2 := (closureList gens).mul_mem ((closureList gens).inv_mem ha.1) h1
  rwa [inv_mul_cancel_left] at h2

/-- The number of generators returned by `tupleTransporter` in `1 · ⟨gens⟩`. -/
theorem length_le_of_tupleTransporter {O : MembershipOracle} {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {z z₀ : List (Fin d → ℚ)}
    {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (hp : tupleTransporter O Q 1 gens z z₀ = some (a, H)) :
    H.length ≤ gens.length + 2 * (d * d) := by
  by_cases hz : z = []
  · subst hz
    cases z₀ with
    | nil =>
      simp only [tupleTransporter, Option.some.injEq, Prod.mk.injEq] at hp
      rw [← hp.2]
      omega
    | cons _ _ => simp [tupleTransporter] at hp
  · exact (length_of_tupleTransporter_eq_some O z z₀ 1 gens a H hz hp).trans
      (VecTransporterW.log_le_add d gens.length)

/-- Digit bound for the elements of `⟨gens⟩` (`Q`-isometries), by Eq. (20). -/
theorem digitLen_le_of_mem_closure {w : ℕ} (hw : 2 ≤ w) {d b : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    {gens : List (GL (Fin d) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) {g : GL (Fin d) ℤ}
    (hg : g ∈ closureList gens) (r c : Fin d) :
    digitLen w (g.1 r c).natAbs ≤ VecTransporterW.isoL d b :=
  VecTransporterW.digitLen_le_isoL hw hQ hbQ g (closure_le_aut hgens hg) r c

end CanonTransW

/-! ### Labeling cosets: `labelCosetOf` -/

namespace LabelCosetW

open Algorithm Algorithm.CanonTransporter TupleTransporterW CanonTransW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the rows of `Q` (`VecListAt`; preserved). -/
abbrev pq : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨0, by omega⟩
/-- The address of the identity with its inverse (`GLPairAt`; preserved). -/
abbrev pone : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨1, by omega⟩
/-- The address of the matrix generators with inverses (`GLPairListAt`; preserved). -/
abbrev ph : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨2, by omega⟩
/-- The address of the matrix generators (`GLListAt`; preserved). -/
abbrev pl : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨3, by omega⟩
/-- The address of the permutation generators `perms` (`PermListAt`; preserved). -/
abbrev pp : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨4, by omega⟩
/-- The degree `m` (preserved). -/
abbrev nn : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨5, by omega⟩
/-- The address of the tuple `z` (`VecListAt`; preserved). -/
abbrev pz : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨6, by omega⟩
/-- The address of the representative `z₀` (`VecListAt`; preserved). -/
abbrev pz0 : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨7, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨8, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨9, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨10, by omega⟩
/-- Output: the address of the labeling coset node (`HFObjAt`). -/
abbrev res : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨12, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨13, by omega⟩
/-- The transporter flag. -/
abbrev ok : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨14, by omega⟩
/-- The address of the representative `a` (`GLPairAt`). -/
abbrev ra : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨15, by omega⟩
/-- The address of the generators `H` (`GLPairListAt`). -/
abbrev rh : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨16, by omega⟩
/-- The address of the permutation representative. -/
abbrev rho : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨17, by omega⟩
/-- The address of the list of permutation generators. -/
abbrev sl : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨18, by omega⟩
/-- The address of its first pointer cell. -/
abbrev sl1 : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨19, by omega⟩
/-- The number of generators. -/
abbrev k : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨20, by omega⟩
/-- The loop index. -/
abbrev i : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨21, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨22, by omega⟩
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨23, by omega⟩
/-- The address of the current matrix. -/
abbrev g : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨24, by omega⟩
/-- Scratch for the sentinel. -/
abbrev tmp : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨25, by omega⟩

/-- The bank of `TupleTransW`. -/
abbrev tbank (C : MembershipCode O) :
    Fin (32 + (32 + (32 + (32 + (C.r + 178))))) → Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) :=
  TwoAdicStepW.bank le_rfl
/-- The bank of `ToPermJW`. -/
abbrev jbank (C : MembershipCode O) : Fin (32 + (C.r + 52)) → Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) :=
  TwoAdicStepW.bank (by omega)
/-- The bank of `PermOne`. -/
abbrev obank (C : MembershipCode O) : Fin 12 → Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) :=
  TwoAdicStepW.bank (by omega)
/-- Bank register `TupleTransW.pq`. -/
abbrev tPq : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨32, by omega⟩
/-- Bank register `TupleTransW.pa`. -/
abbrev tPa : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨33, by omega⟩
/-- Bank register `TupleTransW.ph`. -/
abbrev tPh : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨34, by omega⟩
/-- Bank register `TupleTransW.pxs`. -/
abbrev tPx : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨35, by omega⟩
/-- Bank register `TupleTransW.pys`. -/
abbrev tPy : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨36, by omega⟩
/-- Bank register `TupleTransW.beta`. -/
abbrev tBeta : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨37, by omega⟩
/-- Bank register `TupleTransW.half`. -/
abbrev tHalf : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨38, by omega⟩
/-- Bank register `TupleTransW.frontier`. -/
abbrev tFr : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨39, by omega⟩
/-- Bank register `TupleTransW.ok`. -/
abbrev tOk : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨40, by omega⟩
/-- Bank register `TupleTransW.ra`. -/
abbrev tRa : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨41, by omega⟩
/-- Bank register `TupleTransW.rh`. -/
abbrev tRh : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨42, by omega⟩
/-- Bank register `ToPermJW.pl`. -/
abbrev jPl : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨32, by omega⟩
/-- Bank register `ToPermJW.pg`. -/
abbrev jPg : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨33, by omega⟩
/-- Bank register `ToPermJW.pp`. -/
abbrev jPp : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨34, by omega⟩
/-- Bank register `ToPermJW.nn`. -/
abbrev jNn : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨35, by omega⟩
/-- Bank register `ToPermJW.beta`. -/
abbrev jBeta : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨36, by omega⟩
/-- Bank register `ToPermJW.half`. -/
abbrev jHalf : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨37, by omega⟩
/-- Bank register `ToPermJW.frontier`. -/
abbrev jFr : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨38, by omega⟩
/-- Bank register `ToPermJW.res`. -/
abbrev jRes : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨39, by omega⟩
/-- Bank register `PermOne.frontier`. -/
abbrev oFr : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨34, by omega⟩
/-- Bank register `PermOne.res`. -/
abbrev oRes : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨35, by omega⟩
/-- Bank register `PermOne.n`. -/
abbrev oN : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ⟨36, by omega⟩

/-- Generator `i` of `H`: `toPermJ` of its matrix (`ToPermJW`), stored in the reserved cell. -/
def gensBody (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ram[
  t ← rh + one; t ← t + i; t ← *t; g ← *t;
  jPl ← pl; jPg ← g; jPp ← pp; jNn ← nn; jBeta ← beta; jHalf ← half; jFr ← frontier;
  ⟪(ToPermJW.program C).rename (jbank C)⟫;
  frontier ← jFr; t ← sl1 + i; *t ← jRes; i ← i + one ]

/-- All generators of `H`. -/
def gensLoop (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) :=
  .loop (.lt i k) (gensBody C)

/-- The transporter is `a ⟨H⟩`: `toPermJ a`, then the list `H.map toPermJ` in a reserved,
sentinel-filled array. -/
def someCase (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ram[
  g ← *ra;
  jPl ← pl; jPg ← g; jPp ← pp; jNn ← nn; jBeta ← beta; jHalf ← half; jFr ← frontier;
  ⟪(ToPermJW.program C).rename (jbank C)⟫;
  rho ← jRes; frontier ← jFr;
  k ← *rh; sl ← frontier; *sl ← k; sl1 ← sl + one; frontier ← sl1 + k;
  i ← #0; ⟪CanonTransW.fill t sl1 i k vv one⟫;
  i ← #0; ⟪gensLoop C⟫ ]

/-- The empty transporter: the identity and no generators. -/
def noneCase (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ram[
  oFr ← frontier; oN ← nn; ⟪PermOne.program.rename (obank C)⟫;
  rho ← oRes; frontier ← oFr;
  sl ← frontier; *sl ← zero; frontier ← sl + one ]

/-- **`labelCosetOf`**: compute the sentinel, the transporter from `z` to `z₀` in `1 · ⟨gens⟩`
(`TupleTransW`), convert it (`someCase`, `noneCase`), and write the coset node `[1, →ρ, →S]`. -/
def program (C : MembershipCode O) :
    Code .standard (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) := ram[
  one ← #1; zero ← #0; tmp ← width%; tmp ← tmp - one; vv ← one <<< tmp; vv ← vv - one;
  vv ← vv + vv; vv ← vv + one;
  tPq ← pq; tPa ← pone; tPh ← ph; tPx ← pz; tPy ← pz0; tBeta ← beta; tHalf ← half;
  tFr ← frontier;
  ⟪(TupleTransW.program C).rename (tbank C)⟫;
  frontier ← tFr; ok ← tOk; ra ← tRa; rh ← tRh;
  if ok = one then [ ⟪someCase C⟫ ] else [ ⟪noneCase C⟫ ];
  res ← frontier; *res ← one; t ← res + one; *t ← rho; t ← t + one; *t ← sl;
  frontier ← t + one ]

/-- The instruction bound of one generator. -/
def gensBodyTime (C : MembershipCode O) (s₀ d L m : ℕ) : ℕ := ToPermJW.time C s₀ d L m + 20

/-- The instruction bound of `someCase`, for `s₀` matrix generators of `J`, at most `s`
generators in `H`, digit bound `L` and degree `m`. -/
def someTime (C : MembershipCode O) (s₀ d L m s : ℕ) : ℕ :=
  (s + 1) * (ToPermJW.time C s₀ d L m + 30) + 30

/-- The cells of `someCase`. -/
def someAlloc (C : MembershipCode O) (s₀ d m s : ℕ) : ℕ := (s + 1) * (ToPermJW.alloc C s₀ d m + 1)

/-- The generator bound `s + 2 d²` of the transporters. -/
def gensBound (s d : ℕ) : ℕ := s + 2 * (d * d)

/-- The instruction bound, for dimension `d`, height `b`, `s` generators of `J`, tuples of length
`k` and degree `m`. -/
def time (C : MembershipCode O) (d b s k m : ℕ) : ℕ :=
  TupleTransW.time C d b (TupleTransW.tupL d b) (s + 2 * (d * d)) k +
    someTime C s d (VecTransporterW.isoL d b) m (gensBound s d) + PermOne.time m + 40

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (d b s k m : ℕ) : ℕ :=
  SameOrbitW.alloc C d b s k + someAlloc C s d m (gensBound s d) + PermOne.alloc m + 4

/-- The invariant of the generator loop after `j` generators, from the state `y₀` at its start;
`V` is the address of the list. -/
def GensInv (C : MembershipCode O) (w : ℕ)
    (y₀ : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {d m : ℕ}
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (H : List (GL (Fin d) ℤ))
    (V A j : ℕ) (y : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) : Prop :=
  (∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ frontier →
      r ≠ i → r ≠ t → r ≠ g → y.regs r = y₀.regs r) ∧
    V + 1 + H.length ≤ y.regs frontier ∧ y.regs frontier ≤ V + 1 + H.length + j * A ∧
    (∀ c < V + 1, y.mem c = y₀.mem c) ∧
    (∀ i' (hi' : i' < H.length), i' < j →
      PermAt w y.mem (y.mem (V + 1 + i')) (toPermJ O gens perms H[i']) (y.regs frontier)) ∧
    (∀ i', j ≤ i' → i' < H.length → y.mem (V + 1 + i') = 2 ^ w - 1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- One generator. -/
theorem gensBody_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y₀ : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {d m L F₀ V RH : ℕ}
    {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))} {H : List (GL (Fin d) ℤ)}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hone : y₀.regs one = 1) (hsl1 : y₀.regs sl1 = V + 1) (hrh : y₀.regs rh = RH)
    (hn : y₀.regs nn = m) (hF₀ : F₀ ≤ V)
    (hgl : GLListAt w y₀.mem (y₀.regs pl) gens F₀)
    (hperms : PermListAt w y₀.mem (y₀.regs pp) perms F₀)
    (hH : GLPairListAt w y₀.mem RH H F₀)
    (hL : ∀ g ∈ gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hHL : ∀ h ∈ H, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hfit : Fits w (V + 1 + H.length + H.length * ToPermJW.alloc C gens.length d m))
    (y : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))
    (hy : GensInv C w y₀ gens perms H V (ToPermJW.alloc C gens.length d m) (y.regs i) y)
    (hlt : y.regs i < H.length) :
    ∃ y', ExecWithin w (gensBody C) y y' (gensBodyTime C gens.length d L m) ∧
      GensInv C w y₀ gens perms H V (ToPermJW.alloc C gens.length d m) (y.regs i + 1) y' ∧
      y'.regs i = y.regs i + 1 := by
  set A := ToPermJW.alloc C gens.length d m with hA
  obtain ⟨hreg, hlo, hhi, hmem, hdone, hsent⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hhi hdone hsent hlt ⊢
  have hjA : (j + 1) * A ≤ H.length * A := Nat.mul_le_mul_right A (by omega)
  have hjA' : (j + 1) * A = j * A + A := by rw [Nat.succ_mul]
  have yrh : y.regs rh = RH := by rw [hreg rh (by simp) (by simp) (by simp) (by simp) (by simp), hrh]
  have yone : y.regs one = 1 := by
    rw [hreg one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have ysl1 : y.regs sl1 = V + 1 := by
    rw [hreg sl1 (by simp) (by simp) (by simp) (by simp) (by simp), hsl1]
  have hHf := hH.1
  have hP := hH.2.2 j hlt
  have hPf := hP.1
  have hG : IntMatTableAt w y₀.mem (y₀.mem (y₀.mem (RH + 1 + j))) H[j].1 F₀ := hP.2.1
  have hGf := TupleTransporterW.IntMatTableAt.addr_le hG
  have hrd₁ : y.mem (RH + 1 + j) = y₀.mem (RH + 1 + j) := hmem _ (by omega)
  have hrd₂ : y.mem (y₀.mem (RH + 1 + j)) = y₀.mem (y₀.mem (RH + 1 + j)) := hmem _ (by omega)
  have hFw : Fits w (V + 1 + H.length + H.length * A) := hfit
  have f1 : Fits w (RH + 1) := hfit.of_le (by omega)
  have f2 : Fits w (RH + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (V + 1 + j) := hfit.of_le (by omega)
  have f4 : Fits w (j + 1) := hfit.of_le (by omega)
  set Gp := y₀.mem (y₀.mem (RH + 1 + j)) with hGp
  unfold gensBody
  wram_exec [yrh, yone, hj, hrd₁, hrd₂]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ t →
      r ≠ g → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ jPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ jPg := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ jPp := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ jNn := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ jBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ jHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ jFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  have hmy : ∀ c < F₀, x₁.mem c = y₀.mem c := fun c hc => by rw [em₁, hmem c (by omega)]
  obtain ⟨y₁, hy₁, hP₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩ :=
    ToPermJW.exec_rename C (jbank C) (TwoAdicStepW.bank_injective _) hw x₁ (gens := gens)
      (perms := perms) (g := H[j]) (f := y.regs frontier) (L := L)
      (by show x₁.regs jBeta = radix w; subst hx₁; wram_simp
          rw [hreg beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta])
      (by show x₁.regs jHalf = w / 2; subst hx₁; wram_simp
          rw [hreg half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf])
      (by show x₁.regs jFr = y.regs frontier; subst hx₁; wram_simp)
      (by show GLListAt w x₁.mem (x₁.regs jPl) gens (y.regs frontier)
          have e : x₁.regs jPl = y₀.regs pl := by
            subst hx₁; wram_simp; rw [hreg pl (by simp) (by simp) (by simp) (by simp) (by simp)]
          rw [e]
          exact (hgl.mono_mem hmy).mono (by omega))
      (by show IntMatTableAt w x₁.mem (x₁.regs jPg) H[j].1 (y.regs frontier)
          have e : x₁.regs jPg = Gp := by subst hx₁; wram_simp
          rw [e]
          exact (hG.mono_mem hmy).mono (by omega))
      (by show PermListAt w x₁.mem (x₁.regs jPp) perms (y.regs frontier)
          have e : x₁.regs jPp = y₀.regs pp := by
            subst hx₁; wram_simp; rw [hreg pp (by simp) (by simp) (by simp) (by simp) (by simp)]
          rw [e]
          exact (hperms.mono_mem hmy).mono (by omega))
      (by show x₁.regs jNn = m; subst hx₁; wram_simp
          rw [hreg nn (by simp) (by simp) (by simp) (by simp) (by simp), hn])
      hL (hHL _ (List.getElem_mem hlt)) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  have k₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 →
      y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun k => TwoAdicStepW.bank_ne _ k hr
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs jFr = F := ⟨_, rfl⟩
  obtain ⟨Rp, hRp⟩ : ∃ p, y₁.regs jRes = p := ⟨_, rfl⟩
  have hP₁' : PermAt w y₁.mem Rp (toPermJ O gens perms H[j]) F₁ := by
    rw [← hRp, ← hF₁]; exact hP₁
  have hlo₁' : y.regs frontier ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ y.regs frontier + A := hF₁ ▸ hhi₁
  have hm₁ : ∀ c < y.regs frontier, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁sl1 : y₁.regs sl1 = V + 1 := by
    rw [k₁ sl1 (by simp), g₁ sl1 (by simp) (by simp) (by simp), ysl1]
  have y₁i : y₁.regs i = j := by rw [k₁ i (by simp), g₁ i (by simp) (by simp) (by simp), hj]
  have y₁one : y₁.regs one = 1 := by
    rw [k₁ one (by simp), g₁ one (by simp) (by simp) (by simp), yone]
  have hsj : y₁.mem (V + 1 + j) = 2 ^ w - 1 := by
    rw [hm₁ _ (by omega)]; exact hsent j le_rfl hlt
  have hFF : Fits w F₁ := hfit.of_le (by omega)
  have hcg := update_of_sent (v := Rp) hsj
  wram_exec [hF₁, y₁sl1, y₁i, hRp, y₁one]
  refine ⟨by unfold gensBodyTime; omega, ?_, by wram_simp⟩
  refine ⟨fun r hr h₁ h₂ h₃ h₄ => ?_, by wram_simp; omega, by wram_simp; rw [hjA']; omega,
    fun c hc => ?_, fun i' hi' hij => ?_, fun i' hij hi' => ?_⟩
  · wram_simp
    rw [k₁ r hr, g₁ r hr h₃ h₄, hreg r hr h₁ h₂ h₃ h₄]
  · wram_simp
    rw [hm₁ c (by omega), hmem c hc]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · wram_simp
      rw [hm₁ _ (by omega)]
      exact permAt_congr_sent hFF
        (((hdone i' hi' hij).mono_mem fun c hc => hm₁ c hc).mono hlo₁') hcg
    · wram_simp
      exact permAt_congr_sent hFF hP₁' hcg
  · wram_simp
    rw [hm₁ _ (by omega)]
    exact hsent i' (by omega) hi'


set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- **The nonempty case**: `toPermJ a` and the list `H.map toPermJ` (in a sentinel-filled
reserved array). -/
theorem someCase_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {d m L s F : ℕ}
    {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))} {a : GL (Fin d) ℤ}
    {H : List (GL (Fin d) ℤ)}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hfr : y.regs frontier = F)
    (hone : y.regs one = 1) (hvv : y.regs vv = 2 ^ w - 1)
    (hgl : GLListAt w y.mem (y.regs pl) gens F)
    (hperms : PermListAt w y.mem (y.regs pp) perms F) (hn : y.regs nn = m)
    (ha : GLPairAt w y.mem (y.regs ra) a F) (hH : GLPairListAt w y.mem (y.regs rh) H F)
    (hL : ∀ g ∈ gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (haL : ∀ i j, digitLen w (a.1 i j).natAbs ≤ L)
    (hHL : ∀ h ∈ H, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L) (hHs : H.length ≤ s)
    (hfit : Fits w (F + someAlloc C gens.length d m s)) :
    ∃ z, ExecWithin w (someCase C) y z (someTime C gens.length d L m s) ∧
      PermAt w z.mem (z.regs rho) (toPermJ O gens perms a) (z.regs frontier) ∧
      PermListAt w z.mem (z.regs sl) (H.map (toPermJ O gens perms)) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + someAlloc C gens.length d m s ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      (∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 10 →
        z.regs r = y.regs r) ∧ z.regs one = 1 := by
  set A := ToPermJW.alloc C gens.length d m with hA
  have hal : someAlloc C gens.length d m s = (s + 1) * (A + 1) := rfl
  have hst : someTime C gens.length d L m s = (s + 1) * (ToPermJW.time C gens.length d L m + 30) + 30 :=
    rfl
  have hHA : H.length * A ≤ s * A := Nat.mul_le_mul_right A hHs
  have hexp : (s + 1) * (A + 1) = s * A + s + A + 1 := by ring
  have hHT : H.length * (gensBodyTime C gens.length d L m + 2) ≤
      s * (ToPermJW.time C gens.length d L m + 22) := by
    unfold gensBodyTime
    exact Nat.mul_le_mul hHs le_rfl
  have hexpT : (s + 1) * (ToPermJW.time C gens.length d L m + 30) =
      s * (ToPermJW.time C gens.length d L m + 22) + 8 * s + ToPermJW.time C gens.length d L m + 30 :=
    by ring
  have h1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  have hG : IntMatTableAt w y.mem (y.mem (y.regs ra)) a.1 F := ha.2.1
  have hraf := ha.1
  obtain ⟨RH, hRH⟩ : ∃ p, y.regs rh = p := ⟨_, rfl⟩
  rw [hRH] at hH
  have hHf := hH.1
  have hHlen : y.mem RH = H.length := hH.2.1
  unfold someCase
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ g →
      x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ jPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ jPg := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ jPp := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ jNn := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ jBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ jHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ jFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hP₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩ :=
    ToPermJW.exec_rename C (jbank C) (TwoAdicStepW.bank_injective _) hw x₁ (gens := gens)
      (perms := perms) (g := a) (f := F) (L := L)
      (by show x₁.regs jBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs jHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs jFr = F; subst hx₁; wram_simp [hfr])
      (by show GLListAt w x₁.mem (x₁.regs jPl) gens F
          rw [em₁]; subst hx₁; wram_simp; exact hgl)
      (by show IntMatTableAt w x₁.mem (x₁.regs jPg) a.1 F
          rw [em₁]; subst hx₁; wram_simp; exact hG)
      (by show PermListAt w x₁.mem (x₁.regs jPp) perms F
          rw [em₁]; subst hx₁; wram_simp; exact hperms)
      (by show x₁.regs jNn = m; subst hx₁; wram_simp [hn])
      hL haL (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hy₁ ?_
  have k₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 →
      y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun k => TwoAdicStepW.bank_ne _ k hr
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs jFr = F' := ⟨_, rfl⟩
  obtain ⟨Rρ, hRρ⟩ : ∃ p, y₁.regs jRes = p := ⟨_, rfl⟩
  have hP₁' : PermAt w y₁.mem Rρ (toPermJ O gens perms a) F₁ := by rw [← hRρ, ← hF₁]; exact hP₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + A := hF₁ ▸ hhi₁
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁own : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ g →
      y₁.regs r = y.regs r := fun r hr h₁ => (k₁ r hr).trans (g₁ r hr h₁)
  have y₁rh : y₁.regs rh = RH := by rw [y₁own rh (by simp) (by simp), hRH]
  have y₁one : y₁.regs one = 1 := by rw [y₁own one (by simp) (by simp), hone]
  have hrhm : y₁.mem RH = H.length := by rw [hm₁ RH (by omega), hHlen]
  have fF₁ : Fits w (F₁ + 1) := hfit.of_le (by rw [hal]; omega)
  have fF₂ : Fits w (F₁ + 1 + H.length) := hfit.of_le (by rw [hal]; omega)
  wram_exec [hF₁, hRρ, y₁rh, hrhm, y₁one]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = Function.update y₁.mem F₁ H.length := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ g →
      r ≠ rho → r ≠ frontier → r ≠ k → r ≠ sl → r ≠ sl1 → r ≠ i → x₂.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [← y₁own r hr h₁]
    subst hx₂
    wram_simp
  have x₂sl1 : x₂.regs sl1 = F₁ + 1 := by subst hx₂; wram_simp
  have x₂vv : x₂.regs vv = 2 ^ w - 1 := by
    rw [g₂ vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hvv]
  have x₂k : x₂.regs k = H.length := by subst hx₂; wram_simp
  have x₂one : x₂.regs one = 1 := by
    rw [g₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hone]
  have x₂i : x₂.regs i = 0 := by subst hx₂; wram_simp
  obtain ⟨y₂, hy₂, hfill, hfout, hfregs, -⟩ :=
    CanonTransW.fill_exec (t := t) (base := sl1) (k := i) (n := k) (v := vv) (one := one)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) x₂ x₂sl1 x₂vv x₂k x₂one x₂i fF₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have r₃ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r ≠ i → r ≠ t →
      x₃.regs r = x₂.regs r := by
    intro r h₁ h₂
    rw [← hfregs r h₂ h₁]
    subst hx₃
    wram_simp
  have x₃i : x₃.regs i = 0 := by subst hx₃; wram_simp
  have hm₃F : ∀ c < F₁, x₃.mem c = y₁.mem c := by
    intro c hc
    rw [em₃, hfout c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega)]
  have hm₃ : ∀ c < F, x₃.mem c = y.mem c := fun c hc => by rw [hm₃F c (by omega), hm₁ c hc]
  have x₃rh : x₃.regs rh = RH := by
    rw [r₃ rh (by simp) (by simp),
      g₂ rh (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hRH]
  obtain ⟨y₃, hy₃, hI₃, -⟩ := ExecWithin.loop_count (index := i) (limit := k) (N := H.length)
    (body := gensBody C) (T := gensBodyTime C gens.length d L m)
    (fun j z => GensInv C w x₃ gens perms H F₁ A j z)
    (fun z hz => by
      rw [hz.1 k (by simp) (by simp) (by simp) (by simp) (by simp), r₃ k (by simp) (by simp), x₂k])
    (fun z hz hlt => gensBody_step C hw x₃ (F₀ := F) (V := F₁) (RH := RH) (L := L)
      (by rw [r₃ beta (by simp) (by simp), g₂ beta (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp), hbeta])
      (by rw [r₃ half (by simp) (by simp), g₂ half (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp), hhalf])
      (by rw [r₃ one (by simp) (by simp), x₂one])
      (by rw [r₃ sl1 (by simp) (by simp), x₂sl1]) x₃rh
      (by rw [r₃ nn (by simp) (by simp), g₂ nn (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp), hn]) hlo₁'
      (by rw [r₃ pl (by simp) (by simp), g₂ pl (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]; exact hgl.mono_mem hm₃)
      (by rw [r₃ pp (by simp) (by simp), g₂ pp (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]; exact hperms.mono_mem hm₃)
      (hH.mono_mem hm₃) hL hHL
      (hfit.of_le (by rw [hal, ← hA]; omega)) z hz hlt)
    (by rw [x₃i]; exact Nat.zero_le _)
    (by
      rw [x₃i]
      refine ⟨fun r _ _ _ _ _ => rfl, ?_, ?_, fun c _ => rfl,
        fun i' _ hi' => absurd hi' (Nat.not_lt_zero _), fun i' _ hi' => ?_⟩
      · rw [show x₃.regs frontier = F₁ + 1 + H.length by
          rw [r₃ frontier (by simp) (by simp)]; subst hx₂; wram_simp]
      · rw [show x₃.regs frontier = F₁ + 1 + H.length by
          rw [r₃ frontier (by simp) (by simp)]; subst hx₂; wram_simp]
        omega
      · rw [em₃]; exact hfill i' hi')
  rw [x₃i, Nat.sub_zero] at hy₃
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨hreg₃, hlo₃, hhi₃, hmem₃, hdone₃, -⟩ := hI₃
  have hm₄ : ∀ c < F₁, y₃.mem c = y₁.mem c := fun c hc => by
    rw [hmem₃ c (by omega), hm₃F c hc]
  have y₃rho : y₃.regs rho = Rρ := by
    rw [hreg₃ rho (by simp) (by simp) (by simp) (by simp) (by simp), r₃ rho (by simp) (by simp)]
    subst hx₂; wram_simp
  have y₃sl : y₃.regs sl = F₁ := by
    rw [hreg₃ sl (by simp) (by simp) (by simp) (by simp) (by simp), r₃ sl (by simp) (by simp)]
    subst hx₂; wram_simp
  have y₃one : y₃.regs one = 1 := by
    rw [hreg₃ one (by simp) (by simp) (by simp) (by simp) (by simp), r₃ one (by simp) (by simp),
      x₂one]
  have hlen₃ : y₃.mem F₁ = H.length := by
    rw [hmem₃ F₁ (by omega), em₃, hfout F₁ (Or.inl (by omega)), em₂, Function.update_self]
  refine ⟨by rw [hst]; omega, ?_, ?_, by omega, by rw [hal]; omega, fun c hc => ?_,
    fun r hr => ?_, y₃one⟩
  · rw [y₃rho]
    exact (hP₁'.mono_mem hm₄).mono (by omega)
  · rw [y₃sl]
    refine ⟨by rw [List.length_map]; omega, by rw [hlen₃, List.length_map], fun j hj => ?_⟩
    rw [List.length_map] at hj
    rw [List.getElem_map]
    exact hdone₃ j hj hj
  · rw [hm₄ c (by omega), hm₁ c hc]
  · rw [hreg₃ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      r₃ r (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      g₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))]


set_option maxRecDepth 4000 in
/-- **The empty case**: the identity and the empty list. -/
theorem noneCase_exec (C : MembershipCode O) {w : ℕ}
    (y : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {m F : ℕ}
    (hfr : y.regs frontier = F) (hn : y.regs nn = m) (hzero : y.regs zero = 0)
    (hone : y.regs one = 1) (hfit : Fits w (F + (PermOne.alloc m + 1))) :
    ∃ z, ExecWithin w (noneCase C) y z (PermOne.time m + 7) ∧
      PermAt w z.mem (z.regs rho) (1 : Equiv.Perm (Fin m)) (z.regs frontier) ∧
      PermListAt w z.mem (z.regs sl) ([] : List (Equiv.Perm (Fin m))) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + (PermOne.alloc m + 1) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      (∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ rho →
        r ≠ sl → r ≠ frontier → z.regs r = y.regs r) := by
  unfold noneCase
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  obtain ⟨y₁, hy₁, hres₁, hP₁, hhi₁, hmem₁, -, hout₁⟩ :=
    PermOne.exec_rename (obank C) (TwoAdicStepW.bank_injective _) x₁ (N := m) (f := F)
      (by show x₁.regs oFr = F; subst hx₁; wram_simp [hfr])
      (by show x₁.regs oN = m; subst hx₁; wram_simp [hn])
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  have k₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 →
      y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun k => TwoAdicStepW.bank_ne _ k hr
  have g₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 →
      x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ oFr := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ oN := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs oFr = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs oRes = F := hres₁
  have hP₁' : PermAt w y₁.mem F (1 : Equiv.Perm (Fin m)) F₁ := hF₁ ▸ hP₁
  have hhi₁' : F₁ ≤ F + PermOne.alloc m := hF₁ ▸ hhi₁
  have hlo₁ : F + 1 + m ≤ F₁ := hP₁'.1
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by simp), g₁ zero (by simp), hzero]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), g₁ one (by simp), hone]
  have fF : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have fF' : Fits w F₁ := hfit.of_le (by omega)
  wram_exec [hres₁', hF₁, y₁zero, y₁one]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ => ?_⟩
  · wram_simp
    refine (hP₁'.mono_mem fun a ha => ?_).mono (by omega)
    rw [Function.update_of_ne (by omega)]
  · wram_simp
    exact ⟨by simp, by simp, fun k hk => absurd hk (by simp)⟩
  · wram_simp
    rw [hmem₁ c hc, em₁]
  · wram_simp
    rw [k₁ r hr, g₁ r hr]

/-- **`labelCosetOf` in memory**: case analysis of the coset node. -/
theorem labelCosetOf_eq_of_none {O : MembershipOracle} {d m : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))} {z z₀ : List (Fin d → ℚ)}
    (h : tupleTransporter O Q 1 gens z z₀ = none) :
    labelCosetOf O Q gens perms z z₀ = (1, []) := by
  unfold labelCosetOf
  rw [h]

/-- `labelCosetOf` when the transporter is `a ⟨H⟩`. -/
theorem labelCosetOf_eq_of_some {O : MembershipOracle} {d m : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))} {z z₀ : List (Fin d → ℚ)}
    {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (h : tupleTransporter O Q 1 gens z z₀ = some (a, H)) :
    labelCosetOf O Q gens perms z z₀ = (toPermJ O gens perms a, H.map (toPermJ O gens perms)) := by
  unfold labelCosetOf
  rw [h]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- **Labeling cosets on the word RAM** (refines `labelCosetOf`; the atoms of the encoding of
Corollary 1). For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the rows of a positive definite
`Q` at `pq`, the identity with its inverse at `pone`, the generators `gens` of `J`
(`Q`-isometries) both with inverses at `ph` (`GLPairListAt`) and as matrices at `pl` (`GLListAt`),
permutations `perms` of degree `m` (in `nn`) at `pp`, and tuples `z`, `z₀` at `pz`, `pz0`, below
the frontier `f`, numerators and denominators of the entries of `Q`, `z`, `z₀` at most `2^b`, and
`f + alloc C d b |gens| |z| m` fitting a word, the program writes the coset node
`HFObj.coset (labelCosetOf O Q gens perms z z₀).1 (labelCosetOf O Q gens perms z z₀).2`
(`HFObjAt`: the tag `1` and pointers to the representative and the generator list) and leaves
its address in `res`, within `time C d b |gens| |z| m` instructions: Lemma 11 (`TupleTransW`)
from `z` to `z₀` in `1 · ⟨gens⟩`, then `toPermJ` (`ToPermJW`) on the representative and on each
of the at most `|gens| + 2 d²` generators. The generator list is reserved after the transporter is
computed and filled with the sentinel before the conversions (which call the membership code).
New cells lie in `[f, frontier)`; memory below `f` and the registers below `10` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) {d b m f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {z z₀ : List (Fin d → ℚ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hone : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs ph) gens f) (hgl : GLListAt w x.mem (x.regs pl) gens f)
    (hperms : PermListAt w x.mem (x.regs pp) perms f) (hn : x.regs nn = m)
    (hz : VecListAt w x.mem (x.regs pz) z.get f)
    (hz₀ : VecListAt w x.mem (x.regs pz0) z₀.get f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbz : ∀ v ∈ z, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbz₀ : ∀ v ∈ z₀, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C d b gens.length z.length m)) :
    ∃ y, ExecWithin w (program C) x y (time C d b gens.length z.length m) ∧
      HFObjAt w y.mem (y.regs res)
        (Algorithm.HFObj.coset (labelCosetOf O Q gens perms z z₀).1
          (labelCosetOf O Q gens perms z z₀).2) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C d b gens.length z.length m ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 10 →
        y.regs r = x.regs r := by
  set S := gensBound gens.length d with hS
  have hal : alloc C d b gens.length z.length m = SameOrbitW.alloc C d b gens.length z.length +
      someAlloc C gens.length d m S + PermOne.alloc m + 4 := rfl
  have hti : time C d b gens.length z.length m =
      TupleTransW.time C d b (TupleTransW.tupL d b) (gens.length + 2 * (d * d)) z.length +
        someTime C gens.length d (VecTransporterW.isoL d b) m S + PermOne.time m + 40 := rfl
  have hsa : SameOrbitW.alloc C d b gens.length z.length =
      TupleTransW.alloc C d b (TupleTransW.tupL d b) (gens.length + 2 * (d * d)) z.length := rfl
  -- word facts for the sentinel
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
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
  have f1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  unfold program
  wram_exec [hsh, hV2]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 12 →
      x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ tPq := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ tPa := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ tPh := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ tPx := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ tPy := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ tBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ tHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ tFr := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : r ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have n₁₁ : r ≠ tmp := Fin.ne_of_val_ne (by simp; omega)
    have n₁₂ : r ≠ vv := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁vv : x₁.regs vv = 2 ^ w - 1 := by subst hx₁; wram_simp
  obtain ⟨y₁, hy₁, ⟨hout₁, hlo₁, hhi₁, hmem₁, -⟩, hframe₁⟩ :=
    ExecWithin.rename_post (TwoAdicStepW.bank_injective le_rfl)
      (TupleTransW.exec_isometry C hw (x₁.comap (tbank C)) (dim := d) (b := b) (f := f) (Q := Q)
        (a := 1) (H := gens) (xs := z) (ys := z₀)
        (by show x₁.regs tFr = f; subst hx₁; wram_simp [hf])
        (by show x₁.regs tBeta = radix w; subst hx₁; wram_simp [hbeta])
        (by show x₁.regs tHalf = w / 2; subst hx₁; wram_simp [hhalf])
        (by show VecListAt w x₁.mem (x₁.regs tPq) Q f
            rw [em₁]; subst hx₁; wram_simp; exact hQ)
        (by show GLPairAt w x₁.mem (x₁.regs tPa) (1 : GL (Fin d) ℤ) f
            rw [em₁]; subst hx₁; wram_simp; exact hone)
        (by show GLPairListAt w x₁.mem (x₁.regs tPh) gens f
            rw [em₁]; subst hx₁; wram_simp; exact hgp)
        (by show VecListAt w x₁.mem (x₁.regs tPx) z.get f
            rw [em₁]; subst hx₁; wram_simp; exact hz)
        (by show VecListAt w x₁.mem (x₁.regs tPy) z₀.get f
            rw [em₁]; subst hx₁; wram_simp; exact hz₀)
        hQpd (isQIsometry_one' Q) hgQ hbQ hbz hbz₀ (hfit.of_le (by rw [hal, ← hsa]; omega)))
  refine WP.of_execWithin hy₁ ?_
  simp only [Data.comap_regs, Data.comap_mem] at hout₁ hlo₁ hhi₁ hmem₁
  have k₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 →
      y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun k => TwoAdicStepW.bank_ne _ k hr
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs tFr = F := ⟨_, rfl⟩
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + SameOrbitW.alloc C d b gens.length z.length := by
    rw [hsa, ← hF₁]; exact hhi₁
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), x₁one]
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁own : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 10 →
      y₁.regs r = x.regs r := fun r hr => by rw [k₁ r (by omega), g₁ r (by omega)]
  cases ht : tupleTransporter O Q 1 gens z z₀ with
  | none =>
    have hok : y₁.regs tOk = 0 := by
      have := hout₁
      rw [ht] at this
      exact this
    wram_exec [hok, y₁one, hF₁]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ frontier →
        r ≠ ok → r ≠ ra → r ≠ rh → x₂.regs r = y₁.regs r := by
      intro r hr h₁ h₂ h₃ h₄
      subst hx₂
      wram_simp
    obtain ⟨z₂, hz₂, hP₂, hS₂, hlo₂, hhi₂, hmem₂, hreg₂⟩ :=
      noneCase_exec C x₂ (m := m) (F := F₁) (by subst hx₂; wram_simp)
        (by rw [g₂ nn (by simp) (by simp) (by simp) (by simp) (by simp), y₁own nn (by simp), hn])
        (by rw [g₂ zero (by simp) (by simp) (by simp) (by simp) (by simp), k₁ zero (by simp),
          x₁zero])
        (by rw [g₂ one (by simp) (by simp) (by simp) (by simp) (by simp), y₁one])
        (hfit.of_le (by rw [hal]; omega))
    refine WP.of_execWithin hz₂ ?_
    obtain ⟨F₂, hF₂⟩ : ∃ F, z₂.regs frontier = F := ⟨_, rfl⟩
    obtain ⟨Rρ, hRρ⟩ : ∃ p, z₂.regs rho = p := ⟨_, rfl⟩
    obtain ⟨Sl, hSl⟩ : ∃ p, z₂.regs sl = p := ⟨_, rfl⟩
    have hP₂' : PermAt w z₂.mem Rρ (1 : Equiv.Perm (Fin m)) F₂ := by rw [← hRρ, ← hF₂]; exact hP₂
    have hS₂' : PermListAt w z₂.mem Sl ([] : List (Equiv.Perm (Fin m))) F₂ := by
      rw [← hSl, ← hF₂]; exact hS₂
    have z₂one : z₂.regs one = 1 := by
      rw [hreg₂ one (by simp) (by simp) (by simp) (by simp),
        g₂ one (by simp) (by simp) (by simp) (by simp) (by simp), y₁one]
    have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
    have hhi₂' : F₂ ≤ F₁ + (PermOne.alloc m + 1) := hF₂ ▸ hhi₂
    have fN : Fits w (F₂ + 1 + 1 + 1) := hfit.of_le (by rw [hal]; omega)
    have fN1 : Fits w (F₂ + 1) := hfit.of_le (by rw [hal]; omega)
    have fN2 : Fits w (F₂ + 1 + 1) := hfit.of_le (by rw [hal]; omega)
    wram_exec [hF₂, z₂one, hRρ, hSl]
    refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega, fun c hc => ?_,
      fun r hr => ?_⟩
    · rw [labelCosetOf_eq_of_none ht]
      refine HFObjAt.coset _ _ ?_ ?_ ?_ ?_
      · wram_simp
        omega
      · wram_simp
      · wram_simp
        refine (hP₂'.mono_mem fun a ha => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · wram_simp
        refine (hS₂'.mono_mem fun a ha => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
    · wram_simp
      rw [hmem₂ c (by omega), em₂, hm₁ c hc]
    · have n₁ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [hreg₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        n₃, g₂ r (by omega) n₃ (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)), y₁own r hr]
  | some p =>
    obtain ⟨a, H⟩ := p
    have hout : y₁.regs tOk = 1 ∧ GLPairAt w y₁.mem (y₁.regs tRa) a F₁ ∧
        GLPairListAt w y₁.mem (y₁.regs tRh) H F₁ := by
      have := hout₁
      rw [ht] at this
      exact ⟨this.1, hF₁ ▸ this.2.1, hF₁ ▸ this.2.2⟩
    obtain ⟨hok, ha, hH⟩ := hout
    obtain ⟨haJ, hHJ⟩ := mem_closure_of_tupleTransporter hQpd hgQ ht
    have hHs : H.length ≤ S := length_le_of_tupleTransporter ht
    wram_exec [hok, y₁one, hF₁]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have g₂ : ∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 32 → r ≠ frontier →
        r ≠ ok → r ≠ ra → r ≠ rh → x₂.regs r = y₁.regs r := by
      intro r hr h₁ h₂ h₃ h₄
      subst hx₂
      wram_simp
    have hmF : ∀ c < f, x₂.mem c = x.mem c := fun c hc => by rw [em₂, hm₁ c hc]
    obtain ⟨z₂, hz₂, hP₂, hS₂, hlo₂, hhi₂, hmem₂, hreg₂, z₂one⟩ :=
      someCase_exec C hw x₂ (L := VecTransporterW.isoL d b) (s := S) (F := F₁) (gens := gens)
        (perms := perms) (a := a) (H := H)
        (by rw [g₂ beta (by simp) (by simp) (by simp) (by simp) (by simp), y₁own beta (by simp),
          hbeta])
        (by rw [g₂ half (by simp) (by simp) (by simp) (by simp) (by simp), y₁own half (by simp),
          hhalf])
        (by subst hx₂; wram_simp)
        (by rw [g₂ one (by simp) (by simp) (by simp) (by simp) (by simp), y₁one])
        (by rw [g₂ vv (by simp) (by simp) (by simp) (by simp) (by simp), k₁ vv (by simp), x₁vv])
        (by rw [g₂ pl (by simp) (by simp) (by simp) (by simp) (by simp), y₁own pl (by simp)]
            exact (hgl.mono_mem hmF).mono hlo₁')
        (by rw [g₂ pp (by simp) (by simp) (by simp) (by simp) (by simp), y₁own pp (by simp)]
            exact (hperms.mono_mem hmF).mono hlo₁')
        (by rw [g₂ nn (by simp) (by simp) (by simp) (by simp) (by simp), y₁own nn (by simp), hn])
        (by rw [em₂, show x₂.regs ra = y₁.regs tRa by subst hx₂; wram_simp]; exact ha)
        (by rw [em₂, show x₂.regs rh = y₁.regs tRh by subst hx₂; wram_simp]; exact hH)
        (fun g hg i j => CanonTransW.digitLen_le_of_mem_closure hw hQpd hbQ hgQ
          (Subgroup.subset_closure hg) i j)
        (fun i j => CanonTransW.digitLen_le_of_mem_closure hw hQpd hbQ hgQ haJ i j)
        (fun h hh i j => CanonTransW.digitLen_le_of_mem_closure hw hQpd hbQ hgQ (hHJ h hh) i j)
        hHs (hfit.of_le (by rw [hal]; omega))
    refine WP.of_execWithin hz₂ ?_
    obtain ⟨F₂, hF₂⟩ : ∃ F, z₂.regs frontier = F := ⟨_, rfl⟩
    obtain ⟨Rρ, hRρ⟩ : ∃ p, z₂.regs rho = p := ⟨_, rfl⟩
    obtain ⟨Sl, hSl⟩ : ∃ p, z₂.regs sl = p := ⟨_, rfl⟩
    have hP₂' : PermAt w z₂.mem Rρ (toPermJ O gens perms a) F₂ := by rw [← hRρ, ← hF₂]; exact hP₂
    have hS₂' : PermListAt w z₂.mem Sl (H.map (toPermJ O gens perms)) F₂ := by
      rw [← hSl, ← hF₂]; exact hS₂
    have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
    have hhi₂' : F₂ ≤ F₁ + someAlloc C gens.length d m S := hF₂ ▸ hhi₂
    have fN : Fits w (F₂ + 1 + 1 + 1) := hfit.of_le (by rw [hal]; omega)
    have fN1 : Fits w (F₂ + 1) := hfit.of_le (by rw [hal]; omega)
    have fN2 : Fits w (F₂ + 1 + 1) := hfit.of_le (by rw [hal]; omega)
    wram_exec [hF₂, z₂one, hRρ, hSl]
    refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega, fun c hc => ?_,
      fun r hr => ?_⟩
    · rw [labelCosetOf_eq_of_some ht]
      refine HFObjAt.coset _ _ ?_ ?_ ?_ ?_
      · wram_simp
        omega
      · wram_simp
      · wram_simp
        refine (hP₂'.mono_mem fun a ha => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · wram_simp
        refine (hS₂'.mono_mem fun a ha => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
    · wram_simp
      rw [hmem₂ c (by omega), em₂, hm₁ c hc]
    · have n₁ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [hreg₂ r hr, g₂ r (by omega) n₃ (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)), y₁own r hr]

/-- **Labeling cosets on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ}
    (gr : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) → Fin r') (hgr : gr.Injective)
    (hw : 2 ≤ w) (x : Data r') {d b m f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {z z₀ : List (Fin d → ℚ)}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f)
    (hQ : VecListAt w x.mem (x.regs (gr pq)) Q f)
    (hone : GLPairAt w x.mem (x.regs (gr pone)) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs (gr ph)) gens f)
    (hgl : GLListAt w x.mem (x.regs (gr pl)) gens f)
    (hperms : PermListAt w x.mem (x.regs (gr pp)) perms f) (hn : x.regs (gr nn) = m)
    (hz : VecListAt w x.mem (x.regs (gr pz)) z.get f)
    (hz₀ : VecListAt w x.mem (x.regs (gr pz0)) z₀.get f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbz : ∀ v ∈ z, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbz₀ : ∀ v ∈ z₀, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C d b gens.length z.length m)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C d b gens.length z.length m) ∧
      HFObjAt w y.mem (y.regs (gr res))
        (Algorithm.HFObj.coset (labelCosetOf O Q gens perms z z₀).1
          (labelCosetOf O Q gens perms z z₀).2) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C d b gens.length z.length m ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))), r.val < 10 →
        y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hbeta hhalf hf hQ hone hgp hgl hperms hn hz hz₀ hQpd hgQ hbQ hbz hbz₀
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end LabelCosetW

/-! ### Encoded objects in memory: bounds and footprints -/

namespace CanonTransW

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- The node of an encoded object lies below its bound. -/
theorem hfObjAt_addr_lt {p F : ℕ} {X : Algorithm.HFObj N} (h : HFObjAt w m p X F) : p < F := by
  cases h with
  | vertex v hp _ _ => omega
  | coset ρ S hp _ _ _ => omega
  | tuple l hp _ _ _ => omega
  | set l hp _ _ _ => omega

/-- Raising the bound keeps an encoded object valid. -/
theorem hfObjAt_mono {p F : ℕ} {X : Algorithm.HFObj N} (h : HFObjAt w m p X F) {F' : ℕ}
    (hF : F ≤ F') : HFObjAt w m p X F' := by
  induction h with
  | vertex v hp htag hv => exact .vertex v (by omega) htag hv
  | coset ρ S hp htag hρ hS => exact .coset ρ S (by omega) htag (hρ.mono hF) (hS.mono hF)
  | tuple l hp htag hlen _ ih => exact .tuple l (by omega) htag hlen fun i hi => ih i hi hF
  | set l hp htag hlen _ ih => exact .set l (by omega) htag hlen fun i hi => ih i hi hF

/-- **Footprint.** Every cell of an encoded object below a fitting `F` holds a value below the
sentinel `2^w - 1` (tags, lengths and pointers below `F`, vertices below `N`), so changing only
cells holding at least the sentinel keeps it. -/
theorem hfObjAt_congr_sent {p F : ℕ} {X : Algorithm.HFObj N} (hF : Fits w F)
    (h3 : 3 < 2 ^ w - 1) (hN : N < 2 ^ w - 1) (h : HFObjAt w m p X F)
    (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : HFObjAt w m' p X F := by
  have hFw : F < 2 ^ w := hF
  induction h with
  | vertex v hp htag hv =>
    exact .vertex v hp (by rw [hm _ (by rw [htag]; omega), htag])
      (by rw [hm _ (by rw [hv]; have := v.2; omega), hv])
  | coset ρ S hp htag hρ hS =>
    refine .coset ρ S hp (by rw [hm _ (by rw [htag]; omega), htag]) ?_ ?_
    · rw [hm _ (by have := hρ.lt; omega)]
      exact permAt_congr_sent hF hρ hm
    · rw [hm _ (by have := hS.1; omega)]
      exact permListAt_congr_sent hF hS hm
  | tuple l hp htag hlen hl ih =>
    refine .tuple l hp (by rw [hm _ (by rw [htag]; omega), htag])
      (by rw [hm _ (by rw [hlen]; omega), hlen]) fun i hi => ?_
    rw [hm _ (by have := hfObjAt_addr_lt (hl i hi); omega)]
    exact ih i hi hF hFw
  | set l hp htag hlen hl ih =>
    refine .set l hp (by rw [hm _ (by rw [htag]; omega), htag])
      (by rw [hm _ (by rw [hlen]; omega), hlen]) fun i hi => ?_
    rw [hm _ (by have := hfObjAt_addr_lt (hl i hi); omega)]
    exact ih i hi hF hFw

end CanonTransW

/-! ### Level F: the encoding through index positions -/

namespace EncodeW

open Algorithm Algorithm.CanonTransporter

variable {d m : ℕ}

/-- **The index position of a record**: the class index `T.findIdx (sameOrbit O Q gens r.2)` of
its tuple among `T` and its color. For tuples in `T` it determines the class–color position
`posOf` (`posOf_eq_iff`). -/
def iposOf (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (T : List (List (Fin d → ℚ))) (r : Record d) : ℕ × ℕ :=
  (T.findIdx (sameOrbit O Q gens r.2), r.1)

/-- The cell of the encoding at the index position `k`. -/
def cellI (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d)) (k : ℕ × ℕ) : HFObj m :=
  .set ((X.filter fun r => decide (iposOf O Q gens (R.map Prod.snd) r = k)).map
    (atomOf O Q gens perms (R.map Prod.snd)))

/-- The first `j` steps of `List.dedup` read from the left: the entries `l[i]`, `i < j`, that do
not occur later in `l`. -/
def dedupSteps {α : Type*} [DecidableEq α] (l : List α) : ℕ → List α
  | 0 => []
  | j + 1 => dedupSteps l j ++
      match l[j]? with
      | some a => if a ∈ l.drop (j + 1) then [] else [a]
      | none => []

theorem dedupSteps_cons {α : Type*} [DecidableEq α] (a : α) (t : List α) (j : ℕ) :
    dedupSteps (a :: t) (j + 1) = (if a ∈ t then [] else [a]) ++ dedupSteps t j := by
  induction j with
  | zero => simp [dedupSteps]
  | succ j ih =>
    rw [dedupSteps, ih, dedupSteps, List.append_assoc]
    simp

/-- **`List.dedup` from the left**: `dedupSteps l |l| = l.dedup`. -/
theorem dedupSteps_length {α : Type*} [DecidableEq α] (l : List α) :
    dedupSteps l l.length = l.dedup := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, dedupSteps_cons, ih]
    by_cases ha : a ∈ t
    · rw [ite_eq_left ha, List.dedup_cons_of_mem ha, List.nil_append]
    · rw [ite_eq_right ha, List.dedup_cons_of_notMem ha, List.singleton_append]

/-- `dedup` commutes with a map that is injective on the list. -/
theorem dedup_map_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (l : List α) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).dedup = l.dedup.map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ih' := ih fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons]
    by_cases ha : a ∈ t
    · rw [List.dedup_cons_of_mem (List.mem_map_of_mem ha), List.dedup_cons_of_mem ha, ih']
    · have hfa : f a ∉ t.map f := by
        intro h
        obtain ⟨b, hb, hfb⟩ := List.mem_map.1 h
        exact ha (hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb ▸ hb)
      rw [List.dedup_cons_of_notMem hfa, List.dedup_cons_of_notMem ha, ih', List.map_cons]

variable {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}

/-- Under the hypotheses of Lemma 11, a tuple of `T` finds its class among `T`. -/
theorem findIdx_lt_of_mem (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {T : List (List (Fin d → ℚ))} {z : List (Fin d → ℚ)}
    (hz : z ∈ T) : T.findIdx (sameOrbit O Q gens z) < T.length :=
  List.findIdx_lt_length.2 ⟨z, hz, (sameOrbit_iff O hQ hgens z z).2 (InOrbit.refl gens z)⟩

/-- The class representative of a tuple of `T` is the entry at its class index. -/
theorem classRep_eq_getElem (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {T : List (List (Fin d → ℚ))} {z : List (Fin d → ℚ)}
    (hz : z ∈ T) :
    classRep O Q gens T z = T[T.findIdx (sameOrbit O Q gens z)]'(findIdx_lt_of_mem O hQ hgens hz) := by
  unfold classRep
  rw [List.find?_eq_getElem?_findIdx,
    List.getElem?_eq_getElem (findIdx_lt_of_mem O hQ hgens hz), Option.getD_some]

/-- Two tuples of `T` have the same representative exactly when they have the same class
index (the first index of a class is determined by the class). -/
theorem classRep_eq_iff (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {T : List (List (Fin d → ℚ))}
    {z z' : List (Fin d → ℚ)} (hz : z ∈ T) (hz' : z' ∈ T) :
    classRep O Q gens T z = classRep O Q gens T z' ↔
      T.findIdx (sameOrbit O Q gens z) = T.findIdx (sameOrbit O Q gens z') := by
  rw [classRep_eq_getElem O hQ hgens hz, classRep_eq_getElem O hQ hgens hz']
  have hi := findIdx_lt_of_mem O hQ hgens (gens := gens) hz
  have hi' := findIdx_lt_of_mem O hQ hgens (gens := gens) hz'
  constructor
  · intro h
    have e1 : sameOrbit O Q gens z T[T.findIdx (sameOrbit O Q gens z')] = true := by
      rw [← h]; exact List.findIdx_getElem
    have e2 : sameOrbit O Q gens z' T[T.findIdx (sameOrbit O Q gens z)] = true := by
      rw [h]; exact List.findIdx_getElem
    have l1 : T.findIdx (sameOrbit O Q gens z) ≤ T.findIdx (sameOrbit O Q gens z') := by
      by_contra hc
      have := List.not_of_lt_findIdx (p := sameOrbit O Q gens z) (xs := T)
        (i := T.findIdx (sameOrbit O Q gens z')) (by omega)
      rw [e1] at this
      exact Bool.noConfusion this
    have l2 : T.findIdx (sameOrbit O Q gens z') ≤ T.findIdx (sameOrbit O Q gens z) := by
      by_contra hc
      have := List.not_of_lt_findIdx (p := sameOrbit O Q gens z') (xs := T)
        (i := T.findIdx (sameOrbit O Q gens z)) (by omega)
      rw [e2] at this
      exact Bool.noConfusion this
    omega
  · intro h
    simp only [h]

/-- **Positions through index positions**: for records with tuples in `T`, the class–color
positions agree exactly when the index positions agree. -/
theorem posOf_eq_iff (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {T : List (List (Fin d → ℚ))} {r r' : Record d}
    (hr : r.2 ∈ T) (hr' : r'.2 ∈ T) :
    posOf O Q gens T r = posOf O Q gens T r' ↔ iposOf O Q gens T r = iposOf O Q gens T r' := by
  simp only [posOf, iposOf, Prod.mk.injEq]
  rw [classRep_eq_iff O hQ hgens hr hr']

/-- **The encoding through index positions** (`X ⊆ R`): the positions of `R` are the images of
the distinct index positions, and each cell filters `X` by index position. -/
theorem encodeIn_eq (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (perms : List (Equiv.Perm (Fin m)))
    {R X : List (Record d)} (hX : ∀ r ∈ X, r ∈ R) :
    encodeIn O Q gens perms R X =
      .tuple (((R.map (iposOf O Q gens (R.map Prod.snd))).dedup.map
        (cellI O Q gens perms R X)) ++ [.coset 1 perms]) := by
  set T := R.map Prod.snd with hTdef
  have hT : ∀ r ∈ R, r.2 ∈ T := fun r hr => List.mem_map_of_mem hr
  let emb : ℕ × ℕ → List (Fin d → ℚ) × ℕ := fun k => ((T[k.1]?).getD [], k.2)
  have hemb : ∀ r ∈ R, emb (iposOf O Q gens T r) = posOf O Q gens T r := by
    intro r hr
    simp only [emb, iposOf, posOf]
    rw [classRep_eq_getElem O hQ hgens (hT r hr),
      List.getElem?_eq_getElem (findIdx_lt_of_mem O hQ hgens (hT r hr)), Option.getD_some]
  have hmap : R.map (posOf O Q gens T) = (R.map (iposOf O Q gens T)).map emb := by
    rw [List.map_map]
    exact List.map_congr_left fun r hr => (hemb r hr).symm
  have hinj : ∀ a ∈ R.map (iposOf O Q gens T), ∀ b ∈ R.map (iposOf O Q gens T),
      emb a = emb b → a = b := by
    intro a ha b hb hab
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hb
    rw [hemb r hr, hemb r' hr'] at hab
    exact (posOf_eq_iff O hQ hgens (hT r hr) (hT r' hr')).1 hab
  unfold encodeIn positions
  rw [hmap, dedup_map_of_injOn emb _ hinj, List.map_map]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hk)
  simp only [Function.comp_apply, cellOf, cellI]
  rw [hemb r₀ hr₀]
  congr 2
  refine List.filter_congr fun r hr => ?_
  exact decide_eq_decide.2 (posOf_eq_iff O hQ hgens (hT r (hX r hr)) (hT r₀ hr₀))

/-- The class index of a record of `R` lies below `|R|`. -/
theorem findIdx_lt_of_mem_R (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {R : List (Record d)} {r : Record d} (hr : r ∈ R) :
    (R.map Prod.snd).findIdx (sameOrbit O Q gens r.2) < R.length := by
  have := findIdx_lt_of_mem O hQ hgens (gens := gens) (List.mem_map_of_mem (f := Prod.snd) hr)
  rwa [List.length_map] at this

/-- The atom of a record of `X ⊆ R`: its labeling coset relative to the entry of `R` at its class
index. -/
theorem atomOf_eq (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (perms : List (Equiv.Perm (Fin m)))
    {R : List (Record d)} {r : Record d} (hr : r ∈ R) :
    atomOf O Q gens perms (R.map Prod.snd) r =
      .coset (labelCosetOf O Q gens perms r.2
          (R[(R.map Prod.snd).findIdx (sameOrbit O Q gens r.2)]'
            (findIdx_lt_of_mem_R O hQ hgens hr)).2).1
        (labelCosetOf O Q gens perms r.2
          (R[(R.map Prod.snd).findIdx (sameOrbit O Q gens r.2)]'
            (findIdx_lt_of_mem_R O hQ hgens hr)).2).2 := by
  unfold atomOf
  rw [classRep_eq_getElem O hQ hgens (List.mem_map_of_mem (f := Prod.snd) hr), List.getElem_map]

end EncodeW

/-! ### Costs of the transporter routines in the tuple length -/

namespace CanonTransW

/-- `TupleTransW.time` is monotone in the tuple length. -/
theorem tt_time_mono {O : Algorithm.MembershipOracle} (C : MembershipCode O) (d b L s : ℕ)
    {k k' : ℕ} (h : k ≤ k') : TupleTransW.time C d b L s k ≤ TupleTransW.time C d b L s k' := by
  unfold TupleTransW.time
  have := Nat.mul_le_mul_right (TupleTransW.eqTime C d b L s + 2) h
  omega

/-- `TupleTransW.alloc` is monotone in the tuple length. -/
theorem tt_alloc_mono {O : Algorithm.MembershipOracle} (C : MembershipCode O) (d b L s : ℕ)
    {k k' : ℕ} (h : k ≤ k') : TupleTransW.alloc C d b L s k ≤ TupleTransW.alloc C d b L s k' := by
  unfold TupleTransW.alloc
  exact Nat.mul_le_mul_right _ h

/-- `ClassRepW.time` is monotone in the tuple length. -/
theorem classRep_time_mono {O : Algorithm.MembershipOracle} (C : MembershipCode O) (d b s N : ℕ)
    {k k' : ℕ} (h : k ≤ k') : ClassRepW.time C d b s k N ≤ ClassRepW.time C d b s k' N := by
  unfold ClassRepW.time ClassRepW.bodyTime
  have := tt_time_mono C d b (TupleTransW.tupL d b) (s + 2 * (d * d)) h
  have := Nat.mul_le_mul_left N (Nat.add_le_add_right (Nat.add_le_add_right this 30) 2)
  omega

/-- `ClassRepW.alloc` is monotone in the tuple length. -/
theorem classRep_alloc_mono {O : Algorithm.MembershipOracle} (C : MembershipCode O) (d b s N : ℕ)
    {k k' : ℕ} (h : k ≤ k') : ClassRepW.alloc C d b s k N ≤ ClassRepW.alloc C d b s k' N := by
  unfold ClassRepW.alloc SameOrbitW.alloc
  exact Nat.mul_le_mul_left N (tt_alloc_mono C d b (TupleTransW.tupL d b) (s + 2 * (d * d)) h)

/-- `LabelCosetW.time` is monotone in the tuple length. -/
theorem labelCoset_time_mono {O : Algorithm.MembershipOracle} (C : MembershipCode O)
    (d b s m : ℕ) {k k' : ℕ} (h : k ≤ k') :
    LabelCosetW.time C d b s k m ≤ LabelCosetW.time C d b s k' m := by
  unfold LabelCosetW.time
  have := tt_time_mono C d b (TupleTransW.tupL d b) (s + 2 * (d * d)) h
  omega

/-- `LabelCosetW.alloc` is monotone in the tuple length. -/
theorem labelCoset_alloc_mono {O : Algorithm.MembershipOracle} (C : MembershipCode O)
    (d b s m : ℕ) {k k' : ℕ} (h : k ≤ k') :
    LabelCosetW.alloc C d b s k m ≤ LabelCosetW.alloc C d b s k' m := by
  unfold LabelCosetW.alloc SameOrbitW.alloc
  have := tt_alloc_mono C d b (TupleTransW.tupL d b) (s + 2 * (d * d)) h
  omega

end CanonTransW

/-! ### The encoding on the word RAM: registers and phases -/

namespace EncodeW

open Algorithm Algorithm.CanonTransporter TupleTransporterW CanonTransW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the rows of `Q` (preserved). -/
abbrev pq : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨0, by omega⟩
/-- The address of the identity with its inverse (preserved). -/
abbrev pone : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨1, by omega⟩
/-- The address of the matrix generators with inverses (preserved). -/
abbrev ph : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨2, by omega⟩
/-- The address of the matrix generators (`GLListAt`; preserved). -/
abbrev pl : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨3, by omega⟩
/-- The address of the permutation generators `perms` (preserved). -/
abbrev pp : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨4, by omega⟩
/-- The degree `m` (preserved). -/
abbrev nn : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨5, by omega⟩
/-- The address of the records `R` (`RecordListAt`; preserved). -/
abbrev pR : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨6, by omega⟩
/-- The address of the records `X` (`RecordListAt`; preserved). -/
abbrev pX : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨7, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨8, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨9, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨10, by omega⟩
/-- Output: the address of the encoding (`HFObjAt`). -/
abbrev res : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev one : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨12, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨13, by omega⟩
/-- Constant two. -/
abbrev two : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨14, by omega⟩
/-- Constant three. -/
abbrev three : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨15, by omega⟩
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨16, by omega⟩
/-- Scratch. -/
abbrev tmp : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨17, by omega⟩
/-- The record list of an index phase. -/
abbrev pL : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨18, by omega⟩
/-- The destination of an index phase. -/
abbrev dst : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨19, by omega⟩
/-- The length of the record list of an index phase. -/
abbrev nL : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨20, by omega⟩
/-- A loop index. -/
abbrev j : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨21, by omega⟩
/-- Scratch. -/
abbrev t : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨22, by omega⟩
/-- Scratch. -/
abbrev u : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨23, by omega⟩
/-- `|R|`. -/
abbrev nR : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨24, by omega⟩
/-- `|X|`. -/
abbrev nX : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨25, by omega⟩
/-- The index positions of `R` (pairs). -/
abbrev ir : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨26, by omega⟩
/-- The index positions of `X` (pairs). -/
abbrev ix : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨27, by omega⟩
/-- The distinct index positions (pairs). -/
abbrev pos : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨28, by omega⟩
/-- The number of positions. -/
abbrev np : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨29, by omega⟩
/-- The array of atom pointers. -/
abbrev atom : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨30, by omega⟩
/-- The first cell node. -/
abbrev sn0 : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨31, by omega⟩
/-- The size `|X| + 2` of a cell node. -/
abbrev sz : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨32, by omega⟩
/-- The current cell node. -/
abbrev sn : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨33, by omega⟩
/-- The position index. -/
abbrev k : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨34, by omega⟩
/-- The number of atoms in the current cell. -/
abbrev c : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨35, by omega⟩
/-- An inner loop index. -/
abbrev jj : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨36, by omega⟩
/-- The duplicate flag. -/
abbrev dup : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨37, by omega⟩
/-- The current class index. -/
abbrev e0 : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨38, by omega⟩
/-- The current color. -/
abbrev e1 : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨39, by omega⟩
/-- The address of the identity permutation. -/
abbrev idp : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨40, by omega⟩
/-- The final coset node. -/
abbrev cn : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨41, by omega⟩
/-- The tuple node. -/
abbrev tn : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨42, by omega⟩
/-- The first pointer cell of the tuple node. -/
abbrev tn2 : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨43, by omega⟩

/-- The bank of `ClassRepW`. -/
abbrev cbank (C : MembershipCode O) : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) → Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := StabGensW.bank le_rfl
/-- The bank of `LabelCosetW`. -/
abbrev lbank (C : MembershipCode O) : Fin (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))) → Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := StabGensW.bank le_rfl
/-- The bank of `PermOne`. -/
abbrev obank (C : MembershipCode O) : Fin 12 → Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := StabGensW.bank (by omega)
/-- Bank register `ClassRepW.pq`. -/
abbrev cPq : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨64, by omega⟩
/-- Bank register `ClassRepW.pone`. -/
abbrev cPone : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨65, by omega⟩
/-- Bank register `ClassRepW.ph`. -/
abbrev cPh : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨66, by omega⟩
/-- Bank register `ClassRepW.pR`. -/
abbrev cPR : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨67, by omega⟩
/-- Bank register `ClassRepW.pz`. -/
abbrev cPz : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨68, by omega⟩
/-- Bank register `ClassRepW.beta`. -/
abbrev cBeta : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨69, by omega⟩
/-- Bank register `ClassRepW.half`. -/
abbrev cHalf : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨70, by omega⟩
/-- Bank register `ClassRepW.frontier`. -/
abbrev cFr : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨71, by omega⟩
/-- Bank register `ClassRepW.idx`. -/
abbrev cIdx : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨72, by omega⟩
/-- Bank register `LabelCosetW.pq`. -/
abbrev lPq : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨64, by omega⟩
/-- Bank register `LabelCosetW.pone`. -/
abbrev lPone : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨65, by omega⟩
/-- Bank register `LabelCosetW.ph`. -/
abbrev lPh : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨66, by omega⟩
/-- Bank register `LabelCosetW.pl`. -/
abbrev lPl : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨67, by omega⟩
/-- Bank register `LabelCosetW.pp`. -/
abbrev lPp : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨68, by omega⟩
/-- Bank register `LabelCosetW.nn`. -/
abbrev lNn : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨69, by omega⟩
/-- Bank register `LabelCosetW.pz`. -/
abbrev lPz : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨70, by omega⟩
/-- Bank register `LabelCosetW.pz0`. -/
abbrev lPz0 : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨71, by omega⟩
/-- Bank register `LabelCosetW.beta`. -/
abbrev lBeta : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨72, by omega⟩
/-- Bank register `LabelCosetW.half`. -/
abbrev lHalf : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨73, by omega⟩
/-- Bank register `LabelCosetW.frontier`. -/
abbrev lFr : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨74, by omega⟩
/-- Bank register `LabelCosetW.res`. -/
abbrev lRes : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨75, by omega⟩
/-- Bank register `PermOne.frontier`. -/
abbrev oFr : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨66, by omega⟩
/-- Bank register `PermOne.res`. -/
abbrev oRes : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨67, by omega⟩
/-- Bank register `PermOne.n`. -/
abbrev oN : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ⟨68, by omega⟩

/-- Record `j` of the list at `pL`: its class index among the tuples of `R` (`ClassRepW`) and
its color, stored as a pair at `dst + 2 j`. -/
def idxBody (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  t ← pL + one; t ← t + j; t ← *t; u ← t + one; u ← *u;
  cPq ← pq; cPone ← pone; cPh ← ph; cPR ← pR; cPz ← u; cBeta ← beta; cHalf ← half;
  cFr ← frontier;
  ⟪(ClassRepW.program C).rename (cbank C)⟫;
  frontier ← cFr; u ← *t; t ← j + j; t ← dst + t; *t ← cIdx; t ← t + one; *t ← u;
  j ← j + one ]

/-- All records of the list at `pL`. -/
def idxLoop (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  .loop (.lt j nL) (idxBody C)

/-- The index positions of the records at `pL`, as pairs at `dst`. -/
def idxPhase (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  ram[ j ← #0; nL ← *pL; ⟪idxLoop C⟫ ]

/-- Compare the pair `jj` of `ir` with the pair `(e0, e1)`. -/
def innerBody (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  t ← jj + jj; t ← ir + t; u ← *t;
  if u = e0 then [ t ← t + one; u ← *t; if u = e1 then [ dup ← one ] else [ t ← t ] ]
  else [ t ← t ];
  jj ← jj + one ]

/-- The later pairs. -/
def innerLoop (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  .loop (.lt jj nR) (innerBody C)

/-- Pair `j` of `ir` is kept (appended at `pos`) when it does not occur later. -/
def dedupBody (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  t ← j + j; t ← ir + t; e0 ← *t; t ← t + one; e1 ← *t;
  dup ← #0; jj ← j + one; ⟪innerLoop C⟫;
  if dup = zero then [ t ← np + np; t ← pos + t; *t ← e0; t ← t + one; *t ← e1; np ← np + one ]
  else [ t ← t ];
  j ← j + one ]

/-- All pairs. -/
def dedupLoop (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  .loop (.lt j nR) (dedupBody C)

/-- **The distinct index positions** (`List.dedup`, read from the left as in `dedupSteps`). -/
def dedupPhase (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  ram[ j ← #0; np ← #0; ⟪dedupLoop C⟫ ]

/-- Record `j` of `X`: its atom (`LabelCosetW`, relative to the entry of `R` at its class index),
stored in the reserved cell `atom + j`. -/
def atomBody (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  t ← pX + one; t ← t + j; t ← *t; t ← t + one; u ← *t;
  t ← j + j; t ← ix + t; e0 ← *t; t ← pR + one; t ← t + e0; t ← *t; t ← t + one; t ← *t;
  lPq ← pq; lPone ← pone; lPh ← ph; lPl ← pl; lPp ← pp; lNn ← nn; lPz ← u; lPz0 ← t;
  lBeta ← beta; lHalf ← half; lFr ← frontier;
  ⟪(LabelCosetW.program C).rename (lbank C)⟫;
  frontier ← lFr; t ← atom + j; *t ← lRes; j ← j + one ]

/-- All records of `X`. -/
def atomLoop (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  .loop (.lt j nX) (atomBody C)

/-- Record `jj` of `X` joins the current cell when its index position is `(e0, e1)`. -/
def cellInner (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  t ← jj + jj; t ← ix + t; u ← *t;
  if u = e0 then [ t ← t + one; u ← *t;
    if u = e1 then [ t ← atom + jj; u ← *t; t ← sn + two; t ← t + c; *t ← u; c ← c + one ]
    else [ t ← t ] ]
  else [ t ← t ];
  jj ← jj + one ]

/-- All records of `X`. -/
def cellInnerLoop (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  .loop (.lt jj nX) (cellInner C)

/-- The cell node of position `k`: `[3, c, atoms…]` at `sn` (size `|X| + 2`). -/
def cellBody (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  t ← k + k; t ← pos + t; e0 ← *t; t ← t + one; e1 ← *t;
  *sn ← three; c ← #0; jj ← #0; ⟪cellInnerLoop C⟫;
  t ← sn + one; *t ← c; sn ← sn + sz; k ← k + one ]

/-- All positions. -/
def cellLoop (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  .loop (.lt k np) (cellBody C)

/-- The pointer to cell node `k` in the tuple node. -/
def slotBody (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  ram[ t ← tn2 + k; *t ← sn; sn ← sn + sz; k ← k + one ]

/-- All cell pointers. -/
def slotLoop (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  .loop (.lt k np) (slotBody C)

/-- The pairs `(idx, color)` at `p`. -/
def PairsAt (m : ℕ → ℕ) (p : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ i (hi : i < l.length), m (p + (i + i)) = l[i].1 ∧ m (p + (i + i) + 1) = l[i].2

/-- The instruction bound of one record of an index phase. -/
def idxBodyTime (C : MembershipCode O) (d b s K N : ℕ) : ℕ := ClassRepW.time C d b s K N + 30

/-- The invariant of an index phase after `j` records, from the state `y₀` at its start. -/
def IdxInv (C : MembershipCode O) (_w : ℕ)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ)) (R L : List (Record d))
    (D F₀ A jn : ℕ) (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) : Prop :=
  (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ frontier → r ≠ j → r ≠ t → r ≠ u → y.regs r = y₀.regs r) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + jn * A ∧
    (∀ a < F₀, (a < D ∨ D + 2 * L.length ≤ a) → y.mem a = y₀.mem a) ∧
    PairsAt y.mem D ((L.take jn).map (iposOf O Q gens (R.map Prod.snd)))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- One record of an index phase. -/
theorem idxBody_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d b K f₀ D F₀ : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {R L : List (Record d)}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hone : y₀.regs one = 1)
    (hdst : y₀.regs dst = D) (hf₀D : f₀ ≤ D) (hDF : D + 2 * L.length ≤ F₀)
    (hQ : VecListAt w y₀.mem (y₀.regs pq) Q f₀)
    (hone' : GLPairAt w y₀.mem (y₀.regs pone) (1 : GL (Fin d) ℤ) f₀)
    (hgens : GLPairListAt w y₀.mem (y₀.regs ph) gens f₀)
    (hR : RecordListAt w y₀.mem (y₀.regs pR) R f₀)
    (hL : RecordListAt w y₀.mem (y₀.regs pL) L f₀)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbL : ∀ r ∈ L, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKL : ∀ r ∈ L, r.2.length ≤ K)
    (hfit : Fits w (F₀ + L.length * ClassRepW.alloc C d b gens.length K R.length))
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (hy : IdxInv C w y₀ Q gens R L D F₀ (ClassRepW.alloc C d b gens.length K R.length)
      (y.regs j) y)
    (hlt : y.regs j < L.length) :
    ∃ y', ExecWithin w (idxBody C) y y' (idxBodyTime C d b gens.length K R.length) ∧
      IdxInv C w y₀ Q gens R L D F₀ (ClassRepW.alloc C d b gens.length K R.length)
        (y.regs j + 1) y' ∧ y'.regs j = y.regs j + 1 := by
  set A := ClassRepW.alloc C d b gens.length K R.length with hA
  obtain ⟨hreg, hlo, hhi, hmem, hpairs⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hjv] at hhi hpairs hlt ⊢
  have hjA : (jv + 1) * A ≤ L.length * A := Nat.mul_le_mul_right A (by omega)
  have hjA' : (jv + 1) * A = jv * A + A := by rw [Nat.succ_mul]
  have yr : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 10 →
      y.regs r = y₀.regs r := by
    intro r hr
    have n₁ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ j := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ u := Fin.ne_of_val_ne (by simp; omega)
    exact hreg r (by omega) n₁ n₂ n₃ n₄
  obtain ⟨PL, hPL⟩ : ∃ p, y₀.regs pL = p := ⟨_, rfl⟩
  rw [hPL] at hL
  have ypL : y.regs pL = PL := by
    rw [hreg pL (by simp) (by simp) (by simp) (by simp) (by simp), hPL]
  have yone : y.regs one = 1 := by
    rw [hreg one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have ydst : y.regs dst = D := by
    rw [hreg dst (by simp) (by simp) (by simp) (by simp) (by simp), hdst]
  have hLf := hL.1
  have hrecf := hL.ptr_lt hlt
  have hmy : ∀ a < f₀, y.mem a = y₀.mem a := fun a ha => hmem a (by omega) (Or.inl (by omega))
  have hrd₁ : y.mem (PL + 1 + jv) = y₀.mem (PL + 1 + jv) := hmy _ (by omega)
  have hrd₂ : y.mem (y₀.mem (PL + 1 + jv) + 1) = y₀.mem (y₀.mem (PL + 1 + jv) + 1) :=
    hmy _ hrecf
  have hcol : y₀.mem (y₀.mem (PL + 1 + jv)) = L[jv].1 := hL.color hlt
  have hcolf : y₀.mem (PL + 1 + jv) < f₀ := by omega
  set Rp := y₀.mem (PL + 1 + jv) with hRp
  set Up := y₀.mem (Rp + 1) with hUp
  have hFw : Fits w (F₀ + L.length * A) := hfit
  have f1 : Fits w (PL + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PL + 1 + jv) := hfit.of_le (by omega)
  have f3 : Fits w (Rp + 1) := hfit.of_le (by omega)
  have f4 : Fits w (jv + jv) := hfit.of_le (by omega)
  have f5 : Fits w (D + (jv + jv)) := hfit.of_le (by omega)
  have f6 : Fits w (D + (jv + jv) + 1) := hfit.of_le (by omega)
  have f7 : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold idxBody
  wram_exec [ypL, yone, hjv, hrd₁, hrd₂]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ t → r ≠ u → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ cPq := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cPone := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ cPh := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ cPR := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ cPz := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ cBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ cHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ cFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  have hmF : ∀ a < f₀, x₁.mem a = y₀.mem a := fun a ha => by rw [em₁, hmy a ha]
  have hFy : f₀ ≤ y.regs frontier := by omega
  have hz : VecListAt w y₀.mem Up (L[jv].2).get f₀ := hL.tuple hlt
  have hKj : L[jv].2.length ≤ K := hKL _ (List.getElem_mem hlt)
  obtain ⟨y₁, hy₁, hidx₁, -, -, hlo₁, hhi₁, hmem₁, -, hout₁⟩ :=
    ClassRepW.exec_rename C (cbank C) (StabGensW.bank_injective _) hw x₁ (R := R) (z := L[jv].2)
      (f := y.regs frontier) (b := b) (Q := Q) (gens := gens)
      (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp [yr beta (by simp), hbeta])
      (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp [yr half (by simp), hhalf])
      (by show x₁.regs cFr = y.regs frontier; subst hx₁; wram_simp)
      (by show VecListAt w x₁.mem (x₁.regs cPq) Q (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr pq (by simp)]; exact vecListAt_mono (hQ.mono_mem hmy) hFy)
      (by show GLPairAt w x₁.mem (x₁.regs cPone) (1 : GL (Fin d) ℤ) (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr pone (by simp)]; exact (hone'.mono_mem hmy).mono hFy)
      (by show GLPairListAt w x₁.mem (x₁.regs cPh) gens (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr ph (by simp)]; exact (hgens.mono_mem hmy).mono hFy)
      (by show RecordListAt w x₁.mem (x₁.regs cPR) R (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr pR (by simp)]; exact (hR.mono_mem hmy).mono hFy)
      (by show VecListAt w x₁.mem (x₁.regs cPz) (L[jv].2).get (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          exact vecListAt_mono (hz.mono_mem hmy) hFy)
      hQpd hgQ hbQ (hbL _ (List.getElem_mem hlt)) hbR
      (hfit.of_le (by
        have := classRep_alloc_mono C d b gens.length R.length hKj
        rw [← hA] at this; omega))
  refine WP.of_execWithin hy₁ ?_
  have k₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun k => StabGensW.bank_ne _ k hr
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs cFr = F := ⟨_, rfl⟩
  have hidx₁' : y₁.regs cIdx = (R.map Prod.snd).findIdx (sameOrbit O Q gens L[jv].2) := hidx₁
  have hlo₁' : y.regs frontier ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ y.regs frontier + A := by
    have := classRep_alloc_mono C d b gens.length R.length hKj
    rw [← hA] at this
    have h' : F₁ ≤ y.regs frontier + ClassRepW.alloc C d b gens.length L[jv].2.length R.length :=
      hF₁ ▸ hhi₁
    omega
  have hm₁ : ∀ a < y.regs frontier, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁t : y₁.regs t = Rp := by rw [k₁ t (by simp)]; subst hx₁; wram_simp
  have y₁j : y₁.regs j = jv := by rw [k₁ j (by simp), g₁ j (by simp) (by simp) (by simp), hjv]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), g₁ one (by simp) (by simp) (by simp), yone]
  have y₁dst : y₁.regs dst = D := by
    rw [k₁ dst (by simp), g₁ dst (by simp) (by simp) (by simp), ydst]
  have hrdc : y₁.mem Rp = L[jv].1 := by rw [hm₁ Rp (by omega), hmy Rp hcolf, hcol]
  have hti : idxBodyTime C d b gens.length K R.length = ClassRepW.time C d b gens.length K R.length + 30 :=
    rfl
  have htm := classRep_time_mono C d b gens.length R.length hKj
  wram_exec [hF₁, y₁t, hrdc, y₁j, y₁dst, hidx₁', y₁one]
  refine ⟨?_, by wram_simp⟩
  refine ⟨fun r hr h₁ h₂ h₃ h₄ => ?_, by wram_simp; omega, by wram_simp; rw [hjA']; omega,
    fun a ha hout => ?_, fun i hi => ?_⟩
  · wram_simp
    rw [k₁ r hr, g₁ r hr h₃ h₄, hreg r hr h₁ h₂ h₃ h₄]
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha hout]
  · have hlen : ((L.take (jv + 1)).map (iposOf O Q gens (R.map Prod.snd))).length = jv + 1 := by
      rw [List.length_map, List.length_take]; omega
    rw [hlen] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hp := hpairs i (by rw [List.length_map, List.length_take]; omega)
      simp only [List.getElem_map, List.getElem_take] at hp ⊢
      wram_simp
      rw [hm₁ _ (by omega), hm₁ _ (by omega)]
      exact hp
    · simp only [List.getElem_map, List.getElem_take, iposOf]
      wram_simp


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **An index phase**: the index positions of the records at `pL`, as pairs at `dst`. -/
theorem idxPhase_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d b K f₀ D F₀ : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {R L : List (Record d)}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hone : y.regs one = 1)
    (hdst : y.regs dst = D) (hfr : y.regs frontier = F₀) (hf₀D : f₀ ≤ D)
    (hDF : D + 2 * L.length ≤ F₀)
    (hQ : VecListAt w y.mem (y.regs pq) Q f₀)
    (hone' : GLPairAt w y.mem (y.regs pone) (1 : GL (Fin d) ℤ) f₀)
    (hgens : GLPairListAt w y.mem (y.regs ph) gens f₀)
    (hR : RecordListAt w y.mem (y.regs pR) R f₀)
    (hL : RecordListAt w y.mem (y.regs pL) L f₀)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbL : ∀ r ∈ L, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKL : ∀ r ∈ L, r.2.length ≤ K)
    (hfit : Fits w (F₀ + L.length * ClassRepW.alloc C d b gens.length K R.length)) :
    ∃ z, ExecWithin w (idxPhase C) y z
        (L.length * (idxBodyTime C d b gens.length K R.length + 2) + 4) ∧
      PairsAt z.mem D (L.map (iposOf O Q gens (R.map Prod.snd))) ∧
      F₀ ≤ z.regs frontier ∧
      z.regs frontier ≤ F₀ + L.length * ClassRepW.alloc C d b gens.length K R.length ∧
      (∀ a < F₀, (a < D ∨ D + 2 * L.length ≤ a) → z.mem a = y.mem a) ∧
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
        r ≠ frontier → r ≠ j → r ≠ t → r ≠ u → r ≠ nL → z.regs r = y.regs r) := by
  set A := ClassRepW.alloc C d b gens.length K R.length with hA
  have hLl : y.mem (y.regs pL) = L.length := hL.2.1
  have hfl : Fits w L.length := hfit.of_le (by have := hL.1; omega)
  unfold idxPhase
  wram_exec [hLl]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have r₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ j → r ≠ nL →
      y₁.regs r = y.regs r := by
    intro r h₁ h₂
    subst hy₁
    wram_simp
  have hj₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hnL₁ : y₁.regs nL = L.length := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := j) (limit := nL) (N := L.length)
    (body := idxBody C) (T := idxBodyTime C d b gens.length K R.length)
    (fun jn z => IdxInv C w y₁ Q gens R L D F₀ A jn z)
    (fun z hz => by rw [hz.1 nL (by simp) (by simp) (by simp) (by simp) (by simp), hnL₁])
    (fun z hz hlt => idxBody_step C hw y₁ (f₀ := f₀) (K := K)
      (by rw [r₁ beta (by simp) (by simp), hbeta]) (by rw [r₁ half (by simp) (by simp), hhalf])
      (by rw [r₁ one (by simp) (by simp), hone]) (by rw [r₁ dst (by simp) (by simp), hdst]) hf₀D hDF
      (by rw [em₁, r₁ pq (by simp) (by simp)]; exact hQ)
      (by rw [em₁, r₁ pone (by simp) (by simp)]; exact hone')
      (by rw [em₁, r₁ ph (by simp) (by simp)]; exact hgens)
      (by rw [em₁, r₁ pR (by simp) (by simp)]; exact hR)
      (by rw [em₁, r₁ pL (by simp) (by simp)]; exact hL)
      hQpd hgQ hbQ hbR hbL hKL hfit z hz hlt)
    (by rw [hj₁]; exact Nat.zero_le _)
    (by
      rw [hj₁]
      refine ⟨fun r _ _ _ _ _ => rfl, by rw [r₁ frontier (by simp) (by simp), hfr],
        by rw [r₁ frontier (by simp) (by simp), hfr]; omega, fun a _ _ => rfl, fun i hi => ?_⟩
      simp at hi)
  rw [hj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hreg₂, hlo₂, hhi₂, hmem₂, hpairs₂⟩ := hI₂
  rw [List.take_length] at hpairs₂
  refine ⟨by omega, hpairs₂, hlo₂, hhi₂, fun a ha hout => by rw [hmem₂ a ha hout, em₁],
    fun r hr h₁ h₂ h₃ h₄ h₅ => by rw [hreg₂ r hr h₁ h₂ h₃ h₄, r₁ r h₂ h₅]⟩

/-! #### The distinct index positions -/

/-- One step of `dedupSteps`. -/
theorem dedupSteps_succ {α : Type*} [DecidableEq α] (l : List α) {j : ℕ} (hj : j < l.length) :
    dedupSteps l (j + 1) = dedupSteps l j ++ (if l[j] ∈ l.drop (j + 1) then [] else [l[j]]) := by
  rw [dedupSteps, List.getElem?_eq_getElem hj]

/-- `dedupSteps l j` has at most `j` entries. -/
theorem dedupSteps_length_le {α : Type*} [DecidableEq α] (l : List α) (j : ℕ) :
    (dedupSteps l j).length ≤ j := by
  induction j with
  | zero => simp [dedupSteps]
  | succ j ih =>
    rw [dedupSteps, List.length_append]
    split
    · split <;> simp <;> omega
    · simp; omega

/-- Membership in a suffix by indices. -/
theorem mem_drop_succ_iff {α : Type*} (l : List α) (j : ℕ) (a : α) :
    a ∈ l.drop (j + 1) ↔ ∃ j', ∃ hj' : j' < l.length, j < j' ∧ l[j'] = a := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨j + 1 + i, by omega, by omega, rfl⟩
  · rintro ⟨j', hj', hjj, rfl⟩
    refine ⟨j' - (j + 1), by omega, ?_⟩
    simp only [show j + 1 + (j' - (j + 1)) = j' by omega]

/-- The invariant of the comparison loop: the state `y₀` at its start holds the pair `l[jv]` in
`e0`, `e1`; `dup` records whether it occurs among the entries `jv < j' < jn`. -/
def InnerInv (C : MembershipCode O)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (l : List (ℕ × ℕ)) (jv jn : ℕ)
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))  : Prop :=
  (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u → r ≠ dup →
      r ≠ jj → y.regs r = y₀.regs r) ∧ y.mem = y₀.mem ∧ jv < jn ∧
    ((y.regs dup = 1 ∧ ∃ j', ∃ hj' : j' < l.length, jv < j' ∧ j' < jn ∧
        l[j'] = (y₀.regs e0, y₀.regs e1)) ∨
      (y.regs dup = 0 ∧ ∀ j' (hj' : j' < l.length), jv < j' → j' < jn →
        l[j'] ≠ (y₀.regs e0, y₀.regs e1)))

set_option maxRecDepth 8000 in
/-- One comparison. -/
theorem innerBody_step (C : MembershipCode O) {w : ℕ}
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {l : List (ℕ × ℕ)}
    {jv I : ℕ} (hir : y₀.regs ir = I) (hone : y₀.regs one = 1) (hnR : y₀.regs nR = l.length)
    (hI : PairsAt y₀.mem I l) (hfit : Fits w (I + 2 * l.length))
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (hy : InnerInv C y₀ l jv (y.regs jj) y) (hlt : y.regs jj < l.length) :
    ∃ y', ExecWithin w (innerBody C) y y' 12 ∧ InnerInv C y₀ l jv (y.regs jj + 1) y' ∧
      y'.regs jj = y.regs jj + 1 := by
  obtain ⟨hreg, hmem, hjv, hcase⟩ := hy
  obtain ⟨jn, hjn⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjn] at hjv hcase hlt ⊢
  have yir : y.regs ir = I := by rw [hreg ir (by simp) (by simp) (by simp) (by simp), hir]
  have yone : y.regs one = 1 := by rw [hreg one (by simp) (by simp) (by simp) (by simp), hone]
  have ye0 : y.regs e0 = y₀.regs e0 := hreg e0 (by simp) (by simp) (by simp) (by simp)
  have ye1 : y.regs e1 = y₀.regs e1 := hreg e1 (by simp) (by simp) (by simp) (by simp)
  have hp := hI jn hlt
  have hm1 : y.mem (I + (jn + jn)) = l[jn].1 := by rw [hmem]; exact hp.1
  have hm2 : y.mem (I + (jn + jn) + 1) = l[jn].2 := by rw [hmem]; exact hp.2
  have f1 : Fits w (jn + jn) := hfit.of_le (by omega)
  have f2 : Fits w (I + (jn + jn)) := hfit.of_le (by omega)
  have f3 : Fits w (I + (jn + jn) + 1) := hfit.of_le (by omega)
  have f4 : Fits w (jn + 1) := hfit.of_le (by omega)
  have hext : ∀ j' (hj' : j' < l.length), jv < j' → j' < jn + 1 → j' ≠ jn → j' < jn :=
    fun j' _ _ h₁ h₂ => by omega
  have keep : ∀ (z : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))),
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
        r ≠ dup → r ≠ jj → z.regs r = y.regs r) →
      ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
        r ≠ dup → r ≠ jj → z.regs r = y₀.regs r :=
    fun z hz r h₁ h₂ h₃ h₄ => (hz r h₁ h₂ h₃ h₄).trans (hreg r h₁ h₂ h₃ h₄)
  have nodup : ∀ (z : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))),
      z.regs dup = y.regs dup → l[jn] ≠ (y₀.regs e0, y₀.regs e1) →
      (z.regs dup = 1 ∧ ∃ j', ∃ hj' : j' < l.length, jv < j' ∧ j' < jn + 1 ∧
          l[j'] = (y₀.regs e0, y₀.regs e1)) ∨
        (z.regs dup = 0 ∧ ∀ j' (hj' : j' < l.length), jv < j' → j' < jn + 1 →
          l[j'] ≠ (y₀.regs e0, y₀.regs e1)) := by
    intro z hz hne
    rcases hcase with ⟨hd, j', hj', h₁, h₂, h₃⟩ | ⟨hd, hne'⟩
    · exact Or.inl ⟨by rw [hz, hd], j', hj', h₁, by omega, h₃⟩
    · refine Or.inr ⟨by rw [hz, hd], fun j' hj' h₁ h₂ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h₂ with h₂ | rfl
      · exact hne' j' hj' h₁ h₂
      · exact hne
  unfold innerBody
  by_cases h1 : l[jn].1 = y₀.regs e0
  · by_cases h2 : l[jn].2 = y₀.regs e1
    · wram_exec [yir, hjn, hm1, ye0, yone, hm2, ye1, h1, h2]
      refine ⟨⟨keep _ fun r h₁ h₂ h₃ h₄ => by wram_simp, by wram_simp [hmem], by omega,
        Or.inl ⟨by wram_simp, jn, hlt, hjv, by omega, Prod.ext h1 h2⟩⟩, by wram_simp⟩
    · wram_exec [yir, hjn, hm1, ye0, yone, hm2, ye1, h1, h2]
      refine ⟨⟨keep _ fun r h₁ h₂ h₃ h₄ => by wram_simp, by wram_simp [hmem], by omega,
        nodup _ (by wram_simp) fun h => h2 (Prod.ext_iff.1 h).2⟩, by wram_simp⟩
  · wram_exec [yir, hjn, hm1, ye0, yone, h1]
    refine ⟨⟨keep _ fun r h₁ h₂ h₃ h₄ => by wram_simp, by wram_simp [hmem], by omega,
      nodup _ (by wram_simp) fun h => h1 (Prod.ext_iff.1 h).1⟩, by wram_simp⟩

/-- The instruction bound of one step of the distinct positions, for `N` pairs. -/
def dedupBodyTime (N : ℕ) : ℕ := N * 14 + 20

/-- The invariant of the distinct positions after `jn` pairs, from the state `y₀` at the
start. -/
def DedupInv (C : MembershipCode O)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (l : List (ℕ × ℕ)) (P jn : ℕ)
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))  : Prop :=
  (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u → r ≠ e0 →
      r ≠ e1 → r ≠ dup → r ≠ jj → r ≠ j → r ≠ np → y.regs r = y₀.regs r) ∧
    (∀ a, (a < P ∨ P + 2 * l.length ≤ a) → y.mem a = y₀.mem a) ∧
    y.regs np = (dedupSteps l jn).length ∧ PairsAt y.mem P (dedupSteps l jn)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- One pair of the distinct positions. -/
theorem dedupBody_step (C : MembershipCode O) {w : ℕ}
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {l : List (ℕ × ℕ)}
    {I P : ℕ} (hir : y₀.regs ir = I) (hpos : y₀.regs pos = P) (hone : y₀.regs one = 1)
    (hzero : y₀.regs zero = 0) (hnR : y₀.regs nR = l.length) (hI : PairsAt y₀.mem I l)
    (hIP : I + 2 * l.length ≤ P) (hfit : Fits w (P + 2 * l.length))
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (hy : DedupInv C y₀ l P (y.regs j) y) (hlt : y.regs j < l.length) :
    ∃ y', ExecWithin w (dedupBody C) y y' (dedupBodyTime l.length) ∧
      DedupInv C y₀ l P (y.regs j + 1) y' ∧ y'.regs j = y.regs j + 1 := by
  obtain ⟨hreg, hmem, hnp, hpairs⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hjv] at hnp hpairs hlt ⊢
  have yr : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
      r ≠ e0 → r ≠ e1 → r ≠ dup → r ≠ jj → r ≠ j → r ≠ np → y.regs r = y₀.regs r := hreg
  have yir : y.regs ir = I := by
    rw [yr ir (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hir]
  have ypos : y.regs pos = P := by
    rw [yr pos (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hpos]
  have yone : y.regs one = 1 := by
    rw [yr one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hone]
  have yzero : y.regs zero = 0 := by
    rw [yr zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hzero]
  have ynR : y.regs nR = l.length := by
    rw [yr nR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hnR]
  have hIy : PairsAt y.mem I l := fun i hi => by
    rw [hmem _ (Or.inl (by omega)), hmem _ (Or.inl (by omega))]
    exact hI i hi
  have hp := hIy jv hlt
  have hdl := dedupSteps_length_le l jv
  have f1 : Fits w (jv + jv) := hfit.of_le (by omega)
  have f2 : Fits w (I + (jv + jv)) := hfit.of_le (by omega)
  have f3 : Fits w (I + (jv + jv) + 1) := hfit.of_le (by omega)
  have f4 : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold dedupBody
  wram_exec [yir, hjv, hp.1, yone, hp.2]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have r₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ e0 →
      r ≠ e1 → r ≠ dup → r ≠ jj → y₁.regs r = y.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅
    subst hy₁
    wram_simp
  have y₁e0 : y₁.regs e0 = l[jv].1 := by subst hy₁; wram_simp
  have y₁e1 : y₁.regs e1 = l[jv].2 := by subst hy₁; wram_simp
  have y₁jj : y₁.regs jj = jv + 1 := by subst hy₁; wram_simp
  have y₁dup : y₁.regs dup = 0 := by subst hy₁; wram_simp
  have y₁ir : y₁.regs ir = I := by rw [r₁ ir (by simp) (by simp) (by simp) (by simp) (by simp), yir]
  have y₁one : y₁.regs one = 1 := by
    rw [r₁ one (by simp) (by simp) (by simp) (by simp) (by simp), yone]
  have y₁nR : y₁.regs nR = l.length := by
    rw [r₁ nR (by simp) (by simp) (by simp) (by simp) (by simp), ynR]
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := nR) (N := l.length)
    (body := innerBody C) (T := 12) (fun jn z => InnerInv C y₁ l jv jn z)
    (fun z hz => by rw [hz.1 nR (by simp) (by simp) (by simp) (by simp), y₁nR])
    (fun z hz hlt => innerBody_step C y₁ y₁ir y₁one y₁nR (by rw [em₁]; exact hIy)
      (hfit.of_le (by omega)) z hz hlt)
    (by rw [y₁jj]; omega)
    (by
      rw [y₁jj]
      exact ⟨fun r _ _ _ _ => rfl, rfl, by omega, Or.inr ⟨y₁dup, fun j' _ h₁ h₂ => by omega⟩⟩)
  rw [y₁jj] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hreg₂, hmem₂, -, hcase₂⟩ := hI₂
  rw [y₁e0, y₁e1, Prod.mk.eta] at hcase₂
  have y₂r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
      r ≠ e0 → r ≠ e1 → r ≠ dup → r ≠ jj → y₂.regs r = y.regs r :=
    fun r h₁ h₂ h₃ h₄ h₅ h₆ => (hreg₂ r h₁ h₂ h₅ h₆).trans (r₁ r h₁ h₃ h₄ h₅ h₆)
  have y₂e0 : y₂.regs e0 = l[jv].1 := by
    rw [hreg₂ e0 (by simp) (by simp) (by simp) (by simp), y₁e0]
  have y₂e1 : y₂.regs e1 = l[jv].2 := by
    rw [hreg₂ e1 (by simp) (by simp) (by simp) (by simp), y₁e1]
  have y₂zero : y₂.regs zero = 0 := by
    rw [y₂r zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yzero]
  have y₂one : y₂.regs one = 1 := by
    rw [y₂r one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yone]
  have y₂np : y₂.regs np = (dedupSteps l jv).length := by
    rw [y₂r np (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnp]
  have y₂pos : y₂.regs pos = P := by
    rw [y₂r pos (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ypos]
  have y₂j : y₂.regs j = jv := by
    rw [y₂r j (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hjv]
  have hm₂ : y₂.mem = y.mem := by rw [hmem₂, em₁]
  have hdt : dedupBodyTime l.length = l.length * 14 + 20 := rfl
  have hloop : (l.length - (jv + 1)) * (12 + 2) ≤ l.length * 14 := by
    have := Nat.mul_le_mul_right 14 (Nat.sub_le l.length (jv + 1))
    omega
  have hsteps := dedupSteps_succ l hlt
  by_cases hdup : l[jv] ∈ l.drop (jv + 1)
  · have hd : y₂.regs dup = 1 := by
      rcases hcase₂ with ⟨hd, -⟩ | ⟨-, hne⟩
      · exact hd
      · obtain ⟨j', hj', h₁, h₂⟩ := (mem_drop_succ_iff l jv _).1 hdup
        exact absurd h₂ (hne j' hj' h₁ hj')
    rw [ite_eq_left hdup, List.append_nil] at hsteps
    wram_exec [hd, y₂zero, y₂j, y₂one]
    refine ⟨?_, by wram_simp⟩
    refine ⟨fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, fun a ha => ?_, ?_, ?_⟩
    · wram_simp
      rw [y₂r r h₁ h₂ h₃ h₄ h₅ h₆, yr r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
    · wram_simp
      rw [hm₂, hmem a ha]
    · wram_simp
      rw [hsteps, y₂np]
    · rw [hsteps]
      intro i hi
      wram_simp
      rw [hm₂]
      exact hpairs i hi
  · have hd : y₂.regs dup = 0 := by
      rcases hcase₂ with ⟨-, j', hj', h₁, -, h₂⟩ | ⟨hd, -⟩
      · exact absurd ((mem_drop_succ_iff l jv _).2 ⟨j', hj', h₁, h₂⟩) hdup
      · exact hd
    rw [ite_eq_right hdup] at hsteps
    have g1 : Fits w ((dedupSteps l jv).length + (dedupSteps l jv).length) :=
      hfit.of_le (by omega)
    have g2 : Fits w (P + ((dedupSteps l jv).length + (dedupSteps l jv).length)) :=
      hfit.of_le (by omega)
    have g3 : Fits w (P + ((dedupSteps l jv).length + (dedupSteps l jv).length) + 1) :=
      hfit.of_le (by omega)
    have g4 : Fits w ((dedupSteps l jv).length + 1) := hfit.of_le (by omega)
    wram_exec [hd, y₂zero, y₂np, y₂pos, y₂e0, y₂one, y₂e1, y₂j]
    refine ⟨?_, by wram_simp⟩
    refine ⟨fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, fun a ha => ?_, ?_, ?_⟩
    · wram_simp
      rw [y₂r r h₁ h₂ h₃ h₄ h₅ h₆, yr r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
    · wram_simp
      rw [hm₂, hmem a ha]
    · wram_simp
      rw [hsteps, List.length_append, List.length_singleton]
    · rw [hsteps]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [List.getElem_append_left hi]
        have := hpairs i hi
        wram_simp
        rw [hm₂]
        exact this
      · rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        wram_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The distinct index positions on the word RAM**: `l.dedup` (pairs at `pos`), from the pairs
`l` at `ir`. -/
theorem dedupPhase_exec (C : MembershipCode O) {w : ℕ}
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {l : List (ℕ × ℕ)}
    {I P : ℕ} (hir : y.regs ir = I) (hpos : y.regs pos = P) (hone : y.regs one = 1)
    (hzero : y.regs zero = 0) (hnR : y.regs nR = l.length) (hI : PairsAt y.mem I l)
    (hIP : I + 2 * l.length ≤ P) (hfit : Fits w (P + 2 * l.length)) :
    ∃ z, ExecWithin w (dedupPhase C) y z (l.length * (dedupBodyTime l.length + 2) + 4) ∧
      z.regs np = l.dedup.length ∧ PairsAt z.mem P l.dedup ∧
      (∀ a, (a < P ∨ P + 2 * l.length ≤ a) → z.mem a = y.mem a) ∧
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u → r ≠ e0 →
        r ≠ e1 → r ≠ dup → r ≠ jj → r ≠ j → r ≠ np → z.regs r = y.regs r) := by
  have h0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  unfold dedupPhase
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have r₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ j → r ≠ np →
      y₁.regs r = y.regs r := by
    intro r h₁ h₂
    subst hy₁
    wram_simp
  have hj₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hnp₁ : y₁.regs np = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := j) (limit := nR) (N := l.length)
    (body := dedupBody C) (T := dedupBodyTime l.length) (fun jn z => DedupInv C y₁ l P jn z)
    (fun z hz => by
      rw [hz.1 nR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), r₁ nR (by simp) (by simp), hnR])
    (fun z hz hlt => dedupBody_step C y₁ (by rw [r₁ ir (by simp) (by simp), hir])
      (by rw [r₁ pos (by simp) (by simp), hpos]) (by rw [r₁ one (by simp) (by simp), hone])
      (by rw [r₁ zero (by simp) (by simp), hzero]) (by rw [r₁ nR (by simp) (by simp), hnR])
      (by rw [em₁]; exact hI) hIP hfit z hz hlt)
    (by rw [hj₁]; exact Nat.zero_le _)
    (by
      rw [hj₁]
      exact ⟨fun r _ _ _ _ _ _ _ _ => rfl, fun a _ => rfl, by rw [hnp₁]; rfl,
        fun i hi => absurd hi (by simp [dedupSteps])⟩)
  rw [hj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hreg₂, hmem₂, hnp₂, hpairs₂⟩ := hI₂
  rw [dedupSteps_length] at hnp₂ hpairs₂
  exact ⟨by omega, hnp₂, hpairs₂, fun a ha => by rw [hmem₂ a ha, em₁],
    fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by rw [hreg₂ r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, r₁ r h₇ h₈]⟩

/-! #### The atoms -/

/-- The instruction bound of one atom. -/
def atomBodyTime (C : MembershipCode O) (d b s K m : ℕ) : ℕ := LabelCosetW.time C d b s K m + 30

/-- The invariant of the atom loop after `jn` records of `X`, from the state `y₀` at its start;
the atom pointers are stored at `Aa`, the remaining cells hold the sentinel. -/
def AtomInv (C : MembershipCode O) (w : ℕ)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d m : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d)) (Aa F₀ A jn : ℕ)
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) : Prop :=
  (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ frontier → r ≠ j → r ≠ t → r ≠ u → r ≠ e0 → y.regs r = y₀.regs r) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + jn * A ∧
    (∀ a < Aa, y.mem a = y₀.mem a) ∧
    (∀ i (hi : i < X.length), i < jn →
      HFObjAt w y.mem (y.mem (Aa + i)) (atomOf O Q gens perms (R.map Prod.snd) X[i])
        (y.regs frontier)) ∧
    (∀ i, jn ≤ i → i < X.length → y.mem (Aa + i) = 2 ^ w - 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- One atom. -/
theorem atomBody_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d b K m f₀ IXa Aa F₀ : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hone : y₀.regs one = 1)
    (hn : y₀.regs nn = m) (hix : y₀.regs ix = IXa) (hatom : y₀.regs atom = Aa)
    (hf₀ : f₀ ≤ IXa) (hIXA : IXa + 2 * X.length ≤ Aa) (hF₀ : Aa + X.length ≤ F₀)
    (hQ : VecListAt w y₀.mem (y₀.regs pq) Q f₀)
    (hone' : GLPairAt w y₀.mem (y₀.regs pone) (1 : GL (Fin d) ℤ) f₀)
    (hgp : GLPairListAt w y₀.mem (y₀.regs ph) gens f₀)
    (hgl : GLListAt w y₀.mem (y₀.regs pl) gens f₀)
    (hperms : PermListAt w y₀.mem (y₀.regs pp) perms f₀)
    (hR : RecordListAt w y₀.mem (y₀.regs pR) R f₀)
    (hX : RecordListAt w y₀.mem (y₀.regs pX) X f₀)
    (hIX : PairsAt y₀.mem IXa (X.map (iposOf O Q gens (R.map Prod.snd))))
    (hXR : ∀ r ∈ X, r ∈ R)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ R, r.2.length ≤ K) (h3 : 3 < 2 ^ w - 1) (hm : m < 2 ^ w - 1)
    (hfit : Fits w (F₀ + X.length * LabelCosetW.alloc C d b gens.length K m))
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (hy : AtomInv C w y₀ Q gens perms R X Aa F₀ (LabelCosetW.alloc C d b gens.length K m)
      (y.regs j) y)
    (hlt : y.regs j < X.length) :
    ∃ y', ExecWithin w (atomBody C) y y' (atomBodyTime C d b gens.length K m) ∧
      AtomInv C w y₀ Q gens perms R X Aa F₀ (LabelCosetW.alloc C d b gens.length K m)
        (y.regs j + 1) y' ∧ y'.regs j = y.regs j + 1 := by
  set A := LabelCosetW.alloc C d b gens.length K m with hA
  obtain ⟨hreg, hlo, hhi, hmem, hdone, hsent⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hjv] at hhi hdone hsent hlt ⊢
  have hjA : (jv + 1) * A ≤ X.length * A := Nat.mul_le_mul_right A (by omega)
  have hjA' : (jv + 1) * A = jv * A + A := by rw [Nat.succ_mul]
  have yr : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ frontier → r ≠ j → r ≠ t → r ≠ u → r ≠ e0 → y.regs r = y₀.regs r := hreg
  have yr' : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 21 →
      r ≠ frontier → y.regs r = y₀.regs r := by
    intro r hr h₁
    have n₂ : r ≠ j := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ u := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ e0 := Fin.ne_of_val_ne (by simp; omega)
    exact hreg r (by omega) h₁ n₂ n₃ n₄ n₅
  obtain ⟨PX, hPX⟩ : ∃ p, y₀.regs pX = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₀.regs pR = p := ⟨_, rfl⟩
  rw [hPX] at hX
  rw [hPR] at hR
  have ypX : y.regs pX = PX := by rw [yr' pX (by simp) (by simp), hPX]
  have ypR : y.regs pR = PR := by rw [yr' pR (by simp) (by simp), hPR]
  have yone : y.regs one = 1 := by rw [yr' one (by simp) (by simp), hone]
  have yix : y.regs ix = IXa := by
    rw [yr ix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hix]
  have yatom : y.regs atom = Aa := by
    rw [yr atom (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hatom]
  have hFy : F₀ ≤ y.regs frontier := hlo
  have hmy : ∀ a < Aa, y.mem a = y₀.mem a := hmem
  have hXf := hX.1
  have hRf := hR.1
  -- the record of `X` and its tuple
  have hXrecf := hX.ptr_lt hlt
  have hrd₁ : y.mem (PX + 1 + jv) = y₀.mem (PX + 1 + jv) := hmy _ (by omega)
  have hrd₂ : y.mem (y₀.mem (PX + 1 + jv) + 1) = y₀.mem (y₀.mem (PX + 1 + jv) + 1) :=
    hmy _ (by omega)
  have hz : VecListAt w y₀.mem (y₀.mem (y₀.mem (PX + 1 + jv) + 1)) (X[jv].2).get f₀ :=
    hX.tuple hlt
  -- its class index and the representative tuple
  have hXmem : X[jv] ∈ R := hXR _ (List.getElem_mem hlt)
  have hIl : (R.map Prod.snd).findIdx (sameOrbit O Q gens X[jv].2) < R.length :=
    findIdx_lt_of_mem_R O hQpd hgQ hXmem
  set I := (R.map Prod.snd).findIdx (sameOrbit O Q gens X[jv].2) with hIdef
  have hpI := hIX jv (by rw [List.length_map]; exact hlt)
  simp only [List.getElem_map, iposOf] at hpI
  have hrd₃ : y.mem (IXa + (jv + jv)) = I := by rw [hmy _ (by omega)]; exact hpI.1
  have hRrecf := hR.ptr_lt hIl
  have hrd₄ : y.mem (PR + 1 + I) = y₀.mem (PR + 1 + I) := hmy _ (by omega)
  have hrd₅ : y.mem (y₀.mem (PR + 1 + I) + 1) = y₀.mem (y₀.mem (PR + 1 + I) + 1) :=
    hmy _ (by omega)
  have hz₀ : VecListAt w y₀.mem (y₀.mem (y₀.mem (PR + 1 + I) + 1)) (R[I].2).get f₀ :=
    hR.tuple hIl
  have hFw : Fits w (F₀ + X.length * A) := hfit
  have f1 : Fits w (PX + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PX + 1 + jv) := hfit.of_le (by omega)
  have f3 : Fits w (y₀.mem (PX + 1 + jv) + 1) := hfit.of_le (by omega)
  have f4 : Fits w (jv + jv) := hfit.of_le (by omega)
  have f5 : Fits w (IXa + (jv + jv)) := hfit.of_le (by omega)
  have f6 : Fits w (PR + 1) := hfit.of_le (by omega)
  have f7 : Fits w (PR + 1 + I) := hfit.of_le (by omega)
  have f8 : Fits w (y₀.mem (PR + 1 + I) + 1) := hfit.of_le (by omega)
  have f9 : Fits w (Aa + jv) := hfit.of_le (by omega)
  have f10 : Fits w (jv + 1) := hfit.of_le (by omega)
  set Up := y₀.mem (y₀.mem (PX + 1 + jv) + 1) with hUp
  set U₀ := y₀.mem (y₀.mem (PR + 1 + I) + 1) with hU₀
  unfold atomBody
  wram_exec [ypX, yone, hjv, hrd₁, hrd₂, yix, hrd₃, ypR, hrd₄, hrd₅]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ t → r ≠ u → r ≠ e0 → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ lPq := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ lPone := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ lPh := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ lPl := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ lPp := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ lNn := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ lPz := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ lPz0 := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : r ≠ lBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : r ≠ lHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₁₁ : r ≠ lFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  have hmF : ∀ a < f₀, x₁.mem a = y₀.mem a := fun a ha => by rw [em₁, hmy a (by omega)]
  have hFf : f₀ ≤ y.regs frontier := by omega
  have hKj : X[jv].2.length ≤ K := hKR _ hXmem
  have hbz : ∀ v ∈ X[jv].2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b := hbR _ hXmem
  have hbz₀ : ∀ v ∈ R[I].2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b :=
    hbR _ (List.getElem_mem hIl)
  obtain ⟨y₁, hy₁, hO₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩ :=
    LabelCosetW.exec_rename C (lbank C) (StabGensW.bank_injective _) hw x₁ (gens := gens)
      (perms := perms) (z := X[jv].2) (z₀ := R[I].2) (f := y.regs frontier) (b := b) (Q := Q)
      (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp [yr' beta (by simp) (by simp), hbeta])
      (by show x₁.regs lHalf = w / 2; subst hx₁; wram_simp [yr' half (by simp) (by simp), hhalf])
      (by show x₁.regs lFr = y.regs frontier; subst hx₁; wram_simp)
      (by show VecListAt w x₁.mem (x₁.regs lPq) Q (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr' pq (by simp) (by simp)]; exact vecListAt_mono (hQ.mono_mem fun a ha => hmy a (by omega)) hFf)
      (by show GLPairAt w x₁.mem (x₁.regs lPone) (1 : GL (Fin d) ℤ) (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr' pone (by simp) (by simp)]
          exact (hone'.mono_mem fun a ha => hmy a (by omega)).mono hFf)
      (by show GLPairListAt w x₁.mem (x₁.regs lPh) gens (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr' ph (by simp) (by simp)]
          exact (hgp.mono_mem fun a ha => hmy a (by omega)).mono hFf)
      (by show GLListAt w x₁.mem (x₁.regs lPl) gens (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr' pl (by simp) (by simp)]
          exact (hgl.mono_mem fun a ha => hmy a (by omega)).mono hFf)
      (by show PermListAt w x₁.mem (x₁.regs lPp) perms (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          rw [yr' pp (by simp) (by simp)]
          exact (hperms.mono_mem fun a ha => hmy a (by omega)).mono hFf)
      (by show x₁.regs lNn = m; subst hx₁; wram_simp [yr' nn (by simp) (by simp), hn])
      (by show VecListAt w x₁.mem (x₁.regs lPz) (X[jv].2).get (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          exact vecListAt_mono (hz.mono_mem fun a ha => hmy a (by omega)) hFf)
      (by show VecListAt w x₁.mem (x₁.regs lPz0) (R[I].2).get (y.regs frontier)
          rw [em₁]; subst hx₁; wram_simp
          exact vecListAt_mono (hz₀.mono_mem fun a ha => hmy a (by omega)) hFf)
      hQpd hgQ hbQ hbz hbz₀
      (hfit.of_le (by
        have := labelCoset_alloc_mono C d b gens.length m hKj
        rw [← hA] at this; omega))
  refine WP.of_execWithin hy₁ ?_
  have k₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun k => StabGensW.bank_ne _ k hr
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs lFr = F := ⟨_, rfl⟩
  obtain ⟨Rp, hRp⟩ : ∃ p, y₁.regs lRes = p := ⟨_, rfl⟩
  have hatomeq := atomOf_eq O hQpd hgQ perms hXmem
  have hO₁' : HFObjAt w y₁.mem Rp (atomOf O Q gens perms (R.map Prod.snd) X[jv]) F₁ := by
    rw [hatomeq, ← hRp, ← hF₁]; exact hO₁
  have hlo₁' : y.regs frontier ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ y.regs frontier + A := by
    have := labelCoset_alloc_mono C d b gens.length m hKj
    rw [← hA] at this
    have h' : F₁ ≤ y.regs frontier + LabelCosetW.alloc C d b gens.length X[jv].2.length m :=
      hF₁ ▸ hhi₁
    omega
  have hm₁ : ∀ a < y.regs frontier, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁atom : y₁.regs atom = Aa := by
    rw [k₁ atom (by simp), g₁ atom (by simp) (by simp) (by simp) (by simp), yatom]
  have y₁j : y₁.regs j = jv := by
    rw [k₁ j (by simp), g₁ j (by simp) (by simp) (by simp) (by simp), hjv]
  have y₁one : y₁.regs one = 1 := by
    rw [k₁ one (by simp), g₁ one (by simp) (by simp) (by simp) (by simp), yone]
  have hsj : y₁.mem (Aa + jv) = 2 ^ w - 1 := by
    rw [hm₁ _ (by omega)]; exact hsent jv le_rfl hlt
  have hFF : Fits w F₁ := hfit.of_le (by omega)
  have hcg := update_of_sent (v := Rp) hsj
  have hti : atomBodyTime C d b gens.length K m = LabelCosetW.time C d b gens.length K m + 30 := rfl
  have htm := labelCoset_time_mono C d b gens.length m hKj
  wram_exec [hF₁, y₁atom, y₁j, hRp, y₁one]
  refine ⟨?_, by wram_simp⟩
  refine ⟨fun r hr h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp; omega, by wram_simp; rw [hjA']; omega,
    fun a ha => ?_, fun i hi hij => ?_, fun i hij hi => ?_⟩
  · wram_simp
    rw [k₁ r hr, g₁ r hr h₃ h₄ h₅, hreg r hr h₁ h₂ h₃ h₄ h₅]
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · wram_simp
      rw [hm₁ _ (by omega)]
      exact hfObjAt_congr_sent hFF h3 hm
        (hfObjAt_mono ((hdone i hi hij).mono_mem fun a ha => hm₁ a ha) hlo₁') hcg
    · wram_simp
      exact hfObjAt_congr_sent hFF h3 hm hO₁' hcg
  · wram_simp
    rw [hm₁ _ (by omega)]
    exact hsent i (by omega) hi

/-- **The atoms** of the records of `X`. -/
def atomPhase (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  ram[ j ← #0; ⟪atomLoop C⟫ ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The atom phase**: the atoms `atomOf T X[i]` (`LabelCosetW`), their pointers in the reserved,
sentinel-filled cells `Aa + i`. -/
theorem atomPhase_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d b K m f₀ IXa Aa : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hone : y.regs one = 1)
    (hn : y.regs nn = m) (hix : y.regs ix = IXa) (hatom : y.regs atom = Aa)
    (hfr : y.regs frontier = Aa + X.length) (hnX : y.regs nX = X.length)
    (hf₀ : f₀ ≤ IXa) (hIXA : IXa + 2 * X.length ≤ Aa)
    (hQ : VecListAt w y.mem (y.regs pq) Q f₀)
    (hone' : GLPairAt w y.mem (y.regs pone) (1 : GL (Fin d) ℤ) f₀)
    (hgp : GLPairListAt w y.mem (y.regs ph) gens f₀)
    (hgl : GLListAt w y.mem (y.regs pl) gens f₀)
    (hperms : PermListAt w y.mem (y.regs pp) perms f₀)
    (hR : RecordListAt w y.mem (y.regs pR) R f₀)
    (hX : RecordListAt w y.mem (y.regs pX) X f₀)
    (hIX : PairsAt y.mem IXa (X.map (iposOf O Q gens (R.map Prod.snd))))
    (hXR : ∀ r ∈ X, r ∈ R)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ R, r.2.length ≤ K) (h3 : 3 < 2 ^ w - 1) (hm : m < 2 ^ w - 1)
    (hsent : ∀ i < X.length, y.mem (Aa + i) = 2 ^ w - 1)
    (hfit : Fits w (Aa + X.length + X.length * LabelCosetW.alloc C d b gens.length K m)) :
    ∃ z, ExecWithin w (atomPhase C) y z
        (X.length * (atomBodyTime C d b gens.length K m + 2) + 3) ∧
      (∀ i (hi : i < X.length),
        HFObjAt w z.mem (z.mem (Aa + i)) (atomOf O Q gens perms (R.map Prod.snd) X[i])
          (z.regs frontier)) ∧
      Aa + X.length ≤ z.regs frontier ∧
      z.regs frontier ≤ Aa + X.length + X.length * LabelCosetW.alloc C d b gens.length K m ∧
      (∀ a < Aa, z.mem a = y.mem a) ∧
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
        r ≠ frontier → r ≠ j → r ≠ t → r ≠ u → r ≠ e0 → z.regs r = y.regs r) := by
  set A := LabelCosetW.alloc C d b gens.length K m with hA
  have h0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  unfold atomPhase
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have r₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ j →
      y₁.regs r = y.regs r := by
    intro r h₁
    subst hy₁
    wram_simp
  have hj₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := j) (limit := nX) (N := X.length)
    (body := atomBody C) (T := atomBodyTime C d b gens.length K m)
    (fun jn z => AtomInv C w y₁ Q gens perms R X Aa (Aa + X.length) A jn z)
    (fun z hz => by
      rw [hz.1 nX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        r₁ nX (by simp), hnX])
    (fun z hz hlt => atomBody_step C hw y₁ (f₀ := f₀) (IXa := IXa) (b := b) (K := K)
      (by rw [r₁ beta (by simp), hbeta]) (by rw [r₁ half (by simp), hhalf])
      (by rw [r₁ one (by simp), hone]) (by rw [r₁ nn (by simp), hn])
      (by rw [r₁ ix (by simp), hix]) (by rw [r₁ atom (by simp), hatom]) hf₀ hIXA le_rfl
      (by rw [em₁, r₁ pq (by simp)]; exact hQ) (by rw [em₁, r₁ pone (by simp)]; exact hone')
      (by rw [em₁, r₁ ph (by simp)]; exact hgp) (by rw [em₁, r₁ pl (by simp)]; exact hgl)
      (by rw [em₁, r₁ pp (by simp)]; exact hperms) (by rw [em₁, r₁ pR (by simp)]; exact hR)
      (by rw [em₁, r₁ pX (by simp)]; exact hX) (by rw [em₁]; exact hIX) hXR hQpd hgQ hbQ hbR hKR
      h3 hm hfit z hz hlt)
    (by rw [hj₁]; exact Nat.zero_le _)
    (by
      rw [hj₁]
      refine ⟨fun r _ _ _ _ _ _ => rfl, by rw [r₁ frontier (by simp), hfr],
        by rw [r₁ frontier (by simp), hfr]; omega, fun a _ => rfl,
        fun i _ hi => absurd hi (Nat.not_lt_zero _), fun i _ hi => ?_⟩
      rw [em₁]; exact hsent i hi)
  rw [hj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hreg₂, hlo₂, hhi₂, hmem₂, hdone₂, -⟩ := hI₂
  exact ⟨by omega, fun i hi => hdone₂ i hi hi, hlo₂, hhi₂, fun a ha => by rw [hmem₂ a ha, em₁],
    fun r hr h₁ h₂ h₃ h₄ h₅ => by rw [hreg₂ r hr h₁ h₂ h₃ h₄ h₅, r₁ r h₂]⟩

/-! #### The cells -/

/-- The records of the first `jn` entries of `X` at the index position `E`, as atoms. -/
def cellAtoms (O : MembershipOracle) {d m : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d))
    (E : ℕ × ℕ) (jn : ℕ) : List (HFObj m) :=
  ((X.take jn).filter fun r => decide (iposOf O Q gens (R.map Prod.snd) r = E)).map
    (atomOf O Q gens perms (R.map Prod.snd))

/-- One more record in `cellAtoms`. -/
theorem cellAtoms_succ (O : MembershipOracle) {d m : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d))
    (E : ℕ × ℕ) {jn : ℕ} (hjn : jn < X.length) :
    cellAtoms O Q gens perms R X E (jn + 1) = cellAtoms O Q gens perms R X E jn ++
      (if iposOf O Q gens (R.map Prod.snd) X[jn] = E then
        [atomOf O Q gens perms (R.map Prod.snd) X[jn]] else []) := by
  unfold cellAtoms
  rw [List.take_succ_eq_append_getElem hjn, List.filter_append, List.map_append]
  congr 1
  by_cases h : iposOf O Q gens (R.map Prod.snd) X[jn] = E
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

/-- The invariant of the inner cell loop (position `E`, node at `SN`) after `jn` records. -/
def CellInnerInv (C : MembershipCode O) (w : ℕ)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d m : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d)) (E : ℕ × ℕ) (SN FA jn : ℕ)
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) : Prop :=
  (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u → r ≠ c →
      r ≠ jj → y.regs r = y₀.regs r) ∧
    (∀ a, (a < SN + 2 ∨ SN + 2 + X.length ≤ a) → y.mem a = y₀.mem a) ∧
    y.regs c = (cellAtoms O Q gens perms R X E jn).length ∧
    ∀ i (hi : i < (cellAtoms O Q gens perms R X E jn).length),
      HFObjAt w y.mem (y.mem (SN + 2 + i)) (cellAtoms O Q gens perms R X E jn)[i] FA

/-- The number of records in a cell is at most the number read. -/
theorem length_cellAtoms_le (O : MembershipOracle) {d m : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d))
    (E : ℕ × ℕ) (jn : ℕ) : (cellAtoms O Q gens perms R X E jn).length ≤ jn := by
  unfold cellAtoms
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- One record of a cell. -/
theorem cellInner_step (C : MembershipCode O) {w : ℕ}
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d m IXa Aa SN FA : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)}
    (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2) (hix : y₀.regs ix = IXa)
    (hatom : y₀.regs atom = Aa) (hsn : y₀.regs sn = SN) (hnX : y₀.regs nX = X.length)
    (hIXSN : IXa + 2 * X.length ≤ SN) (hASN : Aa + X.length ≤ SN) (hFA : FA ≤ SN)
    (hIX : PairsAt y₀.mem IXa (X.map (iposOf O Q gens (R.map Prod.snd))))
    (hat : ∀ i (hi : i < X.length),
      HFObjAt w y₀.mem (y₀.mem (Aa + i)) (atomOf O Q gens perms (R.map Prod.snd) X[i]) FA)
    (hfit : Fits w (SN + 2 + X.length))
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (hy : CellInnerInv C w y₀ Q gens perms R X (y₀.regs e0, y₀.regs e1) SN FA (y.regs jj) y)
    (hlt : y.regs jj < X.length) :
    ∃ y', ExecWithin w (cellInner C) y y' 16 ∧
      CellInnerInv C w y₀ Q gens perms R X (y₀.regs e0, y₀.regs e1) SN FA (y.regs jj + 1) y' ∧
      y'.regs jj = y.regs jj + 1 := by
  obtain ⟨hreg, hmem, hc, hdone⟩ := hy
  obtain ⟨jn, hjn⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjn] at hc hdone hlt ⊢
  have yr := hreg
  have yone : y.regs one = 1 := by rw [yr one (by simp) (by simp) (by simp) (by simp), hone]
  have ytwo : y.regs two = 2 := by rw [yr two (by simp) (by simp) (by simp) (by simp), htwo]
  have yix : y.regs ix = IXa := by rw [yr ix (by simp) (by simp) (by simp) (by simp), hix]
  have yatom : y.regs atom = Aa := by rw [yr atom (by simp) (by simp) (by simp) (by simp), hatom]
  have ysn : y.regs sn = SN := by rw [yr sn (by simp) (by simp) (by simp) (by simp), hsn]
  have ye0 : y.regs e0 = y₀.regs e0 := yr e0 (by simp) (by simp) (by simp) (by simp)
  have ye1 : y.regs e1 = y₀.regs e1 := yr e1 (by simp) (by simp) (by simp) (by simp)
  have hp := hIX jn (by rw [List.length_map]; exact hlt)
  simp only [List.getElem_map] at hp
  have hm1 : y.mem (IXa + (jn + jn)) = (iposOf O Q gens (R.map Prod.snd) X[jn]).1 := by
    rw [hmem _ (Or.inl (by omega))]; exact hp.1
  have hm2 : y.mem (IXa + (jn + jn) + 1) = (iposOf O Q gens (R.map Prod.snd) X[jn]).2 := by
    rw [hmem _ (Or.inl (by omega))]; exact hp.2
  have hm3 : y.mem (Aa + jn) = y₀.mem (Aa + jn) := hmem _ (Or.inl (by omega))
  have hcl := length_cellAtoms_le O Q gens perms R X (y₀.regs e0, y₀.regs e1) jn
  have hsucc := cellAtoms_succ O Q gens perms R X (y₀.regs e0, y₀.regs e1) hlt
  have f1 : Fits w (jn + jn) := hfit.of_le (by omega)
  have f2 : Fits w (IXa + (jn + jn)) := hfit.of_le (by omega)
  have f3 : Fits w (IXa + (jn + jn) + 1) := hfit.of_le (by omega)
  have f4 : Fits w (Aa + jn) := hfit.of_le (by omega)
  have f5 : Fits w (SN + 2) := hfit.of_le (by omega)
  have f6 : Fits w (SN + 2 + (cellAtoms O Q gens perms R X (y₀.regs e0, y₀.regs e1) jn).length) :=
    hfit.of_le (by omega)
  have f7 : Fits w ((cellAtoms O Q gens perms R X (y₀.regs e0, y₀.regs e1) jn).length + 1) :=
    hfit.of_le (by omega)
  have f8 : Fits w (jn + 1) := hfit.of_le (by omega)
  have keep : ∀ (z : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))),
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
        r ≠ c → r ≠ jj → z.regs r = y.regs r) →
      ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
        r ≠ c → r ≠ jj → z.regs r = y₀.regs r :=
    fun z hz r h₁ h₂ h₃ h₄ => (hz r h₁ h₂ h₃ h₄).trans (hreg r h₁ h₂ h₃ h₄)
  unfold cellInner
  by_cases hE : iposOf O Q gens (R.map Prod.snd) X[jn] = (y₀.regs e0, y₀.regs e1)
  · have h1 : (iposOf O Q gens (R.map Prod.snd) X[jn]).1 = y₀.regs e0 := by rw [hE]
    have h2 : (iposOf O Q gens (R.map Prod.snd) X[jn]).2 = y₀.regs e1 := by rw [hE]
    rw [ite_eq_left hE] at hsucc
    wram_exec [yix, hjn, hm1, ye0, h1, yone, hm2, ye1, h2, yatom, hm3, ysn, ytwo, hc]
    refine ⟨⟨keep _ fun r h₁ h₂ h₃ h₄ => by wram_simp, fun a ha => ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp
      rw [hmem a ha]
    · wram_simp
      rw [hsucc, List.length_append, List.length_singleton]
    · rw [hsucc]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [List.getElem_append_left hi]
        wram_simp
        refine (hdone i hi).mono_mem fun a ha => ?_
        rw [Function.update_of_ne (by omega)]
      · rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        wram_simp
        refine (hat jn hlt).mono_mem fun a ha => ?_
        rw [Function.update_of_ne (by omega), hmem a (Or.inl (by omega))]
  · rw [ite_eq_right hE, List.append_nil] at hsucc
    by_cases h1 : (iposOf O Q gens (R.map Prod.snd) X[jn]).1 = y₀.regs e0
    · have h2 : (iposOf O Q gens (R.map Prod.snd) X[jn]).2 ≠ y₀.regs e1 := fun h2 =>
        hE (Prod.ext h1 h2)
      wram_exec [yix, hjn, hm1, ye0, h1, yone, hm2, ye1, h2]
      refine ⟨⟨keep _ fun r h₁ h₂ h₃ h₄ => by wram_simp, fun a ha => ?_, ?_, ?_⟩, by wram_simp⟩
      · wram_simp
        rw [hmem a ha]
      · wram_simp
        rw [hsucc, hc]
      · rw [hsucc]
        intro i hi
        wram_simp
        exact hdone i hi
    · wram_exec [yix, hjn, hm1, ye0, h1, yone]
      refine ⟨⟨keep _ fun r h₁ h₂ h₃ h₄ => by wram_simp, fun a ha => ?_, ?_, ?_⟩, by wram_simp⟩
      · wram_simp
        rw [hmem a ha]
      · wram_simp
        rw [hsucc, hc]
      · rw [hsucc]
        intro i hi
        wram_simp
        exact hdone i hi

/-- All records read: the cell of `cellI`. -/
theorem cellAtoms_length (O : MembershipOracle) {d m : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d))
    (E : ℕ × ℕ) :
    cellI O Q gens perms R X E = .set (cellAtoms O Q gens perms R X E X.length) := by
  unfold cellI cellAtoms
  rw [List.take_length]

/-- The instruction bound of one cell, for `N` records. -/
def cellBodyTime (N : ℕ) : ℕ := N * 18 + 16

/-- The invariant of the cell loop after `kn` positions (cell nodes of size `SZ` from `SN0`). -/
def CellInv (C : MembershipCode O) (w : ℕ)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d m : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d)) (D : List (ℕ × ℕ))
    (SN0 SZ kn : ℕ) (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) : Prop :=
  (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u → r ≠ e0 →
      r ≠ e1 → r ≠ c → r ≠ jj → r ≠ sn → r ≠ k → y.regs r = y₀.regs r) ∧
    y.regs sn = SN0 + kn * SZ ∧ (∀ a < SN0, y.mem a = y₀.mem a) ∧
    ∀ k' (hk' : k' < D.length), k' < kn →
      HFObjAt w y.mem (SN0 + k' * SZ) (cellI O Q gens perms R X D[k']) (SN0 + (k' + 1) * SZ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- One cell. -/
theorem cellBody_step (C : MembershipCode O) {w : ℕ}
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d m IXa Aa POSa FA SN0 : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)} {D : List (ℕ × ℕ)}
    (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2) (hthree : y₀.regs three = 3)
    (hix : y₀.regs ix = IXa) (hatom : y₀.regs atom = Aa) (hpos : y₀.regs pos = POSa)
    (hnX : y₀.regs nX = X.length) (hsz : y₀.regs sz = X.length + 2)
    (hIXSN : IXa + 2 * X.length ≤ SN0) (hASN : Aa + X.length ≤ SN0) (hFA : FA ≤ SN0)
    (hPSN : POSa + 2 * D.length ≤ SN0)
    (hIX : PairsAt y₀.mem IXa (X.map (iposOf O Q gens (R.map Prod.snd))))
    (hD : PairsAt y₀.mem POSa D)
    (hat : ∀ i (hi : i < X.length),
      HFObjAt w y₀.mem (y₀.mem (Aa + i)) (atomOf O Q gens perms (R.map Prod.snd) X[i]) FA)
    (hfit : Fits w (SN0 + D.length * (X.length + 2)))
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (hy : CellInv C w y₀ Q gens perms R X D SN0 (X.length + 2) (y.regs k) y)
    (hlt : y.regs k < D.length) :
    ∃ y', ExecWithin w (cellBody C) y y' (cellBodyTime X.length) ∧
      CellInv C w y₀ Q gens perms R X D SN0 (X.length + 2) (y.regs k + 1) y' ∧
      y'.regs k = y.regs k + 1 := by
  obtain ⟨hreg, hsnv, hmem, hdone⟩ := hy
  obtain ⟨kn, hkn⟩ : ∃ v, y.regs k = v := ⟨_, rfl⟩
  rw [hkn] at hsnv hdone hlt ⊢
  set SN := SN0 + kn * (X.length + 2) with hSN
  have hSNk : SN0 + (kn + 1) * (X.length + 2) = SN + (X.length + 2) := by rw [hSN, Nat.succ_mul]; ring
  have hkD : (kn + 1) * (X.length + 2) ≤ D.length * (X.length + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have yr := hreg
  have yone : y.regs one = 1 := by
    rw [yr one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have ytwo : y.regs two = 2 := by
    rw [yr two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htwo]
  have ythree : y.regs three = 3 := by
    rw [yr three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hthree]
  have ypos : y.regs pos = POSa := by
    rw [yr pos (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpos]
  have ysz : y.regs sz = X.length + 2 := by
    rw [yr sz (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hsz]
  have hp := hD kn hlt
  have hm1 : y.mem (POSa + (kn + kn)) = D[kn].1 := by rw [hmem _ (by omega)]; exact hp.1
  have hm2 : y.mem (POSa + (kn + kn) + 1) = D[kn].2 := by rw [hmem _ (by omega)]; exact hp.2
  have f1 : Fits w (kn + kn) := hfit.of_le (by omega)
  have f2 : Fits w (POSa + (kn + kn)) := hfit.of_le (by omega)
  have f3 : Fits w (POSa + (kn + kn) + 1) := hfit.of_le (by omega)
  have f4 : Fits w SN := hfit.of_le (by omega)
  have f5 : Fits w (SN + 1) := hfit.of_le (by omega)
  have f6 : Fits w (SN + (X.length + 2)) := hfit.of_le (by omega)
  have f7 : Fits w (kn + 1) := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  unfold cellBody
  wram_exec [hkn, ypos, hm1, yone, hm2, hsnv, ythree]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update y.mem SN 3 := by subst hy₁; rfl
  have r₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ e0 →
      r ≠ e1 → r ≠ c → r ≠ jj → y₁.regs r = y.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅
    subst hy₁
    wram_simp
  have y₁e0 : y₁.regs e0 = D[kn].1 := by subst hy₁; wram_simp
  have y₁e1 : y₁.regs e1 = D[kn].2 := by subst hy₁; wram_simp
  have y₁jj : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have y₁c : y₁.regs c = 0 := by subst hy₁; wram_simp
  have y₁r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
      r ≠ e0 → r ≠ e1 → r ≠ c → r ≠ jj → r ≠ sn → r ≠ k → y₁.regs r = y₀.regs r :=
    fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => (r₁ r h₁ h₃ h₄ h₅ h₆).trans (yr r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)
  have hm₁ : ∀ a < SN0, y₁.mem a = y₀.mem a := fun a ha => by
    rw [em₁, Function.update_of_ne (by omega), hmem a ha]
  have hE : (y₁.regs e0, y₁.regs e1) = D[kn] := by rw [y₁e0, y₁e1]
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := nX) (N := X.length)
    (body := cellInner C) (T := 16)
    (fun jn z => CellInnerInv C w y₁ Q gens perms R X (y₁.regs e0, y₁.regs e1) SN FA jn z)
    (fun z hz => by
      rw [hz.1 nX (by simp) (by simp) (by simp) (by simp),
        y₁r nX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnX])
    (fun z hz hlt => cellInner_step C y₁ (IXa := IXa) (Aa := Aa)
      (by rw [r₁ one (by simp) (by simp) (by simp) (by simp) (by simp), yone])
      (by rw [r₁ two (by simp) (by simp) (by simp) (by simp) (by simp), ytwo])
      (by rw [y₁r ix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), hix])
      (by rw [y₁r atom (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), hatom])
      (by rw [r₁ sn (by simp) (by simp) (by simp) (by simp) (by simp), hsnv])
      (by rw [y₁r nX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), hnX])
      (by omega) (by omega) (by omega)
      (fun i hi => by
        have hi' := hi
        rw [List.length_map] at hi'
        rw [hm₁ _ (by omega), hm₁ _ (by omega)]
        exact hIX i hi)
      (fun i hi => by
        rw [hm₁ _ (by omega)]
        exact (hat i hi).mono_mem fun a ha => hm₁ a (by omega))
      (hfit.of_le (by omega)) z hz hlt)
    (by rw [y₁jj]; exact Nat.zero_le _)
    (by
      rw [y₁jj]
      refine ⟨fun r _ _ _ _ => rfl, fun a _ => rfl, ?_, fun i hi => ?_⟩
      · rw [y₁c]; simp [cellAtoms]
      · simp [cellAtoms] at hi)
  rw [y₁jj, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hreg₂, hmem₂, hc₂, hdone₂⟩ := hI₂
  rw [hE] at hc₂ hdone₂
  have y₂r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
      r ≠ e0 → r ≠ e1 → r ≠ c → r ≠ jj → r ≠ sn → r ≠ k → y₂.regs r = y₀.regs r :=
    fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => (hreg₂ r h₁ h₂ h₅ h₆).trans (y₁r r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)
  have y₂sn : y₂.regs sn = SN := by
    rw [hreg₂ sn (by simp) (by simp) (by simp) (by simp), r₁ sn (by simp) (by simp) (by simp)
      (by simp) (by simp), hsnv]
  have y₂one : y₂.regs one = 1 := by
    rw [y₂r one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have y₂sz : y₂.regs sz = X.length + 2 := by
    rw [y₂r sz (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hsz]
  have y₂k : y₂.regs k = kn := by
    rw [hreg₂ k (by simp) (by simp) (by simp) (by simp), r₁ k (by simp) (by simp) (by simp)
      (by simp) (by simp), hkn]
  have hm₂ : ∀ a < SN0, y₂.mem a = y₀.mem a := fun a ha => by
    rw [hmem₂ a (Or.inl (by omega)), hm₁ a ha]
  have hcl := length_cellAtoms_le O Q gens perms R X D[kn] X.length
  have hcd := cellAtoms_length O Q gens perms R X D[kn]
  have hSN3 : y₂.mem SN = 3 := by
    rw [hmem₂ SN (Or.inl (by omega)), em₁, Function.update_self]
  have hti : cellBodyTime X.length = X.length * 18 + 16 := rfl
  wram_exec [y₂sn, y₂one, y₂sz, y₂k]
  refine ⟨?_, by wram_simp⟩
  refine ⟨fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, by wram_simp; rw [hSNk], fun a ha => ?_,
    fun k' hk' hkk => ?_⟩
  · wram_simp
    exact y₂r r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · wram_simp
    rw [hm₂ a ha]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hkk with hkk | rfl
    · wram_simp
      refine (hdone k' hk' hkk).mono_mem fun a ha => ?_
      have hle : SN0 + (k' + 1) * (X.length + 2) ≤ SN := by
        rw [hSN]
        have := Nat.mul_le_mul_right (X.length + 2) (show k' + 1 ≤ kn by omega)
        omega
      rw [Function.update_of_ne (by omega), hmem₂ a (Or.inl (by omega)), em₁,
        Function.update_of_ne (by omega)]
    · wram_simp
      rw [hcd, hSNk]
      refine HFObjAt.set _ (by omega) ?_ ?_ fun i hi => ?_
      · rw [Function.update_of_ne (by omega)]
        exact hSN3
      · rw [Function.update_self, hc₂]
      · rw [Function.update_of_ne (by omega)]
        exact hfObjAt_mono ((hdone₂ i hi).mono_mem fun a ha => by
          rw [Function.update_of_ne (by omega)]) (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The cell phase**: the cell nodes `cellI D[k]`, of size `|X| + 2` from `SN0`. -/
theorem cellLoop_exec (C : MembershipCode O) {w : ℕ}
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d m IXa Aa POSa FA SN0 : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)} {D : List (ℕ × ℕ)}
    (hone : y.regs one = 1) (htwo : y.regs two = 2) (hthree : y.regs three = 3)
    (hix : y.regs ix = IXa) (hatom : y.regs atom = Aa) (hpos : y.regs pos = POSa)
    (hnX : y.regs nX = X.length) (hsz : y.regs sz = X.length + 2) (hnp : y.regs np = D.length)
    (hk : y.regs k = 0) (hsn : y.regs sn = SN0)
    (hIXSN : IXa + 2 * X.length ≤ SN0) (hASN : Aa + X.length ≤ SN0) (hFA : FA ≤ SN0)
    (hPSN : POSa + 2 * D.length ≤ SN0)
    (hIX : PairsAt y.mem IXa (X.map (iposOf O Q gens (R.map Prod.snd))))
    (hD : PairsAt y.mem POSa D)
    (hat : ∀ i (hi : i < X.length),
      HFObjAt w y.mem (y.mem (Aa + i)) (atomOf O Q gens perms (R.map Prod.snd) X[i]) FA)
    (hfit : Fits w (SN0 + D.length * (X.length + 2))) :
    ∃ z, ExecWithin w (cellLoop C) y z (D.length * (cellBodyTime X.length + 2) + 2) ∧
      z.regs sn = SN0 + D.length * (X.length + 2) ∧ (∀ a < SN0, z.mem a = y.mem a) ∧
      (∀ k' (hk' : k' < D.length),
        HFObjAt w z.mem (SN0 + k' * (X.length + 2)) (cellI O Q gens perms R X D[k'])
          (SN0 + (k' + 1) * (X.length + 2))) ∧
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u → r ≠ e0 →
        r ≠ e1 → r ≠ c → r ≠ jj → r ≠ sn → r ≠ k → z.regs r = y.regs r) := by
  obtain ⟨z, hz, ⟨hreg, hsnz, hmem, hdone⟩, -⟩ := ExecWithin.loop_count (index := k) (limit := np)
    (N := D.length) (body := cellBody C) (T := cellBodyTime X.length)
    (fun kn z => CellInv C w y Q gens perms R X D SN0 (X.length + 2) kn z)
    (fun z hz => by
      rw [hz.1 np (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hnp])
    (fun z hz hlt => cellBody_step C y hone htwo hthree hix hatom hpos hnX hsz hIXSN hASN hFA hPSN
      hIX hD hat hfit z hz hlt)
    (by rw [hk]; exact Nat.zero_le _)
    (by
      rw [hk]
      exact ⟨fun r _ _ _ _ _ _ _ _ => rfl, by rw [hsn]; omega, fun a _ => rfl,
        fun k' _ h => absurd h (Nat.not_lt_zero _)⟩)
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz, hsnz, hmem, fun k' hk' => hdone k' hk' hk', hreg⟩

/-- The invariant of the slot loop after `kn` pointers. -/
def SlotInv (C : MembershipCode O)
    (y₀ : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))
    (TN2 SN0 SZ P kn : ℕ)
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))))  : Prop :=
  (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ sn → r ≠ k →
      y.regs r = y₀.regs r) ∧
    y.regs sn = SN0 + kn * SZ ∧ (∀ a, (a < TN2 ∨ TN2 + P ≤ a) → y.mem a = y₀.mem a) ∧
    ∀ k' < kn, y.mem (TN2 + k') = SN0 + k' * SZ

set_option maxRecDepth 8000 in
/-- **The slot loop**: the pointers to the cell nodes in the tuple node. -/
theorem slotLoop_exec (C : MembershipCode O) {w : ℕ}
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {TN2 SN0 SZ P : ℕ}
    (hone : y.regs one = 1) (htn2 : y.regs tn2 = TN2) (hsz : y.regs sz = SZ)
    (hnp : y.regs np = P) (hk : y.regs k = 0) (hsn : y.regs sn = SN0)
    (hfit : Fits w (TN2 + P)) (hfit₂ : Fits w (SN0 + P * SZ)) :
    ∃ z, ExecWithin w (slotLoop C) y z (P * 6 + 2) ∧
      (∀ a, (a < TN2 ∨ TN2 + P ≤ a) → z.mem a = y.mem a) ∧
      (∀ k' < P, z.mem (TN2 + k') = SN0 + k' * SZ) ∧
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ sn → r ≠ k →
        z.regs r = y.regs r) := by
  obtain ⟨z, hz, ⟨hreg, -, hmem, hdone⟩, -⟩ := ExecWithin.loop_count (index := k) (limit := np)
    (N := P) (body := slotBody C) (T := 4) (fun kn z => SlotInv C y TN2 SN0 SZ P kn z)
    (fun z hz => by rw [hz.1 np (by simp) (by simp) (by simp), hnp])
    (fun z hz hlt => by
      obtain ⟨hreg, hsnz, hmem, hdone⟩ := hz
      obtain ⟨kn, hkn⟩ : ∃ v, z.regs k = v := ⟨_, rfl⟩
      rw [hkn] at hsnz hdone hlt ⊢
      have zone : z.regs one = 1 := by rw [hreg one (by simp) (by simp) (by simp), hone]
      have ztn2 : z.regs tn2 = TN2 := by rw [hreg tn2 (by simp) (by simp) (by simp), htn2]
      have zsz : z.regs sz = SZ := by rw [hreg sz (by simp) (by simp) (by simp), hsz]
      have hkS : (kn + 1) * SZ ≤ P * SZ := Nat.mul_le_mul_right _ (by omega)
      have f1 : Fits w (TN2 + kn) := hfit.of_le (by omega)
      have f2 : Fits w (SN0 + kn * SZ + SZ) := hfit₂.of_le (by rw [Nat.succ_mul] at hkS; omega)
      have f3 : Fits w (kn + 1) := hfit.of_le (by omega)
      unfold slotBody
      wram_exec [ztn2, hkn, hsnz, zsz, zone]
      refine ⟨⟨fun r h₁ h₂ h₃ => ?_, by wram_simp; rw [Nat.succ_mul]; omega, fun a ha => ?_,
        fun k' hk' => ?_⟩, by wram_simp⟩
      · wram_simp
        exact hreg r h₁ h₂ h₃
      · wram_simp
        exact hmem a (by omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
        · wram_simp
          exact hdone k' hk'
        · wram_simp)
    (by rw [hk]; exact Nat.zero_le _)
    (by
      rw [hk]
      exact ⟨fun r _ _ _ => rfl, by rw [hsn]; omega, fun a _ => rfl,
        fun k' h => absurd h (Nat.not_lt_zero _)⟩)
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by omega), hmem, hdone, hreg⟩

/-! #### The whole encoding -/

/-- Constants, the sentinel, and the index positions of `R` and of `X`. -/
def front (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; tmp ← width%; tmp ← tmp - one; vv ← one <<< tmp;
  vv ← vv - one; vv ← vv + vv; vv ← vv + one;
  nR ← *pR; nX ← *pX;
  ir ← frontier; t ← nR + nR; frontier ← frontier + t; pL ← pR; dst ← ir; ⟪idxPhase C⟫;
  ix ← frontier; t ← nX + nX; frontier ← frontier + t; pL ← pX; dst ← ix; ⟪idxPhase C⟫ ]

/-- The distinct positions, then the atoms (in a reserved, sentinel-filled array). -/
def mid (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  pos ← frontier; t ← nR + nR; frontier ← frontier + t; ⟪dedupPhase C⟫;
  atom ← frontier; frontier ← frontier + nX; j ← #0; ⟪CanonTransW.fill t atom j nX vv one⟫;
  ⟪atomPhase C⟫ ]

/-- The cell nodes, the distinguished coset node `[1, →1, →perms]` and the tuple node. -/
def back (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) := ram[
  sn0 ← frontier; sz ← nX + two; sn ← sn0; k ← #0; ⟪cellLoop C⟫; frontier ← sn;
  oFr ← frontier; oN ← nn; ⟪PermOne.program.rename (obank C)⟫; idp ← oRes; frontier ← oFr;
  cn ← frontier; *cn ← one; t ← cn + one; *t ← idp; t ← t + one; *t ← pp; frontier ← t + one;
  tn ← frontier; *tn ← two; t ← tn + one; u ← np + one; *t ← u; tn2 ← tn + two;
  sn ← sn0; k ← #0; ⟪slotLoop C⟫;
  t ← tn2 + np; *t ← cn; frontier ← t + one; res ← tn ]

/-- **`encodeIn O Q gens perms R X`** (`X ⊆ R`). -/
def program (C : MembershipCode O) :
    Code .standard (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) :=
  ram[ ⟪front C⟫; ⟪mid C⟫; ⟪back C⟫ ]

/-- The cells of the front: the index positions and the classes of `R` and `X`. -/
def frontAlloc (C : MembershipCode O) (d b s K nR nX : ℕ) : ℕ :=
  (nR + nX) * (ClassRepW.alloc C d b s K nR + 2)

/-- The instructions of the front. -/
def frontTime (C : MembershipCode O) (d b s K nR nX : ℕ) : ℕ :=
  (nR + nX) * (idxBodyTime C d b s K nR + 2) + 40

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The front**: constants, the sentinel, and the index positions of `R` (at `f`) and of `X`. -/
theorem front_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d b K f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)} {R X : List (Record d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hone' : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs ph) gens f)
    (hR : RecordListAt w x.mem (x.regs pR) R f) (hX : RecordListAt w x.mem (x.regs pX) X f)
    (hXR : ∀ r ∈ X, r ∈ R)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ R, r.2.length ≤ K)
    (hfit : Fits w (f + frontAlloc C d b gens.length K R.length X.length)) :
    ∃ y, ExecWithin w (front C) x y (frontTime C d b gens.length K R.length X.length) ∧
      y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧
      y.regs vv = 2 ^ w - 1 ∧ y.regs nR = R.length ∧ y.regs nX = X.length ∧
      y.regs ir = f ∧ f + 2 * R.length ≤ y.regs ix ∧
      y.regs ix + 2 * X.length ≤ y.regs frontier ∧
      y.regs frontier ≤ f + frontAlloc C d b gens.length K R.length X.length ∧
      PairsAt y.mem f (R.map (iposOf O Q gens (R.map Prod.snd))) ∧
      PairsAt y.mem (y.regs ix) (X.map (iposOf O Q gens (R.map Prod.snd))) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 10 →
        y.regs r = x.regs r := by
  set A := ClassRepW.alloc C d b gens.length K R.length with hA
  have eRA : R.length * ClassRepW.alloc C d b gens.length K R.length = R.length * A := rfl
  have eXA : X.length * ClassRepW.alloc C d b gens.length K R.length = X.length * A := rfl
  have hal : frontAlloc C d b gens.length K R.length X.length = (R.length + X.length) * (A + 2) :=
    rfl
  have hRA : R.length * A + X.length * A + 2 * R.length + 2 * X.length =
      (R.length + X.length) * (A + 2) := by ring
  have hti : frontTime C d b gens.length K R.length X.length =
      (R.length + X.length) * (idxBodyTime C d b gens.length K R.length + 2) + 40 := rfl
  have hRT : (R.length + X.length) * (idxBodyTime C d b gens.length K R.length + 2) =
      R.length * (idxBodyTime C d b gens.length K R.length + 2) +
        X.length * (idxBodyTime C d b gens.length K R.length + 2) := by ring
  -- word facts for the sentinel
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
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
  have f1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  have f2 : Fits w 2 := by
    show 2 < 2 ^ w
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have f3 : Fits w 3 := by
    show 3 < 2 ^ w
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hRl : x.mem (x.regs pR) = R.length := hR.2.1
  have hXl : x.mem (x.regs pX) = X.length := hX.2.1
  have hRf := hR.1
  have hXf := hX.1
  have g1 : Fits w (R.length + R.length) := hfit.of_le (by omega)
  have g2 : Fits w (f + (R.length + R.length)) := hfit.of_le (by omega)
  unfold front
  wram_exec [hsh, hV2, hRl, hXl, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have r₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 10 →
      x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ two := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ three := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ tmp := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ vv := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ nR := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ nX := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : r ≠ ir := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₁₁ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    have n₁₂ : r ≠ pL := Fin.ne_of_val_ne (by simp; omega)
    have n₁₃ : r ≠ dst := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hP₁, hlo₁, hhi₁, hmem₁, hreg₁⟩ :=
    idxPhase_exec C hw x₁ (f₀ := f) (D := f) (F₀ := f + (R.length + R.length)) (K := K)
      (L := R) (R := R) (b := b) (Q := Q) (gens := gens)
      (by rw [r₁ beta (by simp), hbeta]) (by rw [r₁ half (by simp), hhalf])
      (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) le_rfl
      (by omega) (by rw [em₁, r₁ pq (by simp)]; exact hQ)
      (by rw [em₁, r₁ pone (by simp)]; exact hone') (by rw [em₁, r₁ ph (by simp)]; exact hgp)
      (by rw [em₁, r₁ pR (by simp)]; exact hR)
      (by rw [em₁, show x₁.regs pL = x.regs pR by subst hx₁; wram_simp]; exact hR)
      hQpd hgQ hbQ hbR hbR hKR (hfit.of_le (by rw [hal]; nlinarith))
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hlo₁ hhi₁
  have y₁r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ frontier → r ≠ j → r ≠ t → r ≠ u → r ≠ nL → y₁.regs r = x₁.regs r := hreg₁
  have y₁nX : y₁.regs nX = X.length := by
    rw [y₁r nX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
  have y₁pX : y₁.regs pX = x.regs pX := by
    rw [y₁r pX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), r₁ pX (by simp)]
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by
    rw [hmem₁ c (by omega) (Or.inl hc), em₁]
  have g3 : Fits w (X.length + X.length) := hfit.of_le (by rw [hal]; nlinarith)
  have g4 : Fits w (F₁ + (X.length + X.length)) := hfit.of_le (by rw [hal]; nlinarith)
  wram_exec [hF₁, y₁nX, y₁pX]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have r₂ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ ix → r ≠ t →
      r ≠ frontier → r ≠ pL → r ≠ dst → x₂.regs r = y₁.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅
    subst hx₂
    wram_simp
  have hmy : ∀ c < f, x₂.mem c = x.mem c := fun c hc => by rw [em₂, hm₁ c hc]
  have xr : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 10 →
      x₂.regs r = x.regs r := fun r hr => by
    rw [r₂ r (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)),
      y₁r r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), r₁ r hr]
  have hRt : (R.length + X.length) * (A + 2) = R.length * A + 2 * R.length + X.length * A +
      2 * X.length := by ring
  obtain ⟨y₂, hy₂, hP₂, hlo₂, hhi₂, hmem₂, hreg₂⟩ :=
    idxPhase_exec C hw x₂ (f₀ := f) (D := F₁) (F₀ := F₁ + (X.length + X.length)) (K := K)
      (L := X) (R := R) (b := b) (Q := Q) (gens := gens)
      (by rw [xr beta (by simp), hbeta]) (by rw [xr half (by simp), hhalf])
      (by rw [r₂ one (by simp) (by simp) (by simp) (by simp) (by simp),
        y₁r one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
          subst hx₁; wram_simp)
      (by subst hx₂; wram_simp) (by subst hx₂; wram_simp) (by omega) (by omega)
      (by rw [xr pq (by simp)]; exact hQ.mono_mem hmy)
      (by rw [xr pone (by simp)]; exact hone'.mono_mem hmy)
      (by rw [xr ph (by simp)]; exact hgp.mono_mem hmy)
      (by rw [xr pR (by simp)]; exact hR.mono_mem hmy)
      (by rw [show x₂.regs pL = x.regs pX by subst hx₂; wram_simp [y₁pX]]; exact hX.mono_mem hmy)
      hQpd hgQ hbQ hbR (fun r hr => hbR r (hXR r hr)) (fun r hr => hKR r (hXR r hr))
      (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hy₂ ?_
  have y₂r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ frontier → r ≠ j → r ≠ t → r ≠ u → r ≠ nL → y₂.regs r = x₂.regs r := hreg₂
  have y₂own : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ frontier → r ≠ j → r ≠ t → r ≠ u → r ≠ nL → r ≠ ix → r ≠ pL → r ≠ dst →
      y₂.regs r = x₁.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
    rw [y₂r r hr h₁ h₂ h₃ h₄ h₅, r₂ r h₆ h₃ h₁ h₇ h₈, y₁r r hr h₁ h₂ h₃ h₄ h₅]
  refine ⟨by rw [hti]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [y₂own one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; subst hx₁; wram_simp
  · rw [y₂own zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; subst hx₁; wram_simp
  · rw [y₂own two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; subst hx₁; wram_simp
  · rw [y₂own three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; subst hx₁; wram_simp
  · rw [y₂own vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; subst hx₁; wram_simp
  · rw [y₂own nR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; subst hx₁; wram_simp
  · rw [y₂r nX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₂ nX (by simp) (by simp) (by simp) (by simp) (by simp), y₁nX]
  · rw [y₂own ir (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; subst hx₁; wram_simp
  · rw [y₂r ix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      show x₂.regs ix = F₁ by subst hx₂; wram_simp]
    omega
  · rw [y₂r ix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      show x₂.regs ix = F₁ by subst hx₂; wram_simp]
    omega
  · rw [hal]; omega
  · intro i hi
    have hi' := hi
    rw [List.length_map] at hi'
    rw [hmem₂ _ (by omega) (Or.inl (by omega)), hmem₂ _ (by omega) (Or.inl (by omega)), em₂]
    exact hP₁ i hi
  · rw [y₂r ix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      show x₂.regs ix = F₁ by subst hx₂; wram_simp]
    exact hP₂
  · intro c hc
    rw [hmem₂ c (by omega) (Or.inl (by omega)), hmy c hc]
  · intro r hr
    rw [y₂r r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), xr r hr]

/-- The cells of the middle part: the distinct positions, the atom array and the atoms. -/
def midAlloc (C : MembershipCode O) (d b s K m nR nX : ℕ) : ℕ :=
  2 * nR + nX * (LabelCosetW.alloc C d b s K m + 1)

/-- The instructions of the middle part. -/
def midTime (C : MembershipCode O) (d b s K m nR nX : ℕ) : ℕ :=
  nR * (dedupBodyTime nR + 2) + nX * (atomBodyTime C d b s K m + 7) + 20

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The middle part**: the distinct index positions of `R` (at the frontier `F`), then the atoms
of the records of `X` (pointers at `F + 2 |R|`, in a sentinel-filled array). -/
theorem mid_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d b K m f F : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hone : y.regs one = 1)
    (hzero : y.regs zero = 0) (hvv : y.regs vv = 2 ^ w - 1) (hnR : y.regs nR = R.length)
    (hnX : y.regs nX = X.length) (hn : y.regs nn = m) (hfr : y.regs frontier = F)
    (hir : y.regs ir = f) (hfix : f + 2 * R.length ≤ y.regs ix)
    (hixF : y.regs ix + 2 * X.length ≤ F)
    (hQ : VecListAt w y.mem (y.regs pq) Q f)
    (hone' : GLPairAt w y.mem (y.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w y.mem (y.regs ph) gens f)
    (hgl : GLListAt w y.mem (y.regs pl) gens f)
    (hperms : PermListAt w y.mem (y.regs pp) perms f)
    (hR : RecordListAt w y.mem (y.regs pR) R f) (hX : RecordListAt w y.mem (y.regs pX) X f)
    (hIR : PairsAt y.mem f (R.map (iposOf O Q gens (R.map Prod.snd))))
    (hIX : PairsAt y.mem (y.regs ix) (X.map (iposOf O Q gens (R.map Prod.snd))))
    (hXR : ∀ r ∈ X, r ∈ R)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ R, r.2.length ≤ K) (h3 : 3 < 2 ^ w - 1) (hm : m < 2 ^ w - 1)
    (hfit : Fits w (F + midAlloc C d b gens.length K m R.length X.length)) :
    ∃ z, ExecWithin w (mid C) y z (midTime C d b gens.length K m R.length X.length) ∧
      z.regs pos = F ∧
      z.regs np = (R.map (iposOf O Q gens (R.map Prod.snd))).dedup.length ∧
      PairsAt z.mem F (R.map (iposOf O Q gens (R.map Prod.snd))).dedup ∧
      z.regs atom = F + 2 * R.length ∧
      (∀ i (hi : i < X.length),
        HFObjAt w z.mem (z.mem (F + 2 * R.length + i))
          (atomOf O Q gens perms (R.map Prod.snd) X[i]) (z.regs frontier)) ∧
      F + 2 * R.length + X.length ≤ z.regs frontier ∧
      z.regs frontier ≤ F + midAlloc C d b gens.length K m R.length X.length ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
        r ≠ frontier → r ≠ pos → r ≠ np → r ≠ atom → r ≠ t → r ≠ u → r ≠ e0 → r ≠ e1 →
        r ≠ dup → r ≠ jj → r ≠ j → z.regs r = y.regs r) := by
  set A := LabelCosetW.alloc C d b gens.length K m with hA
  have eXA : X.length * LabelCosetW.alloc C d b gens.length K m = X.length * A := rfl
  have hal : midAlloc C d b gens.length K m R.length X.length = 2 * R.length + X.length * (A + 1) :=
    rfl
  have hXA1 : X.length * (A + 1) = X.length * A + X.length := by ring
  have hti : midTime C d b gens.length K m R.length X.length =
      R.length * (dedupBodyTime R.length + 2) + X.length * (atomBodyTime C d b gens.length K m + 7)
        + 20 := rfl
  have hXT : X.length * (atomBodyTime C d b gens.length K m + 7) =
      X.length * (atomBodyTime C d b gens.length K m + 2) + 5 * X.length := by ring
  have hlen : (R.map (iposOf O Q gens (R.map Prod.snd))).length = R.length := List.length_map _
  have g1 : Fits w (R.length + R.length) := hfit.of_le (by omega)
  have g2 : Fits w (F + (R.length + R.length)) := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  unfold mid
  wram_exec [hfr, hnR]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have r₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ pos → r ≠ t →
      r ≠ frontier → x₁.regs r = y.regs r := by
    intro r h₁ h₂ h₃
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hnp₁, hD₁, hmem₁, hreg₁⟩ :=
    dedupPhase_exec C x₁ (l := R.map (iposOf O Q gens (R.map Prod.snd))) (I := f) (P := F)
      (by rw [r₁ ir (by simp) (by simp) (by simp), hir])
      (by subst hx₁; wram_simp)
      (by rw [r₁ one (by simp) (by simp) (by simp), hone])
      (by rw [r₁ zero (by simp) (by simp) (by simp), hzero])
      (by rw [r₁ nR (by simp) (by simp) (by simp), hnR, hlen])
      (by rw [em₁]; exact hIR) (by rw [hlen]; omega) (by rw [hlen]; exact hfit.of_le (by omega))
  rw [hlen] at hmem₁
  refine WP.of_execWithin hy₁ ?_
  have y₁r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ pos → r ≠ t →
      r ≠ frontier → r ≠ u → r ≠ e0 → r ≠ e1 → r ≠ dup → r ≠ jj → r ≠ j → r ≠ np →
      y₁.regs r = y.regs r := fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => by
    rw [hreg₁ r h₂ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀, r₁ r h₁ h₂ h₃]
  have y₁fr : y₁.regs frontier = F + (R.length + R.length) := by
    rw [hreg₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    subst hx₁; wram_simp
  have y₁nX : y₁.regs nX = X.length := by
    rw [y₁r nX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hnX]
  have g3 : Fits w (F + (R.length + R.length) + X.length) := hfit.of_le (by omega)
  wram_exec [y₁fr, y₁nX]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have r₂ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ atom →
      r ≠ frontier → r ≠ j → x₂.regs r = y₁.regs r := by
    intro r h₁ h₂ h₃
    subst hx₂
    wram_simp
  have x₂atom : x₂.regs atom = F + (R.length + R.length) := by subst hx₂; wram_simp
  obtain ⟨y₂, hy₂, hfill, hfout, hfregs, -⟩ :=
    CanonTransW.fill_exec (t := t) (base := atom) (k := j) (n := nX) (v := vv) (one := one)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      x₂ x₂atom
      (by rw [r₂ vv (by simp) (by simp) (by simp), y₁r vv (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hvv])
      (by rw [r₂ nX (by simp) (by simp) (by simp), y₁nX])
      (by rw [r₂ one (by simp) (by simp) (by simp), y₁r one (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
      (by subst hx₂; wram_simp) g3
  refine WP.of_execWithin hy₂ ?_
  have y₂r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ pos → r ≠ t →
      r ≠ frontier → r ≠ u → r ≠ e0 → r ≠ e1 → r ≠ dup → r ≠ jj → r ≠ j → r ≠ np → r ≠ atom →
      y₂.regs r = y.regs r := fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => by
    rw [hfregs r h₂ h₉, r₂ r h₁₁ h₃ h₉, y₁r r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀]
  have hm₂ : ∀ c < F + (R.length + R.length), y₂.mem c = y₁.mem c := fun c hc => by
    rw [hfout c (Or.inl hc), em₂]
  have hmF : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by
    rw [hm₂ c (by omega), hmem₁ c (Or.inl hc), em₁]
  have hf₀ : ∀ c < f, y₂.mem c = y.mem c := fun c hc => hmF c (by omega)
  have yreg : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 10 →
      y₂.regs r = y.regs r := fun r hr =>
    y₂r r (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
  have hIX₂ : PairsAt y₂.mem (y.regs ix) (X.map (iposOf O Q gens (R.map Prod.snd))) := by
    intro i hi
    have hi' := hi
    rw [List.length_map] at hi'
    rw [hmF _ (by omega), hmF _ (by omega)]
    exact hIX i hi
  obtain ⟨y₃, hy₃, hat₃, hlo₃, hhi₃, hmem₃, hreg₃⟩ :=
    atomPhase_exec C hw y₂ (f₀ := f) (IXa := y.regs ix) (Aa := F + (R.length + R.length)) (b := b)
      (K := K) (perms := perms)
      (by rw [yreg beta (by simp), hbeta]) (by rw [yreg half (by simp), hhalf])
      (by rw [y₂r one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp), hone])
      (by rw [yreg nn (by simp), hn])
      (by rw [y₂r ix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp)])
      (by rw [hfregs atom (by simp) (by simp), x₂atom])
      (by rw [hfregs frontier (by simp) (by simp)]; subst hx₂; wram_simp [y₁fr])
      (by rw [hfregs nX (by simp) (by simp), r₂ nX (by simp) (by simp) (by simp), y₁nX])
      (by omega) (by omega)
      (by rw [yreg pq (by simp)]; exact hQ.mono_mem hf₀)
      (by rw [yreg pone (by simp)]; exact hone'.mono_mem hf₀)
      (by rw [yreg ph (by simp)]; exact hgp.mono_mem hf₀)
      (by rw [yreg pl (by simp)]; exact hgl.mono_mem hf₀)
      (by rw [yreg pp (by simp)]; exact hperms.mono_mem hf₀)
      (by rw [yreg pR (by simp)]; exact hR.mono_mem hf₀)
      (by rw [yreg pX (by simp)]; exact hX.mono_mem hf₀)
      hIX₂ hXR hQpd hgQ hbQ hbR hKR h3 hm
      (fun i hi => by rw [hfill i hi]) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  have eT : (R.map (iposOf O Q gens (R.map Prod.snd))).length *
      (dedupBodyTime (R.map (iposOf O Q gens (R.map Prod.snd))).length + 2) =
      R.length * (dedupBodyTime R.length + 2) := by rw [hlen]
  refine ⟨by rw [hti]; omega, ?_, ?_, ?_, ?_, fun i hi => ?_, by omega, by rw [hal]; omega,
    fun c hc => ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => ?_⟩
  · rw [hreg₃ pos (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hfregs pos (by simp) (by simp), r₂ pos (by simp) (by simp) (by simp),
      hreg₁ pos (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hx₁; wram_simp
  · rw [hreg₃ np (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hfregs np (by simp) (by simp), r₂ np (by simp) (by simp) (by simp), hnp₁]
  · intro i hi
    have hil := (List.dedup_sublist (R.map (iposOf O Q gens (R.map Prod.snd)))).length_le
    rw [hlen] at hil
    rw [hmem₃ _ (by omega), hmem₃ _ (by omega), hm₂ _ (by omega), hm₂ _ (by omega)]
    exact hD₁ i hi
  · rw [hreg₃ atom (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hfregs atom (by simp) (by simp), x₂atom]
    omega
  · have := hat₃ i hi
    rwa [show F + (R.length + R.length) = F + 2 * R.length by omega] at this
  · rw [hmem₃ c (by omega), hmF c hc]
  · rw [hreg₃ r hr h₁ h₁₁ h₅ h₆ h₇, y₂r r h₂ h₅ h₁ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₃ h₄]

/-- The cells of the back part: the cell nodes, the identity, the coset node and the tuple node. -/
def backAlloc (m nR nX : ℕ) : ℕ := nR * (nX + 2) + m + nR + 8

/-- The instructions of the back part. -/
def backTime (m nR nX : ℕ) : ℕ := nR * (cellBodyTime nX + 8) + PermOne.time m + 40

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The back part**: the cell nodes, the distinguished coset node `[1, →1, →perms]` and the
tuple node of the encoding (through index positions). -/
theorem back_exec (C : MembershipCode O) {w : ℕ}
    (z : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d m f IXa Aa POSa F₂ : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)} {D : List (ℕ × ℕ)}
    (hone : z.regs one = 1) (htwo : z.regs two = 2) (hthree : z.regs three = 3)
    (hnX : z.regs nX = X.length) (hn : z.regs nn = m) (hnp : z.regs np = D.length)
    (hpos : z.regs pos = POSa) (hix : z.regs ix = IXa) (hatom : z.regs atom = Aa)
    (hfr : z.regs frontier = F₂) (hfF : f ≤ F₂)
    (hIXF : IXa + 2 * X.length ≤ F₂) (hAF : Aa + X.length ≤ F₂) (hPF : POSa + 2 * D.length ≤ F₂)
    (hDR : D.length ≤ R.length)
    (hperms : PermListAt w z.mem (z.regs pp) perms f)
    (hIX : PairsAt z.mem IXa (X.map (iposOf O Q gens (R.map Prod.snd))))
    (hD : PairsAt z.mem POSa D)
    (hat : ∀ i (hi : i < X.length),
      HFObjAt w z.mem (z.mem (Aa + i)) (atomOf O Q gens perms (R.map Prod.snd) X[i]) F₂)
    (hfit : Fits w (F₂ + backAlloc m R.length X.length)) :
    ∃ y, ExecWithin w (back C) z y (backTime m R.length X.length) ∧
      HFObjAt w y.mem (y.regs res)
        (.tuple ((D.map (cellI O Q gens perms R X)) ++ [.coset 1 perms])) (y.regs frontier) ∧
      F₂ ≤ y.regs frontier ∧ y.regs frontier ≤ F₂ + backAlloc m R.length X.length ∧
      (∀ c < F₂, y.mem c = z.mem c) ∧
      ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 10 →
        y.regs r = z.regs r := by
  set SZ := X.length + 2 with hSZ
  have eDS : D.length * (X.length + 2) = D.length * SZ := rfl
  have hal : backAlloc m R.length X.length = R.length * SZ + m + R.length + 8 := rfl
  have hDS : D.length * SZ ≤ R.length * SZ := Nat.mul_le_mul_right _ hDR
  have hti : backTime m R.length X.length = R.length * (cellBodyTime X.length + 8) +
      PermOne.time m + 40 := rfl
  have hDT : D.length * (cellBodyTime X.length + 2) + D.length * 6 ≤
      R.length * (cellBodyTime X.length + 8) := by
    have := Nat.mul_le_mul_right (cellBodyTime X.length + 8) hDR
    nlinarith
  have g1 : Fits w (X.length + 2) := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  unfold back
  wram_exec [hfr, hnX, htwo]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = z.mem := by subst hx₁; rfl
  have r₁ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ sn0 → r ≠ sz →
      r ≠ sn → r ≠ k → x₁.regs r = z.regs r := by
    intro r h₁ h₂ h₃ h₄
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hsn₁, hmem₁, hcells₁, hreg₁⟩ :=
    cellLoop_exec C x₁ (IXa := IXa) (Aa := Aa) (POSa := POSa) (FA := F₂) (SN0 := F₂)
      (Q := Q) (gens := gens) (perms := perms) (R := R) (X := X) (D := D)
      (by rw [r₁ one (by simp) (by simp) (by simp) (by simp), hone])
      (by rw [r₁ two (by simp) (by simp) (by simp) (by simp), htwo])
      (by rw [r₁ three (by simp) (by simp) (by simp) (by simp), hthree])
      (by rw [r₁ ix (by simp) (by simp) (by simp) (by simp), hix])
      (by rw [r₁ atom (by simp) (by simp) (by simp) (by simp), hatom])
      (by rw [r₁ pos (by simp) (by simp) (by simp) (by simp), hpos])
      (by rw [r₁ nX (by simp) (by simp) (by simp) (by simp), hnX])
      (by subst hx₁; wram_simp) (by rw [r₁ np (by simp) (by simp) (by simp) (by simp), hnp])
      (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
      (by omega) (by omega) le_rfl (by omega)
      (by rw [em₁]; exact hIX) (by rw [em₁]; exact hD)
      (fun i hi => by rw [em₁]; exact hat i hi) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  set F₃ := F₂ + D.length * SZ with hF₃
  have y₁r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ u →
      r ≠ e0 → r ≠ e1 → r ≠ c → r ≠ jj → r ≠ sn → r ≠ k → r ≠ sn0 → r ≠ sz →
      y₁.regs r = z.regs r := fun r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => by
    rw [hreg₁ r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, r₁ r h₉ h₁₀ h₇ h₈]
  have y₁nn : y₁.regs nn = m := by
    rw [y₁r nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hn]
  have hm₁ : ∀ a < F₂, y₁.mem a = z.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hsn₁, y₁nn]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  obtain ⟨y₂, hy₂, hres₂, hP₂, hhi₂, hmem₂, -, hout₂⟩ :=
    PermOne.exec_rename (obank C) (StabGensW.bank_injective _) x₂ (N := m) (f := F₃) (w := w)
      (by show x₂.regs oFr = F₃; subst hx₂; wram_simp)
      (by show x₂.regs oN = m; subst hx₂; wram_simp)
      (hfit.of_le (by unfold PermOne.alloc; omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun k => StabGensW.bank_ne _ k hr
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₂.regs oFr = F := ⟨_, rfl⟩
  have hres₂' : y₂.regs oRes = F₃ := hres₂
  have hP₂' : PermAt w y₂.mem F₃ (1 : Equiv.Perm (Fin m)) F₄ := hF₄ ▸ hP₂
  have hhi₂' : F₄ ≤ F₃ + PermOne.alloc m := hF₄ ▸ hhi₂
  have hF₄e : F₄ = F₃ + 1 + m := by have := hP₂'.1; unfold PermOne.alloc at hhi₂'; omega
  have y₂r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ frontier → r ≠ t → r ≠ u → r ≠ e0 → r ≠ e1 → r ≠ c → r ≠ jj → r ≠ sn → r ≠ k →
      r ≠ sn0 → r ≠ sz → y₂.regs r = z.regs r :=
    fun r hr h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => by
    rw [k₂ r hr]
    rw [show x₂.regs r = y₁.regs r by
      have n₁ : r ≠ oFr := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ oN := Fin.ne_of_val_ne (by simp; omega)
      subst hx₂; wram_simp]
    exact y₁r r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  have y₂one : y₂.regs one = 1 := by
    rw [y₂r one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hone]
  have y₂two : y₂.regs two = 2 := by
    rw [y₂r two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), htwo]
  have y₂np : y₂.regs np = D.length := by
    rw [y₂r np (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hnp]
  have y₂sn0 : y₂.regs sn0 = F₂ := by
    rw [k₂ sn0 (by simp)]; subst hx₂; wram_simp
    rw [hreg₁ sn0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    subst hx₁; wram_simp
  have y₂sz : y₂.regs sz = SZ := by
    rw [k₂ sz (by simp)]; subst hx₂; wram_simp
    rw [hreg₁ sz (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    subst hx₁; wram_simp
    rfl
  set PP := z.regs pp with hPP
  have y₂pp : y₂.regs pp = PP := by
    rw [y₂r pp (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]
  have hm₂ : ∀ a < F₃, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have gF : Fits w (F₄ + 1 + 1 + 1 + 1 + 1 + D.length + 1) := hfit.of_le (by omega)
  have gA : Fits w (F₄ + 1) := gF.of_le (by omega)
  have gB : Fits w (F₄ + 1 + 1) := gF.of_le (by omega)
  have gC : Fits w (F₄ + 1 + 1 + 1) := gF.of_le (by omega)
  have gD : Fits w (F₄ + 1 + 1 + 1 + 1) := gF.of_le (by omega)
  have gE : Fits w (D.length + 1) := gF.of_le (by omega)
  have gG : Fits w (F₄ + 1 + 1 + 1 + 2) := gF.of_le (by omega)
  wram_exec [hres₂', hF₄, y₂one, y₂pp, y₂two, y₂np, y₂sn0]
  refine WP.name fun x₃ hx₃ => ?_
  set TN := F₄ + 1 + 1 + 1 with hTN
  have em₃ : x₃.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update y₂.mem F₄ 1) (F₄ + 1) F₃) (F₄ + 1 + 1) PP) TN 2) (TN + 1)
      (D.length + 1) := by subst hx₃; rfl
  obtain ⟨y₃, hy₃, hmem₃, hslot₃, hreg₃⟩ :=
    slotLoop_exec C x₃ (TN2 := TN + 2) (SN0 := F₂) (SZ := SZ) (P := D.length)
      (by subst hx₃; wram_simp [y₂one]) (by subst hx₃; wram_simp) (by subst hx₃; wram_simp [y₂sz])
      (by subst hx₃; wram_simp [y₂np]) (by subst hx₃; wram_simp) (by subst hx₃; wram_simp [y₂sn0])
      (gF.of_le (by omega)) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  have y₃r : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r ≠ t → r ≠ sn →
      r ≠ k → y₃.regs r = x₃.regs r := hreg₃
  have y₃tn2 : y₃.regs tn2 = TN + 2 := by rw [y₃r tn2 (by simp) (by simp) (by simp)]; subst hx₃; wram_simp
  have y₃np : y₃.regs np = D.length := by
    rw [y₃r np (by simp) (by simp) (by simp)]; subst hx₃; wram_simp [y₂np]
  have y₃cn : y₃.regs cn = F₄ := by rw [y₃r cn (by simp) (by simp) (by simp)]; subst hx₃; wram_simp
  have y₃one : y₃.regs one = 1 := by
    rw [y₃r one (by simp) (by simp) (by simp)]; subst hx₃; wram_simp [y₂one]
  have y₃tn : y₃.regs tn = TN := by rw [y₃r tn (by simp) (by simp) (by simp)]; subst hx₃; wram_simp
  have gH : Fits w (TN + 2 + D.length) := gF.of_le (by omega)
  have gI : Fits w (TN + 2 + D.length + 1) := gF.of_le (by omega)
  have hpf := hperms.1
  wram_exec [y₃tn2, y₃np, y₃cn, y₃one, y₃tn]
  have hmF₄ : ∀ a < F₄, Function.update y₃.mem (TN + 2 + D.length) F₄ a = y₂.mem a := by
    intro a ha
    rw [Function.update_of_ne (by omega), hmem₃ a (Or.inl (by omega)), em₃]
    simp only [Function.update_of_ne (show a ≠ TN + 1 by omega), Function.update_of_ne
      (show a ≠ TN by omega), Function.update_of_ne (show a ≠ F₄ + 1 + 1 by omega),
      Function.update_of_ne (show a ≠ F₄ + 1 by omega), Function.update_of_ne (show a ≠ F₄ by omega)]
  have hmF₃ : ∀ a < F₃, Function.update y₃.mem (TN + 2 + D.length) F₄ a = y₁.mem a := by
    intro a ha
    rw [hmF₄ a (by omega), hm₂ a ha]
  refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
    fun c hc => ?_, fun r hr => ?_⟩
  · wram_simp
    refine HFObjAt.tuple _ (by simp; omega) ?_ ?_ fun i hi => ?_
    · rw [Function.update_of_ne (by omega), hmem₃ TN (Or.inl (by omega)), em₃]
      simp
    · rw [Function.update_of_ne (by omega), hmem₃ (TN + 1) (Or.inl (by omega)), em₃]
      simp
    · simp only [List.length_append, List.length_map, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [List.getElem_append_left (by simpa using hi), List.getElem_map,
          Function.update_of_ne (by omega), show TN + 2 + i = TN + 2 + i from rfl, hslot₃ i hi]
        refine hfObjAt_mono ((hcells₁ i hi).mono_mem fun a ha => ?_) (by
          have := Nat.mul_le_mul_right (X.length + 2) (show i + 1 ≤ D.length by omega)
          omega)
        have := Nat.mul_le_mul_right (X.length + 2) (show i + 1 ≤ D.length by omega)
        rw [hmF₃ a (by omega)]
      · have hx : ∀ h : D.length < (D.map (cellI O Q gens perms R X) ++
            [HFObj.coset (1 : Equiv.Perm (Fin m)) perms]).length,
            (D.map (cellI O Q gens perms R X) ++
              [HFObj.coset (1 : Equiv.Perm (Fin m)) perms])[D.length] =
              HFObj.coset (1 : Equiv.Perm (Fin m)) perms := fun h => by simp
        rw [hx, Function.update_self]
        refine HFObjAt.coset _ _ (by omega) ?_ ?_ ?_
        · rw [Function.update_of_ne (by omega), hmem₃ F₄ (Or.inl (by omega)), em₃]
          simp only [Function.update_of_ne (show F₄ ≠ TN + 1 by omega),
            Function.update_of_ne (show F₄ ≠ TN by omega),
            Function.update_of_ne (show F₄ ≠ F₄ + 1 + 1 by omega),
            Function.update_of_ne (show F₄ ≠ F₄ + 1 by omega), Function.update_self]
        · rw [Function.update_of_ne (by omega), hmem₃ (F₄ + 1) (Or.inl (by omega)), em₃]
          simp only [Function.update_of_ne (show F₄ + 1 ≠ TN + 1 by omega),
            Function.update_of_ne (show F₄ + 1 ≠ TN by omega),
            Function.update_of_ne (show F₄ + 1 ≠ F₄ + 1 + 1 by omega), Function.update_self]
          exact (hP₂'.mono_mem fun a ha => hmF₄ a ha).mono (by omega)
        · rw [Function.update_of_ne (by omega), hmem₃ (F₄ + 1 + 1) (Or.inl (by omega)), em₃]
          simp only [Function.update_of_ne (show F₄ + 1 + 1 ≠ TN + 1 by omega),
            Function.update_of_ne (show F₄ + 1 + 1 ≠ TN by omega), Function.update_self]
          refine (hperms.mono_mem fun a ha => ?_).mono (by omega)
          rw [hmF₄ a (by omega), hm₂ a (by omega), hm₁ a (by omega)]
  · wram_simp
    have := hmF₄ c (by omega)
    rw [Function.update_of_ne (by omega)] at this
    rw [this, hm₂ c (by omega), hm₁ c hc]
  · have n₁ : r ≠ res := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [y₃r r n₂ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
    rw [show x₃.regs r = y₂.regs r by
      have m₁ : r ≠ idp := Fin.ne_of_val_ne (by simp; omega)
      have m₂ : r ≠ cn := Fin.ne_of_val_ne (by simp; omega)
      have m₃ : r ≠ tn := Fin.ne_of_val_ne (by simp; omega)
      have m₄ : r ≠ u := Fin.ne_of_val_ne (by simp; omega)
      have m₅ : r ≠ tn2 := Fin.ne_of_val_ne (by simp; omega)
      have m₆ : r ≠ sn := Fin.ne_of_val_ne (by simp; omega)
      have m₇ : r ≠ k := Fin.ne_of_val_ne (by simp; omega)
      subst hx₃; wram_simp]
    exact y₂r r (by omega) n₃ n₂ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))

/-- The cells used by the encoding, for dimension `d`, height `b`, `s` generators of `J`, tuples of
at most `K` vectors, degree `m`, `nR = |R|` and `nX = |X|`. -/
def alloc (C : MembershipCode O) (d b s K m nR nX : ℕ) : ℕ :=
  frontAlloc C d b s K nR nX + midAlloc C d b s K m nR nX + backAlloc m nR nX + 16

/-- The instruction bound of the encoding. -/
def time (C : MembershipCode O) (d b s K m nR nX : ℕ) : ℕ :=
  frontTime C d b s K nR nX + midTime C d b s K m nR nX + backTime m nR nX + 3

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The encoding of Corollary 1 on the word RAM** (refines `encodeIn O Q gens perms R X` for
`X ⊆ R`). For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the rows of a positive definite `Q`
at `pq`, the identity with its inverse at `pone`, the generators `gens` of `J` (`Q`-isometries)
with inverses at `ph` and as matrices at `pl`, permutations `perms` of degree `m` (in `nn`) at
`pp`, and record lists `R`, `X` at `pR`, `pX` (`RecordListAt`), all below the frontier `f`, with
`X ⊆ R`, numerators and denominators of the entries of `Q` and of the tuples of `R` at most `2^b`,
tuples of at most `K` vectors, and `f + alloc C d b |gens| K m |R| |X|` fitting a word, the
program writes the encoding `encodeIn O Q gens perms R X` (`HFObjAt`) and leaves its address in
`res`, within `time C d b |gens| K m |R| |X|` instructions: the class index of each record of `R`
and `X` (`ClassRepW`), the distinct index positions (`List.dedup`), the atoms of the records of
`X` (`LabelCosetW`, pointers kept in a sentinel-filled array, since the conversions call the
membership code), the cell nodes, the distinguished coset node `λ ∘ ρ(J)` and the tuple node.
New cells lie in `[f, frontier)`; memory below `f` and the registers below `10` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178)))))))) {d b K m f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hone' : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs ph) gens f)
    (hgl : GLListAt w x.mem (x.regs pl) gens f)
    (hperms : PermListAt w x.mem (x.regs pp) perms f) (hn : x.regs nn = m)
    (hR : RecordListAt w x.mem (x.regs pR) R f) (hX : RecordListAt w x.mem (x.regs pX) X f)
    (hXR : ∀ r ∈ X, r ∈ R)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ R, r.2.length ≤ K)
    (hfit : Fits w (f + alloc C d b gens.length K m R.length X.length)) :
    ∃ y, ExecWithin w (program C) x y (time C d b gens.length K m R.length X.length) ∧
      HFObjAt w y.mem (y.regs res) (encodeIn O Q gens perms R X) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C d b gens.length K m R.length X.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 10 →
        y.regs r = x.regs r := by
  have hal : alloc C d b gens.length K m R.length X.length =
      frontAlloc C d b gens.length K R.length X.length +
        midAlloc C d b gens.length K m R.length X.length + backAlloc m R.length X.length + 16 :=
    rfl
  have hti : time C d b gens.length K m R.length X.length =
      frontTime C d b gens.length K R.length X.length +
        midTime C d b gens.length K m R.length X.length + backTime m R.length X.length + 3 := rfl
  have hbk : backAlloc m R.length X.length = R.length * (X.length + 2) + m + R.length + 8 := rfl
  have hfw : f + alloc C d b gens.length K m R.length X.length < 2 ^ w := hfit
  have h3 : 3 < 2 ^ w - 1 := by omega
  have hm : m < 2 ^ w - 1 := by omega
  obtain ⟨y₁, hy₁, o₁, z₁, t₁, th₁, v₁, nR₁, nX₁, ir₁, ix₁, ixF₁, fhi₁, P₁, PX₁, m₁, r₁⟩ :=
    front_exec C hw x (K := K) hbeta hhalf hf hQ hone' hgp hR hX hXR hQpd hgQ hbQ hbR hKR
      (hfit.of_le (by omega))
  have hf₁ : ∀ c < f, y₁.mem c = x.mem c := m₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at ixF₁ fhi₁
  obtain ⟨y₂, hy₂, pos₂, np₂, D₂, atom₂, at₂, lo₂, hi₂, m₂, r₂⟩ :=
    mid_exec C hw y₁ (f := f) (F := F₁) (K := K) (perms := perms)
      (by rw [r₁ beta (by simp), hbeta]) (by rw [r₁ half (by simp), hhalf]) o₁ z₁ v₁ nR₁ nX₁
      (by rw [r₁ nn (by simp), hn]) hF₁ ir₁ ix₁ ixF₁
      (by rw [r₁ pq (by simp)]; exact hQ.mono_mem hf₁)
      (by rw [r₁ pone (by simp)]; exact hone'.mono_mem hf₁)
      (by rw [r₁ ph (by simp)]; exact hgp.mono_mem hf₁)
      (by rw [r₁ pl (by simp)]; exact hgl.mono_mem hf₁)
      (by rw [r₁ pp (by simp)]; exact hperms.mono_mem hf₁)
      (by rw [r₁ pR (by simp)]; exact hR.mono_mem hf₁)
      (by rw [r₁ pX (by simp)]; exact hX.mono_mem hf₁)
      P₁ PX₁ hXR hQpd hgQ hbQ hbR hKR h3 hm (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at at₂ lo₂ hi₂
  have r₂' : ∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 64 →
      r ≠ frontier → r ≠ pos → r ≠ np → r ≠ atom → r ≠ t → r ≠ u → r ≠ e0 → r ≠ e1 →
      r ≠ dup → r ≠ jj → r ≠ j → y₂.regs r = y₁.regs r := r₂
  have hDl : (R.map (iposOf O Q gens (R.map Prod.snd))).dedup.length ≤ R.length := by
    have := (List.dedup_sublist (R.map (iposOf O Q gens (R.map Prod.snd)))).length_le
    rwa [List.length_map] at this
  have hm₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [m₂ c (by omega), hf₁ c hc]
  obtain ⟨y₃, hy₃, H₃, lo₃, hi₃, m₃, r₃⟩ :=
    back_exec C y₂ (f := f) (IXa := y₁.regs ix) (Aa := F₁ + 2 * R.length) (POSa := F₁)
      (F₂ := F₂) (Q := Q) (gens := gens) (perms := perms) (R := R) (X := X)
      (D := (R.map (iposOf O Q gens (R.map Prod.snd))).dedup)
      (by rw [r₂' one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), o₁])
      (by rw [r₂' two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), t₁])
      (by rw [r₂' three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), th₁])
      (by rw [r₂' nX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), nX₁])
      (by rw [r₂' nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), r₁ nn (by simp), hn])
      np₂ pos₂
      (by rw [r₂' ix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)])
      atom₂ hF₂ (by omega) (by omega) (by omega) (by omega) hDl
      (by rw [r₂' pp (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp), r₁ pp (by simp)]
          exact hperms.mono_mem hm₂)
      (by
        intro i hi
        have hi' := hi
        rw [List.length_map] at hi'
        rw [m₂ _ (by omega), m₂ _ (by omega)]
        exact PX₁ i hi)
      D₂ (fun i hi => at₂ i hi) (hfit.of_le (by omega))
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.seq ?_
  refine WP.of_execWithin hy₂ ?_
  refine WP.of_execWithin hy₃ ?_
  refine ⟨by rw [hti]; omega, ?_, by omega, by rw [hal]; omega,
    fun c hc => by rw [m₃ c (by omega), hm₂ c hc], fun r hr => ?_⟩
  · rw [encodeIn_eq O hQpd hgQ perms hXR]
    exact H₃
  · rw [r₃ r hr, r₂' r (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)), r₁ r hr]

set_option maxRecDepth 8000 in
/-- **The encoding on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ}
    (gr : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) → Fin r') (hgr : gr.Injective)
    (hw : 2 ≤ w) (x : Data r') {d b K m f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {R X : List (Record d)}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f)
    (hQ : VecListAt w x.mem (x.regs (gr pq)) Q f)
    (hone' : GLPairAt w x.mem (x.regs (gr pone)) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs (gr ph)) gens f)
    (hgl : GLListAt w x.mem (x.regs (gr pl)) gens f)
    (hperms : PermListAt w x.mem (x.regs (gr pp)) perms f) (hn : x.regs (gr nn) = m)
    (hR : RecordListAt w x.mem (x.regs (gr pR)) R f)
    (hX : RecordListAt w x.mem (x.regs (gr pX)) X f)
    (hXR : ∀ r ∈ X, r ∈ R)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ R, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ R, r.2.length ≤ K)
    (hfit : Fits w (f + alloc C d b gens.length K m R.length X.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C d b gens.length K m R.length X.length) ∧
      HFObjAt w y.mem (y.regs (gr res)) (encodeIn O Q gens perms R X) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc C d b gens.length K m R.length X.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))), r.val < 10 →
        y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hbeta hhalf hf hQ hone' hgp hgl hperms hn hR hX hXR hQpd hgQ hbQ hbR
      hKR hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end EncodeW

end SingleExponentialLIP.WordRAM
