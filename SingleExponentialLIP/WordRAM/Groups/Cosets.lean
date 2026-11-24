import SingleExponentialLIP.WordRAM.Groups.Orbit
import SingleExponentialLIP.WordRAM.LinAlg.RatVec
import SingleExponentialLIP.Algorithm.Cosets

/-!
# Compact cosets on the word RAM: representation, membership and pruning

Section 4 of the paper represents a nonempty coset `aG` of lattice isometries by a representative
and generators of a finite group `G ≤ GL(M) ∩ O(Q)`, and decides membership in `G` and prunes
generator lists through the permutation action on `M/3M`, which is faithful by Lemma 8
([KL90, Secs. 3–4, 9]). Level F (`Algorithm/Cosets.lean`, `Algorithm/MatrixGroups.lean`) models
this by `CosetF`, `matMem` and `matPrune`. This file is the word-RAM (Level W) counterpart of those
three: a memory representation of compact cosets, and programs computing `matMem` and `matPrune`
exactly. It proves no numbered lemma of the paper; it realizes the computational side of Lemma 8
and of the generator pruning of Section 4 used in Lemma 17.

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the initial
frontier `f` is written, new data lie in `[f, frontier)`, and every cell read is written first.
Each program has a main theorem `exec` and a form `exec_rename` on injectively renamed registers.

## Representation

* `GLListAt w m q l f`: a list `l` of elements of `GL_d(ℤ)`: the cell `q` holds the length and the
  cell `q + 1 + k` a pointer to the integer table of the matrix of `l[k]` (`IntMatTableAt`). Only
  the matrix is stored; the inverse is determined by it (`Units.ext`).
* `CosetAt w m p C f`: a compact coset `C : CosetF n n'`: the cell `p` holds the rank `C.d`, and
  the cells `p + 1`, `p + 2`, `p + 3` pointers to the reference basis `C.src` and to the
  representative images `C.rep` (both `VecListAt`: the number of vectors and their length, then
  pointers to the vectors) and to the generators `C.gens` (`GLListAt`).
* `OptCosetAt w m p oC f`: an optional coset: the cell `p` holds `0` for `none` and `1` for
  `some C`, and then the cell `p + 1` a pointer to `C` (`CosetAt`).
* `CosetListAt w m q Cs f`: a list of cosets: the length, then pointers to `CosetAt` records.

Every predicate keeps its cells below `f`, and has the frame lemmas `mono_mem` and `mono`.

## Programs

* `PermOf3ListW` (42 registers; `PermOf3W` in the bank `0, …, 31`): the permutations
  `S.map permOf3` of a list `S` of `d × d` integer matrices (`PermListAt` at `f`);
  `time m d L = m (PermOf3W.time d L + 11) + 10`, `alloc m d = 1 + m + m PermOf3W.alloc d`
  for `m = |S|` and entries of at most `L` digits.
* `MatMemW` (`C.r + 52` registers: the oracle's registers through `Fin.castAdd`, then
  `PermOf3ListW` in the bank `C.r, …, C.r + 41`): `matMem O S g`. It maps the generators and `g`
  through `PermOf3W` and calls the membership code `C : MembershipCode O` once; `flag` is `0` if
  `matMem O S g = none` and `1` with the program at the address in `res` otherwise.
  `time C m d L = PermOf3ListW.time m d L + PermOf3W.time d L + (C.c (3^d + m + 1))^C.c + 20`,
  `alloc C m d = PermOf3ListW.alloc m d + PermOf3W.alloc d + (C.c (3^d + m + 1))^C.c`.
* `MatPruneW` (`C.r + 70` registers: `PruneW` in the bank `0, …, C.r + 15` through `Fin.castLE`,
  `PermOf3ListW` in the bank `C.r + 16, …, C.r + 57`): `matPrune O [] S` (`GLListAt` at `f`,
  pointers shared with the input), through `PruneW` on the permutations, since
  `matPrune O [] S = pruneBy O permOf3 S` keeps the matrices at the indices `pruneIdx`
  (`matPrune_nil_eq_map_pruneIdx`).
  `time C m d L = PermOf3ListW.time m d L + PruneW.time C (3^d) m + 9 m + 30`,
  `alloc C m d = 1 + m + PermOf3ListW.alloc m d + PruneW.alloc C (3^d) m`.

The relative maps `relGL` of Lemma 17 are implemented in `Groups/CosetRelGL.lean`, and the merge
`CosetF.merge` (Lemma 17) in `Groups/CosetMerge.lean`, on top of this file.

## Main results

* `GLListAt.mono_mem`, `CosetAt.mono_mem`, `OptCosetAt.mono_mem`, `CosetListAt.mono_mem` and the
  `mono` forms; `GLListAt.unique`.
* Level F: `matPrune_eq_foldl`, `matPrune_nil_eq_pruneBy`, `matPrune_nil_eq_map_pruneIdx`,
  `matMem_eq_run`.
* `PermOf3ListW.exec`, `MatMemW.exec`, `MatPruneW.exec` and their `exec_rename` forms.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Representation -/

/-- A list `l` of elements of `GL_d(ℤ)` at `q`: the cell `q` holds the length of `l` and the cell
`q + 1 + k` a pointer to the integer table of the matrix of `l[k]` (`IntMatTableAt`), all below
`f`. -/
def GLListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {d : ℕ} (l : List (GL (Fin d) ℤ)) (f : ℕ) : Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧
    ∀ k (hk : k < l.length), IntMatTableAt w m (m (q + 1 + k)) (l[k]).1 f

/-- A compact coset `C` at `p`: the cell `p` holds the rank `C.d`, and the cells `p + 1`, `p + 2`
and `p + 3` pointers to the reference basis `C.src` (`VecListAt`), to the representative images
`C.rep` (`VecListAt`) and to the generators `C.gens` (`GLListAt`), all below `f`. -/
def CosetAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {n n' : ℕ} (C : Algorithm.CosetF n n') (f : ℕ) : Prop :=
  p + 4 ≤ f ∧ m p = C.d ∧ VecListAt w m (m (p + 1)) C.src f ∧
    VecListAt w m (m (p + 2)) C.rep f ∧ GLListAt w m (m (p + 3)) C.gens f

/-- An optional compact coset at `p`: the cell `p` holds `0` for the empty coset `none`, and `1`
for `some C`, with a pointer to `C` (`CosetAt`) in the cell `p + 1`; both cells lie below `f`. -/
def OptCosetAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {n n' : ℕ} :
    Option (Algorithm.CosetF n n') → ℕ → Prop
  | none, f => p + 2 ≤ f ∧ m p = 0
  | some C, f => p + 2 ≤ f ∧ m p = 1 ∧ CosetAt w m (m (p + 1)) C f

/-- A list of compact cosets at `q`: the cell `q` holds the length and the cell `q + 1 + k` a
pointer to the coset `l[k]` (`CosetAt`), all below `f`. -/
def CosetListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {n n' : ℕ} (l : List (Algorithm.CosetF n n'))
    (f : ℕ) : Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧ ∀ k (hk : k < l.length), CosetAt w m (m (q + 1 + k)) l[k] f

section CosetFrame

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** A list of matrices below `f` stays valid when memory below `f` is unchanged. -/
theorem GLListAt.mono_mem {q d : ℕ} {l : List (GL (Fin d) ℤ)} (h : GLListAt w m q l f)
    (hm : ∀ a < f, m' a = m a) : GLListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

/-- Raising the bound keeps a list of matrices valid. -/
theorem GLListAt.mono {q d : ℕ} {l : List (GL (Fin d) ℤ)} (h : GLListAt w m q l f) {f' : ℕ}
    (hf : f ≤ f') : GLListAt w m q l f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- **The representation determines the list of matrices.** -/
theorem GLListAt.unique {q d f' : ℕ} {l l' : List (GL (Fin d) ℤ)} (h : GLListAt w m q l f)
    (h' : GLListAt w m q l' f') : l = l' := by
  have hlen : l.length = l'.length := h.2.1.symm.trans h'.2.1
  refine List.ext_getElem hlen fun k hk hk' => Units.ext ?_
  obtain ⟨T, hT, -, -, hTe⟩ := h.2.2 k hk
  obtain ⟨T', hT', -, -, hTe'⟩ := h'.2.2 k hk'
  have e : T = T' := hT.unique hT'
  subst e
  ext i j
  rw [← hTe, ← hTe']

/-- A list of matrices transported along an equality of dimensions. -/
theorem GLListAt.cast {q d d' : ℕ} {l : List (GL (Fin d) ℤ)} (h : GLListAt w m q l f)
    (hd : d = d') : GLListAt w m q (hd ▸ l) f := by
  subst hd
  exact h

/-- **Frame.** A coset below `f` stays valid when memory below `f` is unchanged. -/
theorem CosetAt.mono_mem {p n n' : ℕ} {C : Algorithm.CosetF n n'} (h : CosetAt w m p C f)
    (hm : ∀ a < f, m' a = m a) : CosetAt w m' p C f := by
  obtain ⟨hp, hd, hs, hr, hg⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hd], ?_, ?_, ?_⟩
  · rw [hm (p + 1) (by omega)]; exact hs.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact hr.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact hg.mono_mem hm

/-- A list of vectors stays valid when the bound is raised. -/
theorem VecListAt.mono_cosets {p n k f' : ℕ} {V : Fin n → Fin k → ℚ} (h : VecListAt w m p V f)
    (hf : f ≤ f') : VecListAt w m p V f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun j => (h.2.2.2 j).mono hf⟩

/-- Raising the bound keeps a coset valid. -/
theorem CosetAt.mono {p n n' : ℕ} {C : Algorithm.CosetF n n'} (h : CosetAt w m p C f) {f' : ℕ}
    (hf : f ≤ f') : CosetAt w m p C f' :=
  ⟨h.1.trans hf, h.2.1, h.2.2.1.mono_cosets hf, h.2.2.2.1.mono_cosets hf, h.2.2.2.2.mono hf⟩

/-- **Frame.** An optional coset below `f` stays valid when memory below `f` is unchanged. -/
theorem OptCosetAt.mono_mem {p n n' : ℕ} {oC : Option (Algorithm.CosetF n n')}
    (h : OptCosetAt w m p oC f) (hm : ∀ a < f, m' a = m a) : OptCosetAt w m' p oC f := by
  cases oC with
  | none =>
    obtain ⟨hp, h0⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0]⟩
  | some C =>
    obtain ⟨hp, h1, hC⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h1], ?_⟩
    rw [hm (p + 1) (by omega)]
    exact hC.mono_mem hm

/-- Raising the bound keeps an optional coset valid. -/
theorem OptCosetAt.mono {p n n' : ℕ} {oC : Option (Algorithm.CosetF n n')}
    (h : OptCosetAt w m p oC f) {f' : ℕ} (hf : f ≤ f') : OptCosetAt w m p oC f' := by
  cases oC with
  | none => exact ⟨h.1.trans hf, h.2⟩
  | some C => exact ⟨h.1.trans hf, h.2.1, h.2.2.mono hf⟩

/-- **Frame.** A list of cosets below `f` stays valid when memory below `f` is unchanged. -/
theorem CosetListAt.mono_mem {q n n' : ℕ} {l : List (Algorithm.CosetF n n')}
    (h : CosetListAt w m q l f) (hm : ∀ a < f, m' a = m a) : CosetListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

/-- Raising the bound keeps a list of cosets valid. -/
theorem CosetListAt.mono {q n n' : ℕ} {l : List (Algorithm.CosetF n n')}
    (h : CosetListAt w m q l f) {f' : ℕ} (hf : f ≤ f') : CosetListAt w m q l f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

end CosetFrame

/-! ### Level F: membership and pruning through the permutation action -/

section LevelF

open Algorithm Algorithm.PermGroup

variable {d : ℕ}

/-- `matMem` is one call of the membership oracle on the permutations of `M/3M`. -/
theorem matMem_eq_run (O : MembershipOracle) (S : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) :
    matMem O S g = O.run (S.map permOf3) (permOf3 g) :=
  rfl

/-- `matPrune` is the fold of `pruneStep` for the permutation action `permOf3`. -/
theorem matPrune_eq_foldl (O : MembershipOracle) (xs : List (GL (Fin d) ℤ)) :
    ∀ kept : List (GL (Fin d) ℤ),
      matPrune O kept xs = xs.foldl (pruneStep O (fun g => permOf3 g)) kept := by
  induction xs with
  | nil => intro kept; rfl
  | cons x xs ih =>
    intro kept
    rw [List.foldl_cons, ← ih]
    simp only [matPrune]
    congr 1
    unfold pruneStep matMem
    cases O.run (kept.map fun g => permOf3 g) (permOf3 x) <;> rfl

/-- **Pruning from scratch is `pruneBy` for `permOf3`.** -/
theorem matPrune_nil_eq_pruneBy (O : MembershipOracle) (xs : List (GL (Fin d) ℤ)) :
    matPrune O [] xs = pruneBy O (fun g => permOf3 g) xs :=
  matPrune_eq_foldl O xs []

/-- **Pruning by indices.** `matPrune O [] xs` keeps the matrices of `xs` at the indices
`pruneIdx O (xs.map permOf3)` found by pruning their permutations. -/
theorem matPrune_nil_eq_map_pruneIdx (O : MembershipOracle) (xs : List (GL (Fin d) ℤ)) :
    matPrune O [] xs = (pruneIdx O (xs.map fun g => permOf3 g)).map (fun k => xs.getD k 1) := by
  rw [matPrune_nil_eq_pruneBy, pruneBy_eq_map_pruneIdx O _ xs 1]

/-- The indices kept by pruning are indices of the list. -/
theorem lt_of_mem_pruneIdx (O : MembershipOracle) {N : ℕ} {ps : List (Equiv.Perm (Fin N))}
    {k : ℕ} (hk : k ∈ pruneIdx O ps) : k < ps.length :=
  lt_of_mem_pruneBy_range O _ hk

/-- At most `|ps|` indices are kept. -/
theorem length_pruneIdx_le (O : MembershipOracle) {N : ℕ} (ps : List (Equiv.Perm (Fin N))) :
    (pruneIdx O ps).length ≤ ps.length := by
  have := (sublist_pruneBy O (fun j => ps.getD j 1) (List.range ps.length)).length_le
  rwa [List.length_range] at this

end LevelF

/-! ### The permutations of a list of matrices -/

namespace PermOf3ListW

/-- Bank register `0`: `PermOf3W.pt`. -/
abbrev bPt : Fin 42 := 0
/-- Bank register `1`: `PermOf3W.beta`. -/
abbrev bBeta : Fin 42 := 1
/-- Bank register `2`: `PermOf3W.frontier`. -/
abbrev bFrontier : Fin 42 := 2
/-- Bank register `3`: `PermOf3W.res`. -/
abbrev bRes : Fin 42 := 3
/-- The address of the list of matrices (`GLListAt`; preserved). -/
abbrev pl : Fin 42 := 32
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 42 := 33
/-- The frontier. -/
abbrev frontier : Fin 42 := 34
/-- The result: the address of the list of permutations, the initial frontier. -/
abbrev res : Fin 42 := 35
/-- The length of the list. -/
abbrev n : Fin 42 := 36
/-- Loop index. -/
abbrev kk : Fin 42 := 37
/-- Scratch. -/
abbrev t : Fin 42 := 38
/-- Constant one. -/
abbrev one : Fin 42 := 39
/-- The address of the first pointer of the input list. -/
abbrev pl1 : Fin 42 := 40
/-- The address of the first pointer of the output list. -/
abbrev res1 : Fin 42 := 41

/-- One matrix: its permutation by `PermOf3W` at the frontier, and its pointer in the output. -/
def body : Code .standard 42 := ram[
  t ← pl1 + kk; t ← *t; bPt ← t; bBeta ← beta; bFrontier ← frontier;
  ⟪PermOf3W.program.rename (natBank (by norm_num))⟫;
  frontier ← bFrontier; t ← res1 + kk; *t ← bRes; kk ← kk + one ]

/-- All matrices. -/
def loop : Code .standard 42 := .loop (.lt kk n) body

/-- Reserve the output list (the length and one pointer per matrix) at the frontier, then write
the permutations above it. -/
def program : Code .standard 42 := ram[
  one ← #1; res ← frontier; n ← *pl; *res ← n; pl1 ← pl + one; res1 ← res + one;
  frontier ← res1 + n; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound of one matrix, for dimension `d` and entries of at most `L` digits. -/
def bodyTime (d L : ℕ) : ℕ := PermOf3W.time d L + 9

/-- The instruction bound for `m` matrices of dimension `d` with entries of at most `L` digits. -/
def time (m d L : ℕ) : ℕ := m * (PermOf3W.time d L + 11) + 10

/-- The cells allocated: the output list and the permutations with their scratch. -/
def alloc (m d : ℕ) : ℕ := 1 + m + m * PermOf3W.alloc d

/-- The invariant after `k` matrices, with `A` the allocation of one call of `PermOf3W`. -/
def Inv (w : ℕ) (x : Data 42) {d : ℕ} (S : List (GL (Fin d) ℤ)) (f A : ℕ) (k : ℕ)
    (y : Data 42) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧ y.regs res = f ∧ y.regs n = S.length ∧
    y.regs one = 1 ∧ y.regs pl1 = x.regs pl + 1 ∧ y.regs res1 = f + 1 ∧
    f + 1 + S.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 1 + S.length + k * A ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = S.length ∧
    ∀ j (hj : j < S.length), j < k →
      PermAt w y.mem (y.mem (f + 1 + j)) (Algorithm.permOf3 S[j]) (y.regs frontier) ∧
        f + 1 + S.length ≤ y.mem (f + 1 + j)

/-- **One matrix.** -/
theorem body_step {w : ℕ} {x : Data 42} {d : ℕ} {S : List (GL (Fin d) ℤ)} {f L : ℕ}
    (hS : GLListAt w x.mem (x.regs pl) S f)
    (hL : ∀ g ∈ S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc S.length d)) (y : Data 42)
    (hy : Inv w x S f (PermOf3W.alloc d) (y.regs kk) y) (hlt : y.regs kk < S.length) :
    ∃ z, ExecWithin w body y z (bodyTime d L) ∧
      Inv w x S f (PermOf3W.alloc d) (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpl, hbeta, hres, hn, hone, hpl1, hres1, hlo, hhi, hmem, hlen, hperm⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hperm
  have hal : alloc S.length d = 1 + S.length + S.length * PermOf3W.alloc d := rfl
  have hp3 : 0 < 3 ^ d := by positivity
  have hSf := hS.1
  have hkA : (k + 1) * PermOf3W.alloc d ≤ S.length * PermOf3W.alloc d :=
    Nat.mul_le_mul_right _ hlt
  have hkA' : k * PermOf3W.alloc d + PermOf3W.alloc d = (k + 1) * PermOf3W.alloc d := by ring
  have hfF : Fits w (F + PermOf3W.alloc d) := hfit.of_le (by omega)
  have hfpk : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
  have hffk : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hyk : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := hmem _ (by omega)
  obtain ⟨T, hT, hrows, hcols, hent⟩ := hS.2.2 k hlt
  have hT' : IntTableAt w y.mem (x.mem (x.regs pl + 1 + k)) T F :=
    (hT.mono_mem hmem).mono (by omega)
  have hTL : ∀ i < d, ∀ j < d, digitLen w (T.entry i j).natAbs ≤ L := by
    intro i hi j hj
    have e := hent ⟨i, hi⟩ ⟨j, hj⟩
    simp only at e
    rw [e]
    exact hL _ (List.getElem_mem hlt) _ _
  unfold body
  wram_exec [hpl1, hk, hyk, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bPt = x.mem (x.regs pl + 1 + k) := by subst hy₁; wram_simp
  have e₂ : y₁.regs bBeta = radix w := by subst hy₁; wram_simp [hbeta]
  have e₃ : y₁.regs bFrontier = F := by subst hy₁; wram_simp [hF]
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 42, 32 ≤ r.val → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ bPt := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ bBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ bFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  wram_call (PermOf3W.exec (y₁.comap (natBank (k := 32) (n := 42) (by norm_num)))
      (T := T) (g := S[k]) (f := F) (L := L) e₂ e₃
      (by show IntTableAt w y₁.mem (y₁.regs bPt) T F; rw [e₁, em₁]; exact hT')
      hrows hcols hent hTL hfF)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F (Algorithm.permOf3 S[k]) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + PermOf3W.alloc d := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F + 1 + 3 ^ d ≤ F₂ := hP₂'.1
  have k₂ : ∀ r : Fin 42, 32 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂res1 : y₂.regs res1 = f + 1 := by
    rw [k₂ res1 (by decide), g₁ res1 (by decide) (by decide), hres1]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide), g₁ kk (by decide) (by decide), hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), g₁ one (by decide) (by decide), hone]
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  wram_exec [hres₂', hF₂, y₂res1, y₂kk, y₂one]
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_,
    fun j hj hjk => ?_⟩, by wram_simp [y₂kk]⟩
  · wram_simp
    rw [k₂ pl (by decide), g₁ pl (by decide) (by decide), hpl]
  · wram_simp
    rw [k₂ beta (by decide), g₁ beta (by decide) (by decide), hbeta]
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
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | hjk'
    · obtain ⟨hPj, hpj⟩ := hperm j hj hjk'
      have hpj' : y₂.mem (f + 1 + j) = y.mem (f + 1 + j) := m₂ _ (by omega)
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [hpj']
        refine ((hPj.mono_mem m₂).frame fun c hc₁ hc₂ => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega)]
      · wram_simp
        rw [hpj']
        exact hpj
    · subst hjk'
      refine ⟨?_, ?_⟩
      · wram_simp
        exact hP₂'.frame fun c hc₁ hc₂ => by rw [Function.update_of_ne (by omega)]
      · wram_simp
        omega

/-- **The permutations of a list of matrices** (refines `List.map permOf3`). With a list `S` of
`d × d` integer matrices at `pl` (`GLListAt`) below the frontier `f`, with entries of at most `L`
digits, the radix in `beta`, and `f + alloc |S| d` fitting a word, the program writes the list of
permutations `S.map permOf3` of `Fin (3^d)` at `f` (`PermListAt`: the length, then one pointer per
matrix, the permutations above), leaves `f` in `res`, and advances the frontier, within
`time |S| d L = |S| (PermOf3W.time d L + 11) + 10` instructions. Memory below `f` and the registers
`pl`, `beta` are unchanged. -/
theorem exec {w : ℕ} (x : Data 42) {d : ℕ} {S : List (GL (Fin d) ℤ)} {f L : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hS : GLListAt w x.mem (x.regs pl) S f)
    (hL : ∀ g ∈ S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc S.length d)) :
    ∃ y, ExecWithin w program x y (time S.length d L) ∧ y.regs res = f ∧
      PermListAt w y.mem f (S.map fun g => Algorithm.permOf3 g) (y.regs frontier) ∧
      f + 1 + S.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc S.length d ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pl = x.regs pl ∧ y.regs beta = radix w := by
  have hal : alloc S.length d = 1 + S.length + S.length * PermOf3W.alloc d := rfl
  have hSf := hS.1
  have hSlen := hS.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + S.length) := hfit.of_le (by omega)
  have hfpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hSlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x S f (PermOf3W.alloc d) (y₁.regs kk) y₁ := by
    rw [hkk₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp [hbeta], by wram_simp [hf], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [hf], by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun c hc => by wram_simp [hf], by wram_simp [hf], fun j hj hj0 => absurd hj0 (by omega)⟩
  obtain ⟨y₂, hy₂, ⟨hpl₂, hbeta₂, hres₂, -, -, -, -, hlo₂, hhi₂, hmem₂, hlen₂, hperm₂⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := n) (body := body)
      (Inv w x S f (PermOf3W.alloc d)) (fun y hy => hy.2.2.2.1)
      (body_step hS hL hfit) (by rw [hkk₁]; exact Nat.zero_le _) hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  have hT : S.length * (bodyTime d L + 2) + 2 + 8 = time S.length d L := by
    unfold time bodyTime; ring
  refine WP.of_execWithin hy₂ ⟨by omega, hres₂, ⟨?_, ?_, fun j hj => ?_⟩,
    hlo₂, by rw [hal]; omega, hmem₂, hpl₂, hbeta₂⟩
  · rw [List.length_map]; exact hlo₂
  · rw [List.length_map]; exact hlen₂
  · rw [List.length_map] at hj
    rw [List.getElem_map]
    exact (hperm₂ j hj hj).1

/-- **The permutations of a list of matrices on renamed registers.** `PermOf3ListW.exec` for the
program run on the registers chosen by an injective `g`; the registers outside the image of `g`
keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 42 → Fin r) (hg : g.Injective) (x : Data r) {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {f L : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hS : GLListAt w x.mem (x.regs (g pl)) S f)
    (hL : ∀ g ∈ S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc S.length d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time S.length d L) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (S.map fun g => Algorithm.permOf3 g) (y.regs (g frontier)) ∧
      f + 1 + S.length ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc S.length d ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pl) = x.regs (g pl) ∧
      y.regs (g beta) = radix w ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hbeta hf hS hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end PermOf3ListW

/-! ### Register banks at an offset -/

section Banks

/-- The bank of `k` registers starting at `r + o` in a file of `r + K` registers (above a bank of
`r` registers reached through `Fin.castAdd`). -/
def shiftBank (r o : ℕ) {k K : ℕ} (h : o + k ≤ K) (i : Fin k) : Fin (r + K) :=
  ⟨r + (o + i.val), by have := i.2; omega⟩

theorem shiftBank_injective (r o : ℕ) {k K : ℕ} (h : o + k ≤ K) :
    (shiftBank r o h).Injective := by
  intro a b hab
  have := congrArg Fin.val hab
  simp only [shiftBank] at this
  exact Fin.ext (by omega)

/-- Registers of a shifted bank are outside the low bank. -/
theorem shiftBank_ne_castAdd (r o : ℕ) {k K : ℕ} (h : o + k ≤ K) (i : Fin k) (j : Fin r) :
    shiftBank r o h i ≠ Fin.castAdd K j := by
  intro hij
  have := congrArg Fin.val hij
  simp only [shiftBank, Fin.val_castAdd] at this
  omega

/-- Registers of a shifted bank are outside a register `r + c` with `c` outside `[o, o + k)`. -/
theorem shiftBank_ne_of_le (r o : ℕ) {k K : ℕ} (h : o + k ≤ K) (i : Fin k) {c : ℕ}
    (hc : r + c < r + K) (hco : c < o ∨ o + k ≤ c) : shiftBank r o h i ≠ ⟨r + c, hc⟩ := by
  intro hij
  have := congrArg Fin.val hij
  simp only [shiftBank] at this
  have := i.2
  omega

/-- The low bank is outside the registers `r + c`. -/
theorem castAdd_ne_high {r K c : ℕ} (hc : r + c < r + K) (j : Fin r) :
    Fin.castAdd K j ≠ (⟨r + c, hc⟩ : Fin (r + K)) := by
  intro hij
  have := congrArg Fin.val hij
  simp only [Fin.val_castAdd] at this
  have := j.2
  omega

end Banks

/-! ### Membership of a matrix in a matrix group -/

namespace MatMemW

open Algorithm

variable {O : MembershipOracle} {C : MembershipCode O}

/-- Bank register `PermOf3W.pt` (also `PermOf3ListW`'s bank). -/
abbrev bPt : Fin (C.r + 52) := ⟨C.r + 0, by omega⟩
/-- Bank register `PermOf3W.beta`. -/
abbrev bBeta : Fin (C.r + 52) := ⟨C.r + 1, by omega⟩
/-- Bank register `PermOf3W.frontier`. -/
abbrev bFrontier : Fin (C.r + 52) := ⟨C.r + 2, by omega⟩
/-- Bank register `PermOf3W.res`. -/
abbrev bRes : Fin (C.r + 52) := ⟨C.r + 3, by omega⟩
/-- Bank register `PermOf3ListW.pl`. -/
abbrev lPl : Fin (C.r + 52) := ⟨C.r + 32, by omega⟩
/-- Bank register `PermOf3ListW.beta`. -/
abbrev lBeta : Fin (C.r + 52) := ⟨C.r + 33, by omega⟩
/-- Bank register `PermOf3ListW.frontier`. -/
abbrev lFrontier : Fin (C.r + 52) := ⟨C.r + 34, by omega⟩
/-- Bank register `PermOf3ListW.res`. -/
abbrev lRes : Fin (C.r + 52) := ⟨C.r + 35, by omega⟩
/-- The address of the generators (`GLListAt`; preserved). -/
abbrev pl : Fin (C.r + 52) := ⟨C.r + 42, by omega⟩
/-- The address of the element (`IntMatTableAt`; preserved). -/
abbrev pg : Fin (C.r + 52) := ⟨C.r + 43, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (C.r + 52) := ⟨C.r + 44, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (C.r + 52) := ⟨C.r + 45, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (C.r + 52) := ⟨C.r + 46, by omega⟩
/-- Output: `1` if the element lies in the group, `0` otherwise. -/
abbrev flag : Fin (C.r + 52) := ⟨C.r + 47, by omega⟩
/-- Output: the address of the program, when there is one. -/
abbrev res : Fin (C.r + 52) := ⟨C.r + 48, by omega⟩
/-- The address of the permutations of the generators. -/
abbrev ps : Fin (C.r + 52) := ⟨C.r + 49, by omega⟩
/-- The address of the permutation of the element. -/
abbrev pp : Fin (C.r + 52) := ⟨C.r + 50, by omega⟩
/-- The oracle's generators register. -/
abbrev opS : Fin (C.r + 52) := Fin.castAdd 52 C.pS
/-- The oracle's element register. -/
abbrev opg : Fin (C.r + 52) := Fin.castAdd 52 C.pg
/-- The oracle's radix register. -/
abbrev obeta : Fin (C.r + 52) := Fin.castAdd 52 C.beta
/-- The oracle's half-width register. -/
abbrev ohalf : Fin (C.r + 52) := Fin.castAdd 52 C.half
/-- The oracle's frontier register. -/
abbrev ofr : Fin (C.r + 52) := Fin.castAdd 52 C.frontier
/-- The oracle's flag register. -/
abbrev oflag : Fin (C.r + 52) := Fin.castAdd 52 C.flag
/-- The oracle's result register. -/
abbrev ores : Fin (C.r + 52) := Fin.castAdd 52 C.res

/-- The bank of `PermOf3ListW`. -/
abbrev lbank (C : MembershipCode O) : Fin 42 → Fin (C.r + 52) := shiftBank C.r 0 (by norm_num)

/-- The bank of `PermOf3W` (inside the bank of `PermOf3ListW`). -/
abbrev pbank (C : MembershipCode O) : Fin 32 → Fin (C.r + 52) := shiftBank C.r 0 (by norm_num)

/-- The permutations of the generators (`PermOf3ListW`) and of the element (`PermOf3W`) at the
frontier, then one call of the membership code on them. -/
def program (C : MembershipCode O) : Code .standard (C.r + 52) := ram[
  lPl ← pl; lBeta ← beta; lFrontier ← frontier;
  ⟪PermOf3ListW.program.rename (lbank C)⟫;
  ps ← lRes; frontier ← lFrontier; bPt ← pg; bBeta ← beta; bFrontier ← frontier;
  ⟪PermOf3W.program.rename (pbank C)⟫;
  pp ← bRes; frontier ← bFrontier; opS ← ps; opg ← pp; obeta ← beta; ohalf ← half;
  ofr ← frontier;
  ⟪C.code.rename (Fin.castAdd 52)⟫;
  flag ← oflag; res ← ores; frontier ← ofr ]

/-- The instruction bound for `m` generators of dimension `d` with entries of at most `L`
digits: the permutations, and one oracle call on `3^d` points and `m` generators. -/
def time (C : MembershipCode O) (m d L : ℕ) : ℕ :=
  PermOf3ListW.time m d L + PermOf3W.time d L + citedPolyBound C.c (3 ^ d + m) + 20

/-- The cells allocated: the permutations and the oracle's data. -/
def alloc (C : MembershipCode O) (m d : ℕ) : ℕ :=
  PermOf3ListW.alloc m d + PermOf3W.alloc d + citedPolyBound C.c (3 ^ d + m)

/-- The oracle's role registers are distinct in the bank. -/
theorem roles_ne (C : MembershipCode O) :
    opS (C := C) ≠ opg ∧ opS (C := C) ≠ obeta ∧ opS (C := C) ≠ ohalf ∧ opS (C := C) ≠ ofr ∧
      opS (C := C) ≠ oflag ∧ opS (C := C) ≠ ores ∧ opg (C := C) ≠ obeta ∧
      opg (C := C) ≠ ohalf ∧ opg (C := C) ≠ ofr ∧ opg (C := C) ≠ oflag ∧ opg (C := C) ≠ ores ∧
      obeta (C := C) ≠ ohalf ∧ obeta (C := C) ≠ ofr ∧ obeta (C := C) ≠ oflag ∧
      obeta (C := C) ≠ ores ∧ ohalf (C := C) ≠ ofr ∧ ohalf (C := C) ≠ oflag ∧
      ohalf (C := C) ≠ ores ∧ ofr (C := C) ≠ oflag ∧ ofr (C := C) ≠ ores ∧
      oflag (C := C) ≠ ores := by
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17⟩, ⟨n23, n24, n25, n26, n27⟩, ⟨n34, n35, n36, n37⟩,
    ⟨n45, n46, n47⟩, ⟨n56, n57⟩, n67⟩ := hnd
  have inj := Fin.castAdd_injective C.r 52
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n17, inj.ne n23,
    inj.ne n24, inj.ne n25, inj.ne n26, inj.ne n27, inj.ne n34, inj.ne n35, inj.ne n36,
    inj.ne n37, inj.ne n45, inj.ne n46, inj.ne n47, inj.ne n56, inj.ne n57, inj.ne n67⟩

/-- **Membership of a matrix** (refines `matMem`). With the word size `w ≥ 2`, `radix w` in
`beta`, `w / 2` in `half`, a list `S` of `d × d` integer matrices at `pl` (`GLListAt`) and an
integer table of `g ∈ GL_d(ℤ)` at `pg` (`IntMatTableAt`), below the frontier `f`, with entries of
at most `L` digits, and `f + alloc C |S| d` fitting a word, the program writes the permutations of
`M/3M` (`PermOf3ListW`, `PermOf3W`) at the frontier and calls the membership code `C` once on
them. It sets `flag` to `0` if `matMem O S g = none` (`g ∉ ⟨S⟩` for isometries), and to `1` with
the program `matMem O S g = some P` at the address in `res` otherwise, within
`time C |S| d L = PermOf3ListW.time |S| d L + PermOf3W.time d L + (C.c (3^d + |S| + 1))^C.c + 20`
instructions. Memory below `f` and the registers `pl`, `pg`, `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 52)) {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ} {f L : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hS : GLListAt w x.mem (x.regs pl) S f) (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hL : ∀ h ∈ S, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hgL : ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc C S.length d)) :
    ∃ y, ExecWithin w (program C) x y (time C S.length d L) ∧
      (match matMem O S g with
        | none => y.regs flag = 0
        | some P => y.regs flag = 1 ∧ SLPAt y.mem (y.regs res) P (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C S.length d ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pl = x.regs pl ∧ y.regs pg = x.regs pg ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc C S.length d =
      PermOf3ListW.alloc S.length d + PermOf3W.alloc d + citedPolyBound C.c (3 ^ d + S.length) :=
    rfl
  have hp3 : 0 < 3 ^ d := by positivity
  obtain ⟨d12, d13, d14, d15, d16, d17, d23, d24, d25, d26, d27, d34, d35, d36, d37, d45, d46,
    d47, d56, d57, d67⟩ := roles_ne C
  -- the permutations of the generators
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ c (hc : C.r + c < C.r + 52), 42 ≤ c → x₁.regs ⟨C.r + c, hc⟩ = x.regs ⟨C.r + c, hc⟩ := by
    intro c hc hc'
    subst hx₁
    have n₁ : (⟨C.r + c, hc⟩ : Fin (C.r + 52)) ≠ lPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨C.r + c, hc⟩ : Fin (C.r + 52)) ≠ lBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨C.r + c, hc⟩ : Fin (C.r + 52)) ≠ lFrontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  wram_call (PermOf3ListW.exec (x₁.comap (lbank C)) (S := S) (f := f) (L := L)
      (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs lFrontier = f; subst hx₁; wram_simp [hf])
      (by show GLListAt w x₁.mem (x₁.regs lPl) S f; rw [em₁]; subst hx₁; wram_simp; exact hS)
      hL (hfit.of_le (by rw [hal]; omega)))
    renamed (shiftBank_injective _ _ _) with y₁ ⟨⟨hres₁, hP₁, hlo₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs lRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs lFrontier = F := ⟨_, rfl⟩
  have hP₁' : PermListAt w y₁.mem f (S.map fun h => permOf3 h) F₁ := by rw [← hF₁]; exact hP₁
  have hlo₁' : f + 1 + S.length ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + PermOf3ListW.alloc S.length d := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ c (hc : C.r + c < C.r + 52), 42 ≤ c → y₁.regs ⟨C.r + c, hc⟩ = x.regs ⟨C.r + c, hc⟩ :=
    fun c hc hc' => (hout₁ _ fun i => shiftBank_ne_of_le _ _ _ i hc (Or.inr hc')).trans
      (g₁ c hc hc')
  have y₁pg : y₁.regs pg = x.regs pg := k₁ 43 _ (by norm_num)
  have y₁beta : y₁.regs beta = radix w := (k₁ 44 _ (by norm_num)).trans hbeta
  have y₁half : y₁.regs half = w / 2 := (k₁ 45 _ (by norm_num)).trans hhalf
  -- the permutation of the element
  obtain ⟨T, hT, hrows, hcols, hent⟩ := hg
  have hTL : ∀ i < d, ∀ j < d, digitLen w (T.entry i j).natAbs ≤ L := by
    intro i hi j hj
    have e := hent ⟨i, hi⟩ ⟨j, hj⟩
    simp only at e
    rw [e]
    exact hgL _ _
  have hT₁ : IntTableAt w y₁.mem (x.regs pg) T F₁ :=
    (hT.mono_mem fun c hc => by rw [hmem₁ c hc, em₁]).mono (by omega)
  wram_exec [hres₁', hF₁, y₁pg, y₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ c (hc : C.r + c < C.r + 52), 42 ≤ c → c ≠ 49 → c ≠ 46 →
      x₂.regs ⟨C.r + c, hc⟩ = y₁.regs ⟨C.r + c, hc⟩ := by
    intro c hc hc' h₁ h₂
    subst hx₂
    have n₁ : (⟨C.r + c, hc⟩ : Fin (C.r + 52)) ≠ bPt := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨C.r + c, hc⟩ : Fin (C.r + 52)) ≠ bBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨C.r + c, hc⟩ : Fin (C.r + 52)) ≠ bFrontier := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨C.r + c, hc⟩ : Fin (C.r + 52)) ≠ ps := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : (⟨C.r + c, hc⟩ : Fin (C.r + 52)) ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  have x₂ps : x₂.regs ps = f := by subst hx₂; wram_simp [hres₁']
  have x₂fr : x₂.regs frontier = F₁ := by subst hx₂; wram_simp [hF₁]
  wram_call (PermOf3W.exec (x₂.comap (pbank C)) (T := T) (g := g) (f := F₁) (L := L)
      (by show x₂.regs bBeta = radix w; subst hx₂; wram_simp [y₁beta])
      (by show x₂.regs bFrontier = F₁; subst hx₂; wram_simp [hF₁])
      (by show IntTableAt w x₂.mem (x₂.regs bPt) T F₁; rw [em₂]; subst hx₂; wram_simp [y₁pg]
          exact hT₁)
      hrows hcols hent hTL (hfit.of_le (by rw [hal]; omega)))
    renamed (shiftBank_injective _ _ _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs bRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs bFrontier = F := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F₁ (permOf3 g) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F₁ + PermOf3W.alloc d := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F₁ + 1 + 3 ^ d ≤ F₂ := hP₂'.1
  have k₂ : ∀ c (hc : C.r + c < C.r + 52), 42 ≤ c → y₂.regs ⟨C.r + c, hc⟩ = x₂.regs ⟨C.r + c, hc⟩ :=
    fun c hc hc' => hout₂ _ fun i => shiftBank_ne_of_le _ _ _ i hc (Or.inr (by omega))
  have y₂ps : y₂.regs ps = f := (k₂ 49 _ (by norm_num)).trans x₂ps
  have y₂beta : y₂.regs beta = radix w :=
    (k₂ 44 _ (by norm_num)).trans ((g₂ 44 _ (by norm_num) (by norm_num) (by norm_num)).trans y₁beta)
  have y₂half : y₂.regs half = w / 2 :=
    (k₂ 45 _ (by norm_num)).trans ((g₂ 45 _ (by norm_num) (by norm_num) (by norm_num)).trans y₁half)
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  -- the oracle
  wram_exec [hres₂', hF₂, y₂ps, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hS₃ : PermListAt w x₃.mem (x₃.regs opS) (S.map fun h => permOf3 h) F₂ := by
    have e : x₃.regs opS = f := by subst hx₃; wram_simp [d12.symm, d13.symm, d14.symm, d15.symm]
    rw [e, em₃]
    exact (hP₁'.mono_mem m₂).mono (by omega)
  have hσ₃ : PermAt w x₃.mem (x₃.regs opg) (permOf3 g) F₂ := by
    have e : x₃.regs opg = F₁ := by subst hx₃; wram_simp [d23.symm, d24.symm, d25.symm]
    rw [e, em₃]
    exact hP₂'
  have hsz : permListsSize [S.map fun h => permOf3 h] = 3 ^ d + S.length := by
    rw [PruneW.permListsSize_singleton, List.length_map]
  obtain ⟨y₃, hy₃, hout₃, hlo₃, hhi₃, hmem₃, -, hframe₃⟩ :=
    C.exec_rename (Fin.castAdd_injective C.r 52) x₃ hw
      (by subst hx₃; wram_simp [d34.symm, d35.symm, y₂beta])
      (by subst hx₃; wram_simp [d45.symm, y₂half])
      (by subst hx₃; wram_simp [hF₂]) hS₃ hσ₃
      (hfit.of_le (by rw [hsz, hal]; omega))
  rw [hsz] at hy₃ hhi₃
  have hlo₃' : F₂ ≤ y₃.regs ofr := hlo₃
  have hhi₃' : y₃.regs ofr ≤ F₂ + citedPolyBound C.c (3 ^ d + S.length) := hhi₃
  refine WP.of_execWithin hy₃ ?_
  have k₃ : ∀ c (hc : C.r + c < C.r + 52), y₃.regs ⟨C.r + c, hc⟩ = x₃.regs ⟨C.r + c, hc⟩ :=
    fun c hc => hframe₃ _ fun i => castAdd_ne_high hc i
  have x₃pl : x₃.regs pl = x.regs pl := by
    subst hx₃
    wram_simp
    rw [k₂ 42 _ (by norm_num), g₂ 42 _ (by norm_num) (by norm_num) (by norm_num),
      k₁ 42 _ (by norm_num)]
  have x₃pg : x₃.regs pg = x.regs pg := by
    subst hx₃
    wram_simp
    rw [k₂ 43 _ (by norm_num), g₂ 43 _ (by norm_num) (by norm_num) (by norm_num), y₁pg]
  have x₃beta : x₃.regs beta = radix w := by subst hx₃; wram_simp [y₂beta]
  have x₃half : x₃.regs half = w / 2 := by subst hx₃; wram_simp [y₂half]
  have hTo : time C S.length d L = PermOf3ListW.time S.length d L + PermOf3W.time d L +
      citedPolyBound C.c (3 ^ d + S.length) + 20 := rfl
  have m₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [hmem₃ c (by omega), em₃, m₂ c (by omega), hmem₁ c hc, em₁]
  cases hrun : O.run (S.map fun h => permOf3 h) (permOf3 g) with
  | none =>
    rw [hrun] at hout₃
    have hfl : y₃.regs oflag = 0 := hout₃
    wram_exec [hfl]
    refine ⟨?_, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
    · rw [matMem_eq_run, hrun]
      wram_simp
    · wram_simp
      omega
    · wram_simp
      rw [hal]
      omega
    · wram_simp
      exact m₃ c hc
    · wram_simp
      rw [k₃ 42 _]
      exact x₃pl
    · wram_simp
      rw [k₃ 43 _]
      exact x₃pg
    · wram_simp
      rw [k₃ 44 _]
      exact x₃beta
    · wram_simp
      rw [k₃ 45 _]
      exact x₃half
  | some P =>
    rw [hrun] at hout₃
    have hfl : y₃.regs oflag = 1 := hout₃.1
    have hsl : SLPAt y₃.mem (y₃.regs ores) P (y₃.regs ofr) := hout₃.2
    wram_exec [hfl]
    refine ⟨?_, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
    · rw [matMem_eq_run, hrun]
      refine ⟨by wram_simp, ?_⟩
      wram_simp
      exact hsl
    · wram_simp
      omega
    · wram_simp
      rw [hal]
      omega
    · wram_simp
      exact m₃ c hc
    · wram_simp
      rw [k₃ 42 _]
      exact x₃pl
    · wram_simp
      rw [k₃ 43 _]
      exact x₃pg
    · wram_simp
      rw [k₃ 44 _]
      exact x₃beta
    · wram_simp
      rw [k₃ 45 _]
      exact x₃half

/-- **Membership of a matrix on renamed registers.** `MatMemW.exec` for the program run on the
registers chosen by an injective `gr`; the registers outside the image of `gr` keep their
contents. -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (C.r + 52) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {d : ℕ} {S : List (GL (Fin d) ℤ)}
    {g : GL (Fin d) ℤ} {f L : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hS : GLListAt w x.mem (x.regs (gr pl)) S f)
    (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hL : ∀ h ∈ S, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hgL : ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc C S.length d)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C S.length d L) ∧
      (match matMem O S g with
        | none => y.regs (gr flag) = 0
        | some P => y.regs (gr flag) = 1 ∧ SLPAt y.mem (y.regs (gr res)) P (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C S.length d ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pl) = x.regs (gr pl) ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hbeta hhalf hf hS hg hL hgL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end MatMemW

/-! ### Pruning a list of matrices -/

namespace MatPruneW

open Algorithm

variable {O : MembershipOracle} {C : MembershipCode O}

/-- Bank register `PruneW.pl`. -/
abbrev qPl : Fin (C.r + 72) := ⟨C.r + 0, by omega⟩
/-- Bank register `PruneW.beta`. -/
abbrev qBeta : Fin (C.r + 72) := ⟨C.r + 1, by omega⟩
/-- Bank register `PruneW.half`. -/
abbrev qHalf : Fin (C.r + 72) := ⟨C.r + 2, by omega⟩
/-- Bank register `PruneW.frontier`. -/
abbrev qFrontier : Fin (C.r + 72) := ⟨C.r + 3, by omega⟩
/-- Bank register `PruneW.res`. -/
abbrev qRes : Fin (C.r + 72) := ⟨C.r + 4, by omega⟩
/-- Bank register `PermOf3ListW.pl`. -/
abbrev lPl : Fin (C.r + 72) := ⟨C.r + 48, by omega⟩
/-- Bank register `PermOf3ListW.beta`. -/
abbrev lBeta : Fin (C.r + 72) := ⟨C.r + 49, by omega⟩
/-- Bank register `PermOf3ListW.frontier`. -/
abbrev lFrontier : Fin (C.r + 72) := ⟨C.r + 50, by omega⟩
/-- Bank register `PermOf3ListW.res`. -/
abbrev lRes : Fin (C.r + 72) := ⟨C.r + 51, by omega⟩
/-- The address of the list of matrices (`GLListAt`; preserved). -/
abbrev pl : Fin (C.r + 72) := ⟨C.r + 58, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (C.r + 72) := ⟨C.r + 59, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (C.r + 72) := ⟨C.r + 60, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (C.r + 72) := ⟨C.r + 61, by omega⟩
/-- The result: the address of the kept matrices, the initial frontier. -/
abbrev res : Fin (C.r + 72) := ⟨C.r + 62, by omega⟩
/-- The length of the input list. -/
abbrev n : Fin (C.r + 72) := ⟨C.r + 63, by omega⟩
/-- The address of the first pointer of the output. -/
abbrev res1 : Fin (C.r + 72) := ⟨C.r + 64, by omega⟩
/-- The address of the first kept index. -/
abbrev idx : Fin (C.r + 72) := ⟨C.r + 65, by omega⟩
/-- The number of kept indices. -/
abbrev cnt : Fin (C.r + 72) := ⟨C.r + 66, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (C.r + 72) := ⟨C.r + 67, by omega⟩
/-- Scratch. -/
abbrev t : Fin (C.r + 72) := ⟨C.r + 68, by omega⟩
/-- Constant one. -/
abbrev one : Fin (C.r + 72) := ⟨C.r + 69, by omega⟩
/-- The address of the first pointer of the input. -/
abbrev pl1 : Fin (C.r + 72) := ⟨C.r + 70, by omega⟩
/-- Scratch. -/
abbrev u : Fin (C.r + 72) := ⟨C.r + 71, by omega⟩

/-- The bank of `PruneW`. -/
abbrev qbank (C : MembershipCode O) : Fin (C.r + 16) → Fin (C.r + 72) := Fin.castLE (by omega)

/-- The bank of `PermOf3ListW`. -/
abbrev lbank (C : MembershipCode O) : Fin 42 → Fin (C.r + 72) := shiftBank C.r 16 (by norm_num)

/-- Copy the pointer of the matrix at the next kept index into the output. -/
def body (C : MembershipCode O) : Code .standard (C.r + 72) := ram[
  t ← idx + kk; t ← *t; t ← pl1 + t; t ← *t; u ← res1 + kk; *u ← t; kk ← kk + one ]

/-- All kept indices. -/
def loop (C : MembershipCode O) : Code .standard (C.r + 72) := .loop (.lt kk cnt) (body C)

/-- Reserve the output (`|S| + 1` cells) at the frontier, write the permutations of the matrices
above it (`PermOf3ListW`), prune them (`PruneW`), and copy the pointers of the matrices at the kept
indices into the output. -/
def program (C : MembershipCode O) : Code .standard (C.r + 72) := ram[
  one ← #1; res ← frontier; n ← *pl; res1 ← res + one; frontier ← res1 + n;
  lPl ← pl; lBeta ← beta; lFrontier ← frontier;
  ⟪PermOf3ListW.program.rename (lbank C)⟫;
  frontier ← lFrontier; qPl ← lRes; qBeta ← beta; qHalf ← half; qFrontier ← frontier;
  ⟪(PruneW.program C).rename (qbank C)⟫;
  frontier ← qFrontier; idx ← qRes + one; idx ← idx + n; cnt ← *idx; idx ← idx + one;
  *res ← cnt; pl1 ← pl + one; kk ← #0; ⟪loop C⟫ ]

/-- The instruction bound for `m` matrices of dimension `d` with entries of at most `L` digits:
the permutations, the pruning on `3^d` points, and the copying. -/
def time (C : MembershipCode O) (m d L : ℕ) : ℕ :=
  PermOf3ListW.time m d L + PruneW.time C (3 ^ d) m + 9 * m + 30

/-- The cells allocated: the output, the permutations, and the data of `PruneW`. -/
def alloc (C : MembershipCode O) (m d : ℕ) : ℕ :=
  1 + m + PermOf3ListW.alloc m d + PruneW.alloc C (3 ^ d) m

/-- The low bank is outside the registers `r + c` for `c ≥ 16`. -/
theorem castLE_ne_high (C : MembershipCode O) {c : ℕ} (hc : C.r + c < C.r + 72) (hc' : 16 ≤ c)
    (j : Fin (C.r + 16)) : qbank C j ≠ (⟨C.r + c, hc⟩ : Fin (C.r + 72)) := by
  intro hij
  have := congrArg Fin.val hij
  simp only [Fin.val_castLE] at this
  have := j.2
  omega

/-- The invariant of the copying loop after `k` kept indices, for the kept indices `K`. -/
def Inv (C : MembershipCode O) (w : ℕ) (x : Data (C.r + 72)) (K : List ℕ) (f I F : ℕ) (k : ℕ)
    (y : Data (C.r + 72)) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧
    y.regs res1 = f + 1 ∧ y.regs idx = I ∧ y.regs cnt = K.length ∧ y.regs pl1 = x.regs pl + 1 ∧
    y.regs one = 1 ∧ y.regs frontier = F ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.mem f = K.length ∧ (∀ i < K.length, y.mem (I + i) = K.getD i 0) ∧
    ∀ i (hi : i < K.length), i < k → y.mem (f + 1 + i) = x.mem (x.regs pl + 1 + K[i])

/-- **One kept index.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} {x : Data (C.r + 72)} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {K : List ℕ} {f I F : ℕ}
    (hS : GLListAt w x.mem (x.regs pl) S f) (hK : ∀ j ∈ K, j < S.length)
    (hKlen : K.length ≤ S.length) (hfI : f + 1 + S.length ≤ I) (hIF : I + K.length ≤ F)
    (hfit : Fits w F) (y : Data (C.r + 72)) (hy : Inv C w x K f I F (y.regs kk) y)
    (hlt : y.regs kk < K.length) :
    ∃ z, ExecWithin w (body C) y z 7 ∧ Inv C w x K f I F (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpl, hbeta, hhalf, hres, hres1, hidx, hcnt, hpl1, hone, hfr, hmem, hlen, hKw, hcells⟩ :=
    hy
  have hSf := hS.1
  have hKk : K[k] < S.length := hK _ (List.getElem_mem hlt)
  have hIk : y.mem (I + k) = K[k] := by rw [hKw k hlt, List.getD_eq_getElem _ _ hlt]
  have hpk : y.mem (x.regs pl + 1 + K[k]) = x.mem (x.regs pl + 1 + K[k]) := hmem _ (by omega)
  have hf1 : Fits w (I + k) := hfit.of_le (by omega)
  have hf2 : Fits w (x.regs pl + 1 + K[k]) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hf4 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hidx, hk, hIk, hpl1, hpk, hres1, hone]
  refine ⟨⟨by wram_simp [hpl], by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hres],
    by wram_simp [hres1], by wram_simp [hidx], by wram_simp [hcnt], by wram_simp [hpl1],
    by wram_simp [hone], by wram_simp [hfr], fun c hc => ?_, ?_, fun i hi => ?_,
    fun i hi hik => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hmem c hc
  · wram_simp
    exact hlen
  · wram_simp
    exact hKw i hi
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hik with hik' | hik'
    · wram_simp
      exact hcells i hi hik'
    · subst hik'
      wram_simp

/-- **Pruning a list of matrices** (refines `matPrune O []`). With the word size `w ≥ 2`,
`radix w` in `beta`, `w / 2` in `half`, a list `S` of `d × d` integer matrices at `pl`
(`GLListAt`) below the frontier `f` with entries of at most `L` digits, and `f + alloc C |S| d`
fitting a word, the program writes at `f` the list `matPrune O [] S` (`GLListAt`; its pointers
are those of the kept matrices of `S`): the permutations of `M/3M` (`PermOf3ListW`) are pruned by
`PruneW` (one oracle call per matrix), and the matrices at the kept indices are copied
(`matPrune_nil_eq_map_pruneIdx`). It runs within
`time C |S| d L = PermOf3ListW.time |S| d L + PruneW.time C (3^d) |S| + 9 |S| + 30`
instructions. Memory below `f` and the registers `pl`, `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 72)) {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {f L : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hS : GLListAt w x.mem (x.regs pl) S f)
    (hL : ∀ h ∈ S, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc C S.length d)) :
    ∃ y, ExecWithin w (program C) x y (time C S.length d L) ∧ y.regs res = f ∧
      GLListAt w y.mem f (matPrune O [] S) (y.regs frontier) ∧
      f + 1 + S.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C S.length d ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have hal : alloc C S.length d =
      1 + S.length + PermOf3ListW.alloc S.length d + PruneW.alloc C (3 ^ d) S.length := rfl
  have hSf := hS.1
  have hSlen := hS.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + S.length) := hfit.of_le (by omega)
  have hfpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hSlen]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ c (hc : C.r + c < C.r + 72), 58 ≤ c → c ≠ 61 → c ≠ 62 → c ≠ 63 → c ≠ 64 →
      c ≠ 69 → x₁.regs ⟨C.r + c, hc⟩ = x.regs ⟨C.r + c, hc⟩ := by
    intro c hc hc' h₁ h₂ h₃ h₄ h₅
    subst hx₁
    have n₁ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ lPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ lBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ lFrontier := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ res := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ n := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ res1 := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ one := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  have x₁res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have x₁n : x₁.regs n = S.length := by subst hx₁; wram_simp [hSlen]
  have x₁res1 : x₁.regs res1 = f + 1 := by subst hx₁; wram_simp [hf]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have hS₁ : GLListAt w x₁.mem (x₁.regs lPl) S (f + 1 + S.length) := by
    rw [em₁]; subst hx₁; wram_simp; exact hS.mono (by omega)
  wram_call (PermOf3ListW.exec (x₁.comap (lbank C)) (S := S) (f := f + 1 + S.length) (L := L)
      (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs lFrontier = f + 1 + S.length; subst hx₁; wram_simp [hf])
      hS₁ hL (hfit.of_le (by rw [hal]; omega)))
    renamed (shiftBank_injective _ _ _) with y₁ ⟨⟨hres₁, hP₁, hlo₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs lRes = f + 1 + S.length := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs lFrontier = F := ⟨_, rfl⟩
  have hP₁' : PermListAt w y₁.mem (f + 1 + S.length) (S.map fun h => permOf3 h) F₁ := by
    rw [← hF₁]; exact hP₁
  have hlo₁' : f + 1 + S.length + 1 + S.length ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + 1 + S.length + PermOf3ListW.alloc S.length d := by
    rw [← hF₁]; exact hhi₁
  have k₁ : ∀ c (hc : C.r + c < C.r + 72), 58 ≤ c →
      y₁.regs ⟨C.r + c, hc⟩ = x₁.regs ⟨C.r + c, hc⟩ :=
    fun c hc hc' => hout₁ _ fun i => shiftBank_ne_of_le _ _ _ i hc (Or.inr (by omega))
  have y₁beta : y₁.regs beta = radix w :=
    (k₁ 59 _ (by norm_num)).trans ((g₁ 59 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans hbeta)
  have y₁half : y₁.regs half = w / 2 :=
    (k₁ 60 _ (by norm_num)).trans ((g₁ 60 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).trans hhalf)
  have m₁ : ∀ c < f + 1 + S.length, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  -- pruning
  wram_exec [hres₁', hF₁, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ c (hc : C.r + c < C.r + 72), 58 ≤ c → c ≠ 61 →
      x₂.regs ⟨C.r + c, hc⟩ = y₁.regs ⟨C.r + c, hc⟩ := by
    intro c hc hc' h₁
    subst hx₂
    have n₁ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ qPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ qBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ qHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ qFrontier := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : (⟨C.r + c, hc⟩ : Fin (C.r + 72)) ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  have hps : PermListAt w x₂.mem (x₂.regs qPl) (S.map fun h => permOf3 h) F₁ := by
    rw [em₂]; subst hx₂; wram_simp [hres₁']; exact hP₁'
  have hlenps : (S.map fun h => permOf3 h).length = S.length := List.length_map _
  obtain ⟨y₂, hy₂, hres₂, -, hcnt₂, hK₂, hfr₂, hmem₂, -, -, -, hout₂⟩ :=
    PruneW.exec_rename C (qbank C) (Fin.castLE_injective _) hw x₂ (ps := S.map fun h => permOf3 h)
      (f := F₁) (by show x₂.regs qFrontier = F₁; subst hx₂; wram_simp [hF₁])
      (by show x₂.regs qBeta = radix w; subst hx₂; wram_simp [y₁beta])
      (by show x₂.regs qHalf = w / 2; subst hx₂; wram_simp [y₁half]) hps
      (hfit.of_le (by rw [hlenps, hal]; omega))
  rw [hlenps] at hcnt₂ hK₂ hfr₂ hy₂
  have hres₂' : y₂.regs qRes = F₁ := hres₂
  have hfr₂' : y₂.regs qFrontier = F₁ + 2 + 2 * S.length := hfr₂
  refine WP.of_execWithin hy₂ ?_
  set K := pruneIdx O (S.map fun h => permOf3 h) with hKdef
  have hKlt : ∀ j ∈ K, j < S.length := fun j hj => by
    have := lt_of_mem_pruneIdx O hj
    rwa [hlenps] at this
  have hKlen : K.length ≤ S.length := by
    have := length_pruneIdx_le O (S.map fun h => permOf3 h)
    rwa [hlenps] at this
  have k₂ : ∀ c (hc : C.r + c < C.r + 72), 16 ≤ c →
      y₂.regs ⟨C.r + c, hc⟩ = x₂.regs ⟨C.r + c, hc⟩ :=
    fun c hc hc' => hout₂ _ fun j => castLE_ne_high C hc hc' j
  have y₂n : y₂.regs n = S.length := by
    rw [k₂ 63 _ (by norm_num), g₂ 63 _ (by norm_num) (by norm_num), k₁ 63 _ (by norm_num), x₁n]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ 69 _ (by norm_num), g₂ 69 _ (by norm_num) (by norm_num), k₁ 69 _ (by norm_num), x₁one]
  have y₂res : y₂.regs res = f := by
    rw [k₂ 62 _ (by norm_num), g₂ 62 _ (by norm_num) (by norm_num), k₁ 62 _ (by norm_num), x₁res]
  have y₂pl : y₂.regs pl = x.regs pl := by
    rw [k₂ 58 _ (by norm_num), g₂ 58 _ (by norm_num) (by norm_num), k₁ 58 _ (by norm_num),
      g₁ 58 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hcntK : y₂.mem (F₁ + 1 + S.length) = K.length := hcnt₂
  have hfK : Fits w (F₁ + 2 + S.length) := hfit.of_le (by rw [hal]; unfold PruneW.alloc; omega)
  wram_exec [hres₂', y₂one, y₂n, hcntK, y₂res, y₂pl, hfr₂']
  refine WP.name fun x₃ hx₃ => ?_
  have hkk₃ : x₃.regs kk = 0 := by subst hx₃; wram_simp
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hI₃ : Inv C w x K f (F₁ + 2 + S.length) (F₁ + 2 + 2 * S.length) (x₃.regs kk) x₃ := by
    rw [hkk₃]
    subst hx₃
    refine ⟨by wram_simp [y₂pl], ?_, ?_, by wram_simp [y₂res], ?_, by wram_simp; omega,
      by wram_simp, by wram_simp [y₂pl], by wram_simp [y₂one], by wram_simp, fun c hc => ?_,
      by wram_simp, fun i hi => ?_, fun i hi hi0 => absurd hi0 (by omega)⟩
    · wram_simp
      rw [k₂ 59 _ (by norm_num), g₂ 59 _ (by norm_num) (by norm_num), y₁beta]
    · wram_simp
      rw [k₂ 60 _ (by norm_num), g₂ 60 _ (by norm_num) (by norm_num), y₁half]
    · wram_simp
      rw [k₂ 64 _ (by norm_num), g₂ 64 _ (by norm_num) (by norm_num), k₁ 64 _ (by norm_num),
        x₁res1]
    · wram_simp
      rw [m₂ c (by omega), m₁ c (by omega)]
    · wram_simp
      exact hK₂.2 i hi
  have hfF : Fits w (F₁ + 2 + 2 * S.length) := hfit.of_le (by rw [hal]; unfold PruneW.alloc; omega)
  obtain ⟨y₄, hy₄, hI₄, -⟩ := ExecWithin.loop_count (index := kk) (limit := cnt) (body := body C)
    (Inv C w x K f (F₁ + 2 + S.length) (F₁ + 2 + 2 * S.length))
    (fun y hy => hy.2.2.2.2.2.2.1)
    (body_step C hS hKlt hKlen (by omega) (by omega) hfF) (by rw [hkk₃]; exact Nat.zero_le _) hI₃
  rw [hkk₃, Nat.sub_zero] at hy₄
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨g_pl, g_beta, g_half, g_res, -, -, -, -, -, g_fr, g_mem, g_len, -, g_cells⟩ := hI₄
  have hKm : K.length * (7 + 2) ≤ S.length * 9 := Nat.mul_le_mul_right _ hKlen
  have hTo : time C S.length d L = PermOf3ListW.time S.length d L +
      PruneW.time C (3 ^ d) S.length + 9 * S.length + 30 := rfl
  have hMP : matPrune O [] S = K.map (fun k => S.getD k 1) := matPrune_nil_eq_map_pruneIdx O S
  refine ⟨by omega, g_res, ⟨?_, ?_, fun j hj => ?_⟩, by omega, ?_, g_mem, g_pl, g_beta, g_half⟩
  · rw [hMP, List.length_map, g_fr]
    omega
  · rw [hMP, List.length_map]
    exact g_len
  · have hjK : j < K.length := by rw [hMP, List.length_map] at hj; exact hj
    have hKj : K[j] < S.length := hKlt _ (List.getElem_mem hjK)
    have e : (matPrune O [] S)[j] = S[K[j]] := by
      simp only [hMP, List.getElem_map, List.getD_eq_getElem _ _ hKj]
    rw [e, g_cells j hjK hjK, g_fr]
    exact ((hS.2.2 _ hKj).mono_mem g_mem).mono (by omega)
  · rw [g_fr, hal]
    unfold PruneW.alloc
    omega

/-- **Pruning a list of matrices on renamed registers.** `MatPruneW.exec` for the program run on
the registers chosen by an injective `gr`; the registers outside the image of `gr` keep their
contents. -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (C.r + 72) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {d : ℕ} {S : List (GL (Fin d) ℤ)} {f L : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hS : GLListAt w x.mem (x.regs (gr pl)) S f)
    (hL : ∀ h ∈ S, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc C S.length d)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C S.length d L) ∧ y.regs (gr res) = f ∧
      GLListAt w y.mem f (matPrune O [] S) (y.regs (gr frontier)) ∧
      f + 1 + S.length ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C S.length d ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pl) = x.regs (gr pl) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hbeta hhalf hf hS hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end MatPruneW

end SingleExponentialLIP.WordRAM
