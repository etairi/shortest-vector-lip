import SingleExponentialLIP.Algorithm.CitedOracles
import SingleExponentialLIP.WordRAM.Numbers
import SingleExponentialLIP.WordRAM.LinAlg.Bareiss
import SingleExponentialLIP.WordRAM.LinAlg.RatSolve
import SingleExponentialLIP.WordRAM.Groups.Perm

/-!
# Word-RAM contracts for the cited algorithms

The final theorem of the formalization takes, for each algorithm cited by the paper, the
hypothesis that some word-RAM program computes the function of the corresponding Level-F oracle
(`Algorithm/Oracles.lean`, `Algorithm/CitedOracles.lean`) within the cited time bound:
`∃ (O : …Oracle) (C : …Code O), True`. This module states these contracts, one structure
`…Code O` per cited algorithm. It proves no numbered lemma of the paper; it fixes the cost
hypotheses behind Lemma 1 ([KB79]), Lemma 2 and Theorem 2 ([MV13]), Lemma 7 ([FSG23]), Lemmas 9
and 10 ([KL90], [LST26]), Lemma 15 ([LLL82]), Corollary 1 ([SW19]) and Step 1 of `Shell_D`
([Bab16]).

## Conventions (those of `docs/BIGNUM_BRIEF.md`)

A structure `…Code O` holds a register count `r`, a program `code : Code .standard r`, its register
roles (input pointers, `beta` with `radix w`, `half` with `w / 2`, `frontier`, and the result
pointer or flag; `roles_nodup`: the roles are distinct registers), a constant `c`, a bound on the
size of the oracle's output (`run_size`; not for `GraphIsoCode`, whose output is a flag), and the
contract `exec`: for every width `w ≥ 2`, every
input represented below the initial frontier `f` and the single width hypothesis
`Fits w (f + T)`, the run satisfies `CitedRun`: it ends within `T` instructions with the output
`O.run input` represented below the final frontier, which lies in `[f, f + T]`, with memory below
`f` unchanged and the input pointers, `beta` and `half` preserved. Results may share data below `f`
(as in `LinAlg/Bareiss.lean`); data below `f` is never modified, so they stay valid.

The input is arbitrary: the contract covers invalid inputs too, where the oracle's specification
says nothing. This is no restriction, since `O` is existentially quantified with the code: a
program that first tests validity in polynomial time (or counts its steps) and returns a fixed
output otherwise defines `O.run` everywhere.

## Bounds and size measures

* `citedPolyBound c s = (c (s + 1))^c` for [KB79], [LLL82], [FSG23], [KL90] (each problem) and
  [LST26]; `citedExpPolyBound c k s = 2^{c k} (c (s + 1))^c` for [MV13] (`k` the number of rows of
  the basis, its rank) and [SW19] (`k` the size `N` of the ground set);
  `citedQuasiPolyBound c n = 2^{c (log₂ (n + 2))^c}` for [Bab16] (`n` the number of vertices).
* Sizes count bits (`intBitSize z = ⌊log₂ |z|⌋ + 1`, `ratBits`), not digits, plus dimensions:
  `intMatSize`, `intVecListSize`, `intMatFamilySize`, `intListSize`, `intListListSize`,
  `ratMatSize`; for permutation groups the degree plus the numbers of generators
  (`permListsSize`, `permListListSize`); for [SW19] the degree, the number of generators and the
  tree size `hfObjSize` of the object.

## Representations

Existing: `IntAt`, `MatAt` (`Numbers.lean`), `IntTableAt` (`LinAlg/Bareiss.lean`), `PermAt`,
`PermListAt` (`Groups/Perm.lean`). New, each with a frame lemma `mono_mem`:

* `IntMatTableAt`: an integer matrix as an `IntTableAt` table (the same predicate as
  `IntMatrixAt` of `WordRAM/IO.lean`, which this module may not import); `IntVecListAt`: a list
  of integer vectors as the table of its rows; `IntMatFamilyAt`: a header `p, m, n` and pointers
  to `p` tables;
* `IntListAt`, `IntListListAt`: integer lists (coefficients, lowest degree first) and lists of
  them; `PermListListAt`: lists of lists of permutations; `DegPermListAt`: a degree `d` and a list
  of permutations of `Fin d`;
* `ColoredGraphAt`: the number `n` of vertices, the `n²` adjacency bits and the `n` colors, one
  word each; `HFObjAt`: hereditarily finite objects as tagged trees.

## Contracts

`SquareHNFCode` ([KB79]), `VoronoiCode` ([MV13]), `FactorCode` ([LLL82]),
`ShrunkSubspaceCode` ([FSG23]), `QuotientCentralizerCode`, `QuotientChiefSeriesCode`,
`QuotientSocleCode`, `QuotientSolvableRadicalCode` ([KL90] P6(i), P11(iii), P15(i), P16(i)),
`SimpleQuotientRepCode` ([LST26]), `CanonLabelingCode` ([SW19]), `GraphIsoCode` ([Bab16]). Each
has `exec_rename`, the contract for the program run in an injectively renamed register bank
(`CitedRun.rename`, from cslib-frontier's `ExecWithin.rename_post`). Constructive membership is
stated elsewhere (`WordRAM/Groups/Orbit.lean`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Bounds -/

/-- The polynomial bound `(c (s + 1))^c` in a size `s`. -/
def citedPolyBound (c s : ℕ) : ℕ := (c * (s + 1)) ^ c

/-- The bound `2^{c k} (c (s + 1))^c`: single exponential in `k`, polynomial in a size `s`. -/
def citedExpPolyBound (c k s : ℕ) : ℕ := 2 ^ (c * k) * (c * (s + 1)) ^ c

/-- The quasipolynomial bound `2^{c (log₂ (n + 2))^c}` in `n`. -/
def citedQuasiPolyBound (c n : ℕ) : ℕ := 2 ^ (c * Nat.log 2 (n + 2) ^ c)

/-! ### Size measures -/

/-- The bit length `⌊log₂ |z|⌋ + 1` of an integer (`1` for `z = 0`), as in `ratBits`. -/
def intBitSize (z : ℤ) : ℕ := Nat.log 2 z.natAbs + 1

/-- The size of an integer matrix: its dimensions plus the bit lengths of its entries. -/
def intMatSize {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℤ) : ℕ :=
  k + l + ∑ i, ∑ j, intBitSize (A i j)

/-- The size of a list of integer vectors of length `k`: the number of vectors, `k`, and the bit
lengths of all entries. -/
def intVecListSize {k : ℕ} (V : List (Fin k → ℤ)) : ℕ :=
  V.length + k + (V.map fun v => ∑ j, intBitSize (v j)).sum

/-- The size of a family of `p` integer `m × n` matrices: `p + m + n` plus the bit lengths of all
entries. -/
def intMatFamilySize {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  p + m + n + ∑ g, ∑ i, ∑ j, intBitSize (A g i j)

/-- The size of a list of integers: its length plus the bit lengths of its entries. -/
def intListSize (l : List ℤ) : ℕ :=
  l.length + (l.map intBitSize).sum

/-- The size of a list of integer lists: its length plus the sizes of its entries. -/
def intListListSize (L : List (List ℤ)) : ℕ :=
  L.length + (L.map intListSize).sum

/-- The size of a rational matrix: its dimensions plus the bit lengths of the numerators and
denominators of its entries (`ratBits`). -/
def ratMatSize {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℚ) : ℕ :=
  k + l + ∑ i, ∑ j, ratBits (A i j)

/-- The size of an input made of lists of permutations of `Fin N`: the degree `N` plus the total
number of permutations. -/
def permListsSize {N : ℕ} (Ls : List (List (Equiv.Perm (Fin N)))) : ℕ :=
  N + (Ls.map List.length).sum

/-- The size of a list of lists of permutations: the number of lists plus the total number of
permutations. -/
def permListListSize {N : ℕ} (L : List (List (Equiv.Perm (Fin N)))) : ℕ :=
  L.length + (L.map List.length).sum

mutual

/-- The tree size of a hereditarily finite object: `1` for a vertex, the number of generators
plus `2` for a labeling coset, and `1` plus the sizes of the entries for a tuple or a set. Its
encoding by `HFObjAt` takes at most `(N + 3) hfObjSize X` words. -/
def hfObjSize {N : ℕ} : Algorithm.HFObj N → ℕ
  | .vertex _ => 1
  | .coset _ S => S.length + 2
  | .tuple l => hfObjListSize l + 1
  | .set l => hfObjListSize l + 1

/-- The total tree size of a list of hereditarily finite objects (`hfObjSize`). -/
def hfObjListSize {N : ℕ} : List (Algorithm.HFObj N) → ℕ
  | [] => 0
  | X :: l => hfObjSize X + hfObjListSize l

end

/-! ### Representations -/

/-- An integer matrix `M` at `p`: an integer table (`IntTableAt`) with the dimensions and the
entries of `M`, all cells below `f`. This is the predicate `IntMatrixAt` of `WordRAM/IO.lean`. -/
def IntMatTableAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ)
    (f : ℕ) : Prop :=
  ∃ T : Cslib.LinearAlgebra.IntTable, IntTableAt w m p T f ∧ T.numRows = k ∧ T.numCols = l ∧
    ∀ (i : Fin k) (j : Fin l), T.entry i j = M i j

/-- A list `V` of integer vectors of length `k` at `p`: the integer table (`IntMatTableAt`) whose
rows are the vectors of `V`, in order. The table records `k` even for the empty list. -/
def IntVecListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k : ℕ} (V : List (Fin k → ℤ)) (f : ℕ) : Prop :=
  IntMatTableAt w m p (Matrix.of fun i : Fin V.length => V[i]) f

/-- A family `A` of `p` integer `m × n` matrices at `q`: the cells `q, q + 1, q + 2` hold `p`, `m`
and `n`, and the cell `q + 3 + g` a pointer to the table of `A g` (`IntMatTableAt`), all below
`f`. The header records `m` and `n` even for `p = 0`. -/
def IntMatFamilyAt (w : ℕ) (mem : ℕ → ℕ) (q : ℕ) {p m n : ℕ}
    (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (f : ℕ) : Prop :=
  q + 2 + p < f ∧ mem q = p ∧ mem (q + 1) = m ∧ mem (q + 2) = n ∧
    ∀ g : Fin p, IntMatTableAt w mem (mem (q + 3 + g)) (A g) f

/-- A list `l` of integers at `p`: the cell `p` holds the length and the cell `p + 1 + i` a
pointer to the integer `l[i]` (`IntAt`), all below `f`. -/
def IntListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (l : List ℤ) (f : ℕ) : Prop :=
  p + l.length < f ∧ m p = l.length ∧
    ∀ (i : ℕ) (hi : i < l.length), IntAt w m (m (p + 1 + i)) l[i] f

/-- A list `L` of integer lists at `p`: the cell `p` holds the length and the cell `p + 1 + i` a
pointer to the list `L[i]` (`IntListAt`), all below `f`. -/
def IntListListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (L : List (List ℤ)) (f : ℕ) : Prop :=
  p + L.length < f ∧ m p = L.length ∧
    ∀ (i : ℕ) (hi : i < L.length), IntListAt w m (m (p + 1 + i)) L[i] f

/-- A list `L` of lists of permutations of `Fin N` at `q`: the cell `q` holds the length and the
cell `q + 1 + k` a pointer to the list `L[k]` (`PermListAt`), all below `f`. -/
def PermListListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ}
    (L : List (List (Equiv.Perm (Fin N)))) (f : ℕ) : Prop :=
  q + 1 + L.length ≤ f ∧ m q = L.length ∧
    ∀ (k : ℕ) (hk : k < L.length), PermListAt w m (m (q + 1 + k)) L[k] f

/-- A degree `d` with a list of permutations of `Fin d` at `p`: the cell `p` holds `d` and the cell
`p + 1` a pointer to the list (`PermListAt`), all below `f`. The degree is recorded even for the
empty list. -/
def DegPermListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (o : (d : ℕ) × List (Equiv.Perm (Fin d)))
    (f : ℕ) : Prop :=
  p + 1 < f ∧ m p = o.1 ∧ PermListAt w m (m (p + 1)) o.2 f

/-- A vertex-colored graph `Γ` at `p`: the cell `p` holds the number `n` of vertices, the cell
`p + 1 + (u n + v)` holds `1` if `u` and `v` are adjacent and `0` otherwise, and the cell
`p + 1 + n² + u` holds the color of `u`, one word each, all below `f`. -/
def ColoredGraphAt (m : ℕ → ℕ) (p : ℕ) (Γ : Algorithm.ColoredGraph) (f : ℕ) : Prop :=
  p + 1 + Γ.n * Γ.n + Γ.n ≤ f ∧ m p = Γ.n ∧
    (∀ u v : Fin Γ.n, m (p + 1 + ((u : ℕ) * Γ.n + v)) = (Γ.adj u v).toNat) ∧
    ∀ u : Fin Γ.n, m (p + 1 + Γ.n * Γ.n + u) = Γ.color u

/-- A hereditarily finite object over `Fin N` at `p` ([SW19]'s objects, encoded as trees by
`Algorithm.HFObj`): a tag word, then the data of the node, all below `f`. -/
inductive HFObjAt (w : ℕ) (m : ℕ → ℕ) {N : ℕ} : ℕ → Algorithm.HFObj N → ℕ → Prop
  /-- A vertex `v`: the tag `0`, then `v`. -/
  | vertex {p f : ℕ} (v : Fin N) : p + 1 < f → m p = 0 → m (p + 1) = (v : ℕ) →
      HFObjAt w m p (.vertex v) f
  /-- A labeling coset `ρ⟨S⟩`: the tag `1`, then pointers to `ρ` (`PermAt`) and to `S`
  (`PermListAt`). -/
  | coset {p f : ℕ} (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))) : p + 2 < f →
      m p = 1 → PermAt w m (m (p + 1)) ρ f → PermListAt w m (m (p + 2)) S f →
      HFObjAt w m p (.coset ρ S) f
  /-- An ordered tuple: the tag `2`, the length, then pointers to the entries. -/
  | tuple {p f : ℕ} (l : List (Algorithm.HFObj N)) : p + 1 + l.length < f → m p = 2 →
      m (p + 1) = l.length →
      (∀ (i : ℕ) (hi : i < l.length), HFObjAt w m (m (p + 2 + i)) l[i] f) →
      HFObjAt w m p (.tuple l) f
  /-- A finite set (given by a list): the tag `3`, the length, then pointers to the entries. -/
  | set {p f : ℕ} (l : List (Algorithm.HFObj N)) : p + 1 + l.length < f → m p = 3 →
      m (p + 1) = l.length →
      (∀ (i : ℕ) (hi : i < l.length), HFObjAt w m (m (p + 2 + i)) l[i] f) →
      HFObjAt w m p (.set l) f

/-! ### Frame lemmas for the new representations -/

section Frame

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** An integer matrix below `f` stays valid when memory below `f` is unchanged. -/
theorem IntMatTableAt.mono_mem {p k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ}
    (h : IntMatTableAt w m p M f) (hm : ∀ a < f, m' a = m a) : IntMatTableAt w m' p M f := by
  obtain ⟨T, hT, hk, hl, hM⟩ := h
  exact ⟨T, hT.mono_mem hm, hk, hl, hM⟩

/-- Raising the bound keeps an integer matrix valid. -/
theorem IntMatTableAt.mono {p k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ} {f' : ℕ}
    (h : IntMatTableAt w m p M f) (hf : f ≤ f') : IntMatTableAt w m p M f' := by
  obtain ⟨T, hT, hk, hl, hM⟩ := h
  exact ⟨T, hT.mono hf, hk, hl, hM⟩

/-- **Frame.** A list of integer vectors below `f` stays valid when memory below `f` is
unchanged. -/
theorem IntVecListAt.mono_mem {p k : ℕ} {V : List (Fin k → ℤ)} (h : IntVecListAt w m p V f)
    (hm : ∀ a < f, m' a = m a) : IntVecListAt w m' p V f :=
  IntMatTableAt.mono_mem h hm

/-- **Frame.** A family of integer matrices below `f` stays valid when memory below `f` is
unchanged. -/
theorem IntMatFamilyAt.mono_mem {q p k l : ℕ} {A : Fin p → Matrix (Fin k) (Fin l) ℤ}
    (h : IntMatFamilyAt w m q A f) (hm : ∀ a < f, m' a = m a) : IntMatFamilyAt w m' q A f := by
  obtain ⟨hq, hp, hk, hl, hA⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hp], by rw [hm (q + 1) (by omega), hk],
    by rw [hm (q + 2) (by omega), hl], fun g => ?_⟩
  rw [hm (q + 3 + g) (by have := g.2; omega)]
  exact (hA g).mono_mem hm

/-- **Frame.** A list of integers below `f` stays valid when memory below `f` is unchanged. -/
theorem IntListAt.mono_mem {p : ℕ} {l : List ℤ} (h : IntListAt w m p l f)
    (hm : ∀ a < f, m' a = m a) : IntListAt w m' p l f := by
  obtain ⟨hp, hlen, hl⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hlen], fun i hi => ?_⟩
  rw [hm (p + 1 + i) (by omega)]
  exact (hl i hi).mono_mem hm

/-- **Frame.** A list of integer lists below `f` stays valid when memory below `f` is
unchanged. -/
theorem IntListListAt.mono_mem {p : ℕ} {L : List (List ℤ)} (h : IntListListAt w m p L f)
    (hm : ∀ a < f, m' a = m a) : IntListListAt w m' p L f := by
  obtain ⟨hp, hlen, hL⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hlen], fun i hi => ?_⟩
  rw [hm (p + 1 + i) (by omega)]
  exact (hL i hi).mono_mem hm

/-- **Frame.** A list of lists of permutations below `f` stays valid when memory below `f` is
unchanged. -/
theorem PermListListAt.mono_mem {q N : ℕ} {L : List (List (Equiv.Perm (Fin N)))}
    (h : PermListListAt w m q L f) (hm : ∀ a < f, m' a = m a) : PermListListAt w m' q L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hL k hk).mono_mem hm

/-- **Frame.** A degree with a list of permutations below `f` stays valid when memory below `f` is
unchanged. -/
theorem DegPermListAt.mono_mem {p : ℕ} {o : (d : ℕ) × List (Equiv.Perm (Fin d))}
    (h : DegPermListAt w m p o f) (hm : ∀ a < f, m' a = m a) : DegPermListAt w m' p o f := by
  obtain ⟨hp, hd, hl⟩ := h
  exact ⟨hp, by rw [hm p (by omega), hd], by rw [hm (p + 1) hp]; exact hl.mono_mem hm⟩

/-- **Frame.** A colored graph below `f` stays valid when memory below `f` is unchanged. -/
theorem ColoredGraphAt.mono_mem {p : ℕ} {Γ : Algorithm.ColoredGraph} (h : ColoredGraphAt m p Γ f)
    (hm : ∀ a < f, m' a = m a) : ColoredGraphAt m' p Γ f := by
  obtain ⟨hp, hn, hadj, hcol⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hn], fun u v => ?_, fun u => ?_⟩
  · have hidx : (u : ℕ) * Γ.n + v < Γ.n * Γ.n := by
      have hu := u.2
      have hv := v.2
      have : (u : ℕ) * Γ.n + v < ((u : ℕ) + 1) * Γ.n := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hu)
    rw [hm _ (by omega)]
    exact hadj u v
  · rw [hm _ (by have := u.2; omega)]
    exact hcol u

/-- **Frame.** A hereditarily finite object below `f` stays valid when memory below `f` is
unchanged. -/
theorem HFObjAt.mono_mem {N p : ℕ} {X : Algorithm.HFObj N} (h : HFObjAt w m p X f)
    (hm : ∀ a < f, m' a = m a) : HFObjAt w m' p X f := by
  induction h with
  | vertex v hp htag hv =>
    exact .vertex v hp (by rw [hm _ (by omega), htag]) (by rw [hm _ hp, hv])
  | coset ρ S hp htag hρ hS =>
    refine .coset ρ S hp (by rw [hm _ (by omega), htag]) ?_ ?_
    · rw [hm _ (by omega)]
      exact hρ.mono_mem hm
    · rw [hm _ hp]
      exact hS.mono_mem hm
  | tuple l hp htag hlen _ ih =>
    refine .tuple l hp (by rw [hm _ (by omega), htag]) (by rw [hm _ (by omega), hlen])
      fun i hi => ?_
    rw [hm _ (by omega)]
    exact ih i hi hm
  | set l hp htag hlen _ ih =>
    refine .set l hp (by rw [hm _ (by omega), htag]) (by rw [hm _ (by omega), hlen])
      fun i hi => ?_
    rw [hm _ (by omega)]
    exact ih i hi hm

end Frame

/-! ### The shape of a contract -/

/-- The postcondition shared by the contracts: from `x`, the program `code` reaches a state `y`
within `T` instructions with `out y`; the frontier register goes from `f` to a value in
`[f, f + T]`; memory below `f` is unchanged; and the registers in `keep` keep their values. -/
def CitedRun {r : ℕ} (w : ℕ) (code : Code .standard r) (x : Data r) (frontier : Fin r)
    (keep : List (Fin r)) (f T : ℕ) (out : Data r → Prop) : Prop :=
  ∃ y, ExecWithin w code x y T ∧ out y ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + T ∧
    (∀ a < f, y.mem a = x.mem a) ∧ ∀ i ∈ keep, y.regs i = x.regs i

/-- `CitedRun` for the program run on the registers chosen by `g`: the postcondition `out` holds
of the bank view `y.comap g`, and the registers outside the image of `g` keep their values. -/
def CitedRunIn {r r' : ℕ} (g : Fin r → Fin r') (w : ℕ) (code : Code .standard r) (x : Data r')
    (frontier : Fin r) (keep : List (Fin r)) (f T : ℕ) (out : Data r → Prop) : Prop :=
  ∃ y, ExecWithin w (code.rename g) x y T ∧ out (y.comap g) ∧ f ≤ y.regs (g frontier) ∧
    y.regs (g frontier) ≤ f + T ∧ (∀ a < f, y.mem a = x.mem a) ∧
    (∀ i ∈ keep, y.regs (g i) = x.regs (g i)) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j

/-- **Renaming.** A contract run in the bank view `x.comap g` gives the contract for the renamed
program, by cslib-frontier's `ExecWithin.rename_post`. -/
theorem CitedRun.rename {r r' : ℕ} {g : Fin r → Fin r'} (hg : g.Injective) {w : ℕ}
    {code : Code .standard r} {x : Data r'} {frontier : Fin r} {keep : List (Fin r)} {f T : ℕ}
    {out : Data r → Prop} (h : CitedRun w code (x.comap g) frontier keep f T out) :
    CitedRunIn g w code x frontier keep f T out := by
  obtain ⟨z, hz, ⟨hout, hf₁, hf₂, hmem, hkeep⟩, hframe⟩ := ExecWithin.rename_post hg h
  exact ⟨z, hz, hout, hf₁, hf₂, hmem, hkeep, hframe⟩

/-! ### [KB79]: the Hermite normal form of a nonsingular square matrix -/

/-- **[KB79, Thms. 1–2]** on the word RAM: a program computing `SquareHNFOracle.run` on a square
integer matrix within `(c (s + 1))^c` instructions, `s = intMatSize A` ("Algorithm HNF is
polynomial", in the bit length of the input). -/
structure SquareHNFCode (O : Algorithm.SquareHNFOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the matrix `A` (`IntMatTableAt`). -/
  pa : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the normal form `O.run A` (`IntMatTableAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The size of the output is within the bound. -/
  run_size : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ),
    intMatSize (O.run A) ≤ citedPolyBound c (intMatSize A)
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {k f : ℕ} {A : Matrix (Fin k) (Fin k) ℤ},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    IntMatTableAt w x.mem (x.regs pa) A f → Fits w (f + citedPolyBound c (intMatSize A)) →
    CitedRun w code x frontier [pa, beta, half] f (citedPolyBound c (intMatSize A))
      fun y => IntMatTableAt w y.mem (y.regs res) (O.run A) (y.regs frontier)

/-- `SquareHNFCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem SquareHNFCode.exec_rename {O : Algorithm.SquareHNFOracle} (C : SquareHNFCode O)
    {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {k f : ℕ}
    {A : Matrix (Fin k) (Fin k) ℤ} (hw : 2 ≤ w) (hbeta : x.regs (g C.beta) = radix w)
    (hhalf : x.regs (g C.half) = w / 2) (hf : x.regs (g C.frontier) = f)
    (hA : IntMatTableAt w x.mem (x.regs (g C.pa)) A f)
    (hfit : Fits w (f + citedPolyBound C.c (intMatSize A))) :
    CitedRunIn g w C.code x C.frontier [C.pa, C.beta, C.half] f
      (citedPolyBound C.c (intMatSize A))
      fun y => IntMatTableAt w y.mem (y.regs C.res) (O.run A) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hA hfit).rename hg

/-! ### [MV13]: the Voronoi-relevant vectors -/

/-- **[MV13, Thm. 4.10 of the full version]** on the word RAM: a program computing
`VoronoiOracle.run` on an integer `k × m` matrix within `2^{c k} (c (s + 1))^c` instructions,
`s = intMatSize B` (time `Õ(2^{3.5 k})`, polynomial in the entry size and the ambient dimension by
the remark in Sec. 2 of the full version). -/
structure VoronoiCode (O : Algorithm.VoronoiOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the basis `B`, one basis vector per row (`IntMatTableAt`). -/
  pa : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the list `O.run B` of relevant vectors (`IntVecListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The size of the output is within the bound. -/
  run_size : ∀ {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℤ),
    intVecListSize (O.run B) ≤ citedExpPolyBound c k (intMatSize B)
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {k m f : ℕ} {B : Matrix (Fin k) (Fin m) ℤ},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    IntMatTableAt w x.mem (x.regs pa) B f → Fits w (f + citedExpPolyBound c k (intMatSize B)) →
    CitedRun w code x frontier [pa, beta, half] f (citedExpPolyBound c k (intMatSize B))
      fun y => IntVecListAt w y.mem (y.regs res) (O.run B) (y.regs frontier)

/-- `VoronoiCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem VoronoiCode.exec_rename {O : Algorithm.VoronoiOracle} (C : VoronoiCode O) {r' : ℕ}
    {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {k m f : ℕ}
    {B : Matrix (Fin k) (Fin m) ℤ} (hw : 2 ≤ w) (hbeta : x.regs (g C.beta) = radix w)
    (hhalf : x.regs (g C.half) = w / 2) (hf : x.regs (g C.frontier) = f)
    (hB : IntMatTableAt w x.mem (x.regs (g C.pa)) B f)
    (hfit : Fits w (f + citedExpPolyBound C.c k (intMatSize B))) :
    CitedRunIn g w C.code x C.frontier [C.pa, C.beta, C.half] f
      (citedExpPolyBound C.c k (intMatSize B))
      fun y => IntVecListAt w y.mem (y.regs C.res) (O.run B) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hB hfit).rename hg

/-! ### [LLL82]: factoring integer polynomials -/

/-- **[LLL82]** on the word RAM: a program computing `FactorOracle.run` on a coefficient list
(lowest degree first) within `(c (s + 1))^c` instructions, `s = intListSize l`. -/
structure FactorCode (O : Algorithm.FactorOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the coefficient list `l` (`IntListAt`). -/
  pa : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the list `O.run l` of factors (`IntListListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The size of the output is within the bound. -/
  run_size : ∀ l : List ℤ, intListListSize (O.run l) ≤ citedPolyBound c (intListSize l)
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {f : ℕ} {l : List ℤ},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    IntListAt w x.mem (x.regs pa) l f → Fits w (f + citedPolyBound c (intListSize l)) →
    CitedRun w code x frontier [pa, beta, half] f (citedPolyBound c (intListSize l))
      fun y => IntListListAt w y.mem (y.regs res) (O.run l) (y.regs frontier)

/-- `FactorCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem FactorCode.exec_rename {O : Algorithm.FactorOracle} (C : FactorCode O) {r' : ℕ}
    {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ} {l : List ℤ}
    (hw : 2 ≤ w) (hbeta : x.regs (g C.beta) = radix w) (hhalf : x.regs (g C.half) = w / 2)
    (hf : x.regs (g C.frontier) = f) (hl : IntListAt w x.mem (x.regs (g C.pa)) l f)
    (hfit : Fits w (f + citedPolyBound C.c (intListSize l))) :
    CitedRunIn g w C.code x C.frontier [C.pa, C.beta, C.half] f
      (citedPolyBound C.c (intListSize l))
      fun y => IntListListAt w y.mem (y.regs C.res) (O.run l) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hl hfit).rename hg

/-! ### [FSG23]: the smallest shrunk subspace -/

/-- **[FSG23, Thms. 3.14–3.15]** on the word RAM: a program computing `ShrunkSubspaceOracle.run`
on a family of integer matrices within `(c (s + 1))^c` instructions, `s = intMatFamilySize A`
(polynomially many arithmetic operations on numbers of polynomial bit size, Thm. 3.15, in finite
arithmetic by Remark 3.16 and Appendix B). -/
structure ShrunkSubspaceCode (O : Algorithm.ShrunkSubspaceOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the family `A` (`IntMatFamilyAt`). -/
  pa : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the projector `O.run A` (`MatAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The size of the output is within the bound. -/
  run_size : ∀ {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ),
    ratMatSize (O.run A) ≤ citedPolyBound c (intMatFamilySize A)
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {p m n f : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    IntMatFamilyAt w x.mem (x.regs pa) A f →
    Fits w (f + citedPolyBound c (intMatFamilySize A)) →
    CitedRun w code x frontier [pa, beta, half] f (citedPolyBound c (intMatFamilySize A))
      fun y => MatAt w y.mem (y.regs res) (O.run A) (y.regs frontier)

/-- `ShrunkSubspaceCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem ShrunkSubspaceCode.exec_rename {O : Algorithm.ShrunkSubspaceOracle}
    (C : ShrunkSubspaceCode O) {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ}
    (x : Data r') {p m n f : ℕ} {A : Fin p → Matrix (Fin m) (Fin n) ℤ} (hw : 2 ≤ w)
    (hbeta : x.regs (g C.beta) = radix w) (hhalf : x.regs (g C.half) = w / 2)
    (hf : x.regs (g C.frontier) = f) (hA : IntMatFamilyAt w x.mem (x.regs (g C.pa)) A f)
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize A))) :
    CitedRunIn g w C.code x C.frontier [C.pa, C.beta, C.half] f
      (citedPolyBound C.c (intMatFamilySize A))
      fun y => MatAt w y.mem (y.regs C.res) (O.run A) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hA hfit).rename hg

/-! ### [KL90]: computing in quotients of permutation groups

Inputs are generators of `G`, `K` (and, for P6(i), of `A` and `B`) as lists of permutations of
`Fin N` (`PermListAt`); the size is `N` plus the numbers of generators (`permListsSize`); the
bound is polynomial ([KL90, Sec. 4]: "each of the following problems is solvable in
polynomial-time"). -/

/-- **[KL90, P6(i)]** on the word RAM: a program computing `QuotientCentralizerOracle.run`
within `(c (s + 1))^c` instructions, `s = N + |gG| + |gK| + |gA| + |gB|`. -/
structure QuotientCentralizerCode (O : Algorithm.QuotientCentralizerOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators of `G` (`PermListAt`). -/
  pG : Fin r
  /-- Input: a pointer to the generators of `K`. -/
  pK : Fin r
  /-- Input: a pointer to the generators of `A` (modulo `K`). -/
  pA : Fin r
  /-- Input: a pointer to the generators of `B` (modulo `K`). -/
  pB : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the generators `O.run gG gK gA gB` (`PermListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pG, pK, pA, pB, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The number of output generators is bounded in terms of `G` and `K` only (not of the
  current arguments `A`, `B`): an implementation can prune its output modulo `K` to at most
  `log₂ |G/K| ≤ log₂ N!` generators in polynomial time. A bound depending on `|A|` would compound
  when the outputs are fed back as arguments (as in the socle factorization, `N²` rounds). -/
  run_size : ∀ {N : ℕ} (gG gK gA gB : List (Equiv.Perm (Fin N))),
    (O.run gG gK gA gB).length ≤ citedPolyBound c (permListsSize [gG, gK])
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {gG gK gA gB : List (Equiv.Perm (Fin N))},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    PermListAt w x.mem (x.regs pG) gG f → PermListAt w x.mem (x.regs pK) gK f →
    PermListAt w x.mem (x.regs pA) gA f → PermListAt w x.mem (x.regs pB) gB f →
    Fits w (f + citedPolyBound c (permListsSize [gG, gK, gA, gB])) →
    CitedRun w code x frontier [pG, pK, pA, pB, beta, half] f
      (citedPolyBound c (permListsSize [gG, gK, gA, gB]))
      fun y => PermListAt w y.mem (y.regs res) (O.run gG gK gA gB) (y.regs frontier)

/-- `citedPolyBound` is monotone in the size. -/
theorem citedPolyBound_le_of_le (c : ℕ) {s s' : ℕ} (h : s ≤ s') :
    citedPolyBound c s ≤ citedPolyBound c s' := by
  unfold citedPolyBound
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left c (Nat.succ_le_succ h)) c

/-- The size of a list of generator lists only grows when lists are appended. -/
theorem permListsSize_le_append {N : ℕ} (L L' : List (List (Equiv.Perm (Fin N)))) :
    permListsSize L ≤ permListsSize (L ++ L') := by
  unfold permListsSize
  simp only [List.map_append, List.sum_append]
  omega

/-- The output-size bound of [KL90, P6(i)] in terms of all four arguments (a consequence of
`run_size`). -/
theorem QuotientCentralizerCode.run_size_four {O : Algorithm.QuotientCentralizerOracle}
    (C : QuotientCentralizerCode O) {N : ℕ} (gG gK gA gB : List (Equiv.Perm (Fin N))) :
    (O.run gG gK gA gB).length ≤ citedPolyBound C.c (permListsSize [gG, gK, gA, gB]) :=
  (C.run_size gG gK gA gB).trans
    (citedPolyBound_le_of_le C.c (permListsSize_le_append [gG, gK] [gA, gB]))

/-- `QuotientCentralizerCode.exec` for the program run on the registers chosen by an injective
`g`. -/
theorem QuotientCentralizerCode.exec_rename {O : Algorithm.QuotientCentralizerOracle}
    (C : QuotientCentralizerCode O) {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ}
    (x : Data r') {N f : ℕ} {gG gK gA gB : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w)
    (hbeta : x.regs (g C.beta) = radix w) (hhalf : x.regs (g C.half) = w / 2)
    (hf : x.regs (g C.frontier) = f) (hG : PermListAt w x.mem (x.regs (g C.pG)) gG f)
    (hK : PermListAt w x.mem (x.regs (g C.pK)) gK f)
    (hA : PermListAt w x.mem (x.regs (g C.pA)) gA f)
    (hB : PermListAt w x.mem (x.regs (g C.pB)) gB f)
    (hfit : Fits w (f + citedPolyBound C.c (permListsSize [gG, gK, gA, gB]))) :
    CitedRunIn g w C.code x C.frontier [C.pG, C.pK, C.pA, C.pB, C.beta, C.half] f
      (citedPolyBound C.c (permListsSize [gG, gK, gA, gB]))
      fun y => PermListAt w y.mem (y.regs C.res) (O.run gG gK gA gB) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hG hK hA hB hfit).rename hg

/-- **[KL90, P11(iii)]** on the word RAM: a program computing `QuotientChiefSeriesOracle.run`
within `(c (s + 1))^c` instructions, `s = N + |gG| + |gK|`. -/
structure QuotientChiefSeriesCode (O : Algorithm.QuotientChiefSeriesOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators of `G` (`PermListAt`). -/
  pG : Fin r
  /-- Input: a pointer to the generators of `K`. -/
  pK : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the generator lists `O.run gG gK` of the terms of the chief series
  (`PermListListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pG, pK, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The size of the output is within the bound. -/
  run_size : ∀ {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))),
    permListListSize (O.run gG gK) ≤ citedPolyBound c (permListsSize [gG, gK])
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {gG gK : List (Equiv.Perm (Fin N))},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    PermListAt w x.mem (x.regs pG) gG f → PermListAt w x.mem (x.regs pK) gK f →
    Fits w (f + citedPolyBound c (permListsSize [gG, gK])) →
    CitedRun w code x frontier [pG, pK, beta, half] f (citedPolyBound c (permListsSize [gG, gK]))
      fun y => PermListListAt w y.mem (y.regs res) (O.run gG gK) (y.regs frontier)

/-- `QuotientChiefSeriesCode.exec` for the program run on the registers chosen by an injective
`g`. -/
theorem QuotientChiefSeriesCode.exec_rename {O : Algorithm.QuotientChiefSeriesOracle}
    (C : QuotientChiefSeriesCode O) {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ}
    (x : Data r') {N f : ℕ} {gG gK : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w)
    (hbeta : x.regs (g C.beta) = radix w) (hhalf : x.regs (g C.half) = w / 2)
    (hf : x.regs (g C.frontier) = f) (hG : PermListAt w x.mem (x.regs (g C.pG)) gG f)
    (hK : PermListAt w x.mem (x.regs (g C.pK)) gK f)
    (hfit : Fits w (f + citedPolyBound C.c (permListsSize [gG, gK]))) :
    CitedRunIn g w C.code x C.frontier [C.pG, C.pK, C.beta, C.half] f
      (citedPolyBound C.c (permListsSize [gG, gK]))
      fun y => PermListListAt w y.mem (y.regs C.res) (O.run gG gK) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hG hK hfit).rename hg

/-- **[KL90, P15(i)]** on the word RAM: a program computing `QuotientSocleOracle.run` within
`(c (s + 1))^c` instructions, `s = N + |gG| + |gK|`. -/
structure QuotientSocleCode (O : Algorithm.QuotientSocleOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators of `G` (`PermListAt`). -/
  pG : Fin r
  /-- Input: a pointer to the generators of `K`. -/
  pK : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the generators `O.run gG gK` of the socle (`PermListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pG, pK, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The number of output generators is within the bound. -/
  run_size : ∀ {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))),
    (O.run gG gK).length ≤ citedPolyBound c (permListsSize [gG, gK])
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {gG gK : List (Equiv.Perm (Fin N))},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    PermListAt w x.mem (x.regs pG) gG f → PermListAt w x.mem (x.regs pK) gK f →
    Fits w (f + citedPolyBound c (permListsSize [gG, gK])) →
    CitedRun w code x frontier [pG, pK, beta, half] f (citedPolyBound c (permListsSize [gG, gK]))
      fun y => PermListAt w y.mem (y.regs res) (O.run gG gK) (y.regs frontier)

/-- `QuotientSocleCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem QuotientSocleCode.exec_rename {O : Algorithm.QuotientSocleOracle}
    (C : QuotientSocleCode O) {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ}
    (x : Data r') {N f : ℕ} {gG gK : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w)
    (hbeta : x.regs (g C.beta) = radix w) (hhalf : x.regs (g C.half) = w / 2)
    (hf : x.regs (g C.frontier) = f) (hG : PermListAt w x.mem (x.regs (g C.pG)) gG f)
    (hK : PermListAt w x.mem (x.regs (g C.pK)) gK f)
    (hfit : Fits w (f + citedPolyBound C.c (permListsSize [gG, gK]))) :
    CitedRunIn g w C.code x C.frontier [C.pG, C.pK, C.beta, C.half] f
      (citedPolyBound C.c (permListsSize [gG, gK]))
      fun y => PermListAt w y.mem (y.regs C.res) (O.run gG gK) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hG hK hfit).rename hg

/-- **[KL90, P16(i)]** (for `Σ` the groups of prime order) on the word RAM: a program computing
`QuotientSolvableRadicalOracle.run` within `(c (s + 1))^c` instructions,
`s = N + |gG| + |gK|`. -/
structure QuotientSolvableRadicalCode (O : Algorithm.QuotientSolvableRadicalOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators of `G` (`PermListAt`). -/
  pG : Fin r
  /-- Input: a pointer to the generators of `K`. -/
  pK : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the generators `O.run gG gK` of the solvable radical
  (`PermListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pG, pK, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The number of output generators is within the bound. -/
  run_size : ∀ {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))),
    (O.run gG gK).length ≤ citedPolyBound c (permListsSize [gG, gK])
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {gG gK : List (Equiv.Perm (Fin N))},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    PermListAt w x.mem (x.regs pG) gG f → PermListAt w x.mem (x.regs pK) gK f →
    Fits w (f + citedPolyBound c (permListsSize [gG, gK])) →
    CitedRun w code x frontier [pG, pK, beta, half] f (citedPolyBound c (permListsSize [gG, gK]))
      fun y => PermListAt w y.mem (y.regs res) (O.run gG gK) (y.regs frontier)

/-- `QuotientSolvableRadicalCode.exec` for the program run on the registers chosen by an
injective `g`. -/
theorem QuotientSolvableRadicalCode.exec_rename {O : Algorithm.QuotientSolvableRadicalOracle}
    (C : QuotientSolvableRadicalCode O) {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective)
    {w : ℕ} (x : Data r') {N f : ℕ} {gG gK : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w)
    (hbeta : x.regs (g C.beta) = radix w) (hhalf : x.regs (g C.half) = w / 2)
    (hf : x.regs (g C.frontier) = f) (hG : PermListAt w x.mem (x.regs (g C.pG)) gG f)
    (hK : PermListAt w x.mem (x.regs (g C.pK)) gK f)
    (hfit : Fits w (f + citedPolyBound C.c (permListsSize [gG, gK]))) :
    CitedRunIn g w C.code x C.frontier [C.pG, C.pK, C.beta, C.half] f
      (citedPolyBound C.c (permListsSize [gG, gK]))
      fun y => PermListAt w y.mem (y.regs C.res) (O.run gG gK) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hG hK hfit).rename hg

/-! ### [LST26]: minimal permutation representations of simple quotients -/

/-- **[LST26, Thm. 2.11]** on the word RAM: a program computing `SimpleQuotientRepOracle.run`
(the degree and the images of the generators of `G`) within `(c (s + 1))^c` instructions,
`s = N + |gG| + |gK|` (the theorem gives an NC algorithm, hence a polynomial-time one). -/
structure SimpleQuotientRepCode (O : Algorithm.SimpleQuotientRepOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators of `G` (`PermListAt`). -/
  pG : Fin r
  /-- Input: a pointer to the generators of `K`. -/
  pK : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the degree and the images `O.run gG gK` (`DegPermListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pG, pK, beta, half, frontier, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The degree and the number of images are within the bound. -/
  run_size : ∀ {N : ℕ} (gG gK : List (Equiv.Perm (Fin N))),
    (O.run gG gK).1 + (O.run gG gK).2.length ≤ citedPolyBound c (permListsSize [gG, gK])
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {gG gK : List (Equiv.Perm (Fin N))},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    PermListAt w x.mem (x.regs pG) gG f → PermListAt w x.mem (x.regs pK) gK f →
    Fits w (f + citedPolyBound c (permListsSize [gG, gK])) →
    CitedRun w code x frontier [pG, pK, beta, half] f (citedPolyBound c (permListsSize [gG, gK]))
      fun y => DegPermListAt w y.mem (y.regs res) (O.run gG gK) (y.regs frontier)

/-- `SimpleQuotientRepCode.exec` for the program run on the registers chosen by an injective
`g`. -/
theorem SimpleQuotientRepCode.exec_rename {O : Algorithm.SimpleQuotientRepOracle}
    (C : SimpleQuotientRepCode O) {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ}
    (x : Data r') {N f : ℕ} {gG gK : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w)
    (hbeta : x.regs (g C.beta) = radix w) (hhalf : x.regs (g C.half) = w / 2)
    (hf : x.regs (g C.frontier) = f) (hG : PermListAt w x.mem (x.regs (g C.pG)) gG f)
    (hK : PermListAt w x.mem (x.regs (g C.pK)) gK f)
    (hfit : Fits w (f + citedPolyBound C.c (permListsSize [gG, gK]))) :
    CitedRunIn g w C.code x C.frontier [C.pG, C.pK, C.beta, C.half] f
      (citedPolyBound C.c (permListsSize [gG, gK]))
      fun y => DegPermListAt w y.mem (y.regs C.res) (O.run gG gK) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hG hK hfit).rename hg

/-! ### [SW19]: canonical labelings -/

/-- **[SW19, Thm. 17 of the full version]** on the word RAM: a program computing
`CanonLabelingOracle.run` (a representative and generators of the canonical labeling coset of
`(X, ρ⟨S⟩)`) within `2^{c N} (c (s + 1))^c` instructions, `s = N + hfObjSize X + |S|` (time
`2^{O(k)} n^{O(1)}` with `k ≤ N` the size of the largest orbit of `⟨S⟩`). -/
structure CanonLabelingCode (O : Algorithm.CanonLabelingOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the object `X` (`HFObjAt`). -/
  pX : Fin r
  /-- Input: a pointer to the representative `ρ` of the initial labeling coset (`PermAt`). -/
  pRho : Fin r
  /-- Input: a pointer to the generators `S` of the initial labeling coset (`PermListAt`). -/
  pS : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the representative `(O.run X ρ S).1` (`PermAt`). -/
  resRep : Fin r
  /-- Output: a pointer to the generators `(O.run X ρ S).2` (`PermListAt`). -/
  resGens : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pX, pRho, pS, beta, half, frontier, resRep, resGens].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The number of output generators is within the bound. -/
  run_size : ∀ {N : ℕ} (X : Algorithm.HFObj N) (ρ : Equiv.Perm (Fin N))
    (S : List (Equiv.Perm (Fin N))),
    (O.run X ρ S).2.length ≤ citedExpPolyBound c N (N + hfObjSize X + S.length)
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {X : Algorithm.HFObj N} {ρ : Equiv.Perm (Fin N)}
    {S : List (Equiv.Perm (Fin N))},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    HFObjAt w x.mem (x.regs pX) X f → PermAt w x.mem (x.regs pRho) ρ f →
    PermListAt w x.mem (x.regs pS) S f →
    Fits w (f + citedExpPolyBound c N (N + hfObjSize X + S.length)) →
    CitedRun w code x frontier [pX, pRho, pS, beta, half] f
      (citedExpPolyBound c N (N + hfObjSize X + S.length))
      fun y => PermAt w y.mem (y.regs resRep) (O.run X ρ S).1 (y.regs frontier) ∧
        PermListAt w y.mem (y.regs resGens) (O.run X ρ S).2 (y.regs frontier)

/-- `CanonLabelingCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem CanonLabelingCode.exec_rename {O : Algorithm.CanonLabelingOracle}
    (C : CanonLabelingCode O) {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ}
    (x : Data r') {N f : ℕ} {X : Algorithm.HFObj N} {ρ : Equiv.Perm (Fin N)}
    {S : List (Equiv.Perm (Fin N))} (hw : 2 ≤ w) (hbeta : x.regs (g C.beta) = radix w)
    (hhalf : x.regs (g C.half) = w / 2) (hf : x.regs (g C.frontier) = f)
    (hX : HFObjAt w x.mem (x.regs (g C.pX)) X f) (hρ : PermAt w x.mem (x.regs (g C.pRho)) ρ f)
    (hS : PermListAt w x.mem (x.regs (g C.pS)) S f)
    (hfit : Fits w (f + citedExpPolyBound C.c N (N + hfObjSize X + S.length))) :
    CitedRunIn g w C.code x C.frontier [C.pX, C.pRho, C.pS, C.beta, C.half] f
      (citedExpPolyBound C.c N (N + hfObjSize X + S.length))
      fun y => PermAt w y.mem (y.regs C.resRep) (O.run X ρ S).1 (y.regs C.frontier) ∧
        PermListAt w y.mem (y.regs C.resGens) (O.run X ρ S).2 (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hX hρ hS hfit).rename hg

/-! ### [Bab16]: isomorphism of vertex-colored graphs -/

/-- **[Bab16, Cor. 1.1.4]** on the word RAM: a program computing `GraphIsoOracle.run` on two
vertex-colored graphs within `2^{c (log₂ (n + 2))^c}` instructions, `n = Γ.n + Δ.n` ("The GI
problem for vertex-colored graphs can be solved in time, polynomial in `n` (the number of
vertices) and quasipolynomial in the largest color multiplicity"). Colors are natural numbers,
one per cell; they need not fit a word, since the program only compares them (cslib-frontier's
loads, stores and comparisons do not check word fit). The answer is a flag. The timing analysis
of the 2016 version contained an error (found by H. Helfgott in January 2017) that Babai repaired
in his January 2017 revision; the contract relies on the revised version. -/
structure GraphIsoCode (O : Algorithm.GraphIsoOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the first graph `Γ` (`ColoredGraphAt`). -/
  pa : Fin r
  /-- Input: a pointer to the second graph `Δ`. -/
  pb : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: `1` if `O.run Γ Δ` and `0` otherwise. -/
  flag : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, pb, beta, half, frontier, flag].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {f : ℕ} {Γ Δ : Algorithm.ColoredGraph},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    ColoredGraphAt x.mem (x.regs pa) Γ f → ColoredGraphAt x.mem (x.regs pb) Δ f →
    Fits w (f + citedQuasiPolyBound c (Γ.n + Δ.n)) →
    CitedRun w code x frontier [pa, pb, beta, half] f (citedQuasiPolyBound c (Γ.n + Δ.n))
      fun y => y.regs flag = (O.run Γ Δ).toNat

/-- `GraphIsoCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem GraphIsoCode.exec_rename {O : Algorithm.GraphIsoOracle} (C : GraphIsoCode O) {r' : ℕ}
    {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ}
    {Γ Δ : Algorithm.ColoredGraph} (hw : 2 ≤ w) (hbeta : x.regs (g C.beta) = radix w)
    (hhalf : x.regs (g C.half) = w / 2) (hf : x.regs (g C.frontier) = f)
    (hΓ : ColoredGraphAt x.mem (x.regs (g C.pa)) Γ f)
    (hΔ : ColoredGraphAt x.mem (x.regs (g C.pb)) Δ f)
    (hfit : Fits w (f + citedQuasiPolyBound C.c (Γ.n + Δ.n))) :
    CitedRunIn g w C.code x C.frontier [C.pa, C.pb, C.beta, C.half] f
      (citedQuasiPolyBound C.c (Γ.n + Δ.n))
      fun y => y.regs C.flag = (O.run Γ Δ).toNat :=
  (C.exec (x.comap g) hw hbeta hhalf hf hΓ hΔ hfit).rename hg

end SingleExponentialLIP.WordRAM
