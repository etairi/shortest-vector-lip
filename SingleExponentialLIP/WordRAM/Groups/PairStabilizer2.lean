import SingleExponentialLIP.WordRAM.Groups.PairStabilizer
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval5

/-!
# The pair stabilizer `J` of Lemma 10 on the word RAM, part 2: the generators of `J`, and the elements of a permutation group as values

Continuation of `WordRAM/Groups/PairStabilizer.lean` (Lemma 10 of the paper, last paragraph: "The
orbit has size at most `∏_{i∈I_B} |Sᵢ|² = |S_B|²`, so its traversal gives `J` and a transversal of
`H/J`"; "For each `i ∈ I_B`, enumerate an ordered generating pair `pᵢ` of `Sᵢ`"). This part gives
the word-RAM (Level W) refinement of the last step of `pairStabGens` (the pruning of the Schreier
generators) and the value route for `eltProgs` (the elements of a permutation group along its
stabilizer chain), used by `genPair` in `WordRAM/Groups/PairStabilizer3.lean`. Every routine computes
its Level-F value exactly (`Algorithm/PairStabilizer.lean`, `Algorithm/RadicalRemoval.lean`); no
Level-F definition was changed. It proves no numbered lemma of the paper.

## Level F

* `pairStabGens_eq`: `pairStabGens O OL gR gH IB` keeps the Schreier generators at the indices
  `pruneIdx` of their permutations (`pruneBy_eq_map_pruneIdx`); `length_actSchreier`,
  `length_actSchreier_assignment` (`ℓ |gH|` Schreier generators for a transversal of `ℓ` elements),
  `lt_of_mem_pruneIdx`, `length_pruneIdx_le`.
* `EltF.valsFrom O Sc T done rest`: the values on any list `T` of the programs
  `cosetProgs O Sc done rest` (`map_eval_cosetProgs`, `map_eval_eltProgs`; no program
  `SLP.mul (SLP.subst …) q` is built); `genVals_eq` (the values on `T` of the generators of an earlier
  level are read off the values of the shared program of the whole chain), `valsFrom_take` (one
  level), `valsFrom_end`, `valsFrom_zero`, `length_valsFrom`, `length_valsFrom_le` (no level has more
  values than the whole chain); `permLevel`, `length_permLevel`, `getElem_permLevel`.

## Programs

* `PairStabGensW` (the register file `52 + bk C` of `PairTransversalW`): the Schreier generators
  (`ActOrbitW.stabProgram`), their permutations (`PermProgToListW`, low bank), the kept indices
  (`PruneW` with the membership code `C`, high bank) and the copy of the kept entries;
  **`exec`** refines `pairStabGens O OL gR gH IB` (`PermProgListAt` at `res`);
  `time C N nh nr s ℓ = stabTime … ℓ + PermProgToListW.time (ℓ nh) + PruneW.time C N (ℓ nh) +
  16 ℓ nh + 40`, `alloc C N nh nr s ℓ = stabAlloc … ℓ + (1 + ℓ nh) + PruneW.alloc C N (ℓ nh) +
  (1 + 2 ℓ nh)` for a transversal of `ℓ` elements; `time_le_orbitBound` (the bounds at the orbit bound
  `∏_{i∈I_B} [S̃ᵢ : R]²`, never `N!`; `time_mono`, `alloc_mono`, `stabTime_mono`, `stabAlloc_mono`, …).
* `PermRowW` (21 registers; `PermMul` in the bank `0–11`): a row of products `v · L'[j]` stored into
  cells holding the sentinel `2^w - 1`; `time k n = k (9n + 23) + 6`, `alloc k n = k (n + 1)`.
* `PermLevelW` (69 registers; `OrbitTransversalW`, `SLPEvalPerm`, `PermRowW` in the bank `0–46`):
  one level `permLevel K (orbitTransversal ps β) L'` (orbit of degree `m`, each orbit program
  evaluated on the values `K` of degree `n`, then a row of products);
  `time m s n k = OrbitTransversalW.time m s + 4 m k + m (entryTime m n k + 2) + 50`.
* `PermGatherW.exec`: `RadicalRemovalW.GatherW.program` on lists of permutations.
* `ValsW` (`24 + (16 + (110 + (C.r + 16)))` registers; `PStabW`, `SLPEvalPerm`, `GatherW`, `PermOne`,
  `PermLevelW` in the bank from `24`): **`exec`** refines `valsFrom O Sc T [] pts`: the chain through
  all points, the values on `T` of its shared program, and per level, from the last, the chain
  through the prefix, the values of its generators and the level;
  `time C m s n M np = frontTime C m s n np + np (levelTime C m s n M np + 2) + 10` for at most `M`
  values (`M = |eltProgs O Sc|` for `pts = finRange m`; no factor `(m + 1)^np`).

## Hazard

Cited codes are called only inside `PruneW`, which uses only the flag. `PairStabGensW` allocates its
output after the last call; `PermLevelW` reserves its output after `OrbitTransversalW` (no cited
call) and fills it with the sentinel; `ValsW` allocates every array after the calls preceding it.
-/

namespace SingleExponentialLIP.WordRAM.PairStabW

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.PairStabilizer

/-! ### Level F: the pruning step of `pairStabGens` -/

section PruneStepF

variable {N : ℕ}

/-- The Schreier list of an orbit has one generator per listed point and generator. -/
theorem length_actSchreier {Γ X : Type*} [Group Γ] (act : Γ → X → X) (r : X → X → Bool)
    (S : List Γ) (x₀ : X) (fuel : ℕ) :
    (actSchreier act r S x₀ fuel).length = (actOrbit act r S x₀ fuel).length * S.length := by
  unfold actSchreier actSchreierOf
  exact RadicalRemoval.length_flatMap_const fun _ _ => by simp

/-- **The pruning step of `pairStabGens` by indices**: the generators of `J` are the Schreier
generators at the indices kept by pruning their permutations (`pruneBy_eq_map_pruneIdx`). -/
theorem pairStabGens_eq (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) :
    pairStabGens O OL gR gH IB =
      (pruneIdx O ((actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB)
        N.factorial).map Prod.fst)).map fun k =>
          (actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB)
            N.factorial).getD k (1, []) :=
  pruneBy_eq_map_pruneIdx O Prod.fst _ (1, [])

/-- The Schreier list of the orbit of the assignment has `ℓ |gH|` entries, for `ℓ` the length of
the transversal of `H/J`. -/
theorem length_actSchreier_assignment (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) :
    (actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N.factorial).length =
      (pairTransversal O OL gR gH IB).length * gH.length := by
  rw [length_actSchreier]
  simp only [pairTransversal, assignOrbit, List.length_map]

/-- The indices kept by pruning are below the length of the list. -/
theorem lt_of_mem_pruneIdx (O : MembershipOracle) (ps : List (Equiv.Perm (Fin N))) {k : ℕ}
    (hk : k ∈ pruneIdx O ps) : k < ps.length :=
  lt_of_mem_pruneBy_range O _ hk

/-- At most `|ps|` indices are kept. -/
theorem length_pruneIdx_le (O : MembershipOracle) (ps : List (Equiv.Perm (Fin N))) :
    (pruneIdx O ps).length ≤ ps.length := by
  have := (PermGroup.sublist_pruneBy O (fun j => ps.getD j 1) (List.range ps.length)).length_le
  rwa [List.length_range] at this

end PruneStepF

/-! ### `PairStabGensW`: the generators of `J` -/

namespace PairStabGensW

open ActOrbitW

variable {O : MembershipOracle}

/-- The size of the bank of the two codes of the instance (that of `PairTransversalW`). -/
abbrev bk (C : MembershipCode O) : ℕ := PairTransversalW.bk C

/-- The registers of `PruneW` fit in the high bank. -/
theorem hle (C : MembershipCode O) : C.r + 16 ≤ bk C := by
  show C.r + 16 ≤ max 28 (44 + C.r)
  omega

/-- Bank register `PermProgToListW.pa`. -/
abbrev cPa {M : ℕ} : Fin (52 + M) := ⟨0, by omega⟩
/-- Bank register `PermProgToListW.frontier`. -/
abbrev cFr {M : ℕ} : Fin (52 + M) := ⟨1, by omega⟩
/-- Bank register `PermProgToListW.res`. -/
abbrev cRes {M : ℕ} : Fin (52 + M) := ⟨2, by omega⟩

section Roles

variable {C : MembershipCode O}

/-- Bank register `PruneW.pl`. -/
abbrev qPl : Fin (52 + bk C) := obank (hle C) (PruneW.pl (C := C))
/-- Bank register `PruneW.beta`. -/
abbrev qBeta : Fin (52 + bk C) := obank (hle C) (PruneW.beta (C := C))
/-- Bank register `PruneW.half`. -/
abbrev qHalf : Fin (52 + bk C) := obank (hle C) (PruneW.half (C := C))
/-- Bank register `PruneW.frontier`. -/
abbrev qFr : Fin (52 + bk C) := obank (hle C) (PruneW.frontier (C := C))
/-- Bank register `PruneW.res`. -/
abbrev qRes : Fin (52 + bk C) := obank (hle C) (PruneW.res (C := C))

end Roles

/-- The input roles of `PruneW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPl (C := C)) ≠ qBeta ∧ (qPl (C := C)) ≠ qHalf ∧ (qPl (C := C)) ≠ qFr ∧
      (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧ (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [obank] at h

/-- `PermProgToListW` in the low bank. -/
def convCode {M : ℕ} : Code .standard (52 + M) := PermProgToListW.program.rename (lbank (by norm_num))

/-- `PruneW` (with the membership code `C`) in the high bank. -/
def pruneCode (C : MembershipCode O) : Code .standard (52 + bk C) :=
  (PruneW.program C).rename (obank (hle C))

/-- One kept index `k = *(start + kk)`: copy the two pointers of the Schreier generator `k`
(at `out + 1 + 2k`) to the output cells `arr + 2 kk`, `arr + 2 kk + 1`. -/
def selBody {M : ℕ} : Code .standard (52 + M) := ram[
  t ← start + kk; t ← *t; t ← t + t; t ← out + t; t ← t + one; u ← *t; t ← t + one; v ← *t;
  ad ← kk + kk; ad ← arr + ad; *ad ← u; ad ← ad + one; *ad ← v; kk ← kk + one ]

/-- All kept indices. -/
def selLoop {M : ℕ} : Code .standard (52 + M) := .loop (.lt kk cnt) selBody

/-- **The generators of `J`** (refines `pairStabGens`): the Schreier generators of the orbit of
the assignment (`stabProgram`, at `out`), the list of their permutations (`PermProgToListW`), the
indices kept by pruning it (`PruneW`), and the Schreier generators at the kept indices (the list
at `res`, pointers shared with the Schreier list). -/
def program (C : MembershipCode O) : Code .standard (52 + bk C) := ram[
  ⟪stabProgram conjPairsCode (pairSetEqvCode C)⟫;
  cPa ← out; cFr ← frontier; ⟪convCode⟫; t ← cRes; frontier ← cFr;
  qPl ← t; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪pruneCode C⟫; t ← qRes; frontier ← qFr;
  one ← #1; len ← *out; start ← t + one; start ← start + len; cnt ← *start; start ← start + one;
  res ← frontier; *res ← cnt; arr ← res + one; frontier ← arr + cnt; frontier ← frontier + cnt;
  kk ← #0; ⟪selLoop⟫ ]

/-- The instruction bound, for degree `N`, `nh` generators of `H`, `nr` generators of `R`, `s`
pairs per assignment and a transversal of `ℓ` elements (so `ℓ nh` Schreier generators). -/
def time (C : MembershipCode O) (N nh nr s ℓ : ℕ) : ℕ :=
  stabTime conjPairsCode (pairSetEqvCode C) N nh nr s ℓ + PermProgToListW.time (ℓ * nh) +
    PruneW.time C N (ℓ * nh) + (ℓ * nh) * 16 + 40

/-- The cells used. -/
def alloc (C : MembershipCode O) (N nh nr s ℓ : ℕ) : ℕ :=
  stabAlloc conjPairsCode (pairSetEqvCode C) N nh nr s ℓ + (1 + ℓ * nh) +
    PruneW.alloc C N (ℓ * nh) + (1 + 2 * (ℓ * nh))

/-- The low bank avoids the registers from `20` on. -/
theorem lbank_ne' {M k : ℕ} (hk : k ≤ 20) (j : Fin k) (i : Fin (52 + M)) (hi : 20 ≤ i.val) :
    lbank hk j ≠ i := lbank_ne hk j i hi

/-- **The loop invariant of the selection** after `j` kept indices. -/
structure SelInv {M : ℕ} (y₀ : Data (52 + M)) (m₀ : ℕ → ℕ) (PL KS F3 : ℕ) (idx : List ℕ)
    (j : ℕ) (y : Data (52 + M)) : Prop where
  regs : ∀ r : Fin (52 + M), r ≠ t → r ≠ u → r ≠ v → r ≠ ad → r ≠ kk → y.regs r = y₀.regs r
  kk_eq : y.regs kk = j
  done : ∀ i < j, y.mem (F3 + 1 + 2 * i) = m₀ (PL + 1 + 2 * idx.getD i 0) ∧
    y.mem (F3 + 2 + 2 * i) = m₀ (PL + 2 + 2 * idx.getD i 0)
  rest : ∀ a, ¬(F3 + 1 ≤ a ∧ a < F3 + 1 + 2 * j) → y.mem a = y₀.mem a

set_option maxHeartbeats 4000000 in
/-- **One kept index.** -/
theorem selBody_step {M w : ℕ} {y₀ : Data (52 + M)} {m₀ : ℕ → ℕ} {PL KS F3 B : ℕ}
    {idx : List ℕ} (hout : y₀.regs out = PL) (hstart : y₀.regs start = KS)
    (harr : y₀.regs arr = F3 + 1) (hone : y₀.regs one = 1)
    (hidx : ∀ i < idx.length, y₀.mem (KS + i) = idx.getD i 0)
    (hlt : ∀ i < idx.length, PL + 2 + 2 * idx.getD i 0 < F3)
    (hKS : KS + idx.length ≤ F3) (hm : ∀ a < F3 + 1, y₀.mem a = m₀ a)
    (hB : F3 + 1 + 2 * idx.length ≤ B) (hfit : Fits w B)
    (y : Data (52 + M)) (hy : SelInv y₀ m₀ PL KS F3 idx (y.regs kk) y)
    (hj : y.regs kk < idx.length) :
    ∃ z, ExecWithin w selBody y z 14 ∧ SelInv y₀ m₀ PL KS F3 idx (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj'⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj'] at hy hj ⊢
  obtain ⟨hregs, -, hdone, hrest⟩ := hy
  have yout : y.regs out = PL := by
    rw [hregs out (by simp) (by simp) (by simp) (by simp) (by simp), hout]
  have ystart : y.regs start = KS := by
    rw [hregs start (by simp) (by simp) (by simp) (by simp) (by simp), hstart]
  have yarr : y.regs arr = F3 + 1 := by
    rw [hregs arr (by simp) (by simp) (by simp) (by simp) (by simp), harr]
  have yone : y.regs one = 1 := by
    rw [hregs one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have hk := hlt j hj
  have hmidx : y.mem (KS + j) = idx.getD j 0 := by
    rw [hrest _ (by omega), hidx j hj]
  have hm1 : y.mem (PL + 1 + 2 * idx.getD j 0) = m₀ (PL + 1 + 2 * idx.getD j 0) := by
    rw [hrest _ (by omega), hm _ (by omega)]
  have hm2 : y.mem (PL + 2 + 2 * idx.getD j 0) = m₀ (PL + 2 + 2 * idx.getD j 0) := by
    rw [hrest _ (by omega), hm _ (by omega)]
  have e1 : PL + (idx.getD j 0 + idx.getD j 0) + 1 = PL + 1 + 2 * idx.getD j 0 := by omega
  have e2 : PL + 1 + 2 * idx.getD j 0 + 1 = PL + 2 + 2 * idx.getD j 0 := by omega
  have e3 : F3 + 1 + (j + j) = F3 + 1 + 2 * j := by omega
  have f1 : Fits w (KS + j) := hfit.of_le (by omega)
  have f2 : Fits w (idx.getD j 0 + idx.getD j 0) := hfit.of_le (by omega)
  have f3 : Fits w (PL + (idx.getD j 0 + idx.getD j 0)) := hfit.of_le (by omega)
  have f4 : Fits w (PL + 1 + 2 * idx.getD j 0) := hfit.of_le (by omega)
  have f5 : Fits w (PL + 2 + 2 * idx.getD j 0) := hfit.of_le (by omega)
  have f6 : Fits w (j + j) := hfit.of_le (by omega)
  have f7 : Fits w (F3 + 1 + 2 * j) := hfit.of_le (by omega)
  have f8 : Fits w (F3 + 1 + 2 * j + 1) := hfit.of_le (by omega)
  have f9 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold selBody
  wram_exec [ystart, hj', hmidx, yout, yone, e1, hm1, e2, hm2, yarr, e3]
  refine ⟨⟨fun r h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp, fun i hi => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp
    exact hregs r h₁ h₂ h₃ h₄ h₅
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · obtain ⟨d1, d2⟩ := hdone i hi'
      refine ⟨?_, ?_⟩
      · have n1 : F3 + 1 + 2 * i ≠ F3 + 1 + 2 * j + 1 := by omega
        have n2 : F3 + 1 + 2 * i ≠ F3 + 1 + 2 * j := by omega
        wram_simp
        exact d1
      · have n1 : F3 + 2 + 2 * i ≠ F3 + 1 + 2 * j + 1 := by omega
        have n2 : F3 + 2 + 2 * i ≠ F3 + 1 + 2 * j := by omega
        wram_simp
        exact d2
    · refine ⟨?_, ?_⟩
      · have n1 : F3 + 1 + 2 * i ≠ F3 + 1 + 2 * i + 1 := by omega
        wram_simp
      · have n1 : F3 + 2 + 2 * i = F3 + 1 + 2 * i + 1 := by omega
        wram_simp
  · have n1 : a ≠ F3 + 1 + 2 * j + 1 := by omega
    have n2 : a ≠ F3 + 1 + 2 * j := by omega
    wram_simp
    exact hrest a (by omega)

set_option maxHeartbeats 16000000 in
/-- **The generators of `J` on the word RAM** (refines `pairStabGens O OL gR gH IB`). With the word
size `w ≥ 2`, `radix w` in `beta`, `w / 2` in `half`, the generators `gH` of `H` at `pS`, the
assignment `assignment O OL gR IB` at `px0` (`PairListAt`) and the generators `gR` of `R` at `pc`
below the frontier `f`, `N` in `nn`, and `H` normalizing `R` (so the fuel `N!` of the orbit search
is never used up), the program writes `pairStabGens O OL gR gH IB` (`PermProgListAt`: the
generators of `J` with their programs over `gH`, pointers shared with the Schreier list) at the
address in `res`, within `time C N |gH| |gR| |IB| ℓ` instructions for `ℓ` the length of the
transversal of `H/J`. The membership code is called only inside `PruneW` (only its flag is used),
and the output list is allocated after the last call, so the hazard of `docs/BIGNUM_BRIEF.md` does
not arise. Memory below `f` and the registers `pS`, `pc`, `nn`, `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) (OL : SimpleQuotientRepOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + bk C)) {N f : ℕ} {gR gH : List (Equiv.Perm (Fin N))}
    {IB : List (List (Equiv.Perm (Fin N)))}
    (hHR : Normalizes (closureList gH) (closureList gR))
    (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) gH f)
    (hx₀ : PairListAt w x.mem (x.regs px0) (assignment O OL gR IB) f)
    (hc : PermListAt w x.mem (x.regs pc) gR f)
    (hfit : Fits w (f + alloc C N gH.length gR.length IB.length
      (pairTransversal O OL gR gH IB).length)) :
    ∃ y, ExecWithin w (program C) x y
        (time C N gH.length gR.length IB.length (pairTransversal O OL gR gH IB).length) ∧
      PermProgListAt w y.mem (y.regs res) (pairStabGens O OL gR gH IB) (y.regs frontier) ∧
      f ≤ y.regs res ∧
      y.regs frontier ≤ f + alloc C N gH.length gR.length IB.length
        (pairTransversal O OL gR gH IB).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pc = x.regs pc ∧
      y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hlen : (pairTransversal O OL gR gH IB).length =
      (actOrbit (fun g l => conjPairs g l) (fun l l' => pairSetEqvB O gR l l') gH
        (assignment O OL gR IB) N.factorial).length := by
    simp only [pairTransversal, assignOrbit, List.length_map]
  have hsz : pairRep.size (assignment O OL gR IB) = IB.length :=
    PairTransversalW.length_assignment O OL gR IB
  have hcs : permListRep.size gR = gR.length := rfl
  have hspec := actSpec_conjPairs O hHR (gH := gH)
  have hfuel := actProductive_lt_of_card hspec (assignment O OL gR IB)
    (nat_card_perm_le_factorial N)
  have hcl := actOrbit_closed hspec (assignment O OL gR IB) (nat_card_perm_le_factorial N)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (pairTransversal O OL gR gH IB).length = ℓ := ⟨_, rfl⟩
  have hLlen := length_actSchreier_assignment O OL gR gH IB
  rw [hℓ] at hLlen hfit ⊢
  rw [hℓ] at hlen
  obtain ⟨n, hnL⟩ : ∃ n, ℓ * gH.length = n := ⟨_, rfl⟩
  rw [hnL] at hLlen
  have hal : alloc C N gH.length gR.length IB.length ℓ =
      stabAlloc conjPairsCode (pairSetEqvCode C) N gH.length gR.length IB.length ℓ + (1 + n) +
        PruneW.alloc C N n + (1 + 2 * n) := by rw [← hnL]; rfl
  have hPA : 2 + 2 * n ≤ PruneW.alloc C N n := by unfold PruneW.alloc; omega
  obtain ⟨y₁, hy₁, hP₁, hlo₁, hhi₁, hm₁, hpS₁, hpc₁, hnn₁, hbeta₁, hhalf₁⟩ :=
    stabExec conjPairsCode (pairSetEqvCode C) hw x (c := gR) (x₀ := assignment O OL gR IB)
      (fuel := N.factorial) hf hn hbeta hhalf hS hx₀ hc hfuel hcl
      (by rw [hsz, hcs, ← hlen]; exact hfit.of_le (by rw [hal]; omega))
  rw [hsz, hcs, ← hlen] at hy₁ hhi₁
  set L := actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N.factorial
    with hLdef
  have hP₁' : PermProgListAt w y₁.mem (y₁.regs out) L (y₁.regs frontier) := hP₁
  obtain ⟨PL, hPL⟩ : ∃ p, y₁.regs out = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, y₁.regs frontier = p := ⟨_, rfl⟩
  rw [hPL, hF₁] at hP₁'
  rw [hPL] at hlo₁
  rw [hF₁] at hhi₁
  have hPLF := hP₁'.1
  have hPLlen := hP₁'.2.1
  -- the permutations of the Schreier generators
  have fconv : Fits w (F₁ + 1 + L.length) := hfit.of_le (by rw [hal]; omega)
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hPL, hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (PermProgToListW.exec (x₂.comap (lbank (M := bk C) (by norm_num))) (f := F₁) (L := L)
      (by show x₂.regs cFr = F₁; subst hx₂; wram_simp)
      (by
        show PermProgListAt w x₂.mem (x₂.regs cPa) L F₁
        rw [em₂]; subst hx₂; wram_simp; exact hP₁')
      fconv)
    renamed (lbank_injective _) with y₂ ⟨⟨hres₂, hconv₂, hfr₂, hmem₂, -⟩, hframe₂⟩
  have hres₂' : y₂.regs cRes = F₁ := hres₂
  have hfr₂' : y₂.regs cFr = F₁ + 1 + L.length := hfr₂
  have hconv₂' : PermListAt w y₂.mem F₁ (L.map Prod.fst) (F₁ + 1 + L.length) := by
    rw [← hfr₂']; exact hconv₂
  have k₂ : ∀ i : Fin (52 + bk C), 20 ≤ i.val → y₂.regs i = x₂.regs i :=
    fun i hi => hframe₂ i fun j => lbank_ne _ j i hi
  have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp)]; subst hx₂; wram_simp [hbeta₁]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by simp)]; subst hx₂; wram_simp [hhalf₁]
  -- pruning
  obtain ⟨F₂, hF₂⟩ : ∃ p, F₁ + 1 + L.length = p := ⟨_, rfl⟩
  rw [hF₂] at hconv₂' hfr₂'
  have hmapl : (L.map Prod.fst).length = n := by rw [List.length_map, hLlen]
  have fprune : Fits w (F₂ + PruneW.alloc C N (L.map Prod.fst).length) :=
    hfit.of_le (by rw [hal, hmapl]; omega)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := qroles C
  wram_exec [hres₂', hfr₂', y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (PruneW.exec C hw (x₃.comap (obank (hle C))) (N := N) (ps := L.map Prod.fst) (f := F₂)
      (by show x₃.regs qFr = F₂; subst hx₃; wram_simp)
      (by show x₃.regs qBeta = radix w; subst hx₃; wram_simp)
      (by show x₃.regs qHalf = w / 2; subst hx₃; wram_simp)
      (by
        show PermListAt w x₃.mem (x₃.regs qPl) (L.map Prod.fst) F₂
        rw [em₃]; subst hx₃; wram_simp; exact hconv₂')
      fprune)
    renamed (obank_injective _) with y₃ ⟨⟨hres₃, -, hcnt₃, hidx₃, hfr₃, hmem₃, -, -, -⟩, hframe₃⟩
  have hres₃' : y₃.regs qRes = F₂ := hres₃
  have hfr₃' : y₃.regs qFr = F₂ + 2 + 2 * (L.map Prod.fst).length := hfr₃
  have k₃ : ∀ i : Fin (52 + bk C), i.val < 52 → y₃.regs i = x₃.regs i :=
    fun i hi => hframe₃ i fun j => obank_ne _ j i hi
  have m₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  rw [hmapl] at hcnt₃ hfr₃'
  obtain ⟨K, hK⟩ : ∃ K, (pruneIdx O (L.map Prod.fst)).length = K := ⟨_, rfl⟩
  rw [hK] at hcnt₃
  have hKn : K ≤ n := by rw [← hK, ← hmapl]; exact length_pruneIdx_le O _
  have y₃out : y₃.regs out = PL := by
    rw [k₃ out (by simp)]; subst hx₃; wram_simp; rw [k₂ out (by simp)]; subst hx₂; wram_simp [hPL]
  have y₃len : y₃.mem PL = n := by
    rw [m₃ PL (by omega), m₂ PL (by omega), hPLlen, hLlen]
  have e₁ : F₂ + 1 + n = F₂ + 1 + (L.map Prod.fst).length := by rw [hmapl]
  have hcnt₃' : y₃.mem (F₂ + 1 + n) = K := by rw [e₁, hmapl]; exact hcnt₃
  obtain ⟨F₃, hF₃⟩ : ∃ p, F₂ + 2 + 2 * n = p := ⟨_, rfl⟩
  rw [hF₃] at hfr₃'
  have fF3 : Fits w (F₃ + 1 + K + K) := hfit.of_le (by rw [hal]; omega)
  wram_exec [hres₃', hfr₃', y₃out, y₃len, hcnt₃']
  refine WP.name fun y₄ hy₄ => ?_
  -- the selection loop
  have y₄kk : y₄.regs kk = 0 := by subst hy₄; wram_simp
  have y₄out : y₄.regs out = PL := by subst hy₄; wram_simp [y₃out]
  have y₄start : y₄.regs start = F₂ + 2 + n := by subst hy₄; wram_simp; omega
  have y₄cnt : y₄.regs cnt = (pruneIdx O (L.map Prod.fst)).length := by
    subst hy₄; wram_simp [hK]
  have y₄arr : y₄.regs arr = F₃ + 1 := by subst hy₄; wram_simp
  have y₄one : y₄.regs one = 1 := by subst hy₄; wram_simp
  have y₄fr : y₄.regs frontier = F₃ + 1 + K + K := by subst hy₄; wram_simp
  have y₄res : y₄.regs res = F₃ := by subst hy₄; wram_simp
  have y₄memF : y₄.mem F₃ = K := by subst hy₄; wram_simp
  have y₄mem : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by
    subst hy₄; wram_simp [show a ≠ F₃ by omega]
  have hwords := hidx₃.2
  rw [hmapl] at hwords
  have hKS : ∀ i < (pruneIdx O (L.map Prod.fst)).length,
      y₄.mem (F₂ + 2 + n + i) = (pruneIdx O (L.map Prod.fst)).getD i 0 := fun i hi => by
    rw [y₄mem _ (by omega)]
    exact hwords i hi
  have hidxlt : ∀ i < (pruneIdx O (L.map Prod.fst)).length,
      PL + 2 + 2 * (pruneIdx O (L.map Prod.fst)).getD i 0 < F₃ := fun i hi => by
    have hm := List.getElem_mem hi
    have := lt_of_mem_pruneIdx O _ hm
    rw [hmapl] at this
    rw [List.getD_eq_getElem _ _ hi]
    omega
  obtain ⟨y₅, hy₅, hI₅, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := cnt)
    (body := selBody) (N := (pruneIdx O (L.map Prod.fst)).length) (T := 14)
    (SelInv y₄ y₄.mem PL (F₂ + 2 + n) F₃ (pruneIdx O (L.map Prod.fst)))
    (fun y hy => by
      rw [hy.regs cnt (by simp) (by simp) (by simp) (by simp) (by simp), y₄cnt])
    (fun y hy hlt => selBody_step (B := F₃ + 1 + K + K) y₄out y₄start y₄arr y₄one hKS hidxlt
      (by rw [hK]; omega) (fun a _ => rfl) (by rw [hK]; omega) fF3 y hy hlt)
    (by rw [y₄kk]; exact Nat.zero_le _)
    (by
      rw [y₄kk]
      exact ⟨fun r _ _ _ _ _ => rfl, y₄kk, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun a _ => rfl⟩)
  rw [y₄kk, Nat.sub_zero] at hy₅
  refine WP.of_execWithin hy₅ ?_
  obtain ⟨g₅, -, gdone, grest⟩ := hI₅
  have r₅ : ∀ r : Fin (52 + bk C), r ≠ t → r ≠ u → r ≠ v → r ≠ ad → r ≠ kk →
      y₅.regs r = y₄.regs r := g₅
  have m₅ : ∀ a < F₃, y₅.mem a = y₃.mem a := fun a ha => by
    rw [grest a (by omega), y₄mem a ha]
  have m₅₁ : ∀ a < F₁, y₅.mem a = y₁.mem a := fun a ha => by
    rw [m₅ a (by omega), m₃ a (by omega), m₂ a ha]
  have hPSG := pairStabGens_eq O OL gR gH IB
  rw [← hLdef] at hPSG
  have hlenPSG : (pairStabGens O OL gR gH IB).length = K := by
    rw [hPSG, List.length_map, hK]
  refine ⟨?_, ⟨?_, ?_, fun k hk => ?_⟩, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time
    rw [List.length_map, hLlen, hK, hnL]
    omega
  · rw [r₅ res (by simp) (by simp) (by simp) (by simp) (by simp), y₄res,
      r₅ frontier (by simp) (by simp) (by simp) (by simp) (by simp), y₄fr, hlenPSG]
    omega
  · rw [r₅ res (by simp) (by simp) (by simp) (by simp) (by simp), y₄res, hlenPSG,
      grest F₃ (by omega), y₄memF]
  · rw [hlenPSG] at hk
    rw [r₅ res (by simp) (by simp) (by simp) (by simp) (by simp), y₄res,
      r₅ frontier (by simp) (by simp) (by simp) (by simp) (by simp), y₄fr]
    have hkK : k < (pruneIdx O (L.map Prod.fst)).length := by rw [hK]; exact hk
    obtain ⟨d1, d2⟩ := gdone k hkK
    have hm := List.getElem_mem hkK
    have hidxk := lt_of_mem_pruneIdx O _ hm
    rw [List.length_map] at hidxk
    have hval : (pairStabGens O OL gR gH IB)[k] = L[(pruneIdx O (L.map Prod.fst))[k]] := by
      simp only [hPSG, List.getElem_map, List.getD_eq_getElem _ _ hidxk]
    rw [List.getD_eq_getElem _ _ hkK] at d1 d2
    have hent := hP₁'.2.2 _ hidxk
    rw [hval]
    refine ⟨?_, ?_⟩
    · rw [show F₃ + 1 + 2 * k = F₃ + 1 + 2 * k from rfl, d1, y₄mem _ (by omega), m₃ _ (by omega),
        m₂ _ (by omega)]
      exact (hent.1.mono_mem m₅₁).mono (by omega)
    · rw [show F₃ + (1 + 1) + 2 * k = F₃ + 2 + 2 * k by omega, d2, y₄mem _ (by omega),
        m₃ _ (by omega), m₂ _ (by omega)]
      exact (hent.2.mono_mem m₅₁).mono (by omega)
  · rw [r₅ res (by simp) (by simp) (by simp) (by simp) (by simp), y₄res]
    omega
  · rw [r₅ frontier (by simp) (by simp) (by simp) (by simp) (by simp), y₄fr, hal]
    omega
  · rw [m₅₁ a (by omega), hm₁ a ha]
  · rw [r₅ pS (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₄; wram_simp; rw [k₃ pS (by simp)]; subst hx₃; wram_simp
    rw [k₂ pS (by simp)]; subst hx₂; wram_simp [hpS₁]
  · rw [r₅ pc (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₄; wram_simp; rw [k₃ pc (by simp)]; subst hx₃; wram_simp
    rw [k₂ pc (by simp)]; subst hx₂; wram_simp [hpc₁]
  · rw [r₅ nn (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₄; wram_simp; rw [k₃ nn (by simp)]; subst hx₃; wram_simp
    rw [k₂ nn (by simp)]; subst hx₂; wram_simp [hnn₁]
  · rw [r₅ beta (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₄; wram_simp; rw [k₃ beta (by simp)]; subst hx₃; wram_simp [y₂beta]
  · rw [r₅ half (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₄; wram_simp; rw [k₃ half (by simp)]; subst hx₃; wram_simp [y₂half]

/-- **The generators of `J` on renamed registers.** `PairStabGensW.exec` for the program run on
the registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename (C : MembershipCode O) (OL : SimpleQuotientRepOracle) {r' w : ℕ}
    (g : Fin (52 + bk C) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ}
    {gR gH : List (Equiv.Perm (Fin N))} {IB : List (List (Equiv.Perm (Fin N)))}
    (hHR : Normalizes (closureList gH) (closureList gR))
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (g pS)) gH f)
    (hx₀ : PairListAt w x.mem (x.regs (g px0)) (assignment O OL gR IB) f)
    (hc : PermListAt w x.mem (x.regs (g pc)) gR f)
    (hfit : Fits w (f + alloc C N gH.length gR.length IB.length
      (pairTransversal O OL gR gH IB).length)) :
    ∃ y, ExecWithin w ((program C).rename g) x y
        (time C N gH.length gR.length IB.length (pairTransversal O OL gR gH IB).length) ∧
      PermProgListAt w y.mem (y.regs (g res)) (pairStabGens O OL gR gH IB)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧
      y.regs (g frontier) ≤ f + alloc C N gH.length gR.length IB.length
        (pairTransversal O OL gR gH IB).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pS) = x.regs (g pS) ∧
      y.regs (g pc) = x.regs (g pc) ∧ y.regs (g nn) = N ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C OL hw (x.comap g) hHR hf hn hbeta hhalf hS hx₀ hc hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-! #### Monotonicity in the length of the transversal -/

/-- `schTaskTime` is monotone in `ℓ` and `P`. -/
theorem schTaskTime_mono (C : MembershipCode O) (N cs s : ℕ) {ℓ ℓ' P P' : ℕ} (hℓ : ℓ ≤ ℓ')
    (hP : P ≤ P') :
    schTaskTime conjPairsCode (pairSetEqvCode C) N cs s ℓ P ≤
      schTaskTime conjPairsCode (pairSetEqvCode C) N cs s ℓ' P' := by
  unfold schTaskTime
  have h1 := Nat.mul_le_mul_right ((pairSetEqvCode C).time N cs (s + s) + 21) hℓ
  have h2 := progTime_mono hP hP
  omega

/-- `schEntryTime` is monotone in `ℓ` and `P`. -/
theorem schEntryTime_mono (C : MembershipCode O) (N ns cs s : ℕ) {ℓ ℓ' P P' : ℕ}
    (hℓ : ℓ ≤ ℓ') (hP : P ≤ P') :
    schEntryTime conjPairsCode (pairSetEqvCode C) N ns cs s ℓ P ≤
      schEntryTime conjPairsCode (pairSetEqvCode C) N ns cs s ℓ' P' := by
  unfold schEntryTime
  have := Nat.mul_le_mul_left ns
    (Nat.add_le_add_right (schTaskTime_mono C N cs s hℓ hP) 2)
  omega

/-- `schTime` is monotone in `ℓ` and `P`. -/
theorem schTime_mono (C : MembershipCode O) (N ns cs s : ℕ) {ℓ ℓ' P P' : ℕ} (hℓ : ℓ ≤ ℓ')
    (hP : P ≤ P') :
    schTime conjPairsCode (pairSetEqvCode C) N ns cs s ℓ P ≤
      schTime conjPairsCode (pairSetEqvCode C) N ns cs s ℓ' P' := by
  unfold schTime
  have := Nat.mul_le_mul hℓ (Nat.add_le_add_right (schEntryTime_mono C N ns cs s hℓ hP) 2)
  omega

/-- `schAlloc` is monotone in the number of generators and `P`. -/
theorem schAlloc_mono (C : MembershipCode O) (N cs s : ℕ) {n n' P P' : ℕ} (hn : n ≤ n')
    (hP : P ≤ P') :
    schAlloc conjPairsCode (pairSetEqvCode C) N cs s n P ≤
      schAlloc conjPairsCode (pairSetEqvCode C) N cs s n' P' := by
  unfold schAlloc schEntryAlloc
  have h1 := progAlloc_mono hP hP
  have := Nat.mul_le_mul hn (Nat.add_le_add_right h1 (3 * (N + 1)))
  omega

/-- `stabTime` is monotone in `ℓ`. -/
theorem stabTime_mono (C : MembershipCode O) (N ns cs s : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    stabTime conjPairsCode (pairSetEqvCode C) N ns cs s ℓ ≤
      stabTime conjPairsCode (pairSetEqvCode C) N ns cs s ℓ' := by
  unfold stabTime
  have h1 := ActOrbitW.time_mono conjPairsCode (pairSetEqvCode C) N ns cs s h
  have h2 := schTime_mono C N ns cs s h (show 2 * ℓ ≤ 2 * ℓ' by omega)
  omega

/-- `stabAlloc` is monotone in `ℓ`. -/
theorem stabAlloc_mono (C : MembershipCode O) (N ns cs s : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    stabAlloc conjPairsCode (pairSetEqvCode C) N ns cs s ℓ ≤
      stabAlloc conjPairsCode (pairSetEqvCode C) N ns cs s ℓ' := by
  unfold stabAlloc
  have h1 := ActOrbitW.alloc_mono conjPairsCode (pairSetEqvCode C) N cs s h
  have h2 := schAlloc_mono C N cs s (Nat.mul_le_mul_right ns h) (show 2 * ℓ ≤ 2 * ℓ' by omega)
  omega

/-- `time` is monotone in `ℓ`. -/
theorem time_mono (C : MembershipCode O) (N nh nr s : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    time C N nh nr s ℓ ≤ time C N nh nr s ℓ' := by
  unfold time PermProgToListW.time
  have h1 := stabTime_mono C N nh nr s h
  have h2 := Nat.mul_le_mul_right nh h
  have h3 := OrderW.prune_time_mono C N h2
  omega

/-- `alloc` is monotone in `ℓ`. -/
theorem alloc_mono (C : MembershipCode O) (N nh nr s : ℕ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    alloc C N nh nr s ℓ ≤ alloc C N nh nr s ℓ' := by
  unfold alloc
  have h1 := stabAlloc_mono C N nh nr s h
  have h2 := Nat.mul_le_mul_right nh h
  have h3 := OrderW.prune_alloc_mono C N h2
  omega

/-- **The generators of `J` within the orbit bound of Lemma 10** (assuming [GK00], under the
hypotheses of `length_pairTransversal_le`): the instruction and cell bounds of `exec` hold at the
orbit bound `∏_{i∈I_B} [S̃ᵢ : R]²` in place of the length of the transversal (no factor `N!`). -/
theorem time_le_orbitBound (hGK : GuralnickKantor.{0}) (C : MembershipCode O)
    (OL : SimpleQuotientRepOracle) {N : ℕ} {gR gH : List (Equiv.Perm (Fin N))}
    {Sg : Subgroup (Equiv.Perm (Fin N))} {Ts IB : List (List (Equiv.Perm (Fin N)))}
    (hTs : IsSimpleFactorList (closureList gR) Sg (Ts.map fun gT => preimageClosure gT gR))
    (hIB : IB.Sublist Ts) (hHR : Normalizes (closureList gH) (closureList gR))
    (hinv : ∀ h ∈ closureList gH, ∀ gT ∈ IB, ∃ gT' ∈ IB,
      preimageClosure gT' gR = (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom) :
    time C N gH.length gR.length IB.length (pairTransversal O OL gR gH IB).length ≤
        time C N gH.length gR.length IB.length
          (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod ∧
      alloc C N gH.length gR.length IB.length (pairTransversal O OL gR gH IB).length ≤
        alloc C N gH.length gR.length IB.length
          (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod := by
  have h := length_pairTransversal_le hGK O OL hTs hIB hHR hinv
  exact ⟨time_mono C N _ _ _ h, alloc_mono C N _ _ _ h⟩

end PairStabGensW

/-! ### Level F: the elements of a permutation group as values -/

namespace EltF

open Algorithm.PermGroup Algorithm.RadicalRemoval RadicalRemovalW PStabF

section Values

variable {Γ : Type*} [Group Γ] {m : ℕ}

/-- **The values on a list `T` of the programs `cosetProgs O Sc done rest`**: the orbit programs of
each level evaluated on the values on `T` of the generators of the pointwise stabilizer, multiplied
along the chain (the programs `SLP.mul (SLP.subst …) q` are never built). `T` is any list of group
elements: for `T = Sc` these are the elements of `⟨Sc⟩`, for `T = gT ++ gR` the lifts used by
`genPair`. -/
def valsFrom (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m))) (T : List Γ) :
    List (Fin m) → List (Fin m) → List Γ
  | _, [] => [1]
  | done, p :: rest =>
    (orbitTransversal ((pstab O Sc done).map Prod.fst) p).flatMap fun x =>
      (valsFrom O Sc T (done ++ [p]) rest).map fun t =>
        SLP.eval ((pstab O Sc done).map fun y => SLP.eval T y.2) x.2 * t

/-- **The value route**: `cosetProgs` evaluated on `T` is `valsFrom` (`SLP.eval_mul`,
`SLP.eval_subst`). -/
theorem map_eval_cosetProgs (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m))) (T : List Γ)
    (rest : List (Fin m)) :
    ∀ done : List (Fin m), (cosetProgs O Sc done rest).map (SLP.eval T) =
      valsFrom O Sc T done rest := by
  induction rest with
  | nil => intro done; simp [cosetProgs, valsFrom]
  | cons p rest ih =>
    intro done
    simp only [cosetProgs, valsFrom, List.map_flatMap]
    congr 1
    funext x
    rw [← ih (done ++ [p])]
    simp only [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, SLP.eval_mul, SLP.eval_subst, List.map_map]
    rfl

/-- **The elements of `⟨imgs⟩` as values**: `eltProgs O imgs` evaluated on `T`. -/
theorem map_eval_eltProgs (O : MembershipOracle) (imgs : List (Equiv.Perm (Fin m)))
    (T : List Γ) :
    (eltProgs O imgs).map (SLP.eval T) = valsFrom O imgs T [] (List.finRange m) :=
  map_eval_cosetProgs O imgs T _ []

/-- **The values on `T` of the generators of an earlier level**, through the values of the shared
program of the whole chain (the earlier programs are prefixes, `pstabChain_prog_append`). -/
theorem genVals_eq (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m))) (T : List Γ)
    (pts : List (Fin m)) (k : ℕ) :
    (pstab O Sc (pts.take k)).map (fun y => SLP.eval T y.2) =
      ((pstabChain O Sc (pts.take k)).gens.map Prod.snd).map fun i =>
        (SLP.values T (pstabChain O Sc pts).prog).getD i 1 := by
  obtain ⟨l, hl⟩ := pstabChain_prog_append O Sc (pts.take k) (pts.drop k)
  rw [List.take_append_drop] at hl
  simp only [pstab, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have hlt := (PermGroup.valid_pstabChain O Sc (pts.take k) x hx).1
  simp only [Function.comp_apply]
  rw [SLP.eval_take T _ hlt, hl, SLP.getD_values_append T _ l hlt]

/-- **One level of the values**, for the split `pts = pts.take k ++ pts.drop k`. -/
theorem valsFrom_take (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m))) (T : List Γ)
    (pts : List (Fin m)) {k : ℕ} (hk : k < pts.length) :
    valsFrom O Sc T (pts.take k) (pts.drop k) =
      (orbitTransversal (pstabChain O Sc (pts.take k)).perms pts[k]).flatMap fun x =>
        (valsFrom O Sc T (pts.take (k + 1)) (pts.drop (k + 1))).map fun t =>
          SLP.eval (((pstabChain O Sc (pts.take k)).gens.map Prod.snd).map fun i =>
            (SLP.values T (pstabChain O Sc pts).prog).getD i 1) x.2 * t := by
  rw [List.drop_eq_getElem_cons hk, valsFrom, List.take_succ_eq_append_getElem hk,
    RemRadF.map_fst_pstab, ← List.take_succ_eq_append_getElem hk, genVals_eq O Sc T pts k]

/-- The values after the last point. -/
theorem valsFrom_end (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m))) (T : List Γ)
    (pts : List (Fin m)) :
    valsFrom O Sc T (pts.take pts.length) (pts.drop pts.length) = [1] := by
  rw [List.drop_length]
  rfl

/-- The values of the whole chain. -/
theorem valsFrom_zero (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m))) (T : List Γ)
    (pts : List (Fin m)) :
    valsFrom O Sc T (pts.take 0) (pts.drop 0) = valsFrom O Sc T [] pts := by
  rw [List.take_zero, List.drop_zero]

/-- The values do not depend on `T` in their number. -/
theorem length_valsFrom (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m))) (T : List Γ)
    (done rest : List (Fin m)) :
    (valsFrom O Sc T done rest).length = (cosetProgs O Sc done rest).length := by
  rw [← map_eval_cosetProgs, List.length_map]

/-- A level has at least as many values as the next one (orbits are nonempty). -/
theorem length_valsFrom_succ_le (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m)))
    (T : List Γ) (pts : List (Fin m)) {k : ℕ} (hk : k < pts.length) :
    (valsFrom O Sc T (pts.take (k + 1)) (pts.drop (k + 1))).length ≤
      (valsFrom O Sc T (pts.take k) (pts.drop k)).length := by
  rw [valsFrom_take O Sc T pts hk, RadicalRemoval.length_flatMap_const fun _ _ => List.length_map _]
  have := orbitTransversal_length_pos (pstabChain O Sc (pts.take k)).perms pts[k]
  exact Nat.le_mul_of_pos_left _ this

/-- **Every level has at most as many values as there are elements**: the lists of the levels
are no longer than the list of all values. -/
theorem length_valsFrom_le (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m))) (T : List Γ)
    (pts : List (Fin m)) : ∀ k ≤ pts.length,
      (valsFrom O Sc T (pts.take k) (pts.drop k)).length ≤ (valsFrom O Sc T [] pts).length
  | 0, _ => by rw [valsFrom_zero]
  | k + 1, hk =>
    (length_valsFrom_succ_le O Sc T pts (by omega)).trans (length_valsFrom_le O Sc T pts k (by omega))

end Values

/-- One level of the values: the products `SLP.eval K x.2 * t` for the orbit entries `x` and the
values `t` of the next level. -/
def permLevel {m n : ℕ} (K : List (Equiv.Perm (Fin n))) (Ob : List (Fin m × SLP))
    (Lp : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  Ob.flatMap fun x => Lp.map fun t => SLP.eval K x.2 * t

/-- The length of a level. -/
theorem length_permLevel {m n : ℕ} (K : List (Equiv.Perm (Fin n))) (Ob : List (Fin m × SLP))
    (Lp : List (Equiv.Perm (Fin n))) : (permLevel K Ob Lp).length = Ob.length * Lp.length :=
  RadicalRemoval.length_flatMap_const fun _ _ => List.length_map _

/-- The entries of a level. -/
theorem getElem_permLevel {m n : ℕ} (K : List (Equiv.Perm (Fin n))) (Ob : List (Fin m × SLP))
    (Lp : List (Equiv.Perm (Fin n))) {e j : ℕ} (he : e < Ob.length) (hj : j < Lp.length) :
    ∃ h, (permLevel K Ob Lp)[e * Lp.length + j]'h = SLP.eval K Ob[e].2 * Lp[j] := by
  have hl : ∀ x ∈ Ob, ((fun x : Fin m × SLP => Lp.map fun t => SLP.eval K x.2 * t) x).length =
      Lp.length := fun x _ => List.length_map _
  have hi : e * Lp.length + j < (permLevel K Ob Lp).length := by
    rw [length_permLevel]
    have : (e + 1) * Lp.length ≤ Ob.length * Lp.length := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨h₁, h₂, e₁⟩ := RadicalF.getElem_flatMap_const Ob hl _ hi
  have hd : (e * Lp.length + j) / Lp.length = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (e * Lp.length + j) % Lp.length = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  refine ⟨hi, ?_⟩
  unfold permLevel
  rw [e₁]
  simp only [hd, hm, List.getElem_map]

end EltF

/-! ### Sentinel footprints of permutations -/

section KeepSent

variable {w : ℕ} {m m' : ℕ → ℕ} {p q F f N : ℕ}

/-- **Footprint below a bound.** A permutation below `F ≤ f` (with `F` fitting a word) stays valid
when every cell below `f` that does not hold the sentinel `2^w - 1` is unchanged. -/
theorem permAt_keep_sent {σ : Equiv.Perm (Fin N)} (hF : Fits w F) (h : PermAt w m p σ F)
    (hFf : F ≤ f) (hm : ∀ c < f, m c < 2 ^ w - 1 → m' c = m c) : PermAt w m' p σ F := by
  have h₁ : PermAt w (fun a => if a < f then m' a else m a) p σ F :=
    RadicalRemovalW.permAt_congr_sent hF h fun a ha => by
      by_cases hc : a < f
      · simp only [hc, ite_true]; exact hm a hc ha
      · simp only [hc, ite_false]
  exact h₁.mono_mem fun a ha => by simp only [show a < f by omega, ite_true]

/-- **Footprint below a bound** for a list of permutations. -/
theorem permListAt_keep_sent {l : List (Equiv.Perm (Fin N))} (hF : Fits w F)
    (h : PermListAt w m q l F) (hFf : F ≤ f) (hm : ∀ c < f, m c < 2 ^ w - 1 → m' c = m c) :
    PermListAt w m' q l F := by
  have h₁ : PermListAt w (fun a => if a < f then m' a else m a) q l F :=
    RadicalRemovalW.permListAt_congr_sent hF h fun a ha => by
      by_cases hc : a < f
      · simp only [hc, ite_true]; exact hm a hc ha
      · simp only [hc, ite_false]
  exact h₁.mono_mem fun a ha => by simp only [show a < f by omega, ite_true]

end KeepSent

/-! ### `PermRowW`: a row of products of permutations -/

namespace PermRowW

/-- Bank register `PermMul.pa`. -/
abbrev mPa : Fin 21 := 0
/-- Bank register `PermMul.pb`. -/
abbrev mPb : Fin 21 := 1
/-- Bank register `PermMul.frontier`. -/
abbrev mFr : Fin 21 := 2
/-- Bank register `PermMul.res`. -/
abbrev mRes : Fin 21 := 3
/-- The permutation `v` (`PermAt`; preserved). -/
abbrev pv : Fin 21 := 12
/-- The list `L'` (`PermListAt`; preserved). -/
abbrev pl : Fin 21 := 13
/-- The frontier. -/
abbrev frontier : Fin 21 := 14
/-- The first cell of the row (preserved). -/
abbrev base : Fin 21 := 15
/-- The length of `L'` (preserved). -/
abbrev n2 : Fin 21 := 16
/-- Loop index. -/
abbrev jj : Fin 21 := 17
/-- Scratch. -/
abbrev a : Fin 21 := 18
/-- Constant one. -/
abbrev one : Fin 21 := 19
/-- The first pointer cell of `L'`. -/
abbrev pl1 : Fin 21 := 20

/-- One product `v · L'[jj]` (`PermMul`), its address stored at `base + jj`. -/
def body : Code .standard 21 := ram[
  a ← pl1 + jj; a ← *a; mPa ← pv; mPb ← a; mFr ← frontier;
  ⟪PermMul.program.rename (natBank (by norm_num))⟫; frontier ← mFr; a ← base + jj; *a ← mRes;
  jj ← jj + one ]

/-- All products. -/
def loop : Code .standard 21 := .loop (.lt jj n2) body

/-- **A row of products** `v · L'[j]`, stored at `base + j`. -/
def program : Code .standard 21 := ram[ one ← #1; pl1 ← pl + one; jj ← #0; ⟪loop⟫ ]

/-- The instruction bound of one product, for degree `n`. -/
def bodyTime (n : ℕ) : ℕ := PermMul.time n + 10

/-- The instruction bound for `k` products of degree `n`. -/
def time (k n : ℕ) : ℕ := k * (bodyTime n + 2) + 6

/-- The cells allocated for `k` products of degree `n`. -/
def alloc (k n : ℕ) : ℕ := k * PermMul.alloc n

/-- The invariant after `k` products. -/
def Inv (w : ℕ) (x : Data 21) {n : ℕ} (v : Equiv.Perm (Fin n)) (Lp : List (Equiv.Perm (Fin n)))
    (f B : ℕ) (k : ℕ) (y : Data 21) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs pl = x.regs pl ∧ y.regs base = B ∧
    y.regs n2 = Lp.length ∧ y.regs one = 1 ∧ y.regs pl1 = x.regs pl + 1 ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + k * PermMul.alloc n ∧
    (∀ j (hj : j < Lp.length), j < k →
      PermAt w y.mem (y.mem (B + j)) (v * Lp[j]) (y.regs frontier)) ∧
    (∀ j, k ≤ j → j < Lp.length → y.mem (B + j) = 2 ^ w - 1) ∧
    (∀ c < f, x.mem c < 2 ^ w - 1 → y.mem c = x.mem c) ∧
    ∀ c < f, (c < B ∨ B + Lp.length ≤ c) → y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **One product.** -/
theorem body_step {w : ℕ} {x : Data 21} {n f B : ℕ} {v : Equiv.Perm (Fin n)}
    {Lp : List (Equiv.Perm (Fin n))} (hv : PermAt w x.mem (x.regs pv) v f)
    (hLp : PermListAt w x.mem (x.regs pl) Lp f) (hB : B + Lp.length ≤ f)
    (hfit : Fits w (f + alloc Lp.length n)) (y : Data 21)
    (hy : Inv w x v Lp f B (y.regs jj) y) (hlt : y.regs jj < Lp.length) :
    ∃ z, ExecWithin w body y z (bodyTime n) ∧ Inv w x v Lp f B (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs jj = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpv, hpl, hbase, hn2, hone, hpl1, hlo, hhi, hrec, hsent, hns, hout⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hrec
  have hal : alloc Lp.length n = Lp.length * PermMul.alloc n := rfl
  have hkA : (k + 1) * PermMul.alloc n ≤ Lp.length * PermMul.alloc n :=
    Nat.mul_le_mul_right _ hlt
  have hexp : (k + 1) * PermMul.alloc n = k * PermMul.alloc n + PermMul.alloc n := by ring
  rw [hexp] at hkA
  have hFfit : Fits w F := hfit.of_le (by omega)
  have hfit₂ : Fits w (F + PermMul.alloc n) := hfit.of_le (by omega)
  have hLpf := hLp.1
  have hvf := hv.1
  have hFw : F < 2 ^ w := hFfit
  have hcell : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := by
    have hP := hLp.2.2 k hlt
    exact hns _ (by omega) (by have := hP.lt; omega)
  have hLk : PermAt w y.mem (x.mem (x.regs pl + 1 + k)) Lp[k] F :=
    ((permAt_keep_sent (hfit.of_le (by omega)) (hLp.2.2 k hlt) le_rfl hns).mono (by omega))
  have hv' : PermAt w y.mem (x.regs pv) v F :=
    ((permAt_keep_sent (hfit.of_le (by omega)) hv le_rfl hns).mono (by omega))
  have hfk : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
  have hfB : Fits w (B + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hsk : y.mem (B + k) = 2 ^ w - 1 := hsent k le_rfl hlt
  unfold body
  wram_exec [hpl1, hk, hcell, hpv, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 21, 12 ≤ r.val → r ≠ a → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ mPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ mPb := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ mFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  wram_call (PermMul.exec (y₁.comap (natBank (k := 12) (n := 21) (by norm_num)))
      (N := n) (f := F) (σ := v) (τ := Lp[k])
      (by show y₁.regs mFr = F; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs mPa) v F
          rw [em₁, show y₁.regs mPa = x.regs pv by subst hy₁; wram_simp]; exact hv')
      (by show PermAt w y₁.mem (y₁.regs mPb) Lp[k] F
          rw [em₁, show y₁.regs mPb = x.mem (x.regs pl + 1 + k) by subst hy₁; wram_simp]
          exact hLk)
      hfit₂)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs mRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs mFr = v := ⟨_, rfl⟩
  have hR₂' : PermAt w y₂.mem F (v * Lp[k]) F₂ := by rw [← hF₂]; exact hR₂
  have hlo₂' : F + 1 + n ≤ F₂ := hR₂'.1
  have hhi₂' : F₂ ≤ F + PermMul.alloc n := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin 21, 12 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂base : y₂.regs base = B := by
    rw [k₂ base (by decide), g₁ base (by decide) (by decide), hbase]
  have y₂jj : y₂.regs jj = k := by rw [k₂ jj (by decide), g₁ jj (by decide) (by decide), hk]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide), g₁ one (by decide) (by decide), hone]
  have hsk₂ : y₂.mem (B + k) = 2 ^ w - 1 := by rw [m₂ _ (by omega), hsk]
  have fF₂ : Fits w F₂ := hfit.of_le (by omega)
  have keep : ∀ {p : ℕ} {g : Equiv.Perm (Fin n)}, PermAt w y₂.mem p g F₂ →
      PermAt w (Function.update y₂.mem (B + k) F) p g F₂ := fun h =>
    RadicalRemovalW.RadicalGensW.permAt_update_sent fF₂ h hsk₂
  wram_exec [hres₂', hF₂, y₂base, y₂jj, y₂one]
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun j hj hjk => ?_, fun j hj₁ hj₂ => ?_, fun c hc hcs => ?_,
    fun c hc hcB => ?_⟩, by wram_simp [y₂jj]⟩
  · wram_simp; rw [k₂ pv (by decide), g₁ pv (by decide) (by decide), hpv]
  · wram_simp; rw [k₂ pl (by decide), g₁ pl (by decide) (by decide), hpl]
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
      exact keep hR₂'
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
/-- **A row of products.** With `v` at `pv` (`PermAt`) and a list `L'` at `pl` (`PermListAt`) of
permutations of degree `n`, both below the frontier `f`, a row of `|L'|` cells at `base` (below `f`)
holding the sentinel `2^w - 1`, and `f + alloc |L'| n` fitting a word, the program computes the
products `v · L'[j]` (`PermMul`) and stores the address of each at `base + j`, within
`time |L'| n` instructions. Below `f`, only the row changes, and only cells holding the sentinel
change (so every permutation valid below `f` stays valid, `permAt_keep_sent`). The input
registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 21) {n f B : ℕ} {v : Equiv.Perm (Fin n)}
    {Lp : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f)
    (hbase : x.regs base = B) (hn2 : x.regs n2 = Lp.length)
    (hv : PermAt w x.mem (x.regs pv) v f) (hLp : PermListAt w x.mem (x.regs pl) Lp f)
    (hB : B + Lp.length ≤ f) (hsent : ∀ j < Lp.length, x.mem (B + j) = 2 ^ w - 1)
    (hfit : Fits w (f + alloc Lp.length n)) :
    ∃ y, ExecWithin w program x y (time Lp.length n) ∧
      (∀ j (hj : j < Lp.length), PermAt w y.mem (y.mem (B + j)) (v * Lp[j]) (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Lp.length n ∧
      (∀ c < f, x.mem c < 2 ^ w - 1 → y.mem c = x.mem c) ∧
      (∀ c < f, (c < B ∨ B + Lp.length ≤ c) → y.mem c = x.mem c) ∧
      y.regs pv = x.regs pv ∧ y.regs pl = x.regs pl ∧ y.regs base = B ∧
      y.regs n2 = Lp.length := by
  have hal : alloc Lp.length n = Lp.length * PermMul.alloc n := rfl
  have hLpf := hLp.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hjj₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x v Lp f B (y₁.regs jj) y₁ := by
    rw [hjj₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hbase],
      by wram_simp [hn2], by wram_simp, by wram_simp, by wram_simp [hf]; omega,
      by wram_simp [hf]; omega, fun j _ hj => absurd hj (Nat.not_lt_zero _),
      fun j _ hj => by wram_simp; exact hsent j hj, fun c _ _ => by wram_simp,
      fun c _ _ => by wram_simp⟩
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, -, -, glo, ghi, grec, -, gns, gout⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := jj) (limit := n2) (body := body) (N := Lp.length)
      (T := bodyTime n) (Inv w x v Lp f B) (fun y hy => hy.2.2.2.1)
      (body_step hv hLp hB hfit) (by rw [hjj₁]; exact Nat.zero_le _) hI₁
  rw [hjj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, fun j hj => grec j hj hj, glo,
    by rw [hal]; omega, gns, gout, g₁, g₂, g₃, g₄⟩

/-- **A row of products on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 21 → Fin r) (hgr : gr.Injective) (x : Data r)
    {n f B : ℕ} {v : Equiv.Perm (Fin n)} {Lp : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hbase : x.regs (gr base) = B)
    (hn2 : x.regs (gr n2) = Lp.length) (hv : PermAt w x.mem (x.regs (gr pv)) v f)
    (hLp : PermListAt w x.mem (x.regs (gr pl)) Lp f)
    (hB : B + Lp.length ≤ f) (hsent : ∀ j < Lp.length, x.mem (B + j) = 2 ^ w - 1)
    (hfit : Fits w (f + alloc Lp.length n)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time Lp.length n) ∧
      (∀ j (hj : j < Lp.length), PermAt w y.mem (y.mem (B + j)) (v * Lp[j])
        (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc Lp.length n ∧
      (∀ c < f, x.mem c < 2 ^ w - 1 → y.mem c = x.mem c) ∧
      (∀ c < f, (c < B ∨ B + Lp.length ≤ c) → y.mem c = x.mem c) ∧
      y.regs (gr pv) = x.regs (gr pv) ∧ y.regs (gr pl) = x.regs (gr pl) ∧
      y.regs (gr base) = B ∧ y.regs (gr n2) = Lp.length ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hbase hn2 hv hLp hB hsent hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end PermRowW

/-! ### `PermLevelW`: one level of the values -/

namespace PermLevelW

open Algorithm.PermGroup EltF

/-- Bank register `OrbitTransversalW.pg`. -/
abbrev oPg : Fin 69 := 20
/-- Bank register `OrbitTransversalW.nn`. -/
abbrev oNn : Fin 69 := 21
/-- Bank register `OrbitTransversalW.bp`. -/
abbrev oBp : Fin 69 := 22
/-- Bank register `OrbitTransversalW.frontier`. -/
abbrev oFr : Fin 69 := 23
/-- Bank register `OrbitTransversalW.res`. -/
abbrev oRes : Fin 69 := 24
/-- Bank register `SLPEvalPerm.pg`. -/
abbrev ePg : Fin 69 := 12
/-- Bank register `SLPEvalPerm.pp`. -/
abbrev ePp : Fin 69 := 13
/-- Bank register `SLPEvalPerm.nn`. -/
abbrev eNn : Fin 69 := 14
/-- Bank register `SLPEvalPerm.frontier`. -/
abbrev eFr : Fin 69 := 15
/-- Bank register `SLPEvalPerm.res`. -/
abbrev eRes : Fin 69 := 16
/-- Bank register `PermRowW.pv`. -/
abbrev rPv : Fin 69 := 12
/-- Bank register `PermRowW.pl`. -/
abbrev rPl : Fin 69 := 13
/-- Bank register `PermRowW.frontier`. -/
abbrev rFr : Fin 69 := 14
/-- Bank register `PermRowW.base`. -/
abbrev rBase : Fin 69 := 15
/-- Bank register `PermRowW.n2`. -/
abbrev rN2 : Fin 69 := 16
/-- The permutations of the generators of the stabilizer (`PermListAt`, degree `m`; preserved). -/
abbrev pp : Fin 69 := 48
/-- The degree `m` of the orbit (preserved). -/
abbrev mm : Fin 69 := 49
/-- The point (preserved). -/
abbrev bp : Fin 69 := 50
/-- The values of the generators of the stabilizer (`PermListAt`, degree `n`; preserved). -/
abbrev pg : Fin 69 := 51
/-- The degree `n` of the values (preserved). -/
abbrev nn : Fin 69 := 52
/-- The values of the next level (`PermListAt`; preserved). -/
abbrev pl : Fin 69 := 53
/-- The frontier. -/
abbrev frontier : Fin 69 := 54
/-- The result: the address of the list of values. -/
abbrev res : Fin 69 := 55
/-- The orbit list. -/
abbrev orb : Fin 69 := 56
/-- The length of the orbit. -/
abbrev n1 : Fin 69 := 57
/-- The number of values of the next level. -/
abbrev n2 : Fin 69 := 58
/-- The first pointer cell of the result. -/
abbrev out1 : Fin 69 := 59
/-- Loop index over the orbit. -/
abbrev ee : Fin 69 := 60
/-- The value of the current orbit program. -/
abbrev v : Fin 69 := 61
/-- Scratch. -/
abbrev t : Fin 69 := 62
/-- Scratch. -/
abbrev a : Fin 69 := 63
/-- Constant one. -/
abbrev one : Fin 69 := 64
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 69 := 65
/-- The cell being filled with the sentinel. -/
abbrev fl : Fin 69 := 66
/-- The end of the reserved cells. -/
abbrev lim : Fin 69 := 67
/-- The first cell of the current row. -/
abbrev base : Fin 69 := 68

/-- Fill the cell `fl` with the sentinel. -/
def fillBody : Code .standard 69 := ram[ *fl ← vv; fl ← fl + one ]

/-- Fill `[fl, lim)` with the sentinel. -/
def fillLoop : Code .standard 69 := .loop (.lt fl lim) fillBody

/-- The sentinel, the orbit (`OrbitTransversalW`), and the output list (its length, and its
pointer cells filled with the sentinel). -/
def setup : Code .standard 69 := ram[
  one ← #1; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one;
  oPg ← pp; oNn ← mm; oBp ← bp; oFr ← frontier;
  ⟪OrbitTransversalW.program.rename (natBank (by norm_num))⟫; orb ← oRes; frontier ← oFr;
  n1 ← *orb; n2 ← *pl; t ← n1 * n2; res ← frontier; *res ← t; out1 ← res + one;
  lim ← out1 + t; frontier ← lim; fl ← out1; ⟪fillLoop⟫; ee ← #0 ]

/-- One orbit entry: the value of its program on the values of the generators of the stabilizer
(`SLPEvalPerm`), then the row of its products with the values of the next level (`PermRowW`). -/
def entry : Code .standard 69 := ram[
  a ← ee + ee; a ← a + ee; a ← orb + a; a ← a + one; a ← a + one; t ← *a;
  ePg ← pg; ePp ← t; eNn ← nn; eFr ← frontier;
  ⟪SLPEvalPerm.program.rename (natBank (by norm_num))⟫; v ← eRes; frontier ← eFr;
  base ← ee * n2; base ← out1 + base;
  rPv ← v; rPl ← pl; rFr ← frontier; rBase ← base; rN2 ← n2;
  ⟪PermRowW.program.rename (natBank (by norm_num))⟫; frontier ← rFr; ee ← ee + one ]

/-- All orbit entries. -/
def loop : Code .standard 69 := .loop (.lt ee n1) entry

/-- **One level of the values** (refines one level of `EltF.valsFrom`): the list
`orbitTransversal ps β` flat-mapped to the products `SLP.eval K x.2 * t` with the values `t` of the
next level. -/
def program : Code .standard 69 := ram[ ⟪setup⟫; ⟪loop⟫ ]

/-- The instruction bound of one orbit entry, for orbit degree `m`, value degree `n` and `k` values
of the next level (orbit programs have at most `2m` instructions). -/
def entryTime (m n k : ℕ) : ℕ := SLPEvalPerm.time n (2 * m) + PermRowW.time k n + 30

/-- The cells allocated by one orbit entry. -/
def entryAlloc (m n k : ℕ) : ℕ := SLPEvalPerm.alloc n (2 * m) + PermRowW.alloc k n

/-- **The instruction bound** for orbit degree `m`, `s` generators, value degree `n` and `k`
values of the next level. -/
def time (m s n k : ℕ) : ℕ :=
  OrbitTransversalW.time m s + 4 * (m * k) + m * (entryTime m n k + 2) + 50

/-- **The cells allocated.** -/
def alloc (m n k : ℕ) : ℕ := OrbitTransversalW.alloc m + 1 + m * k + m * entryAlloc m n k

/-- **The state after the setup** from `x`. -/
structure SetupPost (w : ℕ) (x : Data 69) {m n : ℕ} (ps : List (Equiv.Perm (Fin m))) (β : Fin m)
    (Lp : List (Equiv.Perm (Fin n))) (f RES : ℕ) (y : Data 69) : Prop where
  keep : ∀ i : Fin 69, 48 ≤ i.val → i.val ≤ 53 → y.regs i = x.regs i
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
  lo : f + 1 + 4 * m ≤ RES
  hi : RES ≤ f + OrbitTransversalW.alloc m

set_option maxHeartbeats 4000000 in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 69) {m n f : ℕ}
    {ps : List (Equiv.Perm (Fin m))} {β : Fin m} {Lp : List (Equiv.Perm (Fin n))}
    (hf : x.regs frontier = f) (hm : x.regs mm = m) (hb : x.regs bp = (β : ℕ))
    (hps : PermListAt w x.mem (x.regs pp) ps f) (hLp : PermListAt w x.mem (x.regs pl) Lp f)
    (hfit : Fits w (f + OrbitTransversalW.alloc m + 1 + m * Lp.length)) :
    ∃ y, ExecWithin w setup x y
        (OrbitTransversalW.time m ps.length + 4 * (m * Lp.length) + 40) ∧
      ∃ RES, SetupPost w x ps β Lp f RES y := by
  have hOl := length_orbitTransversal_le ps β
  have hn1n2 : (orbitTransversal ps β).length * Lp.length ≤ m * Lp.length :=
    Nat.mul_le_mul_right _ hOl
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + OrbitTransversalW.alloc m + 1 + m * Lp.length < 2 ^ w := hfit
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
  wram_exec [hsh, hV2, hm, hb, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (OrbitTransversalW.exec (x₁.comap (natBank (k := 47) (n := 69) (by norm_num)))
      (N := m) (S := ps) (β := β) (f := f)
      (by show x₁.regs oFr = f; subst hx₁; wram_simp)
      (by show x₁.regs oNn = m; subst hx₁; wram_simp)
      (by show x₁.regs oBp = (β : ℕ); subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs oPg) ps f; rw [em₁]; subst hx₁; wram_simp; exact hps)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hO₁, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs oRes = f := hres₁
  obtain ⟨RES, hRES⟩ : ∃ v, y₁.regs oFr = v := ⟨_, rfl⟩
  have hO₁' : OrbitListAt w y₁.mem f ps (orbitTransversal ps β) RES := by
    rw [← hRES]; exact hO₁
  have hlo₁' : f + 1 + 4 * m ≤ RES := by rw [← hRES]; exact hlo₁
  have hhi₁' : RES ≤ f + OrbitTransversalW.alloc m := by rw [← hRES]; exact hhi₁
  have k₁ : ∀ i : Fin 69, 47 ≤ i.val → y₁.regs i = x₁.regs i :=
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
  have r₃ : ∀ q : Fin 69, q ≠ fl → q ≠ ee → y₃.regs q = y₂.regs q := fun q h₁ _ => gregs q h₁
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
structure EntInv (w : ℕ) {m n : ℕ} (K : List (Equiv.Perm (Fin n))) (Ob : List (Fin m × SLP))
    (Lp : List (Equiv.Perm (Fin n))) (m₀ : ℕ → ℕ) (RES LIM A : ℕ) (y₀ : Data 69) (e : ℕ)
    (y : Data 69) : Prop where
  keep : ∀ i : Fin 69, 48 ≤ i.val → i ≠ t → i ≠ a → i ≠ v → i ≠ base → i ≠ frontier →
    i ≠ ee → y.regs i = y₀.regs i
  ee_eq : y.regs ee = e
  e_le : e ≤ Ob.length
  lo : LIM ≤ y.regs frontier
  hi : y.regs frontier ≤ LIM + e * A
  mem_lo : ∀ c < RES + 1, y.mem c = m₀ c
  recs : ∀ j (hj : j < (permLevel K Ob Lp).length), j < e * Lp.length →
    PermAt w y.mem (y.mem (RES + 1 + j)) (permLevel K Ob Lp)[j] (y.regs frontier)
  sent : ∀ j, e * Lp.length ≤ j → j < Ob.length * Lp.length → y.mem (RES + 1 + j) = 2 ^ w - 1

set_option maxHeartbeats 8000000 in
/-- **One orbit entry.** -/
theorem entry_step {w : ℕ} (hw : 2 ≤ w) {m n f RES PG PL : ℕ}
    {ps : List (Equiv.Perm (Fin m))} {β : Fin m} {K Lp : List (Equiv.Perm (Fin n))}
    {m₀ : ℕ → ℕ} {y₀ : Data 69}
    (hpg : y₀.regs pg = PG) (hnn : y₀.regs nn = n)
    (hpl : y₀.regs pl = PL) (horb : y₀.regs orb = f) (hn2 : y₀.regs n2 = Lp.length)
    (hout1 : y₀.regs out1 = RES + 1) (hone : y₀.regs one = 1)
    (hK : PermListAt w m₀ PG K f) (hLp : PermListAt w m₀ PL Lp f)
    (hO : OrbitListAt w m₀ f ps (orbitTransversal ps β) RES)
    (hfit : Fits w (RES + 1 + (orbitTransversal ps β).length * Lp.length +
      m * entryAlloc m n Lp.length))
    (y : Data 69)
    (hy : EntInv w K (orbitTransversal ps β) Lp m₀ RES
      (RES + 1 + (orbitTransversal ps β).length * Lp.length) (entryAlloc m n Lp.length) y₀
      (y.regs ee) y)
    (hlt : y.regs ee < (orbitTransversal ps β).length) :
    ∃ z, ExecWithin w entry y z (entryTime m n Lp.length) ∧
      EntInv w K (orbitTransversal ps β) Lp m₀ RES
        (RES + 1 + (orbitTransversal ps β).length * Lp.length) (entryAlloc m n Lp.length) y₀
        (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  set Ob := orbitTransversal ps β with hOdef
  obtain ⟨LIM, hLIM⟩ : ∃ v, v = RES + 1 + Ob.length * Lp.length := ⟨_, rfl⟩
  rw [← hLIM] at hy hfit ⊢
  have kp := hy.keep
  have ypg : y.regs pg = PG := by
    rw [kp pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpg]
  have ynn : y.regs nn = n := by
    rw [kp nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hnn]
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
  have hKf := hK.1
  have hLpf := hLp.1
  have hcell := hO.2.2 e hlt
  obtain ⟨P, hP⟩ : ∃ v, m₀ (f + 2 + 3 * e) = v := ⟨_, rfl⟩
  have hSLP : SLPAt m₀ P Ob[e].2 RES := by rw [← hP]; exact hcell.2.1
  have hPf := hSLP.2.1
  have hmP : y.mem (f + (e + e + e) + 1 + 1) = P := by
    rw [show f + (e + e + e) + 1 + 1 = f + 2 + 3 * e by omega, hy.mem_lo _ (by omega), hP]
  have hlenP : Ob[e].2.length ≤ 2 * m :=
    length_prog_orbitTransversal_le ps β _ (List.getElem_mem hlt)
  have hEA : entryAlloc m n Lp.length = SLPEvalPerm.alloc n (2 * m) +
      PermRowW.alloc Lp.length n := rfl
  have hSA : SLPEvalPerm.alloc n Ob[e].2.length ≤ SLPEvalPerm.alloc n (2 * m) := by
    unfold SLPEvalPerm.alloc
    have : Ob[e].2.length * (n + 1) ≤ 2 * m * (n + 1) := Nat.mul_le_mul_right _ hlenP
    omega
  have hST : SLPEvalPerm.time n Ob[e].2.length ≤ SLPEvalPerm.time n (2 * m) := by
    unfold SLPEvalPerm.time
    have : Ob[e].2.length * (SLPEvalPerm.bodyTime n + 2) ≤
        2 * m * (SLPEvalPerm.bodyTime n + 2) := Nat.mul_le_mul_right _ hlenP
    omega
  have hON : Ob.length ≤ m := length_orbitTransversal_le ps β
  have heA : (e + 1) * entryAlloc m n Lp.length ≤ m * entryAlloc m n Lp.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp : (e + 1) * entryAlloc m n Lp.length =
      e * entryAlloc m n Lp.length + entryAlloc m n Lp.length := by ring
  have hen2 : (e + 1) * Lp.length ≤ Ob.length * Lp.length := Nat.mul_le_mul_right _ hlt
  have hexp2 : (e + 1) * Lp.length = e * Lp.length + Lp.length := by ring
  have f₁ : Fits w (e + e) := hfit.of_le (by omega)
  have f₂ : Fits w (e + e + e) := hfit.of_le (by omega)
  have f₃ : Fits w (f + (e + e + e)) := hfit.of_le (by omega)
  have f₄ : Fits w (f + (e + e + e) + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (f + (e + e + e) + 1 + 1) := hfit.of_le (by omega)
  unfold entry
  wram_exec [he, yorb, yone, hmP, ypg, ynn, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 69, 48 ≤ r.val → r ≠ a → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ ePg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ ePp := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ eNn := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  have hK₁ : PermListAt w y₁.mem PG K F :=
    (hK.mono_mem fun c hc => by rw [em₁, hy.mem_lo c (by omega)]).mono (by omega)
  have hSLP₁ : SLPAt y₁.mem P Ob[e].2 F :=
    (hSLP.mono_mem fun c hc => by rw [em₁, hy.mem_lo c (by omega)]).mono (by omega)
  wram_call (SLPEvalPerm.exec hw (y₁.comap (natBank (k := 34) (n := 69) (by norm_num)))
      (N := n) (S := K) (P := Ob[e].2) (f := F)
      (by show y₁.regs eFr = F; subst hy₁; wram_simp)
      (by show y₁.regs eNn = n; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs ePg) K F
          rw [show y₁.regs ePg = PG by subst hy₁; wram_simp]; exact hK₁)
      (by show SLPAt y₁.mem (y₁.regs ePp) Ob[e].2 F
          rw [show y₁.regs ePp = P by subst hy₁; wram_simp]; exact hSLP₁)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hval₂, -, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨V, hV⟩ : ∃ v, y₂.regs eRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs eFr = v := ⟨_, rfl⟩
  have hval₂' : PermAt w y₂.mem V (SLP.eval K Ob[e].2) F₂ := by rw [← hV, ← hF₂]; exact hval₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + SLPEvalPerm.alloc n Ob[e].2.length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin 69, 48 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂ee : y₂.regs ee = e := by
    rw [k₂ ee (by decide), g₁ ee (by decide) (by decide) (by decide), he]
  have y₂n2 : y₂.regs n2 = Lp.length := by
    rw [k₂ n2 (by decide), g₁ n2 (by decide) (by decide) (by decide), yn2]
  have y₂out1 : y₂.regs out1 = RES + 1 := by
    rw [k₂ out1 (by decide), g₁ out1 (by decide) (by decide) (by decide), yout1]
  have y₂pl : y₂.regs pl = PL := by
    rw [k₂ pl (by decide), g₁ pl (by decide) (by decide) (by decide), ypl]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide), g₁ one (by decide) (by decide) (by decide), yone]
  have f₆ : Fits w (e * Lp.length) := hfit.of_le (by omega)
  have f₇ : Fits w (RES + 1 + e * Lp.length) := hfit.of_le (by omega)
  wram_exec [hV, hF₂, y₂ee, y₂n2, y₂out1, y₂pl]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 69, 48 ≤ r.val → r ≠ v → r ≠ base → r ≠ frontier →
      y₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ rPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ rPl := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ rFr := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ rBase := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ rN2 := Fin.ne_of_val_ne (by simp; omega)
    subst hy₃
    wram_simp
  have hLp₃ : PermListAt w y₃.mem PL Lp F₂ := by
    refine (hLp.mono_mem fun c hc => ?_).mono (by omega)
    rw [em₃, m₂ c (by omega), hy.mem_lo c (by omega)]
  have hsent₃ : ∀ j < Lp.length, y₃.mem (RES + 1 + e * Lp.length + j) = 2 ^ w - 1 := by
    intro j hj
    rw [em₃, m₂ _ (by omega), show RES + 1 + e * Lp.length + j = RES + 1 + (e * Lp.length + j)
      by omega]
    exact hy.sent _ (by omega) (by omega)
  have hMA : PermRowW.alloc Lp.length n ≤ entryAlloc m n Lp.length := by rw [hEA]; omega
  wram_call (PermRowW.exec (y₃.comap (natBank (k := 21) (n := 69) (by norm_num)))
      (n := n) (f := F₂) (B := RES + 1 + e * Lp.length) (v := SLP.eval K Ob[e].2)
      (Lp := Lp)
      (by show y₃.regs rFr = F₂; subst hy₃; wram_simp)
      (by show y₃.regs rBase = RES + 1 + e * Lp.length; subst hy₃; wram_simp)
      (by show y₃.regs rN2 = Lp.length; subst hy₃; wram_simp)
      (by show PermAt w y₃.mem (y₃.regs rPv) _ F₂
          rw [em₃, show y₃.regs rPv = V by subst hy₃; wram_simp]; exact hval₂')
      (by show PermListAt w y₃.mem (y₃.regs rPl) Lp F₂
          rw [show y₃.regs rPl = PL by subst hy₃; wram_simp]; exact hLp₃)
      (by omega) hsent₃ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hrow₄, hlo₄, hhi₄, hns₄, hout₄, -, -, -, -⟩,
      hframe₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs rFr = v := ⟨_, rfl⟩
  have hrow₄' : ∀ j (hj : j < Lp.length), PermAt w y₄.mem (y₄.mem (RES + 1 + e * Lp.length + j))
      (SLP.eval K Ob[e].2 * Lp[j]) F₄ := by rw [← hF₄]; exact hrow₄
  have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₂ + PermRowW.alloc Lp.length n := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ r : Fin 69, 48 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hframe₄ r (natBank_ne _ (by omega))
  have y₄ee : y₄.regs ee = e := by
    rw [k₄ ee (by decide), g₃ ee (by decide) (by decide) (by decide) (by decide), y₂ee]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by decide), g₃ one (by decide) (by decide) (by decide) (by decide), y₂one]
  have f₈ : Fits w (e + 1) := hfit.of_le (by omega)
  have fF₄ : Fits w F₄ := hfit.of_le (by omega)
  wram_exec [hF₄, y₄ee, y₄one]
  have hlen := length_permLevel K Ob Lp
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
      have h₁ : PermAt w y₃.mem (y.mem (RES + 1 + j)) (permLevel K Ob Lp)[j] F₂ :=
        (h₀.mono_mem fun c hc => by rw [em₃, m₂ c hc]).mono hlo₂'
      exact (permAt_keep_sent (hfit.of_le (by omega)) h₁ le_rfl hns₄).mono hlo₄'
    · -- the new row
      obtain ⟨j', rfl⟩ : ∃ j', j = e * Lp.length + j' := ⟨j - e * Lp.length, by omega⟩
      have hj'' : j' < Lp.length := by omega
      obtain ⟨hidx, hget⟩ := getElem_permLevel K Ob Lp hlt hj''
      rw [show RES + 1 + (e * Lp.length + j') = RES + 1 + e * Lp.length + j' by omega, hget]
      exact hrow₄' j' hj''
  · wram_simp
    rw [hout₄ _ (by omega) (Or.inr (by omega)), em₃, m₂ _ (by omega)]
    exact hy.sent j (by omega) hj₂

set_option maxHeartbeats 4000000 in
/-- **One level of the values.** For `w ≥ 2`, permutations `ps` of degree `m` at `pp`
(`PermListAt`), the values `K` of their programs and the values `L'` of the next level at `pg`,
`pl` (`PermListAt`, degree `n`), all below the frontier `f`, a point `β` in `bp`, `m` in `mm`, `n`
in `nn`, and `f + alloc m n |L'|` fitting a word, the program computes the orbit list
`orbitTransversal ps β` (`OrbitTransversalW`) and writes at the address left in `res` the list
`permLevel K (orbitTransversal ps β) L'` of the products `SLP.eval K x.2 * t` (`PermListAt`; the
values by `SLPEvalPerm`, the products by `PermRowW`), within `time m |ps| n |L'|` instructions. The
pointer cells of the result are filled with the sentinel first and each is written once. Memory
below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 69) {m n f : ℕ}
    {ps : List (Equiv.Perm (Fin m))} {β : Fin m} {K Lp : List (Equiv.Perm (Fin n))}
    (hf : x.regs frontier = f) (hm : x.regs mm = m) (hb : x.regs bp = (β : ℕ))
    (hnn : x.regs nn = n)
    (hps : PermListAt w x.mem (x.regs pp) ps f) (hK : PermListAt w x.mem (x.regs pg) K f)
    (hLp : PermListAt w x.mem (x.regs pl) Lp f)
    (hfit : Fits w (f + alloc m n Lp.length)) :
    ∃ y, ExecWithin w program x y (time m ps.length n Lp.length) ∧
      PermListAt w y.mem (y.regs res) (permLevel K (orbitTransversal ps β) Lp)
        (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc m n Lp.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pp = x.regs pp ∧ y.regs mm = m ∧
      y.regs bp = (β : ℕ) ∧ y.regs pg = x.regs pg ∧ y.regs nn = n ∧
      y.regs pl = x.regs pl := by
  have hal : alloc m n Lp.length = OrbitTransversalW.alloc m + 1 + m * Lp.length +
      m * entryAlloc m n Lp.length := rfl
  obtain ⟨y₀, hy₀, RES, hS⟩ := setup_exec hw x hf hm hb hps hLp (hfit.of_le (by omega))
  have hON : (orbitTransversal ps β).length ≤ m := length_orbitTransversal_le ps β
  have hONL : (orbitTransversal ps β).length * Lp.length ≤ m * Lp.length :=
    Nat.mul_le_mul_right _ hON
  have hlo := hS.lo
  have hhi := hS.hi
  have hk : ∀ i : Fin 69, 48 ≤ i.val → i.val ≤ 53 → y₀.regs i = x.regs i := hS.keep
  have hK₀ : PermListAt w y₀.mem (x.regs pg) K f := hK.mono_mem hS.mem_lt
  have hLp₀ : PermListAt w y₀.mem (x.regs pl) Lp f := hLp.mono_mem hS.mem_lt
  have hI₀ : EntInv w K (orbitTransversal ps β) Lp y₀.mem RES
      (RES + 1 + (orbitTransversal ps β).length * Lp.length) (entryAlloc m n Lp.length) y₀
      (y₀.regs ee) y₀ := by
    rw [hS.ee_eq]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, hS.ee_eq, Nat.zero_le _, by rw [hS.fr_eq],
      by rw [hS.fr_eq]; omega, fun _ _ => rfl, fun j _ hj => absurd hj (by simp),
      fun j _ hj => hS.sent j hj⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := ee) (limit := n1)
    (body := entry) (N := (orbitTransversal ps β).length) (T := entryTime m n Lp.length)
    (EntInv w K (orbitTransversal ps β) Lp y₀.mem RES
      (RES + 1 + (orbitTransversal ps β).length * Lp.length) (entryAlloc m n Lp.length) y₀)
    (fun y hy => by
      rw [hy.keep n1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hS.n1_eq])
    (fun y hy hlt => entry_step hw (hk pg (by decide) (by decide))
      (by rw [hk nn (by decide) (by decide), hnn])
      (hk pl (by decide) (by decide)) hS.orb_eq hS.n2_eq hS.out1_eq hS.one_eq hK₀ hLp₀
      hS.orbit (hfit.of_le (by omega)) y hy hlt)
    (by rw [hS.ee_eq]; exact Nat.zero_le _) hI₀
  rw [hS.ee_eq, Nat.sub_zero] at hy₁
  have kp := hI₁.keep
  have hlen := length_permLevel K (orbitTransversal ps β) Lp
  have hNE : (orbitTransversal ps β).length * entryAlloc m n Lp.length ≤
      m * entryAlloc m n Lp.length := Nat.mul_le_mul_right _ hON
  have hNT : (orbitTransversal ps β).length * (entryTime m n Lp.length + 2) ≤
      m * (entryTime m n Lp.length + 2) := Nat.mul_le_mul_right _ hON
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.of_execWithin hy₁ ?_
  have y₁res : y₁.regs res = RES := by
    rw [kp res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hS.res_eq]
  refine ⟨by unfold time; omega, ⟨?_, ?_, fun j hj => ?_⟩, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [y₁res, hlen]; have := hI₁.lo; omega
  · rw [y₁res, hI₁.mem_lo RES (by omega), hS.len, hlen]
  · rw [y₁res]
    exact hI₁.recs j hj (by rw [hlen] at hj; exact hj)
  · rw [y₁res]; omega
  · have := hI₁.hi; omega
  · rw [hI₁.mem_lo c (by omega), hS.mem_lt c hc]
  · rw [kp pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk pp (by decide) (by decide)]
  · rw [kp mm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk mm (by decide) (by decide), hm]
  · rw [kp bp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk bp (by decide) (by decide), hb]
  · rw [kp pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk pg (by decide) (by decide)]
  · rw [kp nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk nn (by decide) (by decide), hnn]
  · rw [kp pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk pl (by decide) (by decide)]

/-- **One level of the values on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 69 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {m n f : ℕ} {ps : List (Equiv.Perm (Fin m))} {β : Fin m}
    {K Lp : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hm : x.regs (gr mm) = m) (hb : x.regs (gr bp) = (β : ℕ))
    (hnn : x.regs (gr nn) = n)
    (hps : PermListAt w x.mem (x.regs (gr pp)) ps f)
    (hK : PermListAt w x.mem (x.regs (gr pg)) K f)
    (hLp : PermListAt w x.mem (x.regs (gr pl)) Lp f)
    (hfit : Fits w (f + alloc m n Lp.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time m ps.length n Lp.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (permLevel K (orbitTransversal ps β) Lp)
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc m n Lp.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pp) = x.regs (gr pp) ∧ y.regs (gr mm) = m ∧
      y.regs (gr bp) = (β : ℕ) ∧ y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr nn) = n ∧
      y.regs (gr pl) = x.regs (gr pl) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hm hb hnn hps hK hLp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end PermLevelW

/-! ### `GatherW` on lists of permutations -/

namespace PermGatherW

open RadicalRemovalW.GatherW

/-- The invariant of `GatherW` after `k` indices (on lists of permutations). -/
def Inv (l : List ℕ) (m₀ : ℕ → ℕ) (f PV PI : ℕ) (k : ℕ) (y : Data 16) : Prop :=
  y.regs pv = PV ∧ y.regs pi = PI ∧ y.regs n = l.length ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs res1 = f + 1 ∧ y.regs frontier = f + 1 + l.length ∧
    y.mem f = l.length ∧ (∀ c < f, y.mem c = m₀ c) ∧
    ∀ j < k, y.mem (f + 1 + j) = m₀ (PV + 1 + l.getD j 0)

/-- **The values with the given indices** (`GatherW` on lists of permutations). With values `V` at
`pv` (`PermListAt`) and indices `l` at `pi` (a word array, `|l|` in `n`), all below the frontier
`f`, every index below `|V|`, and `f + 1 + |l|` fitting a word, `GatherW.program` writes the list
`l.map fun i => V.getD i 1` at `f` (`PermListAt`, sharing the permutations of `V`), within
`10 |l| + 10` instructions; the frontier ends at `f + 1 + |l|`. Memory below `f` and the registers
`pv`, `pi`, `n` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {N f : ℕ} {V : List (Equiv.Perm (Fin N))} {l : List ℕ}
    (hf : x.regs frontier = f) (hV : PermListAt w x.mem (x.regs pv) V f)
    (hl : WordsAt x.mem (x.regs pi) l f) (hn : x.regs n = l.length)
    (hlt : ∀ i ∈ l, i < V.length) (hfit : Fits w (f + 1 + l.length)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (l.map fun i => V.getD i 1) (y.regs frontier) ∧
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
  have hI₁ : Inv l x.mem f PV PI (y₁.regs kk) y₁ := by
    rw [hkk₁]
    subst hy₁
    refine ⟨by wram_simp [hPV], by wram_simp [hPI], by wram_simp [hn], by wram_simp [hf],
      by wram_simp, by wram_simp [hf], by wram_simp [hf], ?_, fun c hc => ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · simp only [Data.set_mem_apply, Data.write_mem_self]
    · simp only [Data.set_mem_apply, Data.write_mem_of_ne (show c ≠ f by omega)]
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, -, -, g₇, glen, gmem, gcell⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := kk) (limit := n) (body := body) (N := l.length)
      (T := 8) (Inv l x.mem f PV PI)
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

end PermGatherW

/-! ### `ValsW`: the values of the elements along the chain -/

namespace ValsW

open Algorithm.PermGroup Algorithm.RadicalRemoval RadicalRemovalW PStabF EltF

variable {O : MembershipOracle}

/-- The bank of the routines: register `j` is register `24 + j`. -/
def vbank (C : MembershipCode O) {k : ℕ} (hk : k ≤ (16 + (110 + OrderW.bk C))) (j : Fin k) : Fin (24 + (16 + (110 + OrderW.bk C))) :=
  ⟨24 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem vbank_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ (16 + (110 + OrderW.bk C))) :
    (vbank C hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [vbank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers. -/
theorem vbank_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ (16 + (110 + OrderW.bk C))) (j : Fin k)
    (i : Fin (24 + (16 + (110 + OrderW.bk C)))) (hi : i.val < 24) : vbank C hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [vbank] at this
  omega

theorem h34 (C : MembershipCode O) : 34 ≤ (16 + (110 + OrderW.bk C)) := by omega
theorem h16 (C : MembershipCode O) : 16 ≤ (16 + (110 + OrderW.bk C)) := by omega
theorem h12 (C : MembershipCode O) : 12 ≤ (16 + (110 + OrderW.bk C)) := by omega
theorem h69 (C : MembershipCode O) : 69 ≤ (16 + (110 + OrderW.bk C)) := by omega

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `Sc` of the chain (`PermListAt`, degree `m`; preserved). -/
abbrev pSc : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨0, by omega⟩
/-- Input: the list `T` on which the programs are evaluated (`PermListAt`, degree `n`;
preserved). -/
abbrev pT : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨1, by omega⟩
/-- Input: the degree `m` (preserved). -/
abbrev mm : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨2, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨3, by omega⟩
/-- Input: the points (a word array; preserved). -/
abbrev pts : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨4, by omega⟩
/-- Input: the number of points (preserved). -/
abbrev np : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨5, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨6, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨7, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨8, by omega⟩
/-- Output: the values (`PermListAt`). -/
abbrev res : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨9, by omega⟩
/-- The last state of the chain. -/
abbrev stF : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨10, by omega⟩
/-- The values on `T` of the shared program. -/
abbrev pV : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨11, by omega⟩
/-- The values of the current level. -/
abbrev pL : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨12, by omega⟩
/-- Loop index. -/
abbrev ii : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨13, by omega⟩
/-- The current level `np - 1 - ii`. -/
abbrev kk : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨14, by omega⟩
/-- The state of the current level. -/
abbrev st : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨15, by omega⟩
/-- The values of the generators of the current level. -/
abbrev pK : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨16, by omega⟩
/-- Scratch. -/
abbrev t : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev a : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨18, by omega⟩
/-- Constant one. -/
abbrev one : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨19, by omega⟩
/-- Constant two. -/
abbrev two : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨20, by omega⟩
/-- Bank register `PStabW.pS`. -/
abbrev cPS : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨24, by omega⟩
/-- Bank register `PStabW.nn`. -/
abbrev cNn : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨25, by omega⟩
/-- Bank register `PStabW.beta`. -/
abbrev cBeta : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨26, by omega⟩
/-- Bank register `PStabW.half`. -/
abbrev cHalf : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨27, by omega⟩
/-- Bank register `PStabW.frontier`. -/
abbrev cFr : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨28, by omega⟩
/-- Bank register `PStabW.res`. -/
abbrev cRes : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨29, by omega⟩
/-- Bank register `PStabW.pts`. -/
abbrev cPts : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨30, by omega⟩
/-- Bank register `PStabW.np`. -/
abbrev cNp : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨31, by omega⟩
/-- Bank register `SLPEvalPerm.pg`. -/
abbrev ePg : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨36, by omega⟩
/-- Bank register `SLPEvalPerm.pp`. -/
abbrev ePp : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨37, by omega⟩
/-- Bank register `SLPEvalPerm.nn`. -/
abbrev eNn : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨38, by omega⟩
/-- Bank register `SLPEvalPerm.frontier`. -/
abbrev eFr : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨39, by omega⟩
/-- Bank register `SLPEvalPerm.resv`. -/
abbrev eResv : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨41, by omega⟩
/-- Bank register `GatherW.pv`. -/
abbrev hPv : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨24, by omega⟩
/-- Bank register `GatherW.pi`. -/
abbrev hPi : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨25, by omega⟩
/-- Bank register `GatherW.n`. -/
abbrev hN : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨26, by omega⟩
/-- Bank register `GatherW.frontier`. -/
abbrev hFr : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨27, by omega⟩
/-- Bank register `GatherW.res`. -/
abbrev hRes : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨28, by omega⟩
/-- Bank register `PermOne.frontier`. -/
abbrev oFr : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨26, by omega⟩
/-- Bank register `PermOne.res`. -/
abbrev oRes : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨27, by omega⟩
/-- Bank register `PermOne.n`. -/
abbrev oN : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨28, by omega⟩
/-- Bank register `PermLevelW.pp`. -/
abbrev lPp : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨72, by omega⟩
/-- Bank register `PermLevelW.mm`. -/
abbrev lMm : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨73, by omega⟩
/-- Bank register `PermLevelW.bp`. -/
abbrev lBp : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨74, by omega⟩
/-- Bank register `PermLevelW.pg`. -/
abbrev lPg : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨75, by omega⟩
/-- Bank register `PermLevelW.nn`. -/
abbrev lNn : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨76, by omega⟩
/-- Bank register `PermLevelW.pl`. -/
abbrev lPl : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨77, by omega⟩
/-- Bank register `PermLevelW.frontier`. -/
abbrev lFr : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨78, by omega⟩
/-- Bank register `PermLevelW.res`. -/
abbrev lRes : Fin (24 + (16 + (110 + OrderW.bk C))) := ⟨79, by omega⟩

end Regs

/-- The front: the chain through all points (`PStabW`), the values on `T` of its shared program
(`SLPEvalPerm`), and the list `[1]` (`PermOne`). -/
def front (C : MembershipCode O) : Code .standard (24 + (16 + (110 + OrderW.bk C))) := ram[
  one ← #1; two ← #2;
  cPS ← pSc; cNn ← mm; cBeta ← beta; cHalf ← half; cFr ← frontier; cPts ← pts; cNp ← np;
  ⟪(PStabW.program C).rename (vbank C le_rfl)⟫; stF ← cRes; frontier ← cFr;
  t ← *stF; ePg ← pT; ePp ← t; eNn ← nn; eFr ← frontier;
  ⟪SLPEvalPerm.program.rename (vbank C (h34 C))⟫; pV ← eResv; frontier ← eFr;
  oN ← nn; oFr ← frontier; ⟪PermOne.program.rename (vbank C (h12 C))⟫; t ← oRes;
  frontier ← oFr; pL ← frontier; *pL ← one; a ← pL + one; *a ← t; frontier ← a + one;
  ii ← #0 ]

/-- One level `k = np - 1 - ii`, from the last to the first: the chain through the first `k`
points (`PStabW`), the values of its generators (`GatherW`), and the level (`PermLevelW`). -/
def level (C : MembershipCode O) : Code .standard (24 + (16 + (110 + OrderW.bk C))) := ram[
  kk ← np - ii; kk ← kk - one;
  cPS ← pSc; cNn ← mm; cBeta ← beta; cHalf ← half; cFr ← frontier; cPts ← pts; cNp ← kk;
  ⟪(PStabW.program C).rename (vbank C le_rfl)⟫; st ← cRes; frontier ← cFr;
  t ← st + two; t ← *t; a ← st + one; a ← *a; a ← *a;
  hPv ← pV; hPi ← t; hN ← a; hFr ← frontier; ⟪GatherW.program.rename (vbank C (h16 C))⟫;
  pK ← hRes; frontier ← hFr;
  a ← st + one; a ← *a; t ← pts + kk; t ← *t;
  lPp ← a; lMm ← mm; lBp ← t; lPg ← pK; lNn ← nn; lPl ← pL; lFr ← frontier;
  ⟪PermLevelW.program.rename (vbank C (h69 C))⟫; pL ← lRes; frontier ← lFr; ii ← ii + one ]

/-- All levels. -/
def loop (C : MembershipCode O) : Code .standard (24 + (16 + (110 + OrderW.bk C))) := .loop (.lt ii np) (level C)

/-- **The values on `T` of the coset representatives along the chain through `pts`** (refines
`EltF.valsFrom O Sc T [] pts`, hence `(cosetProgs O Sc [] pts).map (SLP.eval T)`). -/
def program (C : MembershipCode O) : Code .standard (24 + (16 + (110 + OrderW.bk C))) := ram[
  ⟪front C⟫; ⟪loop C⟫; res ← pL ]

/-- The instruction bound of the front, for degree `m`, `s` generators, value degree `n` and `np`
points. -/
def frontTime (C : MembershipCode O) (m s n np : ℕ) : ℕ :=
  PStabW.time C m s np + SLPEvalPerm.time n (PStabW.wordBound m s np) + PermOne.time n + 40

/-- The cells allocated by the front. -/
def frontAlloc (C : MembershipCode O) (m s n np : ℕ) : ℕ :=
  PStabW.alloc C m s np + SLPEvalPerm.alloc n (PStabW.wordBound m s np) + PermOne.alloc n + 2

/-- The instruction bound of one level, for at most `M` values per level. -/
def levelTime (C : MembershipCode O) (m s n M np : ℕ) : ℕ :=
  PStabW.time C m s np + GatherW.time (m * m) + PermLevelW.time m (m * m) n M + 60

/-- The cells allocated by one level. -/
def levelAlloc (C : MembershipCode O) (m s n M np : ℕ) : ℕ :=
  PStabW.alloc C m s np + (1 + m * m) + PermLevelW.alloc m n M

/-- **The instruction bound**, for degree `m`, `s` generators, value degree `n`, at most `M`
values per level, and `np` points. -/
def time (C : MembershipCode O) (m s n M np : ℕ) : ℕ :=
  frontTime C m s n np + np * (levelTime C m s n M np + 2) + 10

/-- **The cells allocated.** -/
def alloc (C : MembershipCode O) (m s n M np : ℕ) : ℕ :=
  frontAlloc C m s n np + np * levelAlloc C m s n M np

/-- `PermLevelW.time` is monotone in the number of generators and of values. -/
theorem levelW_time_mono {m s s' n k k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') :
    PermLevelW.time m s n k ≤ PermLevelW.time m s' n k' := by
  unfold PermLevelW.time PermLevelW.entryTime PermRowW.time OrbitTransversalW.time
  have h1 := Nat.mul_le_mul_left (m * (49 * m + 111)) hs
  have h2 := Nat.mul_le_mul_left m hk
  have h3 := Nat.mul_le_mul_right (PermRowW.bodyTime n + 2) hk
  have h4 := Nat.mul_le_mul_left m (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right h3 6) (SLPEvalPerm.time n (2 * m))) 30) 2)
  have e1 : m * s * (49 * m + 111) = m * (49 * m + 111) * s := by ring
  have e2 : m * s' * (49 * m + 111) = m * (49 * m + 111) * s' := by ring
  omega

/-- `PermLevelW.alloc` is monotone in the number of values. -/
theorem levelW_alloc_mono {m n k k' : ℕ} (hk : k ≤ k') :
    PermLevelW.alloc m n k ≤ PermLevelW.alloc m n k' := by
  unfold PermLevelW.alloc PermLevelW.entryAlloc PermRowW.alloc
  have h2 := Nat.mul_le_mul_left m hk
  have h3 := Nat.mul_le_mul_right (PermMul.alloc n) hk
  have h4 := Nat.mul_le_mul_left m (Nat.add_le_add_left h3 (SLPEvalPerm.alloc n (2 * m)))
  omega

/-- **The state after the front** from `x` (initial frontier `f`). -/
structure FrontPost (C : MembershipCode O) (w : ℕ) (x : Data (24 + (16 + (110 + OrderW.bk C)))) {m n : ℕ}
    (Sc : List (Equiv.Perm (Fin m))) (T : List (Equiv.Perm (Fin n))) (pts' : List (Fin m))
    (f : ℕ) (y : Data (24 + (16 + (110 + OrderW.bk C)))) : Prop where
  keep : ∀ i : Fin (24 + (16 + (110 + OrderW.bk C))), i.val < 8 → y.regs i = x.regs i
  one_eq : y.regs one = 1
  two_eq : y.regs two = 2
  ii_eq : y.regs ii = 0
  vals : PermListAt w y.mem (y.regs pV) (SLP.values T (pstabChain O Sc pts').prog)
    (y.regs frontier)
  one_list : PermListAt w y.mem (y.regs pL) [(1 : Equiv.Perm (Fin n))] (y.regs frontier)
  pL_ge : f ≤ y.regs pL
  lo : f ≤ y.regs frontier
  hi : y.regs frontier ≤ f + frontAlloc C m Sc.length n pts'.length
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 16000000 in
/-- **The front.** -/
theorem front_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (24 + (16 + (110 + OrderW.bk C))))
    {m n f P : ℕ} {Sc : List (Equiv.Perm (Fin m))} {T : List (Equiv.Perm (Fin n))}
    {pts' : List (Fin m)}
    (hf : x.regs frontier = f) (hmm : x.regs mm = m) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hSc : PermListAt w x.mem (x.regs pSc) Sc f) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hpts : x.regs pts = P) (hnp : x.regs np = pts'.length)
    (hP : WordsAt x.mem P (pts'.map Fin.val) f)
    (hfit : Fits w (f + frontAlloc C m Sc.length n pts'.length)) :
    ∃ y, ExecWithin w (front C) x y (frontTime C m Sc.length n pts'.length) ∧
      FrontPost C w x Sc T pts' f y := by
  have hal : frontAlloc C m Sc.length n pts'.length = PStabW.alloc C m Sc.length pts'.length +
      SLPEvalPerm.alloc n (PStabW.wordBound m Sc.length pts'.length) + PermOne.alloc n + 2 := rfl
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h1 : Fits w 1 := h2.of_le (by omega)
  unfold front
  wram_exec [hf, hmm, hbeta, hhalf, hpts, hnp]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → r ≠ one → r ≠ two →
      x₁.regs r = x.regs r := by
    intro r hr h₁' h₂'
    have n₁ : r ≠ cPS := Fin.ne_of_val_ne (by show r.val ≠ 24; omega)
    have n₂ : r ≠ cNn := Fin.ne_of_val_ne (by show r.val ≠ 25; omega)
    have n₃ : r ≠ cBeta := Fin.ne_of_val_ne (by show r.val ≠ 26; omega)
    have n₄ : r ≠ cHalf := Fin.ne_of_val_ne (by show r.val ≠ 27; omega)
    have n₅ : r ≠ cFr := Fin.ne_of_val_ne (by show r.val ≠ 28; omega)
    have n₆ : r ≠ cPts := Fin.ne_of_val_ne (by show r.val ≠ 30; omega)
    have n₇ : r ≠ cNp := Fin.ne_of_val_ne (by show r.val ≠ 31; omega)
    subst hx₁
    wram_simp
  -- the chain through all points
  wram_call (PStabW.exec C hw (x₁.comap (vbank C le_rfl)) (N := m) (f := f) (P := P)
      (S := Sc) (βs := pts')
      (by show x₁.regs cFr = f; subst hx₁; wram_simp)
      (by show x₁.regs cNn = m; subst hx₁; wram_simp)
      (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs cPS) Sc f
          rw [em₁, show x₁.regs cPS = x.regs pSc by subst hx₁; wram_simp]; exact hSc)
      (by show x₁.regs cPts = P; subst hx₁; wram_simp)
      (by show x₁.regs cNp = pts'.length; subst hx₁; wram_simp)
      (by show WordsAt x₁.mem P _ f; rw [em₁]; exact hP)
      (hfit.of_le (by omega)))
    renamed (vbank_injective C le_rfl) with y₁ ⟨⟨hst₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩,
      hout₁⟩
  obtain ⟨SF, hSF⟩ : ∃ v, y₁.regs cRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFr = v := ⟨_, rfl⟩
  have hst₁' : StabChainAt w y₁.mem SF (pstabChain O Sc pts') F₁ := by
    rw [← hSF, ← hF₁]; exact hst₁
  have hlo₁' : f ≤ SF := by rw [← hSF]; exact hlo₁
  have hhi₁' : F₁ ≤ f + PStabW.alloc C m Sc.length pts'.length := by
    rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => vbank_ne C le_rfl q r hr
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hSF3 := hst₁'.1
  have y₁pT : y₁.regs pT = x.regs pT := by
    rw [k₁ pT (by simp), g₁ pT (by simp) (by simp) (by simp)]
  have y₁nn : y₁.regs nn = n := by
    rw [k₁ nn (by simp), g₁ nn (by simp) (by simp) (by simp), hnn]
  -- the program of the last state, and its length
  have hprog := hst₁'.2.1
  have hprogf := hprog.2.1
  have hplen : (pstabChain O Sc pts').prog.length ≤ PStabW.wordBound m Sc.length pts'.length := by
    have h1' := length_le_slpWords (pstabChain O Sc pts').prog
    have h2' := RemRadF.words_pstabChain_le O Sc pts'
    unfold PStabW.wordBound
    omega
  have hSA : SLPEvalPerm.alloc n (pstabChain O Sc pts').prog.length ≤
      SLPEvalPerm.alloc n (PStabW.wordBound m Sc.length pts'.length) := by
    unfold SLPEvalPerm.alloc
    have := Nat.mul_le_mul_right (n + 1) hplen
    omega
  have hST : SLPEvalPerm.time n (pstabChain O Sc pts').prog.length ≤
      SLPEvalPerm.time n (PStabW.wordBound m Sc.length pts'.length) := by
    unfold SLPEvalPerm.time
    have := Nat.mul_le_mul_right (SLPEvalPerm.bodyTime n + 2) hplen
    omega
  have hTf := hT.1
  wram_exec [hSF, hF₁, y₁pT, y₁nn]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₁.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → r ≠ stF → r ≠ frontier →
      r ≠ t → x₃.regs r = y₁.regs r := by
    intro r hr h₁' h₂' h₃'
    have n₁ : r ≠ ePg := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₂ : r ≠ ePp := Fin.ne_of_val_ne (by show r.val ≠ 37; omega)
    have n₃ : r ≠ eNn := Fin.ne_of_val_ne (by show r.val ≠ 38; omega)
    have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by show r.val ≠ 39; omega)
    subst hx₃
    wram_simp
  -- the values of the shared program
  wram_call (SLPEvalPerm.exec hw (x₃.comap (vbank C (h34 C))) (N := n) (S := T)
      (P := (pstabChain O Sc pts').prog) (f := F₁)
      (by show x₃.regs eFr = F₁; subst hx₃; wram_simp)
      (by show x₃.regs eNn = n; subst hx₃; wram_simp)
      (by show PermListAt w x₃.mem (x₃.regs ePg) T F₁
          rw [em₃, show x₃.regs ePg = x.regs pT by subst hx₃; wram_simp]
          exact (hT.mono_mem m₁).mono (by omega))
      (by show SLPAt x₃.mem (x₃.regs ePp) _ F₁
          rw [em₃, show x₃.regs ePp = y₁.mem SF by subst hx₃; wram_simp]
          exact hprog)
      (hfit.of_le (by omega)))
    renamed (vbank_injective C (h34 C)) with y₃ ⟨⟨-, hV₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  obtain ⟨PV, hPV⟩ : ∃ v, y₃.regs eResv = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs eFr = v := ⟨_, rfl⟩
  have hV₃' : PermListAt w y₃.mem PV (SLP.values T (pstabChain O Sc pts').prog) F₃ := by
    rw [← hPV, ← hF₃]; exact hV₃
  have hlo₃' : F₁ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₁ + SLPEvalPerm.alloc n (pstabChain O Sc pts').prog.length := by
    rw [← hF₃]; exact hhi₃
  have k₃ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r fun q => vbank_ne C (h34 C) q r hr
  have m₃ : ∀ c < F₁, y₃.mem c = y₁.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have y₃two : y₃.regs two = 2 := by
    rw [k₃ two (by simp), g₃ two (by simp) (by simp) (by simp) (by simp), k₁ two (by simp)]
    subst hx₁; wram_simp
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by simp), g₃ one (by simp) (by simp) (by simp) (by simp), k₁ one (by simp)]
    subst hx₁; wram_simp
  have y₃nn : y₃.regs nn = n := by
    rw [k₃ nn (by simp), g₃ nn (by simp) (by simp) (by simp) (by simp), y₁nn]
  wram_exec [hPV, hF₃, y₃nn]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₃.mem := by subst hx₅; rfl
  have g₅ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → r ≠ pV → r ≠ frontier →
      x₅.regs r = y₃.regs r := by
    intro r hr h₁' h₂'
    have n₁ : r ≠ oN := Fin.ne_of_val_ne (by show r.val ≠ 28; omega)
    have n₂ : r ≠ oFr := Fin.ne_of_val_ne (by show r.val ≠ 26; omega)
    subst hx₅
    wram_simp
  -- the identity
  wram_call (PermOne.exec (x₅.comap (vbank C (h12 C))) (N := n) (f := F₃)
      (by show x₅.regs oFr = F₃; subst hx₅; wram_simp)
      (by show x₅.regs oN = n; subst hx₅; wram_simp)
      (hfit.of_le (by omega)))
    renamed (vbank_injective C (h12 C)) with y₅ ⟨⟨hres₅, hI₅, hhi₅, hmem₅, -⟩, hout₅⟩
  have hres₅' : y₅.regs oRes = F₃ := hres₅
  obtain ⟨F₅, hF₅⟩ : ∃ v, y₅.regs oFr = v := ⟨_, rfl⟩
  have hI₅' : PermAt w y₅.mem F₃ (1 : Equiv.Perm (Fin n)) F₅ := by rw [← hF₅]; exact hI₅
  have hhi₅' : F₅ ≤ F₃ + PermOne.alloc n := by rw [← hF₅]; exact hhi₅
  have hlo₅' := hI₅'.1
  have k₅ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → y₅.regs r = x₅.regs r :=
    fun r hr => hout₅ r fun q => vbank_ne C (h12 C) q r hr
  have m₅ : ∀ c < F₃, y₅.mem c = y₃.mem c := fun c hc => by rw [hmem₅ c hc, em₅]
  have y₅one : y₅.regs one = 1 := by
    rw [k₅ one (by simp), g₅ one (by simp) (by simp) (by simp), y₃one]
  have hPOA : PermOne.alloc n = n + 1 := rfl
  have fF5 : Fits w (F₅ + 1 + 1) := hfit.of_le (by omega)
  have fF5' : Fits w (F₅ + 1) := hfit.of_le (by omega)
  wram_exec [hres₅', hF₅, y₅one]
  have hfin : ∀ c, c < F₅ → (Function.update (Function.update y₅.mem F₅ 1) (F₅ + 1) F₃) c =
      y₅.mem c := fun c hc => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨by unfold frontTime; omega, ⟨fun i hi => ?_, ?_, ?_, by wram_simp,
    ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₅ i (by omega), g₅ i (by omega) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)),
      k₃ i (by omega), g₃ i (by omega) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      k₁ i (by omega),
      g₁ i (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
  · wram_simp [y₅one]
  · wram_simp
    rw [k₅ two (by simp), g₅ two (by simp) (by simp) (by simp), y₃two]
  · wram_simp
    rw [k₅ pV (by simp)]
    subst hx₅
    wram_simp
    refine (hV₃'.mono_mem fun c hc => ?_).mono (by omega)
    rw [hfin c (by omega), m₅ c (by omega)]
  · wram_simp
    refine ⟨by simp, by rw [Function.update_of_ne (by omega), Function.update_self]; rfl,
      fun k hk => ?_⟩
    simp only [List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [show F₅ + 1 + 0 = F₅ + 1 by omega, Function.update_self]
    refine (hI₅'.mono_mem fun c hc => ?_).mono (by omega)
    exact hfin c hc
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hal]
    omega
  · wram_simp
    rw [m₅ c (by omega), m₃ c (by omega)]
    exact m₁ c hc

/-- **The invariant of the levels** after `i` levels (the values after the first `|pts| - i`
points), from the state `y₀` after the front (frontier `F₀`). -/
structure LvInv (C : MembershipCode O) (w : ℕ) {m n : ℕ} (Sc : List (Equiv.Perm (Fin m)))
    (T : List (Equiv.Perm (Fin n))) (pts' : List (Fin m)) (f F₀ A : ℕ)
    (y₀ : Data (24 + (16 + (110 + OrderW.bk C)))) (i : ℕ) (y : Data (24 + (16 + (110 + OrderW.bk C)))) : Prop where
  keep : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → r ≠ kk → r ≠ st → r ≠ pK → r ≠ t → r ≠ a → r ≠ pL →
    r ≠ frontier → r ≠ ii → y.regs r = y₀.regs r
  ii_eq : y.regs ii = i
  i_le : i ≤ pts'.length
  vals : PermListAt w y.mem (y.regs pL) (valsFrom O Sc T
    (pts'.take (pts'.length - i)) (pts'.drop (pts'.length - i))) (y.regs frontier)
  pL_ge : f ≤ y.regs pL
  lo : F₀ ≤ y.regs frontier
  hi : y.regs frontier ≤ F₀ + i * A
  mem_lo : ∀ c < F₀, y.mem c = y₀.mem c

set_option maxHeartbeats 16000000 in
/-- **One level.** -/
theorem level_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {m n M f F₀ P PV : ℕ}
    {Sc : List (Equiv.Perm (Fin m))} {T : List (Equiv.Perm (Fin n))} {pts' : List (Fin m)}
    {y₀ : Data (24 + (16 + (110 + OrderW.bk C)))}
    (hpSc : PermListAt w y₀.mem (y₀.regs pSc) Sc f) (hmm : y₀.regs mm = m)
    (hnn : y₀.regs nn = n)
    (hpts : y₀.regs pts = P) (hnp : y₀.regs np = pts'.length)
    (hP : WordsAt y₀.mem P (pts'.map Fin.val) f)
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hpV : y₀.regs pV = PV)
    (hV : PermListAt w y₀.mem PV (SLP.values T (pstabChain O Sc pts').prog) F₀)
    (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2) (hfF₀ : f ≤ F₀)
    (hM : (valsFrom O Sc T [] pts').length ≤ M)
    (hfit : Fits w (F₀ + pts'.length * levelAlloc C m Sc.length n M pts'.length))
    (y : Data (24 + (16 + (110 + OrderW.bk C))))
    (hy : LvInv C w Sc T pts' f F₀ (levelAlloc C m Sc.length n M pts'.length) y₀ (y.regs ii) y)
    (hlt : y.regs ii < pts'.length) :
    ∃ z, ExecWithin w (level C) y z (levelTime C m Sc.length n M pts'.length) ∧
      LvInv C w Sc T pts' f F₀ (levelAlloc C m Sc.length n M pts'.length) y₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = pts'.length - 1 - i := ⟨_, rfl⟩
  have hkl : k < pts'.length := by omega
  have hk1 : pts'.length - i = k + 1 := by omega
  have hk2 : pts'.length - (i + 1) = k := by omega
  have kp := hy.keep
  have yr : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → r ≠ kk → r ≠ st → r ≠ pK →
      r ≠ t → r ≠ a → r ≠ pL → r ≠ frontier → r ≠ ii → y.regs r = y₀.regs r := kp
  have ypSc : y.regs pSc = y₀.regs pSc := yr pSc (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have ymm : y.regs mm = m := by rw [yr mm (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), hmm]
  have ynn : y.regs nn = n := by rw [yr nn (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), hnn]
  have ypts : y.regs pts = P := by rw [yr pts (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp), hpts]
  have ynp : y.regs np = pts'.length := by rw [yr np (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp), hnp]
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
  have hvals := hy.vals
  rw [hF, hPL, hk1] at hvals
  have hPLf : f ≤ PL := by rw [← hPL]; exact hy.pL_ge
  have hLA : levelAlloc C m Sc.length n M pts'.length = PStabW.alloc C m Sc.length pts'.length +
      (1 + m * m) + PermLevelW.alloc m n M := rfl
  have hiA : (i + 1) * levelAlloc C m Sc.length n M pts'.length ≤
      pts'.length * levelAlloc C m Sc.length n M pts'.length := Nat.mul_le_mul_right _ hlt
  have hexp : (i + 1) * levelAlloc C m Sc.length n M pts'.length =
      i * levelAlloc C m Sc.length n M pts'.length + levelAlloc C m Sc.length n M pts'.length := by
    ring
  have hPf := hP.1
  rw [List.length_map] at hPf
  have hpScf := hpSc.1
  have fnp : Fits w (pts'.length - i) := hfit.of_le (by omega)
  have fnp1 : Fits w (pts'.length - i - 1) := hfit.of_le (by omega)
  unfold level
  wram_exec [ynp, hi, ypSc, ymm, ybeta, yhalf, hF, ypts]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → r ≠ kk → x₁.regs r = y.regs r := by
    intro r hr h₁'
    have n₁ : r ≠ cPS := Fin.ne_of_val_ne (by show r.val ≠ 24; omega)
    have n₂ : r ≠ cNn := Fin.ne_of_val_ne (by show r.val ≠ 25; omega)
    have n₃ : r ≠ cBeta := Fin.ne_of_val_ne (by show r.val ≠ 26; omega)
    have n₄ : r ≠ cHalf := Fin.ne_of_val_ne (by show r.val ≠ 27; omega)
    have n₅ : r ≠ cFr := Fin.ne_of_val_ne (by show r.val ≠ 28; omega)
    have n₆ : r ≠ cPts := Fin.ne_of_val_ne (by show r.val ≠ 30; omega)
    have n₇ : r ≠ cNp := Fin.ne_of_val_ne (by show r.val ≠ 31; omega)
    subst hx₁
    wram_simp
  have hx₁kk : x₁.regs kk = k := by subst hx₁; wram_simp; omega
  have hmlo : ∀ c < f, y.mem c = y₀.mem c := fun c hc => hy.mem_lo c (by omega)
  have hAm := PStabW.alloc_mono C m Sc.length (show k ≤ pts'.length by omega)
  have hTm := PStabW.time_mono C m Sc.length (show k ≤ pts'.length by omega)
  -- the chain through the first `k` points
  wram_call (PStabW.exec C hw (x₁.comap (vbank C le_rfl)) (N := m) (f := F) (P := P)
      (S := Sc) (βs := pts'.take k)
      (by show x₁.regs cFr = F; subst hx₁; wram_simp)
      (by show x₁.regs cNn = m; subst hx₁; wram_simp)
      (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs cPS) Sc F
          rw [em₁, show x₁.regs cPS = y₀.regs pSc by subst hx₁; wram_simp]
          exact (hpSc.mono_mem hmlo).mono (by omega))
      (by show x₁.regs cPts = P; subst hx₁; wram_simp)
      (by show x₁.regs cNp = (pts'.take k).length
          rw [List.length_take, Nat.min_eq_left (by omega)]; subst hx₁; wram_simp; omega)
      (by show WordsAt x₁.mem P _ F
          have hmt : (pts'.take k).map Fin.val = (pts'.map Fin.val).take k := by simp
          rw [em₁, hmt]
          exact ((ChainRepsW.wordsAt_take hP k).mono_mem hmlo).mono (by omega))
      (hfit.of_le (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega)))
    renamed (vbank_injective C le_rfl) with y₁ ⟨⟨hst₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩,
      hout₁⟩
  rw [List.length_take, Nat.min_eq_left (by omega : k ≤ pts'.length)] at hhi₁
  obtain ⟨SK, hSK⟩ : ∃ v, y₁.regs cRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFr = v := ⟨_, rfl⟩
  have hst₁' : StabChainAt w y₁.mem SK (pstabChain O Sc (pts'.take k)) F₁ := by
    rw [← hSK, ← hF₁]; exact hst₁
  have hlo₁' : F ≤ SK := by rw [← hSK]; exact hlo₁
  have hhi₁' : F₁ ≤ F + PStabW.alloc C m Sc.length k := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => vbank_ne C le_rfl q r hr
  have m₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hSK3 := hst₁'.1
  have hidx := hst₁'.2.2.2.1
  have hperms := hst₁'.2.2.1
  have hpf := hperms.1
  have hgl : ((pstabChain O Sc (pts'.take k)).gens.map Prod.snd).length ≤ m * m := by
    rw [← StabChainAt.perms_length]; exact RemRadF.length_perms_pstabChain_le O _ _
  have hmLen : y₁.mem (y₁.mem (SK + 1)) =
      ((pstabChain O Sc (pts'.take k)).gens.map Prod.snd).length := by
    rw [hperms.2.1, StabChainAt.perms_length]
  have y₁pV : y₁.regs pV = PV := by rw [k₁ pV (by simp), g₁ pV (by simp) (by simp), ypV]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by simp), g₁ two (by simp) (by simp), ytwo]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), g₁ one (by simp) (by simp), yone]
  have fs1 : Fits w (SK + 1) := hfit.of_le (by omega)
  have fs2 : Fits w (SK + 2) := hfit.of_le (by omega)
  wram_exec [hSK, hF₁, y₁two, y₁one, hmLen, y₁pV]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → r ≠ st → r ≠ frontier →
      r ≠ t → r ≠ a → x₂.regs r = y₁.regs r := by
    intro r hr h₁' h₂' h₃' h₄'
    have n₁ : r ≠ hPv := Fin.ne_of_val_ne (by show r.val ≠ 24; omega)
    have n₂ : r ≠ hPi := Fin.ne_of_val_ne (by show r.val ≠ 25; omega)
    have n₃ : r ≠ hN := Fin.ne_of_val_ne (by show r.val ≠ 26; omega)
    have n₄ : r ≠ hFr := Fin.ne_of_val_ne (by show r.val ≠ 27; omega)
    subst hx₂
    wram_simp
  have hlt' : ∀ j ∈ (pstabChain O Sc (pts'.take k)).gens.map Prod.snd,
      j < (SLP.values T (pstabChain O Sc pts').prog).length := fun j hj => by
    rw [slpValues_length]
    have h1' := idx_lt_of_valid (PermGroup.valid_pstabChain O Sc (pts'.take k)) j hj
    obtain ⟨l, hl⟩ := pstabChain_prog_append O Sc (pts'.take k) (pts'.drop k)
    rw [List.take_append_drop] at hl
    rw [hl, List.length_append]
    omega
  have hVF₁ : PermListAt w x₂.mem PV (SLP.values T (pstabChain O Sc pts').prog) F₁ := by
    rw [em₂]
    refine (hV.mono_mem fun c hc => ?_).mono (by omega)
    rw [m₁ c (by omega), hy.mem_lo c hc]
  -- the values of the generators of the level
  wram_call (PermGatherW.exec (x₂.comap (vbank C (h16 C))) (N := n) (f := F₁)
      (V := SLP.values T (pstabChain O Sc pts').prog)
      (l := (pstabChain O Sc (pts'.take k)).gens.map Prod.snd)
      (by show x₂.regs hFr = F₁; subst hx₂; wram_simp)
      (by show PermListAt w x₂.mem (x₂.regs hPv) _ F₁
          rw [show x₂.regs hPv = PV by subst hx₂; wram_simp]; exact hVF₁)
      (by show WordsAt x₂.mem (x₂.regs hPi) _ F₁
          rw [em₂, show x₂.regs hPi = y₁.mem (SK + 2) by subst hx₂; wram_simp]
          exact hidx)
      (by show x₂.regs hN = _; subst hx₂; wram_simp)
      hlt' (hfit.of_le (by omega)))
    renamed (vbank_injective C (h16 C)) with y₂ ⟨⟨hres₂, hK₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs hRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v,
      v = F₁ + 1 + ((pstabChain O Sc (pts'.take k)).gens.map Prod.snd).length := ⟨_, rfl⟩
  have hfr₂' : y₂.regs hFr = F₂ := by rw [hF₂]; exact hfr₂
  have hK₂' : PermListAt w y₂.mem F₁ (((pstabChain O Sc (pts'.take k)).gens.map Prod.snd).map
      fun i => (SLP.values T (pstabChain O Sc pts').prog).getD i 1) F₂ := by
    rw [← hfr₂']; exact hK₂
  have k₂ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => vbank_ne C (h16 C) q r hr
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
  have g₃ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → r ≠ pK → r ≠ frontier →
      r ≠ t → r ≠ a → x₃.regs r = y₂.regs r := by
    intro r hr h₁' h₂' h₃' h₄'
    have n₁ : r ≠ lPp := Fin.ne_of_val_ne (by show r.val ≠ 72; omega)
    have n₂ : r ≠ lMm := Fin.ne_of_val_ne (by show r.val ≠ 73; omega)
    have n₃ : r ≠ lBp := Fin.ne_of_val_ne (by show r.val ≠ 74; omega)
    have n₄ : r ≠ lPg := Fin.ne_of_val_ne (by show r.val ≠ 75; omega)
    have n₅ : r ≠ lNn := Fin.ne_of_val_ne (by show r.val ≠ 76; omega)
    have n₇ : r ≠ lPl := Fin.ne_of_val_ne (by show r.val ≠ 77; omega)
    have n₈ : r ≠ lFr := Fin.ne_of_val_ne (by show r.val ≠ 78; omega)
    subst hx₃
    wram_simp
  have hRl : (valsFrom O Sc T (pts'.take (k + 1)) (pts'.drop (k + 1))).length ≤ M :=
    (length_valsFrom_le O Sc T pts' (k + 1) (by omega)).trans hM
  have hTA := levelW_alloc_mono (m := m) (n := n) hRl
  have hTT := levelW_time_mono (m := m) (n := n)
    (show (pstabChain O Sc (pts'.take k)).perms.length ≤ m * m from
      RemRadF.length_perms_pstabChain_le O _ _) hRl
  have hRL₃ : PermListAt w x₃.mem PL
      (valsFrom O Sc T (pts'.take (k + 1)) (pts'.drop (k + 1))) F₂ := by
    rw [em₃]
    refine (hvals.mono_mem fun c hc => ?_).mono (by omega)
    rw [m₂ c (by omega), m₁ c hc]
  have x₃pl : x₃.regs lPl = PL := by
    subst hx₃; wram_simp
    rw [k₂ pL (by simp), g₂ pL (by simp) (by simp) (by simp) (by simp) (by simp),
      k₁ pL (by simp), g₁ pL (by simp) (by simp), hPL]
  -- the level
  wram_call (PermLevelW.exec hw (x₃.comap (vbank C (h69 C))) (m := m) (n := n)
      (f := F₂) (ps := (pstabChain O Sc (pts'.take k)).perms) (β := pts'[k])
      (K := ((pstabChain O Sc (pts'.take k)).gens.map Prod.snd).map
        fun i => (SLP.values T (pstabChain O Sc pts').prog).getD i 1)
      (Lp := valsFrom O Sc T (pts'.take (k + 1)) (pts'.drop (k + 1)))
      (by show x₃.regs lFr = F₂; subst hx₃; wram_simp)
      (by show x₃.regs lMm = m; subst hx₃; wram_simp
          rw [k₂ mm (by simp), g₂ mm (by simp) (by simp) (by simp) (by simp) (by simp),
            k₁ mm (by simp), g₁ mm (by simp) (by simp), ymm])
      (by show x₃.regs lBp = (pts'[k] : ℕ); subst hx₃; wram_simp)
      (by show x₃.regs lNn = n; subst hx₃; wram_simp
          rw [k₂ nn (by simp), g₂ nn (by simp) (by simp) (by simp) (by simp) (by simp),
            k₁ nn (by simp), g₁ nn (by simp) (by simp), ynn])
      (by show PermListAt w x₃.mem (x₃.regs lPp) _ F₂
          rw [em₃, show x₃.regs lPp = y₁.mem (SK + 1) by subst hx₃; wram_simp]
          exact (hperms.mono_mem fun c hc => m₂ c hc).mono (by omega))
      (by show PermListAt w x₃.mem (x₃.regs lPg) _ F₂
          rw [em₃, show x₃.regs lPg = F₁ by subst hx₃; wram_simp]; exact hK₂')
      (by show PermListAt w x₃.mem (x₃.regs lPl) _ F₂
          rw [x₃pl]; exact hRL₃)
      (hfit.of_le (by omega)))
    renamed (vbank_injective C (h69 C)) with y₃ ⟨⟨hR₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -⟩,
      hout₃⟩
  obtain ⟨R, hR⟩ : ∃ v, y₃.regs lRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs lFr = v := ⟨_, rfl⟩
  have hR₃' : PermListAt w y₃.mem R (valsFrom O Sc T (pts'.take k) (pts'.drop k)) F₃ := by
    rw [valsFrom_take O Sc T pts' hkl, ← hR, ← hF₃]; exact hR₃
  have hlo₃' : F₂ ≤ R := by rw [← hR]; exact hlo₃
  have hRF₃ := hR₃'.1
  have hhi₃' : F₃ ≤ F₂ + PermLevelW.alloc m n
      (valsFrom O Sc T (pts'.take (k + 1)) (pts'.drop (k + 1))).length := by
    rw [← hF₃]; exact hhi₃
  have k₃ : ∀ r : Fin (24 + (16 + (110 + OrderW.bk C))), r.val < 24 → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r fun q => vbank_ne C (h69 C) q r hr
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have y₃ii : y₃.regs ii = i := by
    rw [k₃ ii (by simp), g₃ ii (by simp) (by simp) (by simp) (by simp) (by simp),
      k₂ ii (by simp), g₂ ii (by simp) (by simp) (by simp) (by simp) (by simp), k₁ ii (by simp),
      g₁ ii (by simp) (by simp), hi]
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by simp), g₃ one (by simp) (by simp) (by simp) (by simp) (by simp), y₂one]
  have fi1 : Fits w (i + 1) := hfit.of_le (by omega)
  have hGT : GatherW.time ((pstabChain O Sc (pts'.take k)).gens.map Prod.snd).length ≤
      GatherW.time (m * m) := by unfold GatherW.time; omega
  have hPT : PStabW.time C m Sc.length (pts'.take k).length ≤
      PStabW.time C m Sc.length pts'.length := by
    rw [List.length_take, Nat.min_eq_left (by omega)]; exact hTm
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
/-- **The values on `T` of the coset representatives along the chain through `pts`** (refines
`EltF.valsFrom O Sc T [] pts = (cosetProgs O Sc [] pts).map (SLP.eval T)` exactly). For `w ≥ 2`,
the radix in `beta`, `w / 2` in `half`, the generators `Sc` of degree `m` at `pSc` and a list `T`
of degree `n` at `pT` (`PermListAt`), the points at `pts` (a word array, their number in `np`),
all below the frontier `f`, `m` in `mm`, `n` in `nn`, a bound `M` on the number of values, and
`f + alloc C m |Sc| n M |pts|` fitting a word, the program writes `valsFrom O Sc T [] pts` at the
address left in `res` (`PermListAt`), within `time C m |Sc| n M |pts|` instructions: the chain
through all points (`PStabW`), the values on `T` of its shared program (`SLPEvalPerm`), and per
level, from the last, the chain through the prefix (`PStabW`), the values of its generators
(`GatherW`) and the level (`PermLevelW`). The membership code is called only inside `PruneW`
(only its flag is used). Memory below `f` and the input registers are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (24 + (16 + (110 + OrderW.bk C))))
    {m n M f P : ℕ} {Sc : List (Equiv.Perm (Fin m))} {T : List (Equiv.Perm (Fin n))}
    {pts' : List (Fin m)}
    (hf : x.regs frontier = f) (hmm : x.regs mm = m) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hSc : PermListAt w x.mem (x.regs pSc) Sc f) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hpts : x.regs pts = P) (hnp : x.regs np = pts'.length)
    (hP : WordsAt x.mem P (pts'.map Fin.val) f)
    (hM : (valsFrom O Sc T [] pts').length ≤ M)
    (hfit : Fits w (f + alloc C m Sc.length n M pts'.length)) :
    ∃ y, ExecWithin w (program C) x y (time C m Sc.length n M pts'.length) ∧
      PermListAt w y.mem (y.regs res) (valsFrom O Sc T [] pts') (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C m Sc.length n M pts'.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (24 + (16 + (110 + OrderW.bk C))), i.val < 8 → y.regs i = x.regs i := by
  have hal : alloc C m Sc.length n M pts'.length = frontAlloc C m Sc.length n pts'.length +
      pts'.length * levelAlloc C m Sc.length n M pts'.length := rfl
  obtain ⟨y₀, hy₀, hp₀⟩ := front_exec C hw x hf hmm hnn hbeta hhalf hSc hT hpts hnp hP
    (hfit.of_le (by omega))
  obtain ⟨F₀, hF₀⟩ : ∃ v, y₀.regs frontier = v := ⟨_, rfl⟩
  have kp₀ := hp₀.keep
  have hV₀ := hp₀.vals
  rw [hF₀] at hV₀
  have hlo₀ := hp₀.lo
  have hhi₀ := hp₀.hi
  rw [hF₀] at hlo₀ hhi₀
  have hI₀ : LvInv C w Sc T pts' f F₀ (levelAlloc C m Sc.length n M pts'.length) y₀
      (y₀.regs ii) y₀ := by
    rw [hp₀.ii_eq]
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, hp₀.ii_eq, Nat.zero_le _, ?_, hp₀.pL_ge,
      by rw [hF₀], by rw [hF₀]; omega, fun _ _ => rfl⟩
    rw [Nat.sub_zero, valsFrom_end]
    exact hp₀.one_list
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := np)
    (body := level C) (N := pts'.length) (T := levelTime C m Sc.length n M pts'.length)
    (LvInv C w Sc T pts' f F₀ (levelAlloc C m Sc.length n M pts'.length) y₀)
    (fun y hy => by
      rw [hy.keep np (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), kp₀ np (by simp), hnp])
    (fun y hy hlt => level_step C hw (by rw [kp₀ pSc (by simp)]; exact hSc.mono_mem hp₀.mem_lt)
      (by rw [kp₀ mm (by simp), hmm]) (by rw [kp₀ nn (by simp), hnn])
      (by rw [kp₀ pts (by simp), hpts])
      (by rw [kp₀ np (by simp), hnp]) (hP.mono_mem hp₀.mem_lt)
      (by rw [kp₀ beta (by simp), hbeta])
      (by rw [kp₀ half (by simp), hhalf]) rfl hV₀ hp₀.one_eq hp₀.two_eq hlo₀ hM
      (hfit.of_le (by omega)) y hy hlt)
    (by rw [hp₀.ii_eq]; exact Nat.zero_le _) hI₀
  rw [hp₀.ii_eq, Nat.sub_zero] at hy₁
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  wram_exec
  have kp₁ := hI₁.keep
  have hvals := hI₁.vals
  rw [Nat.sub_self, List.take_zero, List.drop_zero] at hvals
  refine ⟨by unfold time; omega, ?_, ?_, ?_, fun c hc => ?_, fun i hi => ?_⟩
  · wram_simp
    exact hvals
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

/-- **The values on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (g : Fin (24 + (16 + (110 + OrderW.bk C))) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {m n M f P : ℕ} {Sc : List (Equiv.Perm (Fin m))} {T : List (Equiv.Perm (Fin n))}
    {pts' : List (Fin m)}
    (hf : x.regs (g frontier) = f) (hmm : x.regs (g mm) = m) (hnn : x.regs (g nn) = n)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hSc : PermListAt w x.mem (x.regs (g pSc)) Sc f)
    (hT : PermListAt w x.mem (x.regs (g pT)) T f)
    (hpts : x.regs (g pts) = P) (hnp : x.regs (g np) = pts'.length)
    (hP : WordsAt x.mem P (pts'.map Fin.val) f)
    (hM : (valsFrom O Sc T [] pts').length ≤ M)
    (hfit : Fits w (f + alloc C m Sc.length n M pts'.length)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C m Sc.length n M pts'.length) ∧
      PermListAt w y.mem (y.regs (g res)) (valsFrom O Sc T [] pts') (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ y.regs (g frontier) ≤ f + alloc C m Sc.length n M pts'.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (24 + (16 + (110 + OrderW.bk C))), i.val < 8 → y.regs (g i) = x.regs (g i)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hmm hnn hbeta hhalf hSc hT hpts hnp hP
      hM hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end ValsW


end SingleExponentialLIP.WordRAM.PairStabW
