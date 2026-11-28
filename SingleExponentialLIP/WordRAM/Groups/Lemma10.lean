import SingleExponentialLIP.WordRAM.Groups.RemoveRadical
import SingleExponentialLIP.WordRAM.Groups.RemoveRadical2
import SingleExponentialLIP.WordRAM.Groups.PairStabilizer3

/-!
# Lemma 10 on the word RAM: the program and its stages

Lemma 10 of the paper (*A faithful permutation action of small degree*, Section 4) is implemented
at Level F as `Algorithm.Lemma10.lemma10F M P16 O15 O11 O6 OL S` (`Algorithm/Lemma10F.lean`):
`H` and `T₁` by Lemma 9, the socle factors of `G/R`, the indices `I_B`, the pair stabilizer
`J = H_p` with the transversal of `H/J`, the products with `T₁`, and the action `ρ`. This file
is its word-RAM (Level W) counterpart, composed from the routines of
`WordRAM/Groups/{RemoveRadical,RemoveRadical2,PairStabilizer2,PairStabilizer3,SocleFactors,
TupleTransporter2,Cosets}.lean`: three new routines, the program `Lemma10W.program K` and the
theorems of its stages. The main theorem `Lemma10W.exec` (with `exec_rename`, the corollary for
isometries of a positive definite form and the `CitedRun` form) is in
`WordRAM/Groups/Lemma10Exec.lean`. No numbered result of the paper is proved here; the
correctness of the outputs is `lemma10F_spec` (Level F).

## Level F (glue)

* `hT M P16 S = (removeRadical M P16 S).getD ([], [])`, the pair `(H, T₁)` used by `lemma10F`;
  `hT_mem` and `closureList_hT_le`: `H` and `T₁` lie in `⟨S⟩` (they are values of programs on
  `S`), so the digit bounds on `⟨S⟩` cover every matrix handled, with no validity hypothesis;
  `normalizes_hT`: `H` normalizes the radical on `M/3M` (the hypothesis of the orbit searches of
  the pair stabilizer), also unconditionally.
* `ibGens_eq_map` (`I_B` as factor lists by indices), `ibIdx_lt`; the bounds `facL` (the largest
  factor list plus `|gR|`) and `progL` (the largest program length), with `le_facL`, `le_progL`.

## New routines

* `PermListGatherW.exec`: `RadicalRemovalW.GatherW.program` on lists of lists of permutations
  (`l.map fun i => V.getD i []`, the lists shared); it gives the factors of `I_B`.
* `EvalProgsW` (120 registers; `SLPEvalGLW` in the bank `0–97`): the values
  `Ls.map fun z => SLP.eval H z.2` of the programs of a `PermProgListAt` on generators with
  inverses (`GLPairListAt`), as a `GLPairListAt`; the pointer cells are reserved and filled with
  the sentinel `2^w − 1` first, so storing a pointer keeps the earlier values
  (`GLPairAt.congr_sent`). For `k` programs of at most `B` instructions,
  `time d L k B = k (SLPEvalGLW.time d L B + 18) + 4 k + 30`,
  `alloc d L k B = 1 + k + k SLPEvalGLW.alloc d L B`.
* `PermsW` (`32 + kR CM CQ` registers; `RhoW` in the bank `32 + j`):
  `gs.map fun g => omegaPerm OM OQ Ts gR (permOf3 g)` (hence `gens.map rhoCore`) as a
  `PermListAt`; `time CM CQ d k Lg L m = m (RhoW.time CM CQ d k Lg L + 17) + 12`,
  `alloc CM CQ d k L m = 1 + m + m RhoW.alloc CM CQ d k L` for `m` matrices.

## The program

`Lemma10W.program K : Code .standard (64 + bkSize K)` depends only on the cited codes
`K : Codes M P16 O15 O11 O6 OL` (constructive membership `MembershipCode M`, [KL90] P16(i), P15(i),
P11(iii), P6(i) as `QuotientSolvableRadicalCode P16`, `QuotientSocleCode O15`,
`QuotientChiefSeriesCode O11`, `QuotientCentralizerCode O6`, and [LST26] as
`SimpleQuotientRepCode OL`); no instance data enters it. Own registers `0–63`: inputs `pS 0` (the
generators `S`, `GLListAt`), `dd 1` (`d`), `beta 2` (`radix w`), `half 3` (`w / 2`),
`frontier 4`; outputs `resM 5` (`m = |Ω|`), `resG 6` (generators of `J`, `GLListAt`),
`resGP 7` (the same with inverses, `GLPairListAt`), `resP 8` (their images under `ρ`,
`PermListAt`), `resT 9` (the transversal of `G/J`, `GLPairListAt`); `pq 10`, `ph 11` are never
touched (room for the inputs of a caller's contract). Every routine runs in the shared bank
`64, …` (`bank K h`, `bkSize K` holds them all). Stages:

1. `stage1`: an empty list (one cell `0`, written before any call), `3^d` (`PowsW`), and Lemma 9
   (`RemoveRadicalW`: `H` and `T₁` with inverses, `H` by matrices; on failure all three are the
   empty list, as `getD ([], [])`).
2. `stage2`: `S.map permOf3` (`PermOf3ListW`) and the radical `radicalPerms P16 S` (the P16 code
   on `S.map permOf3` and the empty list).
3. `stage3`: the socle factors `factorsF P16 O15 O11 O6 S` (`SocleFactorsW`).
4. `stage4`: the indices `I_B` (`IbIdxW`) and the factors of `I_B` (`PermListGatherW`).
5. `stage5`: `H.map permOf3` (`PermOf3ListW`) and the assignment (`AssignW`).
6. `stage6a`, `stage6b`: the transversal of `H/J` (`PairTransversalW`) and the generators of `J`
   (`PairStabGensW`), with programs over `H.map permOf3`.
7. `stage7a`: `gens = jGensOf …` (`EvalProgsW` on `H`, then `PairFstListW`); `stage7b`: the
   transversal of `H/J` as matrices (`EvalProgsW`) and `T = transOf …` (`ProdTransW` with `T₁`).
8. `stage8a`: `m = omegaSize …`, read off the degree cell of `ρ 1` (`GLOneW`, then `RhoW`);
   `stage8b`: `perms = gens.map rhoCore` (`PermsW`).

Each stage has a theorem `stageN_exec` with a post-state structure `PostN`: its outputs, `Keeps`
for the other own registers, frontier bounds, and memory below its initial frontier unchanged.

## Costs

`time K S L b` and `alloc K S L b`, for a digit bound `L` on the entries of the elements of `⟨S⟩`
and entries of the generators within `2^b`, are the sums of the stage bounds `time1 … time8b`,
`alloc1 … alloc8b`: explicit compositions of the library bounds and of the contract bounds at the
actual Level-F intermediate values — `d` (through `3^d`, `2^d`), `|S|`, `|gR|`, `|Ts|`, `facL`,
`|I_B|`, `|H|`, `|T₁|`, the length `ℓ` of the transversal of `H/J`, `|gens|`, `progL`, and the
cited costs `SocleFactorsW.time … (S.map permOf3) gR` and `AssignW.time … gR IB` at their
arguments. Bounds on these counts are in `Lemma10Exec.lean`.

## Hazard

Cited codes are called only inside the routines, which handle the hazard of
`docs/BIGNUM_BRIEF.md` themselves, and directly in stage 2 (P16), after which nothing is written
to memory. The glue writes memory only in (a) the empty-list cell, before any call; (b) fresh
cells at the frontier after the calls (`PermListGatherW`); (c) pointer cells reserved and filled
with the sentinel first (`EvalProgsW`); (d) the pointer cells of `PermsW`, which lie below the
fresh blocks of the images under `ρ` and outside every representation still in use
(`PermAt.frame`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma10W

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Level F: the intermediate values of `lemma10F` -/

section LevelF

open Algorithm

variable {d : ℕ}

/-- **The output `(H, T₁)` of Lemma 9 used by `lemma10F`** (the empty lists if the search fails). -/
abbrev hT (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) : List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ) :=
  (RadicalRemoval.removeRadical M P16 S).getD ([], [])

/-- The generators of `H` and the transversal `T₁` lie in `⟨S⟩` (they are values of programs on
`S`). -/
theorem hT_mem (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) :
    (∀ h ∈ (hT M P16 S).1, h ∈ closureList S) ∧ (∀ t ∈ (hT M P16 S).2, t ∈ closureList S) := by
  unfold hT
  rcases hrr : RadicalRemoval.removeRadical M P16 S with _ | ⟨Hg, T₁⟩
  · exact ⟨fun h hh => by simp at hh, fun t ht => by simp at ht⟩
  · simp only [RadicalRemoval.removeRadical] at hrr
    obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.1 hrr
    simp only [Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    simp only [Option.getD_some]
    refine ⟨fun h hh => ?_, fun t ht => ?_⟩
    · unfold RadicalRemoval.stabGensAt at hh
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hh
      exact SLP.eval_mem_closure _ _
    · unfold RadicalRemoval.cosetReps at ht
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
      exact SLP.eval_mem_closure _ _

/-- `⟨H⟩ ≤ ⟨S⟩`. -/
theorem closureList_hT_le (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) : closureList (hT M P16 S).1 ≤ closureList S :=
  (Subgroup.closure_le _).2 fun h hh => (hT_mem M P16 S).1 h hh

/-- **`H` normalizes the radical** on `M/3M` (the hypothesis of the orbit search of the pair
stabilizer), from `⟨H⟩ ≤ ⟨S⟩` and the normality of the output of [KL90, P16(i)]. -/
theorem normalizes_hT (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (S : List (GL (Fin d) ℤ)) :
    Normalizes (closureList ((hT M P16 S).1.map permOf3))
      (closureList (RadicalRemoval.radicalPerms P16 S)) :=
  fun a ha => (Lemma10.setup_factorsF P16 O15 O11 O6 S).normalIn.2 a
    (Lemma10.closureList_map_permOf3_le (closureList_hT_le M P16 S) ha)

/-- **`I_B` as factor lists by indices** (the form computed by the gather of indices). -/
theorem ibGens_eq_map (M : MembershipOracle) (OL : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) :
    Lemma10.ibGens M OL Ts gR =
      ((Lemma10.ibIdx M OL Ts gR).map Fin.val).map fun i => Ts.getD i [] := by
  unfold Lemma10.ibGens
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ i.2, Fin.getElem_fin]

/-- The indices of `I_B` are below the number of factors. -/
theorem ibIdx_lt (M : MembershipOracle) (OL : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) :
    ∀ i ∈ (Lemma10.ibIdx M OL Ts gR).map Fin.val, i < Ts.length := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  exact j.2

/-- **The bound on the generator lists of the factors** used by `IbIdxW` and `RhoW`: the largest
`|Tsᵢ|` plus `|gR|`. -/
def facL {N : ℕ} (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) : ℕ :=
  (Ts.map List.length).foldr max 0 + gR.length

/-- Every factor list `Tsᵢ ++ gR` has at most `facL Ts gR` entries. -/
theorem le_facL {N : ℕ} (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) :
    ∀ T ∈ Ts, T.length + gR.length ≤ facL Ts gR := fun _ hT =>
  Nat.add_le_add_right (PairStabW.AssignW.le_foldr_max (List.mem_map_of_mem hT)) _

/-- **The largest program length** in a list of permutations with programs. -/
def progL {N : ℕ} (Ls : List (Equiv.Perm (Fin N) × SLP)) : ℕ :=
  (Ls.map fun z => z.2.length).foldr max 0

/-- Every program has at most `progL` instructions. -/
theorem le_progL {N : ℕ} (Ls : List (Equiv.Perm (Fin N) × SLP)) :
    ∀ z ∈ Ls, z.2.length ≤ progL Ls := fun _ hz =>
  PairStabW.AssignW.le_foldr_max (List.mem_map_of_mem (f := fun z : Equiv.Perm (Fin N) × SLP =>
    z.2.length) hz)

end LevelF

/-! ### `PermListGatherW`: lists of permutations with given indices -/

namespace PermListGatherW

open RadicalRemovalW.GatherW

/-- **The lists with the given indices** (`GatherW` on lists of lists of permutations). With
lists `V` at `pv` (`PermListListAt`) and indices `l` at `pi` (a word array, `|l|` in `n`), all
below the frontier `f`, every index below `|V|`, and `f + 1 + |l|` fitting a word,
`GatherW.program` writes the list `l.map fun i => V.getD i []` at `f` (`PermListListAt`, sharing
the lists of `V`), within `10 |l| + 10` instructions; the frontier ends at `f + 1 + |l|`. Memory
below `f` and the registers `pv`, `pi`, `n` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {N f : ℕ} {V : List (List (Equiv.Perm (Fin N)))}
    {l : List ℕ} (hf : x.regs frontier = f) (hV : PermListListAt w x.mem (x.regs pv) V f)
    (hl : WordsAt x.mem (x.regs pi) l f) (hn : x.regs n = l.length)
    (hlt : ∀ i ∈ l, i < V.length) (hfit : Fits w (f + 1 + l.length)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧ y.regs res = f ∧
      PermListListAt w y.mem f (l.map fun i => V.getD i []) (y.regs frontier) ∧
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
  have hI₁ : PairStabW.PermGatherW.Inv l x.mem f PV PI (y₁.regs kk) y₁ := by
    rw [hkk₁]
    subst hy₁
    refine ⟨by wram_simp [hPV], by wram_simp [hPI], by wram_simp [hn], by wram_simp [hf],
      by wram_simp, by wram_simp [hf], by wram_simp [hf], ?_, fun c hc => ?_,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · simp only [Data.set_mem_apply, Data.write_mem_self]
    · simp only [Data.set_mem_apply, Data.write_mem_of_ne (show c ≠ f by omega)]
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, -, -, g₇, glen, gmem, gcell⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := kk) (limit := n) (body := body) (N := l.length)
      (T := 8) (PairStabW.PermGatherW.Inv l x.mem f PV PI)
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

/-- **The lists with the given indices on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 16 → Fin r) (hgr : gr.Injective) (x : Data r)
    {N f : ℕ} {V : List (List (Equiv.Perm (Fin N)))} {l : List ℕ}
    (hf : x.regs (gr frontier) = f) (hV : PermListListAt w x.mem (x.regs (gr pv)) V f)
    (hl : WordsAt x.mem (x.regs (gr pi)) l f) (hn : x.regs (gr n) = l.length)
    (hlt : ∀ i ∈ l, i < V.length) (hfit : Fits w (f + 1 + l.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time l.length) ∧ y.regs (gr res) = f ∧
      PermListListAt w y.mem f (l.map fun i => V.getD i []) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + 1 + l.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pv) = x.regs (gr pv) ∧ y.regs (gr pi) = x.regs (gr pi) ∧
      y.regs (gr n) = l.length ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hV hl hn hlt hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end PermListGatherW

/-! ### `EvalProgsW`: the values of the programs of a list -/

namespace EvalProgsW

open Algorithm TupleTransporterW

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
/-- Input: the permutations with their programs (`PermProgListAt`; preserved). -/
abbrev pl : Fin 120 := 98
/-- Input: the generators with their inverses (`GLPairListAt`; preserved). -/
abbrev pg : Fin 120 := 99
/-- The dimension (preserved). -/
abbrev dd : Fin 120 := 100
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 120 := 101
/-- The frontier. -/
abbrev frontier : Fin 120 := 102
/-- Output: the address of the list of values, the initial frontier. -/
abbrev res : Fin 120 := 103
/-- The number of programs. -/
abbrev n : Fin 120 := 104
/-- Loop index. -/
abbrev kk : Fin 120 := 105
/-- Scratch. -/
abbrev t : Fin 120 := 106
/-- Scratch. -/
abbrev u : Fin 120 := 107
/-- Constant one. -/
abbrev one : Fin 120 := 108
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 120 := 109
/-- The cell being filled with the sentinel. -/
abbrev fl : Fin 120 := 110
/-- The end of the reserved cells. -/
abbrev lim : Fin 120 := 111
/-- The first pointer cell of the output. -/
abbrev res1 : Fin 120 := 112
/-- The address of the first program pointer of the input. -/
abbrev pl2 : Fin 120 := 113

/-- Fill the cell `fl` with the sentinel. -/
def fillBody : Code .standard 120 := ram[ *fl ← vv; fl ← fl + one ]

/-- Fill `[fl, lim)` with the sentinel. -/
def fillLoop : Code .standard 120 := .loop (.lt fl lim) fillBody

/-- The sentinel and the output list (its length, and its pointer cells filled with the
sentinel). -/
def setup : Code .standard 120 := ram[
  one ← #1; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one; n ← *pl; res ← frontier; *res ← n; res1 ← res + one; lim ← res1 + n;
  frontier ← lim; fl ← res1; ⟪fillLoop⟫; pl2 ← pl + one; pl2 ← pl2 + one; kk ← #0 ]

/-- One entry: the value of its program on the generators (`SLPEvalGLW`), whose address is
stored into the cell of the entry (which holds the sentinel). -/
def body : Code .standard 120 := ram[
  t ← kk + kk; t ← pl2 + t; t ← *t;
  ePg ← pg; ePp ← t; eDd ← dd; eBeta ← beta; eFr ← frontier;
  ⟪SLPEvalGLW.program.rename (natBank (by norm_num))⟫;
  frontier ← eFr; t ← eRes; u ← res1 + kk; *u ← t; kk ← kk + one ]

/-- All entries. -/
def loop : Code .standard 120 := .loop (.lt kk n) body

/-- **The values of the programs of a list** (refines `Ls.map fun z => SLP.eval H z.2` on
generators with inverses). -/
def program : Code .standard 120 := ram[ ⟪setup⟫; ⟪loop⟫ ]

/-- The instruction bound of one entry, for dimension `d`, digit bound `L` and programs of at
most `B` instructions. -/
def bodyTime (d L B : ℕ) : ℕ := SLPEvalGLW.time d L B + 16

/-- **The instruction bound** for `k` programs of at most `B` instructions. -/
def time (d L k B : ℕ) : ℕ := k * (bodyTime d L B + 2) + 4 * k + 30

/-- **The cells allocated.** -/
def alloc (d L k B : ℕ) : ℕ := 1 + k + k * SLPEvalGLW.alloc d L B

/-- `SLPEvalGLW.time` is monotone in the program length. -/
theorem evTime_le (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    SLPEvalGLW.time d L a ≤ SLPEvalGLW.time d L b := by
  unfold SLPEvalGLW.time
  have := Nat.mul_le_mul_right (SLPEvalGLW.bodyTime d L + 2) h
  omega

/-- `SLPEvalGLW.alloc` is monotone in the program length. -/
theorem evAlloc_le (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    SLPEvalGLW.alloc d L a ≤ SLPEvalGLW.alloc d L b := by
  unfold SLPEvalGLW.alloc
  have := Nat.mul_le_mul_right (GLMulW.alloc d L) h
  omega

/-- **The state after the setup** from `x` (initial frontier `f`). -/
structure SetupPost (w : ℕ) (x : Data 120) {N : ℕ} (Ls : List (Equiv.Perm (Fin N) × SLP))
    (f : ℕ) (y : Data 120) : Prop where
  keep : ∀ i : Fin 120, 98 ≤ i.val → i.val ≤ 101 → y.regs i = x.regs i
  res_eq : y.regs res = f
  n_eq : y.regs n = Ls.length
  res1_eq : y.regs res1 = f + 1
  pl2_eq : y.regs pl2 = x.regs pl + 1 + 1
  fr_eq : y.regs frontier = f + 1 + Ls.length
  one_eq : y.regs one = 1
  kk_eq : y.regs kk = 0
  len : y.mem f = Ls.length
  sent : ∀ j < Ls.length, y.mem (f + 1 + j) = 2 ^ w - 1
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {N f : ℕ}
    {Ls : List (Equiv.Perm (Fin N) × SLP)} (hf : x.regs frontier = f)
    (hLs : PermProgListAt w x.mem (x.regs pl) Ls f) (hfit : Fits w (f + 1 + Ls.length)) :
    ∃ y, ExecWithin w setup x y (4 * Ls.length + 25) ∧ SetupPost w x Ls f y := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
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
  have f1 : Fits w 1 := fits_one (by omega)
  have fw : Fits w w := fits_self w
  have hLsf := hLs.1
  have hnl : x.mem (x.regs pl) = Ls.length := hLs.2.1
  set T := Ls.length with hT
  have fR : Fits w (f + 1 + T) := hfit
  have fR1 : Fits w (f + 1) := hfit.of_le (by omega)
  have fT : Fits w T := hfit.of_le (by omega)
  have fq1 : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  have fq2 : Fits w (x.regs pl + 1 + 1) := hfit.of_le (by omega)
  unfold setup
  wram_exec [hsh, hV2, hnl, hf]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = Function.update x.mem f T := by subst hy₂; rfl
  have hy₂fl : y₂.regs fl = f + 1 := by subst hy₂; wram_simp
  obtain ⟨y₃, hy₃, ⟨-, g₁, g₂, g₃, gsent, gmem, gregs⟩, -⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := fillBody) (N := f + 1 + T) (T := 2)
    (fun c y => f + 1 ≤ c ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs lim = f + 1 + T ∧
      y.regs one = 1 ∧ (∀ e, f + 1 ≤ e → e < c → y.mem e = 2 ^ w - 1) ∧
      (∀ e, (e < f + 1 ∨ c ≤ e) → y.mem e = y₂.mem e) ∧ ∀ r, r ≠ fl → y.regs r = y₂.regs r)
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
      refine ⟨le_rfl, by subst hy₂; wram_simp, by subst hy₂; wram_simp [hT],
        by subst hy₂; wram_simp, fun e he₁ he₂ => absurd he₂ (by omega),
        fun e _ => rfl, fun r _ => rfl⟩)
  rw [hy₂fl] at hy₃
  refine WP.of_execWithin hy₃ ?_
  have y₃pl : y₃.regs pl = x.regs pl := by
    rw [gregs pl (by decide)]; subst hy₂; wram_simp
  wram_exec [y₃pl, g₃]
  have r₃ : ∀ q : Fin 120, q ≠ fl → y₃.regs q = y₂.regs q := fun q h₁ => gregs q h₁
  refine ⟨fun i hi₁ hi₂ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, ?_,
    fun j hj => ?_, fun c hc => ?_⟩
  · have n₁ : i ≠ fl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : i ≠ pl2 := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [r₃ i n₁]
    subst hy₂
    have n₄ : i ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : i ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : i ≠ vv := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : i ≠ n := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : i ≠ res := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : i ≠ res1 := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : i ≠ lim := Fin.ne_of_val_ne (by simp; omega)
    have n₁₁ : i ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  · wram_simp; rw [r₃ res (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ n (by decide)]; subst hy₂; wram_simp [hT]
  · wram_simp; rw [r₃ res1 (by decide)]; subst hy₂; wram_simp
  · wram_simp [g₃]
  · wram_simp; rw [r₃ frontier (by decide)]; subst hy₂; wram_simp [hT]
  · wram_simp [g₃]
  · wram_simp
    rw [gmem f (Or.inl (by omega)), em₂, Function.update_self]
  · wram_simp
    exact gsent _ (by omega) (by omega)
  · wram_simp
    rw [gmem c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega)]

/-- **The invariant of the loop** after `j` entries, from the state `y₀` after the setup (memory
`m₀` below `f + 1`, the output list at `f`). -/
structure LInv (w : ℕ) {N dim : ℕ} (Ls : List (Equiv.Perm (Fin N) × SLP))
    (H : List (GL (Fin dim) ℤ)) (m₀ : ℕ → ℕ) (f A : ℕ) (y₀ : Data 120) (j : ℕ) (z : Data 120) :
    Prop where
  keep : ∀ r : Fin 120, 98 ≤ r.val → r ≠ frontier → r ≠ kk → r ≠ t → r ≠ u →
    z.regs r = y₀.regs r
  kk_eq : z.regs kk = j
  lo : f + 1 + Ls.length ≤ z.regs frontier
  hi : z.regs frontier ≤ f + 1 + Ls.length + j * A
  mem_lo : ∀ a < f + 1, z.mem a = m₀ a
  vals : ∀ j' < j, GLPairAt w z.mem (z.mem (f + 1 + j'))
    (SLP.eval H (Ls.getD j' (1, [])).2) (z.regs frontier)
  sent : ∀ j', j ≤ j' → j' < Ls.length → z.mem (f + 1 + j') = 2 ^ w - 1

set_option maxHeartbeats 4000000 in
/-- **One entry.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 120) {N dim L B f q P : ℕ}
    {Ls : List (Equiv.Perm (Fin N) × SLP)} {H : List (GL (Fin dim) ℤ)} {m₀ : ℕ → ℕ}
    (hpl2 : y₀.regs pl2 = q + 1 + 1) (hres1 : y₀.regs res1 = f + 1)
    (hP : y₀.regs pg = P) (hd : y₀.regs dd = dim) (hbeta : y₀.regs beta = radix w)
    (hone : y₀.regs one = 1)
    (hLs : PermProgListAt w m₀ q Ls f) (hH : GLPairListAt w m₀ P H f)
    (hlen : ∀ z ∈ Ls, z.2.length ≤ B)
    (hLb : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + 1 + Ls.length + Ls.length * SLPEvalGLW.alloc dim L B))
    (z : Data 120) (hz : LInv w Ls H m₀ f (SLPEvalGLW.alloc dim L B) y₀ (z.regs kk) z)
    (hlt : z.regs kk < Ls.length) :
    ∃ z', ExecWithin w body z z' (bodyTime dim L B) ∧
      LInv w Ls H m₀ f (SLPEvalGLW.alloc dim L B) y₀ (z.regs kk + 1) z' ∧
      z'.regs kk = z.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hz hlt ⊢
  obtain ⟨hreg, -, hlo, hhi, hmem, hvals, hsent⟩ := hz
  obtain ⟨F₀, hF₀⟩ : ∃ F', z.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₀] at hlo hhi hvals
  obtain ⟨A, hA⟩ : ∃ A, SLPEvalGLW.alloc dim L B = A := ⟨_, rfl⟩
  rw [hA] at hfit hhi ⊢
  have hjA : (j + 1) * A ≤ Ls.length * A := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have zpl2 : z.regs pl2 = q + 1 + 1 :=
    (hreg pl2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpl2
  have zres1 : z.regs res1 = f + 1 :=
    (hreg res1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hres1
  have zP : z.regs pg = P :=
    (hreg pg (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP
  have zd : z.regs dd = dim :=
    (hreg dd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd
  have zbeta : z.regs beta = radix w :=
    (hreg beta (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbeta
  have zone : z.regs one = 1 :=
    (hreg one (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
  have hLsf := hLs.1
  have hmF : ∀ a < f, z.mem a = m₀ a := fun a ha => hmem a (by omega)
  obtain ⟨PP, hPP⟩ : ∃ p, m₀ (q + 2 + 2 * j) = p := ⟨_, rfl⟩
  have rP : z.mem (q + 1 + 1 + (j + j)) = PP := by
    rw [hmF _ (by omega), ← hPP]
    congr 1
    omega
  have hSLP : SLPAt z.mem PP (Ls.getD j (1, [])).2 F₀ := by
    rw [List.getD_eq_getElem _ _ hlt, ← hPP]
    exact (((hLs.2.2 j hlt).2).mono_mem hmF).mono (by omega)
  have hPlen : (Ls.getD j (1, [])).2.length ≤ B := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact hlen _ (List.getElem_mem hlt)
  have hal := evAlloc_le dim L hPlen
  rw [hA] at hal
  have hH₀ : GLPairListAt w z.mem P H F₀ := (hH.mono_mem hmF).mono (by omega)
  have f1 : Fits w (j + j) := hfit.of_le (by omega)
  have f2 : Fits w (q + 1 + 1 + (j + j)) := hfit.of_le (by omega)
  unfold body
  wram_exec [hj, zpl2, rP, zP, zd, zbeta, hF₀]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = z.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 120, 98 ≤ r.val → r ≠ t → x₁.regs r = z.regs r := by
    intro r hr ht
    have n₁ : r ≠ ePg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ ePp := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ eDd := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ eBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y', hy', hR, -, hlo', hhi', hmem', -, -, -, -, hout'⟩ :=
    SLPEvalGLW.exec_rename (natBank (k := 98) (n := 120) (by norm_num)) (natBank_injective _)
      hw x₁ (S := H) (P := (Ls.getD j (1, [])).2) (f := F₀) (L := L)
      (by show x₁.regs eFr = F₀; subst hx₁; wram_simp)
      (by show x₁.regs eDd = dim; subst hx₁; wram_simp)
      (by show x₁.regs eBeta = radix w; subst hx₁; wram_simp)
      (by show GLPairListAt w x₁.mem (x₁.regs ePg) H F₀; rw [em₁]; subst hx₁; wram_simp
          exact hH₀)
      (by show SLPAt x₁.mem (x₁.regs ePp) _ F₀; rw [em₁]; subst hx₁; wram_simp; exact hSLP)
      hLb (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y'.regs eFr = F' := ⟨_, rfl⟩
  obtain ⟨R, hRr⟩ : ∃ p, y'.regs eRes = p := ⟨_, rfl⟩
  have hR' : GLPairAt w y'.mem R (SLP.eval H (Ls.getD j (1, [])).2) F₁ := by
    rw [← hRr, ← hF₁]; exact hR
  have hlo₁ : F₀ ≤ F₁ := by rw [← hF₁]; exact hlo'
  have hhi₁ : F₁ ≤ F₀ + A := by
    have : y'.regs eFr ≤ F₀ + SLPEvalGLW.alloc dim L (Ls.getD j (1, [])).2.length := hhi'
    omega
  have k' : ∀ r : Fin 120, 98 ≤ r.val → r ≠ t → y'.regs r = z.regs r :=
    fun r hr ht => (hout' r (natBank_ne _ (by omega))).trans (g₁ r hr ht)
  have y'res1 : y'.regs res1 = f + 1 := (k' res1 (by decide) (by decide)).trans zres1
  have y'kk : y'.regs kk = j := (k' kk (by decide) (by decide)).trans hj
  have y'one : y'.regs one = 1 := (k' one (by decide) (by decide)).trans zone
  have hm' : ∀ a < F₀, y'.mem a = z.mem a := fun a ha => by rw [hmem' a ha, em₁]
  have hsj : y'.mem (f + 1 + j) = 2 ^ w - 1 := by
    rw [hm' _ (by omega)]
    exact hsent j le_rfl hlt
  have f4 : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have f5 : Fits w (j + 1) := hfit.of_le (by omega)
  have fF₁ : Fits w F₁ := hfit.of_le (by omega)
  have hcg : ∀ a, y'.mem a < 2 ^ w - 1 → Function.update y'.mem (f + 1 + j) R a = y'.mem a := by
    intro a ha
    by_cases hae : a = f + 1 + j
    · subst hae
      omega
    · rw [Function.update_of_ne hae]
  have post : ∀ z' : Data 120, z'.mem = Function.update y'.mem (f + 1 + j) R →
      z'.regs frontier = F₁ → z'.regs kk = j + 1 →
      (∀ r : Fin 120, 98 ≤ r.val → r ≠ frontier → r ≠ kk → r ≠ t → r ≠ u →
        z'.regs r = y'.regs r) →
      LInv w Ls H m₀ f A y₀ (j + 1) z' := by
    intro z' zm zf zk zr
    refine ⟨fun r hr h₁ h₂ h₃ h₄ => ?_, zk, ?_, ?_, fun a ha => ?_, fun j' hj' => ?_,
      fun j' hj₁ hj₂ => ?_⟩
    · rw [zr r hr h₁ h₂ h₃ h₄, k' r hr h₃]
      exact hreg r hr h₁ h₂ h₃ h₄
    · rw [zf]; omega
    · rw [zf]; omega
    · rw [zm, Function.update_of_ne (by omega), hm' a (by omega)]
      exact hmem a ha
    · rw [zm, zf]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · rw [Function.update_of_ne (show f + 1 + j' ≠ f + 1 + j by omega)]
        have h₀ := hvals j' hj'
        have h₁ : GLPairAt w y'.mem (y'.mem (f + 1 + j'))
            (SLP.eval H (Ls.getD j' (1, [])).2) F₁ := by
          rw [hm' _ (by omega)]
          exact (h₀.mono_mem hm').mono hlo₁
        exact GLPairAt.congr_sent hw fF₁ h₁ hcg
      · rw [Function.update_self]
        exact GLPairAt.congr_sent hw fF₁ hR' hcg
    · rw [zm, Function.update_of_ne (by omega), hm' _ (by omega)]
      exact hsent j' (by omega) hj₂
  refine WP.of_execWithin hy' ?_
  have htm := evTime_le dim L hPlen
  wram_exec [hF₁, hRr, y'res1, y'kk, y'one]
  exact ⟨by unfold bodyTime; omega, post _ (by wram_simp) (by wram_simp) (by wram_simp)
    (fun r hr h₁ h₂ h₃ h₄ => by wram_simp), by wram_simp⟩

set_option maxHeartbeats 4000000 in
/-- **The values of the programs of a list on the word RAM** (refines
`Ls.map fun z => SLP.eval H z.2`). For `w ≥ 2`, the radix in `beta`, `d` in `dd`, a list `Ls` of
permutations with programs at `pl` (`PermProgListAt`) and generators `H` with their inverses at
`pg` (`GLPairListAt`) below the frontier `f`, programs of at most `B` instructions, a digit bound
`L` on the entries of every element of `⟨H⟩`, and `f + alloc d L |Ls| B` fitting a word, the
program writes the list of the values `SLP.eval H z.2` (`GLPairListAt`, each value by
`SLPEvalGLW`) at `f`, within `time d L |Ls| B` instructions. The pointer cells of the result are
reserved first and filled with the sentinel `2^w - 1`, so storing a pointer keeps every value
computed before (`GLPairAt.congr_sent`). Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {N dim L B f : ℕ}
    {Ls : List (Equiv.Perm (Fin N) × SLP)} {H : List (GL (Fin dim) ℤ)}
    (hf : x.regs frontier = f) (hd : x.regs dd = dim) (hbeta : x.regs beta = radix w)
    (hLs : PermProgListAt w x.mem (x.regs pl) Ls f) (hH : GLPairListAt w x.mem (x.regs pg) H f)
    (hlen : ∀ z ∈ Ls, z.2.length ≤ B)
    (hLb : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L Ls.length B)) :
    ∃ y, ExecWithin w program x y (time dim L Ls.length B) ∧ y.regs res = f ∧
      GLPairListAt w y.mem f (Ls.map fun z => SLP.eval H z.2) (y.regs frontier) ∧
      f + 1 + Ls.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc dim L Ls.length B ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pl = x.regs pl ∧ y.regs pg = x.regs pg ∧
      y.regs dd = dim ∧ y.regs beta = radix w := by
  have hal : alloc dim L Ls.length B = 1 + Ls.length + Ls.length * SLPEvalGLW.alloc dim L B :=
    rfl
  obtain ⟨y₀, hy₀, hS⟩ := setup_exec hw x hf hLs (hfit.of_le (by omega))
  have hk := hS.keep
  have hLs₀ : PermProgListAt w y₀.mem (x.regs pl) Ls f := hLs.mono_mem hS.mem_lt
  have hH₀ : GLPairListAt w y₀.mem (x.regs pg) H f := hH.mono_mem hS.mem_lt
  have hI₀ : LInv w Ls H y₀.mem f (SLPEvalGLW.alloc dim L B) y₀ (y₀.regs kk) y₀ := by
    rw [hS.kk_eq]
    refine ⟨fun _ _ _ _ _ _ => rfl, hS.kk_eq, by rw [hS.fr_eq], by rw [hS.fr_eq]; omega,
      fun _ _ => rfl, fun j hj => absurd hj (by simp), fun j _ hj => hS.sent j hj⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := n)
    (body := body) (N := Ls.length) (T := bodyTime dim L B)
    (LInv w Ls H y₀.mem f (SLPEvalGLW.alloc dim L B) y₀)
    (fun y hy => by
      rw [hy.keep n (by decide) (by decide) (by decide) (by decide) (by decide), hS.n_eq])
    (fun y hy hlt => body_step hw y₀ (q := x.regs pl) (P := x.regs pg) hS.pl2_eq hS.res1_eq
      (by rw [hk pg (by decide) (by decide)]) (by rw [hk dd (by decide) (by decide), hd])
      (by rw [hk beta (by decide) (by decide), hbeta]) hS.one_eq hLs₀ hH₀ hlen hLb
      (hfit.of_le (by omega)) y hy hlt)
    (by rw [hS.kk_eq]; exact Nat.zero_le _) hI₀
  rw [hS.kk_eq, Nat.sub_zero] at hy₁
  have kp := hI₁.keep
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.of_execWithin hy₁ ?_
  have y₁res : y₁.regs res = f := by
    rw [kp res (by decide) (by decide) (by decide) (by decide) (by decide), hS.res_eq]
  refine ⟨by unfold time; omega, y₁res, ⟨?_, ?_, fun k hk' => ?_⟩, hI₁.lo, ?_,
    fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map]; have := hI₁.lo; omega
  · rw [List.length_map, hI₁.mem_lo f (by omega), hS.len]
  · rw [List.length_map] at hk'
    have h := hI₁.vals k hk'
    rw [List.getD_eq_getElem _ _ hk'] at h
    rw [List.getElem_map]
    exact h
  · have := hI₁.hi; omega
  · rw [hI₁.mem_lo c (by omega), hS.mem_lt c hc]
  · rw [kp pl (by decide) (by decide) (by decide) (by decide) (by decide),
      hk pl (by decide) (by decide)]
  · rw [kp pg (by decide) (by decide) (by decide) (by decide) (by decide),
      hk pg (by decide) (by decide)]
  · rw [kp dd (by decide) (by decide) (by decide) (by decide) (by decide),
      hk dd (by decide) (by decide), hd]
  · rw [kp beta (by decide) (by decide) (by decide) (by decide) (by decide),
      hk beta (by decide) (by decide), hbeta]

/-- **The values of the programs of a list on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 120 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {N dim L B f : ℕ} {Ls : List (Equiv.Perm (Fin N) × SLP)}
    {H : List (GL (Fin dim) ℤ)} (hf : x.regs (gr frontier) = f) (hd : x.regs (gr dd) = dim)
    (hbeta : x.regs (gr beta) = radix w)
    (hLs : PermProgListAt w x.mem (x.regs (gr pl)) Ls f)
    (hH : GLPairListAt w x.mem (x.regs (gr pg)) H f) (hlen : ∀ z ∈ Ls, z.2.length ≤ B)
    (hLb : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L Ls.length B)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L Ls.length B) ∧ y.regs (gr res) = f ∧
      GLPairListAt w y.mem f (Ls.map fun z => SLP.eval H z.2) (y.regs (gr frontier)) ∧
      f + 1 + Ls.length ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc dim L Ls.length B ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pl) = x.regs (gr pl) ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr dd) = dim ∧ y.regs (gr beta) = radix w ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hd hbeta hLs hH hlen hLb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end EvalProgsW

/-! ### `PermsW`: the action `ρ` on a list of matrices -/

namespace PermsW

open Algorithm RemoveRadicalW

variable {OM : MembershipOracle} {OQ : SimpleQuotientRepOracle}

/-- The number of registers of `RhoW`. -/
abbrev kR (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : ℕ :=
  32 + (32 + (96 + AltFactorsW.bk CM CQ))

/-- The bank of `RhoW`: register `j` is register `32 + j`. -/
def pbk (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (j : Fin (kR CM CQ)) :
    Fin (32 + kR CM CQ) := ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem pbk_injective (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (pbk CM CQ).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [pbk] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem pbk_ne (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (j : Fin (kR CM CQ))
    (i : Fin (32 + kR CM CQ)) (hi : i.val < 32) : pbk CM CQ j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [pbk] at this
  omega

section Regs

variable {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}

/-- Input: the matrices (`GLListAt`; preserved). -/
abbrev pl : Fin (32 + kR CM CQ) := ⟨0, by omega⟩
/-- Input: the factor generators `Ts` (`PermListListAt`; preserved). -/
abbrev pT : Fin (32 + kR CM CQ) := ⟨1, by omega⟩
/-- Input: the radical generators `gR` (`PermListAt`; preserved). -/
abbrev pR : Fin (32 + kR CM CQ) := ⟨2, by omega⟩
/-- Input: the indices `I_B` (a word array; preserved). -/
abbrev pB : Fin (32 + kR CM CQ) := ⟨3, by omega⟩
/-- Input: `|I_B|` (preserved). -/
abbrev nB : Fin (32 + kR CM CQ) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + kR CM CQ) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + kR CM CQ) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + kR CM CQ) := ⟨7, by omega⟩
/-- Output: the address of the list of permutations, the initial frontier. -/
abbrev res : Fin (32 + kR CM CQ) := ⟨8, by omega⟩
/-- The number of matrices. -/
abbrev n : Fin (32 + kR CM CQ) := ⟨9, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (32 + kR CM CQ) := ⟨10, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + kR CM CQ) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + kR CM CQ) := ⟨12, by omega⟩
/-- The address of the first pointer of the input list. -/
abbrev pl1 : Fin (32 + kR CM CQ) := ⟨13, by omega⟩
/-- The address of the first pointer of the output list. -/
abbrev res1 : Fin (32 + kR CM CQ) := ⟨14, by omega⟩
/-- Bank register `RhoW.pg`. -/
abbrev qPg : Fin (32 + kR CM CQ) := ⟨32, by unfold kR; omega⟩
/-- Bank register `RhoW.pT`. -/
abbrev qT : Fin (32 + kR CM CQ) := ⟨33, by unfold kR; omega⟩
/-- Bank register `RhoW.pR`. -/
abbrev qR : Fin (32 + kR CM CQ) := ⟨34, by unfold kR; omega⟩
/-- Bank register `RhoW.pB`. -/
abbrev qB : Fin (32 + kR CM CQ) := ⟨35, by unfold kR; omega⟩
/-- Bank register `RhoW.nB`. -/
abbrev qNB : Fin (32 + kR CM CQ) := ⟨36, by unfold kR; omega⟩
/-- Bank register `RhoW.beta`. -/
abbrev qBeta : Fin (32 + kR CM CQ) := ⟨37, by unfold kR; omega⟩
/-- Bank register `RhoW.half`. -/
abbrev qHalf : Fin (32 + kR CM CQ) := ⟨38, by unfold kR; omega⟩
/-- Bank register `RhoW.frontier`. -/
abbrev qFr : Fin (32 + kR CM CQ) := ⟨39, by unfold kR; omega⟩
/-- Bank register `RhoW.res`. -/
abbrev qRes : Fin (32 + kR CM CQ) := ⟨40, by unfold kR; omega⟩

end Regs

/-- One matrix: its image under `ρ` by `RhoW` at the frontier, and its pointer in the output. -/
def body (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := ram[
  t ← pl1 + kk; t ← *t; qPg ← t; qT ← pT; qR ← pR; qB ← pB; qNB ← nB; qBeta ← beta;
  qHalf ← half; qFr ← frontier;
  ⟪(RhoW.program CM CQ).rename (pbk CM CQ)⟫;
  frontier ← qFr; t ← res1 + kk; *t ← qRes; kk ← kk + one ]

/-- All matrices. -/
def loop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := .loop (.lt kk n) (body CM CQ)

/-- **The action `ρ` on a list of matrices** (refines
`gs.map fun g => Lemma10.omegaPerm OM OQ Ts gR (permOf3 g)`): reserve the output list (the length
and one pointer per matrix) at the frontier, then write the permutations above it. -/
def program (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := ram[
  one ← #1; res ← frontier; n ← *pl; *res ← n; pl1 ← pl + one; res1 ← res + one;
  frontier ← res1 + n; kk ← #0; ⟪loop CM CQ⟫ ]

/-- The instruction bound of one matrix (`RhoW.time` for dimension `d`, `k` factors, digit
bound `Lg` on the entries of the matrix and `L` on the factor lists). -/
def bodyTime (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k Lg L : ℕ) : ℕ :=
  RhoW.time CM CQ d k Lg L + 15

/-- **The instruction bound** for `m` matrices. -/
def time (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k Lg L m : ℕ) : ℕ :=
  m * (bodyTime CM CQ d k Lg L + 2) + 12

/-- **The cells allocated**: the output list and the permutations with their scratch. -/
def alloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k L m : ℕ) : ℕ :=
  1 + m + m * RhoW.alloc CM CQ d k L

/-- The invariant after `k` matrices, with `A` the allocation of one call of `RhoW`. -/
def Inv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (w : ℕ)
    (x : Data (32 + kR CM CQ)) {d : ℕ} (gs : List (GL (Fin d) ℤ))
    (Ts : List (List (Equiv.Perm (Fin (3 ^ d))))) (gR : List (Equiv.Perm (Fin (3 ^ d))))
    (f A : ℕ) (k : ℕ) (y : Data (32 + kR CM CQ)) : Prop :=
  (∀ i : Fin (32 + kR CM CQ), i.val < 7 → y.regs i = x.regs i) ∧ y.regs res = f ∧
    y.regs n = gs.length ∧ y.regs one = 1 ∧ y.regs pl1 = x.regs pl + 1 ∧
    y.regs res1 = f + 1 ∧ f + 1 + gs.length ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 1 + gs.length + k * A ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.mem f = gs.length ∧
    ∀ j (hj : j < gs.length), j < k →
      PermAt w y.mem (y.mem (f + 1 + j)) (Lemma10.omegaPerm OM OQ Ts gR (permOf3 gs[j]))
          (y.regs frontier) ∧
        f + 1 + gs.length ≤ y.mem (f + 1 + j)

set_option maxHeartbeats 4000000 in
/-- **One matrix.** -/
theorem body_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) {x : Data (32 + kR CM CQ)} {d f Lg L PB : ℕ} {gs : List (GL (Fin d) ℤ)}
    {Ts : List (List (Equiv.Perm (Fin (3 ^ d))))} {gR : List (Equiv.Perm (Fin (3 ^ d)))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hgs : GLListAt w x.mem (x.regs pl) gs f)
    (hLg : ∀ g ∈ gs, ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hTs : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hpB : x.regs pB = PB) (hnB : x.regs nB = (Lemma10.ibIdx OM OQ Ts gR).length)
    (hB : WordsAt x.mem PB ((Lemma10.ibIdx OM OQ Ts gR).map Fin.val) f)
    (hfit : Fits w (f + alloc CM CQ d Ts.length L gs.length)) (y : Data (32 + kR CM CQ))
    (hy : Inv CM CQ w x gs Ts gR f (RhoW.alloc CM CQ d Ts.length L) (y.regs kk) y)
    (hlt : y.regs kk < gs.length) :
    ∃ z, ExecWithin w (body CM CQ) y z (bodyTime CM CQ d Ts.length Lg L) ∧
      Inv CM CQ w x gs Ts gR f (RhoW.alloc CM CQ d Ts.length L) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, hres, hn, hone, hpl1, hres1, hlo, hhi, hmem, hlen, hperm⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hperm
  have hal : alloc CM CQ d Ts.length L gs.length =
      1 + gs.length + gs.length * RhoW.alloc CM CQ d Ts.length L := rfl
  have hgsf := hgs.1
  have hkA : (k + 1) * RhoW.alloc CM CQ d Ts.length L ≤
      gs.length * RhoW.alloc CM CQ d Ts.length L := Nat.mul_le_mul_right _ hlt
  have hkA' : k * RhoW.alloc CM CQ d Ts.length L + RhoW.alloc CM CQ d Ts.length L =
      (k + 1) * RhoW.alloc CM CQ d Ts.length L := by ring
  have hfF : Fits w (F + RhoW.alloc CM CQ d Ts.length L) := hfit.of_le (by omega)
  have hfpk : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
  have hffk : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hyk : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := hmem _ (by omega)
  have ypl : y.regs pl = x.regs pl := hkeep pl (by simp)
  have ypT : y.regs pT = x.regs pT := hkeep pT (by simp)
  have ypR : y.regs pR = x.regs pR := hkeep pR (by simp)
  have ypB : y.regs pB = PB := (hkeep pB (by simp)).trans hpB
  have ynB : y.regs nB = (Lemma10.ibIdx OM OQ Ts gR).length := (hkeep nB (by simp)).trans hnB
  have ybeta : y.regs beta = radix w := (hkeep beta (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 := (hkeep half (by simp)).trans hhalf
  have hgk : IntMatTableAt w y.mem (x.mem (x.regs pl + 1 + k)) gs[k].1 F :=
    ((hgs.2.2 k hlt).mono_mem hmem).mono (by omega)
  have hLk : ∀ i j, digitLen w (gs[k].1 i j).natAbs ≤ Lg := hLg _ (List.getElem_mem hlt)
  unfold body
  wram_exec [hpl1, hk, hyk, ypT, ypR, ypB, ynB, ybeta, yhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (32 + kR CM CQ), r.val < 32 → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ qPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ qT := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ qR := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ qB := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ qNB := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ qBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ qHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ qFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  obtain ⟨y₂, hy₂, hP₂, hlo₂, hhi₂, hmem₂, -, hout₂⟩ :=
    RhoW.exec_rename CM CQ (pbk CM CQ) (pbk_injective CM CQ) hw y₁ (f := F) (Lg := Lg) (L := L)
      (PB := PB) (g := gs[k]) (Ts := Ts) (gR := gR)
      (by show y₁.regs qFr = F; subst hy₁; wram_simp)
      (by show y₁.regs qBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs qHalf = w / 2; subst hy₁; wram_simp)
      (by show IntMatTableAt w y₁.mem (y₁.regs qPg) gs[k].1 F
          rw [em₁]; subst hy₁; wram_simp; exact hgk)
      hLk
      (by show PermListListAt w y₁.mem (y₁.regs qT) Ts F
          rw [em₁]; subst hy₁; wram_simp
          exact permListListAt_raise (hTs.mono_mem hmem) (by omega))
      (by show PermListAt w y₁.mem (y₁.regs qR) gR F
          rw [em₁]; subst hy₁; wram_simp
          exact (hR.mono_mem hmem).mono (by omega))
      hL
      (by show y₁.regs qB = PB; subst hy₁; wram_simp)
      (by show y₁.regs qNB = _; subst hy₁; wram_simp)
      (by rw [em₁]; exact (hB.mono_mem hmem).mono (by omega))
      hfF
  obtain ⟨R, hRr⟩ : ∃ p, y₂.regs qRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs qFr = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem R (Lemma10.omegaPerm OM OQ Ts gR (permOf3 gs[k])) F₂ := by
    rw [← hRr, ← hF₂]; exact hP₂
  have hlo₂' : F ≤ R := by rw [← hRr]; exact hlo₂
  have hhi₂' : F₂ ≤ F + RhoW.alloc CM CQ d Ts.length L := by rw [← hF₂]; exact hhi₂
  have hRF := hP₂'.1
  have k₂ : ∀ r : Fin (32 + kR CM CQ), r.val < 32 → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r fun j => pbk_ne CM CQ j r hr
  have y₂res1 : y₂.regs res1 = f + 1 := by
    rw [k₂ res1 (by simp), g₁ res1 (by simp) (by simp), hres1]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by simp), g₁ kk (by simp) (by simp), hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), g₁ one (by simp) (by simp), hone]
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have fR : Fits w F₂ := hfit.of_le (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hRr, hF₂, y₂res1, y₂kk, y₂one]
  refine ⟨by unfold bodyTime; omega, ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun c hc => ?_, ?_, fun j hj hjk => ?_⟩, by wram_simp [y₂kk]⟩
  · have n₁ : i ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : i ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [k₂ i (by omega), g₁ i (by omega) n₂, hkeep i hi]
  · wram_simp
    rw [k₂ res (by simp), g₁ res (by simp) (by simp), hres]
  · wram_simp
    rw [k₂ n (by simp), g₁ n (by simp) (by simp), hn]
  · wram_simp [y₂one]
  · wram_simp
    rw [k₂ pl1 (by simp), g₁ pl1 (by simp) (by simp), hpl1]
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

set_option maxHeartbeats 4000000 in
/-- **The action `ρ` on a list of matrices** (refines
`gs.map fun g => Lemma10.omegaPerm OM OQ Ts gR (permOf3 g)`, hence `gs.map rhoCore` for the
factors of Lemma 10). With matrices `gs` at `pl` (`GLListAt`, entries of at most `Lg` digits),
the factor generators `Ts` at `pT`, `gR` at `pR`, the indices `I_B` at `pB` with their number in
`nB`, all below the frontier `f`, every `Tsᵢ ++ gR` of at most `L` entries, the radix in `beta`,
`w / 2` in `half`, and `f + alloc CM CQ d |Ts| L |gs|` fitting a word, the program writes the list
of the permutations at `f` (`PermListAt`: the length, then one pointer per matrix, each
permutation computed by `RhoW` above the list), leaves `f` in `res`, within
`time CM CQ d |Ts| Lg L |gs|` instructions. Memory below `f` and the input registers are
unchanged. -/
theorem exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + kR CM CQ)) {d f Lg L PB : ℕ} {gs : List (GL (Fin d) ℤ)}
    {Ts : List (List (Equiv.Perm (Fin (3 ^ d))))} {gR : List (Equiv.Perm (Fin (3 ^ d)))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hgs : GLListAt w x.mem (x.regs pl) gs f)
    (hLg : ∀ g ∈ gs, ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hTs : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hpB : x.regs pB = PB) (hnB : x.regs nB = (Lemma10.ibIdx OM OQ Ts gR).length)
    (hB : WordsAt x.mem PB ((Lemma10.ibIdx OM OQ Ts gR).map Fin.val) f)
    (hfit : Fits w (f + alloc CM CQ d Ts.length L gs.length)) :
    ∃ y, ExecWithin w (program CM CQ) x y (time CM CQ d Ts.length Lg L gs.length) ∧
      y.regs res = f ∧
      PermListAt w y.mem f (gs.map fun g => Lemma10.omegaPerm OM OQ Ts gR (permOf3 g))
        (y.regs frontier) ∧
      f + 1 + gs.length ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc CM CQ d Ts.length L gs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + kR CM CQ), i.val < 7 → y.regs i = x.regs i := by
  have hal : alloc CM CQ d Ts.length L gs.length =
      1 + gs.length + gs.length * RhoW.alloc CM CQ d Ts.length L := rfl
  have hgsf := hgs.1
  have hgslen := hgs.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + gs.length) := hfit.of_le (by omega)
  have hfpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hgslen]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hfr₁ : y₁.regs frontier = f + 1 + gs.length := by subst hy₁; wram_simp [hf]
  have hI₁ : Inv CM CQ w x gs Ts gR f (RhoW.alloc CM CQ d Ts.length L) (y₁.regs kk) y₁ := by
    rw [hkk₁]
    refine ⟨fun i hi => ?_, by subst hy₁; wram_simp, by subst hy₁; wram_simp,
      by subst hy₁; wram_simp, by subst hy₁; wram_simp, by subst hy₁; wram_simp [hf],
      by rw [hfr₁], by rw [hfr₁]; omega, fun c hc => ?_, ?_,
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · have n₁ : i ≠ one := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : i ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : i ≠ n := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : i ≠ pl1 := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : i ≠ res1 := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : i ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : i ≠ kk := Fin.ne_of_val_ne (by simp; omega)
      subst hy₁
      wram_simp
    · subst hy₁
      simp only [Data.set_mem_apply, Data.write_mem_of_ne (show c ≠ f by omega)]
    · subst hy₁
      simp only [Data.set_mem_apply, Data.write_mem_self]
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := n)
    (body := body CM CQ) (N := gs.length) (T := bodyTime CM CQ d Ts.length Lg L)
    (Inv CM CQ w x gs Ts gR f (RhoW.alloc CM CQ d Ts.length L))
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => body_step CM CQ hw hbeta hhalf hgs hLg hTs hR hL hpB hnB hB hfit y hy hlt)
    (by rw [hkk₁]; exact Nat.zero_le _) hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hkeep, hres, -, -, -, -, hlo, hhi, hmem, hlen, hperm⟩ := hI₂
  refine ⟨by unfold time; omega, hres, ⟨?_, ?_, fun k hk => ?_⟩, hlo, ?_, hmem, hkeep⟩
  · rw [List.length_map]; omega
  · rw [List.length_map]; exact hlen
  · rw [List.length_map] at hk
    rw [List.getElem_map]
    exact (hperm k hk hk).1
  · rw [hal]
    have := Nat.mul_le_mul_right (RhoW.alloc CM CQ d Ts.length L) (le_refl gs.length)
    omega

/-- **The action `ρ` on a list of matrices, on renamed registers.** -/
theorem exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r w : ℕ}
    (gr : Fin (32 + kR CM CQ) → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r)
    {d f Lg L PB : ℕ} {gs : List (GL (Fin d) ℤ)} {Ts : List (List (Equiv.Perm (Fin (3 ^ d))))}
    {gR : List (Equiv.Perm (Fin (3 ^ d)))}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hgs : GLListAt w x.mem (x.regs (gr pl)) gs f)
    (hLg : ∀ g ∈ gs, ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hTs : PermListListAt w x.mem (x.regs (gr pT)) Ts f)
    (hR : PermListAt w x.mem (x.regs (gr pR)) gR f) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hpB : x.regs (gr pB) = PB) (hnB : x.regs (gr nB) = (Lemma10.ibIdx OM OQ Ts gR).length)
    (hB : WordsAt x.mem PB ((Lemma10.ibIdx OM OQ Ts gR).map Fin.val) f)
    (hfit : Fits w (f + alloc CM CQ d Ts.length L gs.length)) :
    ∃ y, ExecWithin w ((program CM CQ).rename gr) x y (time CM CQ d Ts.length Lg L gs.length) ∧
      y.regs (gr res) = f ∧
      PermListAt w y.mem f (gs.map fun g => Lemma10.omegaPerm OM OQ Ts gR (permOf3 g))
        (y.regs (gr frontier)) ∧
      f + 1 + gs.length ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc CM CQ d Ts.length L gs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (32 + kR CM CQ), i.val < 7 → y.regs (gr i) = x.regs (gr i)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec CM CQ hw (x.comap gr) hf hbeta hhalf hgs hLg hTs hR hL hpB
      hnB hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end PermsW

section Program

open Algorithm

/-! ### The cited codes and the register file -/

/-- **The cited codes used by Lemma 10**: constructive membership, [KL90] P16(i), P15(i),
P11(iii), P6(i), and [LST26, Thm. 2.11]. -/
structure Codes (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) (OL : SimpleQuotientRepOracle) where
  /-- Constructive membership. -/
  CM : MembershipCode M
  /-- [KL90, P16(i)]: the solvable radical. -/
  CP : QuotientSolvableRadicalCode P16
  /-- [KL90, P15(i)]: the socle. -/
  C15 : QuotientSocleCode O15
  /-- [KL90, P11(iii)]: a chief series. -/
  C11 : QuotientChiefSeriesCode O11
  /-- [KL90, P6(i)]: centralizers. -/
  C6 : QuotientCentralizerCode O6
  /-- [LST26, Thm. 2.11]: minimal-degree representations of simple quotients. -/
  CQ : SimpleQuotientRepCode OL

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle}
  {O6 : QuotientCentralizerOracle} {OL : SimpleQuotientRepOracle}

/-- The size of the shared bank of the routines (registers `64, …`): it holds every routine
called. -/
def bkSize (K : Codes M P16 O15 O11 O6 OL) : ℕ :=
  (258 + (K.CP.r + K.CM.r)) + (32 + SocleFactorsW.bk K.C15 K.C11 K.C6) +
    (32 + PermsW.kR K.CM K.CQ) + (24 + (32 + PairStabW.GenPairW.bG K.CM K.CQ)) +
    (52 + PairStabW.PairTransversalW.bk K.CM) + 128

/-- The bank: register `j` of a routine is register `64 + j`. -/
def bank (K : Codes M P16 O15 O11 O6 OL) {k : ℕ} (h : k ≤ bkSize K) (j : Fin k) :
    Fin (64 + bkSize K) := ⟨64 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem bank_injective (K : Codes M P16 O15 O11 O6 OL) {k : ℕ} (h : k ≤ bkSize K) :
    (bank K h).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 63`. -/
theorem bank_ne (K : Codes M P16 O15 O11 O6 OL) {k : ℕ} (h : k ≤ bkSize K) (j : Fin k)
    (i : Fin (64 + bkSize K)) (hi : i.val < 64) : bank K h j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

/-- `PowsW` fits the bank. -/
theorem hPows (K : Codes M P16 O15 O11 O6 OL) : 8 ≤ bkSize K := by unfold bkSize; omega
/-- `RemoveRadicalW` fits the bank. -/
theorem hRR (K : Codes M P16 O15 O11 O6 OL) : 258 + (K.CP.r + K.CM.r) ≤ bkSize K := by
  unfold bkSize; omega
/-- `PermOf3ListW` fits the bank. -/
theorem h42 (K : Codes M P16 O15 O11 O6 OL) : 42 ≤ bkSize K := by unfold bkSize; omega
/-- The code of [KL90, P16(i)] fits the bank. -/
theorem hCP (K : Codes M P16 O15 O11 O6 OL) : K.CP.r ≤ bkSize K := by unfold bkSize; omega
/-- `SocleFactorsW` fits the bank. -/
theorem hSF (K : Codes M P16 O15 O11 O6 OL) :
    32 + SocleFactorsW.bk K.C15 K.C11 K.C6 ≤ bkSize K := by
  unfold bkSize; omega
/-- `IbIdxW` fits the bank. -/
theorem hIb (K : Codes M P16 O15 O11 O6 OL) :
    32 + (96 + AltFactorsW.bk K.CM K.CQ) ≤ bkSize K := by
  unfold bkSize PermsW.kR; omega
/-- `GatherW` and `GLOneW` fit the bank. -/
theorem h16 (K : Codes M P16 O15 O11 O6 OL) : 16 ≤ bkSize K := by unfold bkSize; omega
/-- `AssignW` fits the bank. -/
theorem hAs (K : Codes M P16 O15 O11 O6 OL) :
    24 + (32 + PairStabW.GenPairW.bG K.CM K.CQ) ≤ bkSize K := by unfold bkSize; omega
/-- `PairTransversalW` and `PairStabGensW` fit the bank. -/
theorem hPT (K : Codes M P16 O15 O11 O6 OL) :
    52 + PairStabW.PairTransversalW.bk K.CM ≤ bkSize K := by unfold bkSize; omega
/-- `EvalProgsW` fits the bank. -/
theorem h120 (K : Codes M P16 O15 O11 O6 OL) : 120 ≤ bkSize K := by unfold bkSize; omega
/-- `PairFstListW` fits the bank. -/
theorem h10 (K : Codes M P16 O15 O11 O6 OL) : 10 ≤ bkSize K := by unfold bkSize; omega
/-- `ProdTransW` fits the bank. -/
theorem h101 (K : Codes M P16 O15 O11 O6 OL) : 101 ≤ bkSize K := by unfold bkSize; omega
/-- `RhoW` fits the bank. -/
theorem hRho (K : Codes M P16 O15 O11 O6 OL) :
    32 + (32 + (96 + AltFactorsW.bk K.CM K.CQ)) ≤ bkSize K := by unfold bkSize PermsW.kR; omega
/-- `PermsW` fits the bank. -/
theorem hPm (K : Codes M P16 O15 O11 O6 OL) : 32 + PermsW.kR K.CM K.CQ ≤ bkSize K := by
  unfold bkSize; omega

section Regs

variable {K : Codes M P16 O15 O11 O6 OL}

/-- Input: the generators `S` of `G` (`GLListAt`; preserved). -/
abbrev pS : Fin (64 + bkSize K) := ⟨0, by omega⟩
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin (64 + bkSize K) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (64 + bkSize K) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (64 + bkSize K) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (64 + bkSize K) := ⟨4, by omega⟩
/-- Output: the degree `m = |Ω|`. -/
abbrev resM : Fin (64 + bkSize K) := ⟨5, by omega⟩
/-- Output: the generators of `J` (`GLListAt`). -/
abbrev resG : Fin (64 + bkSize K) := ⟨6, by omega⟩
/-- Output: the generators of `J` with their inverses (`GLPairListAt`). -/
abbrev resGP : Fin (64 + bkSize K) := ⟨7, by omega⟩
/-- Output: their images under `ρ` (`PermListAt`). -/
abbrev resP : Fin (64 + bkSize K) := ⟨8, by omega⟩
/-- Output: the left transversal of `G/J` with inverses (`GLPairListAt`). -/
abbrev resT : Fin (64 + bkSize K) := ⟨9, by omega⟩
/-- Unused input register (a pointer to `Q`, for the contract of the caller; never touched). -/
abbrev pq : Fin (64 + bkSize K) := ⟨10, by omega⟩
/-- Unused input register (the generators with inverses, for the contract of the caller; never
touched). -/
abbrev ph : Fin (64 + bkSize K) := ⟨11, by omega⟩
/-- `3^d`. -/
abbrev n3 : Fin (64 + bkSize K) := ⟨12, by omega⟩
/-- The flag of Lemma 9. -/
abbrev flag : Fin (64 + bkSize K) := ⟨13, by omega⟩
/-- Constant one. -/
abbrev one : Fin (64 + bkSize K) := ⟨14, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (64 + bkSize K) := ⟨15, by omega⟩
/-- The address of a cell holding `0` (the empty list). -/
abbrev pE : Fin (64 + bkSize K) := ⟨16, by omega⟩
/-- The generators of `H` with inverses (`GLPairListAt`). -/
abbrev pH : Fin (64 + bkSize K) := ⟨17, by omega⟩
/-- The transversal `T₁` of `G/H` with inverses (`GLPairListAt`). -/
abbrev pT1 : Fin (64 + bkSize K) := ⟨18, by omega⟩
/-- The generators of `H` (`GLListAt`). -/
abbrev pHL : Fin (64 + bkSize K) := ⟨19, by omega⟩
/-- `S.map permOf3` (`PermListAt`). -/
abbrev p3S : Fin (64 + bkSize K) := ⟨20, by omega⟩
/-- The radical generators `radicalPerms P16 S` (`PermListAt`). -/
abbrev pR : Fin (64 + bkSize K) := ⟨21, by omega⟩
/-- The socle factors `factorsF P16 O15 O11 O6 S` (`PermListListAt`). -/
abbrev pTs : Fin (64 + bkSize K) := ⟨22, by omega⟩
/-- The indices `I_B` (a word array). -/
abbrev pB : Fin (64 + bkSize K) := ⟨23, by omega⟩
/-- `|I_B|`. -/
abbrev nB : Fin (64 + bkSize K) := ⟨24, by omega⟩
/-- The factors of `I_B` (`PermListListAt`). -/
abbrev pIB : Fin (64 + bkSize K) := ⟨25, by omega⟩
/-- `H.map permOf3` (`PermListAt`). -/
abbrev pH3 : Fin (64 + bkSize K) := ⟨26, by omega⟩
/-- The assignment (`PairListAt`). -/
abbrev pA : Fin (64 + bkSize K) := ⟨27, by omega⟩
/-- The transversal of `H/J` (`PermProgListAt`). -/
abbrev pPT : Fin (64 + bkSize K) := ⟨28, by omega⟩
/-- The generators of `J` with programs (`PermProgListAt`). -/
abbrev pPS : Fin (64 + bkSize K) := ⟨29, by omega⟩
/-- The transversal of `H/J` as matrices (`GLPairListAt`). -/
abbrev pT2 : Fin (64 + bkSize K) := ⟨30, by omega⟩
/-- The identity (`GLPairAt`). -/
abbrev pId : Fin (64 + bkSize K) := ⟨31, by omega⟩
/-- Scratch. -/
abbrev t : Fin (64 + bkSize K) := ⟨32, by omega⟩

/-- Bank register `PowsW.dd`. -/
abbrev wDd : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `PowsW.n3`. -/
abbrev wN3 : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.pS`. -/
abbrev rS : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.dd`. -/
abbrev rDd : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.beta`. -/
abbrev rBeta : Fin (64 + bkSize K) := ⟨66, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.half`. -/
abbrev rHalf : Fin (64 + bkSize K) := ⟨67, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.frontier`. -/
abbrev rFr : Fin (64 + bkSize K) := ⟨68, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.flag`. -/
abbrev rFlag : Fin (64 + bkSize K) := ⟨69, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.resH`. -/
abbrev rResH : Fin (64 + bkSize K) := ⟨70, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.resT`. -/
abbrev rResT : Fin (64 + bkSize K) := ⟨71, by unfold bkSize; omega⟩
/-- Bank register `RemoveRadicalW.resHL`. -/
abbrev rResHL : Fin (64 + bkSize K) := ⟨72, by unfold bkSize; omega⟩
/-- Bank register `PermOf3ListW.pl`. -/
abbrev aPl : Fin (64 + bkSize K) := ⟨96, by unfold bkSize; omega⟩
/-- Bank register `PermOf3ListW.beta`. -/
abbrev aBeta : Fin (64 + bkSize K) := ⟨97, by unfold bkSize; omega⟩
/-- Bank register `PermOf3ListW.frontier`. -/
abbrev aFr : Fin (64 + bkSize K) := ⟨98, by unfold bkSize; omega⟩
/-- Bank register `PermOf3ListW.res`. -/
abbrev aRes : Fin (64 + bkSize K) := ⟨99, by unfold bkSize; omega⟩
/-- Bank register `SocleFactorsW.pG`. -/
abbrev sG : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `SocleFactorsW.pR`. -/
abbrev sR : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `SocleFactorsW.nn`. -/
abbrev sNn : Fin (64 + bkSize K) := ⟨66, by unfold bkSize; omega⟩
/-- Bank register `SocleFactorsW.beta`. -/
abbrev sBeta : Fin (64 + bkSize K) := ⟨67, by unfold bkSize; omega⟩
/-- Bank register `SocleFactorsW.half`. -/
abbrev sHalf : Fin (64 + bkSize K) := ⟨68, by unfold bkSize; omega⟩
/-- Bank register `SocleFactorsW.frontier`. -/
abbrev sFr : Fin (64 + bkSize K) := ⟨69, by unfold bkSize; omega⟩
/-- Bank register `SocleFactorsW.res`. -/
abbrev sRes : Fin (64 + bkSize K) := ⟨70, by unfold bkSize; omega⟩
/-- Bank register `IbIdxW.pT`. -/
abbrev iT : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `IbIdxW.pR`. -/
abbrev iR : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `IbIdxW.nn`. -/
abbrev iNn : Fin (64 + bkSize K) := ⟨66, by unfold bkSize; omega⟩
/-- Bank register `IbIdxW.beta`. -/
abbrev iBeta : Fin (64 + bkSize K) := ⟨67, by unfold bkSize; omega⟩
/-- Bank register `IbIdxW.half`. -/
abbrev iHalf : Fin (64 + bkSize K) := ⟨68, by unfold bkSize; omega⟩
/-- Bank register `IbIdxW.frontier`. -/
abbrev iFr : Fin (64 + bkSize K) := ⟨69, by unfold bkSize; omega⟩
/-- Bank register `IbIdxW.res`. -/
abbrev iRes : Fin (64 + bkSize K) := ⟨70, by unfold bkSize; omega⟩
/-- Bank register `IbIdxW.cnt`. -/
abbrev iCnt : Fin (64 + bkSize K) := ⟨71, by unfold bkSize; omega⟩
/-- Bank register `GatherW.pv`. -/
abbrev gV : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `GatherW.pi`. -/
abbrev gI : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `GatherW.n`. -/
abbrev gN : Fin (64 + bkSize K) := ⟨66, by unfold bkSize; omega⟩
/-- Bank register `GatherW.frontier`. -/
abbrev gFr : Fin (64 + bkSize K) := ⟨67, by unfold bkSize; omega⟩
/-- Bank register `GatherW.res`. -/
abbrev gRes : Fin (64 + bkSize K) := ⟨68, by unfold bkSize; omega⟩
/-- Bank register `AssignW.pIB`. -/
abbrev uIB : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `AssignW.pR`. -/
abbrev uR : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `AssignW.nn`. -/
abbrev uNn : Fin (64 + bkSize K) := ⟨66, by unfold bkSize; omega⟩
/-- Bank register `AssignW.beta`. -/
abbrev uBeta : Fin (64 + bkSize K) := ⟨67, by unfold bkSize; omega⟩
/-- Bank register `AssignW.half`. -/
abbrev uHalf : Fin (64 + bkSize K) := ⟨68, by unfold bkSize; omega⟩
/-- Bank register `AssignW.frontier`. -/
abbrev uFr : Fin (64 + bkSize K) := ⟨69, by unfold bkSize; omega⟩
/-- Bank register `AssignW.res`. -/
abbrev uRes : Fin (64 + bkSize K) := ⟨70, by unfold bkSize; omega⟩
/-- Bank register `ActOrbitW.pS`. -/
abbrev oS : Fin (64 + bkSize K) := ⟨84, by unfold bkSize; omega⟩
/-- Bank register `ActOrbitW.px0`. -/
abbrev oX : Fin (64 + bkSize K) := ⟨85, by unfold bkSize; omega⟩
/-- Bank register `ActOrbitW.pc`. -/
abbrev oC : Fin (64 + bkSize K) := ⟨86, by unfold bkSize; omega⟩
/-- Bank register `ActOrbitW.nn`. -/
abbrev oNn : Fin (64 + bkSize K) := ⟨87, by unfold bkSize; omega⟩
/-- Bank register `ActOrbitW.beta`. -/
abbrev oBeta : Fin (64 + bkSize K) := ⟨88, by unfold bkSize; omega⟩
/-- Bank register `ActOrbitW.half`. -/
abbrev oHalf : Fin (64 + bkSize K) := ⟨89, by unfold bkSize; omega⟩
/-- Bank register `ActOrbitW.frontier`. -/
abbrev oFr : Fin (64 + bkSize K) := ⟨90, by unfold bkSize; omega⟩
/-- Bank register `ActOrbitW.res`. -/
abbrev oRes : Fin (64 + bkSize K) := ⟨91, by unfold bkSize; omega⟩
/-- Bank register `EvalProgsW.pl`. -/
abbrev ePl : Fin (64 + bkSize K) := ⟨162, by unfold bkSize; omega⟩
/-- Bank register `EvalProgsW.pg`. -/
abbrev eG : Fin (64 + bkSize K) := ⟨163, by unfold bkSize; omega⟩
/-- Bank register `EvalProgsW.dd`. -/
abbrev eDd : Fin (64 + bkSize K) := ⟨164, by unfold bkSize; omega⟩
/-- Bank register `EvalProgsW.beta`. -/
abbrev eBeta : Fin (64 + bkSize K) := ⟨165, by unfold bkSize; omega⟩
/-- Bank register `EvalProgsW.frontier`. -/
abbrev eFr : Fin (64 + bkSize K) := ⟨166, by unfold bkSize; omega⟩
/-- Bank register `EvalProgsW.res`. -/
abbrev eRes : Fin (64 + bkSize K) := ⟨167, by unfold bkSize; omega⟩
/-- Bank register `PairFstListW.pl`. -/
abbrev fPl : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `PairFstListW.frontier`. -/
abbrev fFr : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `PairFstListW.res`. -/
abbrev fRes : Fin (64 + bkSize K) := ⟨66, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.p1`. -/
abbrev tP1 : Fin (64 + bkSize K) := ⟨148, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.p2`. -/
abbrev tP2 : Fin (64 + bkSize K) := ⟨149, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.beta`. -/
abbrev tBeta : Fin (64 + bkSize K) := ⟨150, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.frontier`. -/
abbrev tFr : Fin (64 + bkSize K) := ⟨151, by unfold bkSize; omega⟩
/-- Bank register `ProdTransW.res`. -/
abbrev tRes : Fin (64 + bkSize K) := ⟨152, by unfold bkSize; omega⟩
/-- Bank register `GLOneW.dd`. -/
abbrev lDd : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `GLOneW.frontier`. -/
abbrev lFr : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `GLOneW.res`. -/
abbrev lRes : Fin (64 + bkSize K) := ⟨66, by unfold bkSize; omega⟩
/-- Bank register `RhoW.pg` (also `PermsW.pl`). -/
abbrev zPg : Fin (64 + bkSize K) := ⟨64, by unfold bkSize; omega⟩
/-- Bank register `RhoW.pT` (also `PermsW.pT`). -/
abbrev zT : Fin (64 + bkSize K) := ⟨65, by unfold bkSize; omega⟩
/-- Bank register `RhoW.pR` (also `PermsW.pR`). -/
abbrev zR : Fin (64 + bkSize K) := ⟨66, by unfold bkSize; omega⟩
/-- Bank register `RhoW.pB` (also `PermsW.pB`). -/
abbrev zB : Fin (64 + bkSize K) := ⟨67, by unfold bkSize; omega⟩
/-- Bank register `RhoW.nB` (also `PermsW.nB`). -/
abbrev zNB : Fin (64 + bkSize K) := ⟨68, by unfold bkSize; omega⟩
/-- Bank register `RhoW.beta` (also `PermsW.beta`). -/
abbrev zBeta : Fin (64 + bkSize K) := ⟨69, by unfold bkSize; omega⟩
/-- Bank register `RhoW.half` (also `PermsW.half`). -/
abbrev zHalf : Fin (64 + bkSize K) := ⟨70, by unfold bkSize; omega⟩
/-- Bank register `RhoW.frontier` (also `PermsW.frontier`). -/
abbrev zFr : Fin (64 + bkSize K) := ⟨71, by unfold bkSize; omega⟩
/-- Bank register `RhoW.res` (also `PermsW.res`). -/
abbrev zRes : Fin (64 + bkSize K) := ⟨72, by unfold bkSize; omega⟩

/-- Bank register `CP.pG` (the roles of the code of [KL90, P16(i)] in the bank). -/
abbrev qG : Fin (64 + bkSize K) := bank K (hCP K) K.CP.pG
/-- Bank register `CP.pK`. -/
abbrev qK : Fin (64 + bkSize K) := bank K (hCP K) K.CP.pK
/-- Bank register `CP.beta`. -/
abbrev qBeta : Fin (64 + bkSize K) := bank K (hCP K) K.CP.beta
/-- Bank register `CP.half`. -/
abbrev qHalf : Fin (64 + bkSize K) := bank K (hCP K) K.CP.half
/-- Bank register `CP.frontier`. -/
abbrev qFr : Fin (64 + bkSize K) := bank K (hCP K) K.CP.frontier
/-- Bank register `CP.res`. -/
abbrev qRes : Fin (64 + bkSize K) := bank K (hCP K) K.CP.res

end Regs

/-! ### The program -/

/-- Stage 1: the constants, the empty list, `3^d` (`PowsW`), and Lemma 9 (`RemoveRadicalW`): the
generators of `H` and the transversal `T₁` (both empty if the search fails). -/
def stage1 (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  one ← #1; zero ← #0; pE ← frontier; *pE ← zero; frontier ← pE + one;
  wDd ← dd; ⟪RemoveRadicalW.PowsW.program.rename (bank K (hPows K))⟫; n3 ← wN3;
  rS ← pS; rDd ← dd; rBeta ← beta; rHalf ← half; rFr ← frontier;
  ⟪(RemoveRadicalW.program K.CP K.CM).rename (bank K (hRR K))⟫; flag ← rFlag; frontier ← rFr;
  if flag = one then [ pH ← rResH; pT1 ← rResT; pHL ← rResHL ]
    else [ pH ← pE; pT1 ← pE; pHL ← pE ] ]

/-- Stage 2: `S.map permOf3` (`PermOf3ListW`) and the radical `radicalPerms P16 S` ([KL90,
P16(i)] on `S.map permOf3` and the empty list). -/
def stage2 (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  aPl ← pS; aBeta ← beta; aFr ← frontier;
  ⟪PermOf3ListW.program.rename (bank K (h42 K))⟫; p3S ← aRes; frontier ← aFr;
  qG ← p3S; qK ← pE; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪K.CP.code.rename (bank K (hCP K))⟫; pR ← qRes; frontier ← qFr ]

/-- Stage 3: the socle factors `factorsF P16 O15 O11 O6 S` (`SocleFactorsW`). -/
def stage3 (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  sG ← p3S; sR ← pR; sNn ← n3; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪(SocleFactorsW.program K.C15 K.C11 K.C6).rename (bank K (hSF K))⟫; pTs ← sRes;
  frontier ← sFr ]

/-- Stage 4: the indices `I_B` (`IbIdxW`) and the factors of `I_B` (`GatherW`). -/
def stage4 (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  iT ← pTs; iR ← pR; iNn ← n3; iBeta ← beta; iHalf ← half; iFr ← frontier;
  ⟪(RemoveRadicalW.IbIdxW.program K.CM K.CQ).rename (bank K (hIb K))⟫; pB ← iRes; nB ← iCnt;
  frontier ← iFr;
  gV ← pTs; gI ← pB; gN ← nB; gFr ← frontier;
  ⟪RadicalRemovalW.GatherW.program.rename (bank K (h16 K))⟫; pIB ← gRes; frontier ← gFr ]

/-- Stage 5: `H.map permOf3` (`PermOf3ListW`) and the assignment (`AssignW`). -/
def stage5 (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  aPl ← pHL; aBeta ← beta; aFr ← frontier;
  ⟪PermOf3ListW.program.rename (bank K (h42 K))⟫; pH3 ← aRes; frontier ← aFr;
  uIB ← pIB; uR ← pR; uNn ← n3; uBeta ← beta; uHalf ← half; uFr ← frontier;
  ⟪(PairStabW.AssignW.program K.CM K.CQ).rename (bank K (hAs K))⟫; pA ← uRes; frontier ← uFr ]

/-- Stage 6a: the transversal of `H/J` (`PairTransversalW`). -/
def stage6a (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  oS ← pH3; oX ← pA; oC ← pR; oNn ← n3; oBeta ← beta; oHalf ← half; oFr ← frontier;
  ⟪(PairStabW.PairTransversalW.program K.CM).rename (bank K (hPT K))⟫; pPT ← oRes;
  frontier ← oFr ]

/-- Stage 6b: the generators of `J` with programs (`PairStabGensW`). -/
def stage6b (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  oS ← pH3; oX ← pA; oC ← pR; oNn ← n3; oBeta ← beta; oHalf ← half; oFr ← frontier;
  ⟪(PairStabW.PairStabGensW.program K.CM).rename (bank K (hPT K))⟫; pPS ← oRes;
  frontier ← oFr ]

/-- Stage 7a: the generators of `J` as matrices (`EvalProgsW` on `H`, then `PairFstListW`). -/
def stage7a (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  ePl ← pPS; eG ← pH; eDd ← dd; eBeta ← beta; eFr ← frontier;
  ⟪EvalProgsW.program.rename (bank K (h120 K))⟫; resGP ← eRes; frontier ← eFr;
  fPl ← resGP; fFr ← frontier;
  ⟪RemoveRadicalW.PairFstListW.program.rename (bank K (h10 K))⟫; resG ← fRes; frontier ← fFr ]

/-- Stage 7b: the transversal of `H/J` as matrices (`EvalProgsW`) and its products with `T₁`
(`ProdTransW`). -/
def stage7b (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  ePl ← pPT; eG ← pH; eDd ← dd; eBeta ← beta; eFr ← frontier;
  ⟪EvalProgsW.program.rename (bank K (h120 K))⟫; pT2 ← eRes; frontier ← eFr;
  tP1 ← pT1; tP2 ← pT2; tBeta ← beta; tFr ← frontier;
  ⟪RemoveRadicalW.ProdTransW.program.rename (bank K (h101 K))⟫; resT ← tRes; frontier ← tFr ]

/-- Stage 8a: the degree `m = |Ω|`, read off `ρ 1` (`GLOneW`, then `RhoW`). -/
def stage8a (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  lDd ← dd; lFr ← frontier; ⟪GLOneW.program.rename (bank K (h16 K))⟫; pId ← lRes;
  frontier ← lFr; t ← *pId;
  zPg ← t; zT ← pTs; zR ← pR; zB ← pB; zNB ← nB; zBeta ← beta; zHalf ← half; zFr ← frontier;
  ⟪(RemoveRadicalW.RhoW.program K.CM K.CQ).rename (bank K (hRho K))⟫; t ← zRes; resM ← *t;
  frontier ← zFr ]

/-- Stage 8b: the images of the generators of `J` under `ρ` (`PermsW`). -/
def stage8b (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  zPg ← resG; zT ← pTs; zR ← pR; zB ← pB; zNB ← nB; zBeta ← beta; zHalf ← half;
  zFr ← frontier;
  ⟪(PermsW.program K.CM K.CQ).rename (bank K (hPm K))⟫; resP ← zRes; frontier ← zFr ]

/-- **Lemma 10 on the word RAM** (refines `lemma10F M P16 O15 O11 O6 OL S` exactly). -/
def program (K : Codes M P16 O15 O11 O6 OL) : Code .standard (64 + bkSize K) := ram[
  ⟪stage1 K⟫; ⟪stage2 K⟫; ⟪stage3 K⟫; ⟪stage4 K⟫; ⟪stage5 K⟫; ⟪stage6a K⟫; ⟪stage6b K⟫;
  ⟪stage7a K⟫; ⟪stage7b K⟫; ⟪stage8a K⟫; ⟪stage8b K⟫ ]

/-! ### Level-F values and costs -/

section Costs

variable (M P16 O15 O11 O6 OL)

/-- The radical generators `radicalPerms P16 S` on `M/3M`. -/
abbrev gRF {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (Equiv.Perm (Fin (3 ^ d))) :=
  RadicalRemoval.radicalPerms P16 S

/-- The socle factors `factorsF P16 O15 O11 O6 S`. -/
abbrev TsF {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (List (Equiv.Perm (Fin (3 ^ d)))) :=
  Lemma10.factorsF P16 O15 O11 O6 S

/-- The factors of `I_B`. -/
abbrev IBF {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (List (Equiv.Perm (Fin (3 ^ d)))) :=
  Lemma10.ibGens M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)

/-- The generators of `H` on `M/3M`. -/
abbrev gHF {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (Equiv.Perm (Fin (3 ^ d))) :=
  (hT M P16 S).1.map permOf3

/-- The transversal of `H/J` with programs. -/
abbrev PTF {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (Equiv.Perm (Fin (3 ^ d)) × SLP) :=
  PairStabilizer.pairTransversal M OL (gRF P16 S) (gHF M P16 S) (IBF M P16 O15 O11 O6 OL S)

/-- The generators of `J` with programs. -/
abbrev PSF {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (Equiv.Perm (Fin (3 ^ d)) × SLP) :=
  PairStabilizer.pairStabGens M OL (gRF P16 S) (gHF M P16 S) (IBF M P16 O15 O11 O6 OL S)

/-- The generators of `J` as matrices (`(lemma10F …).gens`). -/
abbrev GF {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (GL (Fin d) ℤ) :=
  (PSF M P16 O15 O11 O6 OL S).map fun z => SLP.eval (hT M P16 S).1 z.2

/-- The transversal of `H/J` as matrices. -/
abbrev T2F {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (GL (Fin d) ℤ) :=
  (PTF M P16 O15 O11 O6 OL S).map fun t => SLP.eval (hT M P16 S).1 t.2

/-- The transversal of `G/J` (`(lemma10F …).T`). -/
abbrev TF {d : ℕ} (S : List (GL (Fin d) ℤ)) : List (GL (Fin d) ℤ) :=
  PairStabilizer.prodTransversal (hT M P16 S).2 (T2F M P16 O15 O11 O6 OL S)

end Costs

/-- The instruction bound of stage 1, for dimension `d`, `s` generators, a digit bound `L` on
`⟨S⟩` and entries of the generators within `2^b`. -/
def time1 (K : Codes M P16 O15 O11 O6 OL) (d s L b : ℕ) : ℕ :=
  RemoveRadicalW.PowsW.time d + RemoveRadicalW.time K.CP K.CM d s L b + 30

/-- The cells allocated by stage 1 (with the slack `3^d + (3^d + 2^d)` for `PowsW`). -/
def alloc1 (K : Codes M P16 O15 O11 O6 OL) (d s L b : ℕ) : ℕ :=
  1 + RemoveRadicalW.alloc K.CP K.CM d s L b + (3 ^ d + (3 ^ d + 2 ^ d))

/-- The instruction bound of stage 2. -/
def time2 (K : Codes M P16 O15 O11 O6 OL) (d s L : ℕ) : ℕ :=
  PermOf3ListW.time s d L + citedPolyBound K.CP.c (3 ^ d + s) + 20

/-- The cells allocated by stage 2. -/
def alloc2 (K : Codes M P16 O15 O11 O6 OL) (d s : ℕ) : ℕ :=
  PermOf3ListW.alloc s d + citedPolyBound K.CP.c (3 ^ d + s)

/-- The instruction bound of stage 3 (the socle factors, at the actual arguments). -/
def time3 (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  SocleFactorsW.time K.C15 K.C11 K.C6 (S.map permOf3) (gRF P16 S) + 10

/-- The cells allocated by stage 3. -/
def alloc3 (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  SocleFactorsW.alloc K.C15 K.C11 K.C6 (S.map permOf3) (gRF P16 S)

/-- The instruction bound of stage 4. -/
def time4 (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  RemoveRadicalW.IbIdxW.time K.CM K.CQ (3 ^ d) (TsF P16 O15 O11 O6 S).length
      (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) +
    RadicalRemovalW.GatherW.time (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length +
    20

/-- The cells allocated by stage 4. -/
def alloc4 (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  RemoveRadicalW.IbIdxW.alloc K.CM K.CQ (3 ^ d) (TsF P16 O15 O11 O6 S).length
      (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) +
    (1 + (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length)

/-- The instruction bound of stage 5. -/
def time5 (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L : ℕ) : ℕ :=
  PermOf3ListW.time (hT M P16 S).1.length d L +
    PairStabW.AssignW.time K.CM K.CQ (OL := OL) (gRF P16 S) (IBF M P16 O15 O11 O6 OL S) + 20

/-- The cells allocated by stage 5. -/
def alloc5 (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  PermOf3ListW.alloc (hT M P16 S).1.length d +
    PairStabW.AssignW.alloc K.CM K.CQ (OL := OL) (gRF P16 S) (IBF M P16 O15 O11 O6 OL S)

/-- The instruction bound of stage 6a. -/
def time6a (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  PairStabW.PairTransversalW.time K.CM (3 ^ d) (gHF M P16 S).length (gRF P16 S).length
    (IBF M P16 O15 O11 O6 OL S).length (PTF M P16 O15 O11 O6 OL S).length + 10

/-- The cells allocated by stage 6a. -/
def alloc6a (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  PairStabW.PairTransversalW.alloc K.CM (3 ^ d) (gRF P16 S).length
    (IBF M P16 O15 O11 O6 OL S).length (PTF M P16 O15 O11 O6 OL S).length

/-- The instruction bound of stage 6b. -/
def time6b (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  PairStabW.PairStabGensW.time K.CM (3 ^ d) (gHF M P16 S).length (gRF P16 S).length
    (IBF M P16 O15 O11 O6 OL S).length (PTF M P16 O15 O11 O6 OL S).length + 10

/-- The cells allocated by stage 6b. -/
def alloc6b (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  PairStabW.PairStabGensW.alloc K.CM (3 ^ d) (gHF M P16 S).length (gRF P16 S).length
    (IBF M P16 O15 O11 O6 OL S).length (PTF M P16 O15 O11 O6 OL S).length

/-- The instruction bound of stage 7a. -/
def time7a (_K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L : ℕ) : ℕ :=
  EvalProgsW.time d L (PSF M P16 O15 O11 O6 OL S).length (progL (PSF M P16 O15 O11 O6 OL S)) +
    RemoveRadicalW.PairFstListW.time (PSF M P16 O15 O11 O6 OL S).length + 20

/-- The cells allocated by stage 7a. -/
def alloc7a (_K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L : ℕ) : ℕ :=
  EvalProgsW.alloc d L (PSF M P16 O15 O11 O6 OL S).length (progL (PSF M P16 O15 O11 O6 OL S)) +
    RemoveRadicalW.PairFstListW.alloc (PSF M P16 O15 O11 O6 OL S).length

/-- The instruction bound of stage 7b. -/
def time7b (_K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L : ℕ) : ℕ :=
  EvalProgsW.time d L (PTF M P16 O15 O11 O6 OL S).length (progL (PTF M P16 O15 O11 O6 OL S)) +
    RemoveRadicalW.ProdTransW.time (hT M P16 S).2.length (PTF M P16 O15 O11 O6 OL S).length d L +
    20

/-- The cells allocated by stage 7b. -/
def alloc7b (_K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L : ℕ) : ℕ :=
  EvalProgsW.alloc d L (PTF M P16 O15 O11 O6 OL S).length (progL (PTF M P16 O15 O11 O6 OL S)) +
    RemoveRadicalW.ProdTransW.alloc (hT M P16 S).2.length (PTF M P16 O15 O11 O6 OL S).length d L

/-- The instruction bound of stage 8a. -/
def time8a (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L : ℕ) : ℕ :=
  GLOneW.time d + RemoveRadicalW.RhoW.time K.CM K.CQ d (TsF P16 O15 O11 O6 S).length L
    (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) + 30

/-- The cells allocated by stage 8a. -/
def alloc8a (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  GLOneW.alloc d + RemoveRadicalW.RhoW.alloc K.CM K.CQ d (TsF P16 O15 O11 O6 S).length
    (facL (TsF P16 O15 O11 O6 S) (gRF P16 S))

/-- The instruction bound of stage 8b. -/
def time8b (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L : ℕ) : ℕ :=
  PermsW.time K.CM K.CQ d (TsF P16 O15 O11 O6 S).length L
    (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) (PSF M P16 O15 O11 O6 OL S).length + 20

/-- The cells allocated by stage 8b. -/
def alloc8b (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  PermsW.alloc K.CM K.CQ d (TsF P16 O15 O11 O6 S).length
    (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) (PSF M P16 O15 O11 O6 OL S).length

/-- **The instruction bound of Lemma 10 on the word RAM**: the sum of the stage bounds (the
library and contract bounds at the actual Level-F intermediate values). -/
def time (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L b : ℕ) : ℕ :=
  time1 K d S.length L b + time2 K d S.length L + time3 K S + time4 K S + time5 K S L +
    time6a K S + time6b K S + time7a K S L + time7b K S L + time8a K S L + time8b K S L + 20

/-- **The cells allocated by Lemma 10 on the word RAM.** -/
def alloc (K : Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L b : ℕ) : ℕ :=
  alloc1 K d S.length L b + alloc2 K d S.length + alloc3 K S + alloc4 K S + alloc5 K S +
    alloc6a K S + alloc6b K S + alloc7a K S L + alloc7b K S L + alloc8a K S + alloc8b K S

/-- The own registers outside `W` keep their values. -/
def Keeps (K : Codes M P16 O15 O11 O6 OL) (x y : Data (64 + bkSize K))
    (W : List (Fin (64 + bkSize K))) : Prop :=
  ∀ i : Fin (64 + bkSize K), i.val < 64 → i ∉ W → y.regs i = x.regs i

/-- `Keeps` composes. -/
theorem Keeps.trans {K : Codes M P16 O15 O11 O6 OL} {x y z : Data (64 + bkSize K)}
    {W₁ W₂ : List (Fin (64 + bkSize K))} (h₁ : Keeps K x y W₁) (h₂ : Keeps K y z W₂) :
    Keeps K x z (W₁ ++ W₂) := fun i hi hW => by
  rw [List.mem_append, not_or] at hW
  rw [h₂ i hi hW.2, h₁ i hi hW.1]

end Program

section Stages

open Algorithm TupleTransporterW

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle}
  {O6 : QuotientCentralizerOracle} {OL : SimpleQuotientRepOracle}

/-! ### Stage 1 -/

/-- **The state after stage 1** from `x` (initial frontier `f`). -/
structure Post1 (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (f L b : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [one, zero, pE, n3, flag, pH, pT1, pHL, frontier]
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  pE_eq : y.regs pE = f
  n3_eq : y.regs n3 = 3 ^ d
  empty : y.mem f = 0
  hH : GLPairListAt w y.mem (y.regs pH) (hT M P16 S).1 (y.regs frontier)
  hT1 : GLPairListAt w y.mem (y.regs pT1) (hT M P16 S).2 (y.regs frontier)
  hHL : GLListAt w y.mem (y.regs pHL) (hT M P16 S).1 (y.regs frontier)
  lo : f + 1 ≤ y.regs frontier
  hi : y.regs frontier ≤ f + 1 + RemoveRadicalW.alloc K.CP K.CM d S.length L b
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 16000000 in
/-- **Stage 1**: the empty list, `3^d`, and Lemma 9. -/
theorem stage1_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d L b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLListAt w x.mem (x.regs pS) S f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc1 K d S.length L b)) :
    ∃ y, ExecWithin w (stage1 K) x y (time1 K d S.length L b) ∧ Post1 K w x S f L b y := by
  have hal : alloc1 K d S.length L b =
      1 + RemoveRadicalW.alloc K.CP K.CM d S.length L b + (3 ^ d + (3 ^ d + 2 ^ d)) := rfl
  have h3 : 0 < 3 ^ d := by positivity
  have h2 : 0 < 2 ^ d := by positivity
  have hdeg : Fits w (3 ^ d + (3 ^ d + 2 ^ d)) := hfit.of_le (by omega)
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f0 : Fits w 0 := fits_zero w
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hSf := hS.1
  unfold stage1
  wram_exec [hf, hdd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update x.mem f 0 := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → r ≠ one → r ≠ zero → r ≠ pE →
      r ≠ frontier → x₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ wDd := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    subst hx₁
    wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁pE : x₁.regs pE = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, hn3₁, -, -, hm₁, -, hout₁⟩ :=
    RemoveRadicalW.PowsW.exec_rename (bank K (hPows K)) (bank_injective K (hPows K)) x₁
      (d := d) (w := w) (by show x₁.regs wDd = d; subst hx₁; wram_simp [hdd]) hdeg
  have hn3₁' : y₁.regs wN3 = 3 ^ d := hn3₁
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (hPows K) q r hr
  have m₁ : y₁.mem = Function.update x.mem f 0 := by rw [hm₁, em₁]
  have y₁pS : y₁.regs pS = x.regs pS := by
    rw [k₁ pS (by simp), g₁ pS (by simp) (by simp) (by simp) (by simp) (by simp)]
  have y₁dd : y₁.regs dd = d := by
    rw [k₁ dd (by simp), g₁ dd (by simp) (by simp) (by simp) (by simp) (by simp), hdd]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by simp), g₁ beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by simp), g₁ half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  have y₁fr : y₁.regs frontier = f + 1 := by
    rw [k₁ frontier (by simp)]; subst hx₁; wram_simp [hf]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hn3₁', y₁pS, y₁dd, y₁beta, y₁half, y₁fr]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → r ≠ n3 → x₂.regs r = y₁.regs r := by
    intro r hr h₁
    have n₁ : r ≠ rS := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ rDd := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ rBeta := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    have n₄ : r ≠ rHalf := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    have n₅ : r ≠ rFr := Fin.ne_of_val_ne (by show r.val ≠ 68; omega)
    subst hx₂
    wram_simp
  have x₂n3 : x₂.regs n3 = 3 ^ d := by subst hx₂; wram_simp
  have hS₂ : GLListAt w x₂.mem (x₂.regs rS) S (f + 1) := by
    rw [em₂, m₁, show x₂.regs rS = x.regs pS by subst hx₂; wram_simp]
    exact (hS.mono_mem fun c hc => Function.update_of_ne (by omega) _ _).mono (by omega)
  obtain ⟨y₂, hy₂, hres₂, hlo₂, hhi₂, hm₂, -, -, -, -, hout₂⟩ :=
    RemoveRadicalW.exec_rename (O := M) (P16 := P16) K.CP K.CM (bank K (hRR K))
      (bank_injective K (hRR K)) hw x₂ (d := d) (L := L) (b := b) (f := f + 1) (S := S)
      (by show x₂.regs rFr = f + 1; subst hx₂; wram_simp)
      (by show x₂.regs rDd = d; subst hx₂; wram_simp)
      (by show x₂.regs rBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs rHalf = w / 2; subst hx₂; wram_simp)
      hS₂ hb hL (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs rFr = v := ⟨_, rfl⟩
  have hlo₂' : f + 1 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + 1 + RemoveRadicalW.alloc K.CP K.CM d S.length L b := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => bank_ne K (hRR K) q r hr
  have m₂ : ∀ c < f + 1, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  have hE₂ : y₂.mem f = 0 := by rw [m₂ f (by omega), m₁, Function.update_self]
  have m₂x : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [m₂ c (by omega), m₁, Function.update_of_ne (by omega)]
  have y₂pE : y₂.regs pE = f := by
    rw [k₂ pE (by simp), g₂ pE (by simp) (by simp), k₁ pE (by simp), x₁pE]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp), g₂ one (by simp) (by simp), k₁ one (by simp), x₁one]
  have y₂zero : y₂.regs zero = 0 := by
    rw [k₂ zero (by simp), g₂ zero (by simp) (by simp), k₁ zero (by simp), x₁zero]
  have y₂n3 : y₂.regs n3 = 3 ^ d := by rw [k₂ n3 (by simp), x₂n3]
  have hkeep : ∀ i : Fin (64 + bkSize K), i.val < 64 → i ≠ one → i ≠ zero → i ≠ pE →
      i ≠ frontier → i ≠ n3 → y₂.regs i = x.regs i := by
    intro i hi h₁ h₂ h₃ h₄ h₅
    rw [k₂ i hi, g₂ i hi h₅, k₁ i hi, g₁ i hi h₁ h₂ h₃ h₄]
  rcases hrr : RadicalRemoval.removeRadical M P16 S with _ | ⟨Hg, T₁⟩
  · -- the search failed: `H = T₁ = []`, both the empty list at `pE`
    have hflag : y₂.regs rFlag = 0 := by
      have h := hres₂
      rw [hrr] at h
      exact h
    have hHT : hT M P16 S = ([], []) := by simp only [hT, hrr, Option.getD_none]
    wram_exec [hflag, y₂one, hF₂, y₂pE]
    have hEF : f + 1 ≤ F₂ := hlo₂'
    refine ⟨by unfold time1; omega, ⟨fun i hi hW => ?_, by wram_simp [y₂one],
      by wram_simp [y₂zero], by wram_simp [y₂pE], by wram_simp [y₂n3], by wram_simp [hE₂], ?_,
      ?_, ?_, by wram_simp [hF₂]; omega, by wram_simp [hF₂]; omega, fun c hc => ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hW
      wram_simp
      exact hkeep i hi h₁ h₂ h₃ h₉ h₄
    · wram_simp
      rw [hHT]
      exact ⟨by omega, hE₂, fun k hk => absurd hk (by simp)⟩
    · wram_simp
      rw [hHT]
      exact ⟨by omega, hE₂, fun k hk => absurd hk (by simp)⟩
    · wram_simp
      rw [hHT]
      exact ⟨by omega, hE₂, fun k hk => absurd hk (by simp)⟩
    · wram_simp
      exact m₂x c hc
  · -- the search succeeded
    have hres : y₂.regs rFlag = 1 ∧ GLPairListAt w y₂.mem (y₂.regs rResH) Hg F₂ ∧
        GLPairListAt w y₂.mem (y₂.regs rResT) T₁ F₂ ∧
        GLListAt w y₂.mem (y₂.regs rResHL) Hg F₂ := by
      have h := hres₂
      rw [hrr] at h
      rw [← hF₂]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    obtain ⟨hflag, hH₂, hT₂, hHL₂⟩ := hres
    have hHT : hT M P16 S = (Hg, T₁) := by simp only [hT, hrr, Option.getD_some]
    wram_exec [hflag, y₂one, hF₂]
    refine ⟨by unfold time1; omega, ⟨fun i hi hW => ?_, by wram_simp [y₂one],
      by wram_simp [y₂zero], by wram_simp [y₂pE], by wram_simp [y₂n3], by wram_simp [hE₂], ?_,
      ?_, ?_, by wram_simp [hF₂]; omega, by wram_simp [hF₂]; omega, fun c hc => ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hW
      wram_simp
      exact hkeep i hi h₁ h₂ h₃ h₉ h₄
    · wram_simp
      rw [hHT]
      exact hH₂
    · wram_simp
      rw [hHT]
      exact hT₂
    · wram_simp
      rw [hHT]
      exact hHL₂
    · wram_simp
      exact m₂x c hc

/-! ### Stage 2 -/

/-- The roles of the code of [KL90, P16(i)] are distinct registers of the bank. -/
theorem qroles (K : Codes M P16 O15 O11 O6 OL) :
    qG (K := K) ≠ qK ∧ qG (K := K) ≠ qBeta ∧ qG (K := K) ≠ qHalf ∧ qG (K := K) ≠ qFr ∧
      qK (K := K) ≠ qBeta ∧ qK (K := K) ≠ qHalf ∧ qK (K := K) ≠ qFr ∧
      qBeta (K := K) ≠ qHalf ∧ qBeta (K := K) ≠ qFr ∧ qHalf (K := K) ≠ qFr := by
  have hnd := K.CP.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -, -⟩ := hnd
  have inj := bank_injective K (hCP K)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- **The state after stage 2** from `x` (initial frontier `F`). -/
structure Post2 (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [p3S, pR, frontier]
  h3S : PermListAt w y.mem (y.regs p3S) (S.map permOf3) (y.regs frontier)
  hR : PermListAt w y.mem (y.regs pR) (gRF P16 S) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc2 K d S.length
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 16000000 in
/-- **Stage 2**: `S.map permOf3` and the radical generators `radicalPerms P16 S` ([KL90, P16(i)]
on `S.map permOf3` and the empty list at `pE`). The output of P16 is used as given (it may share
cells below the frontier of the call); no reserved cell is written after the call. -/
theorem stage2_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d L F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLListAt w x.mem (x.regs pS) S F)
    (hL : ∀ g ∈ S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hE : PermListAt w x.mem (x.regs pE) ([] : List (Equiv.Perm (Fin (3 ^ d)))) F)
    (hfit : Fits w (F + alloc2 K d S.length)) :
    ∃ y, ExecWithin w (stage2 K) x y (time2 K d S.length L) ∧ Post2 K w x S F y := by
  have hal : alloc2 K d S.length =
      PermOf3ListW.alloc S.length d + citedPolyBound K.CP.c (3 ^ d + S.length) := rfl
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := qroles K
  unfold stage2
  wram_exec [hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ aPl := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₂ : r ≠ aBeta := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    have n₃ : r ≠ aFr := Fin.ne_of_val_ne (by show r.val ≠ 98; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hres₁, hP₁, hlo₁, hhi₁, hm₁, -, -, hout₁⟩ :=
    PermOf3ListW.exec_rename (bank K (h42 K)) (bank_injective K (h42 K)) x₁ (S := S) (f := F)
      (L := L) (w := w)
      (by show x₁.regs aBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs aFr = F; subst hx₁; wram_simp [hf])
      (by show GLListAt w x₁.mem (x₁.regs aPl) S F
          rw [em₁, show x₁.regs aPl = x.regs pS by subst hx₁; wram_simp]; exact hS)
      hL (hfit.of_le (by omega))
  have hres₁' : y₁.regs aRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs aFr = v := ⟨_, rfl⟩
  have hP₁' : PermListAt w y₁.mem F (S.map permOf3) F₁ := by rw [← hF₁]; exact hP₁
  have hlo₁' : F + 1 + S.length ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + PermOf3ListW.alloc S.length d := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (h42 K) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have y₁pE : y₁.regs pE = x.regs pE := by rw [k₁ pE (by simp), g₁ pE (by simp)]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), g₁ beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), g₁ half (by simp), hhalf]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hF₁, y₁pE, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have nb : ∀ (j : Fin K.CP.r) (r : Fin (64 + bkSize K)), r.val < 64 → bank K (hCP K) j ≠ r :=
    fun j r hr => bank_ne K (hCP K) j r hr
  have g₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → r ≠ p3S → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ qG (K := K) := (nb _ r hr).symm
    have n₂ : r ≠ qK (K := K) := (nb _ r hr).symm
    have n₃ : r ≠ qBeta (K := K) := (nb _ r hr).symm
    have n₄ : r ≠ qHalf (K := K) := (nb _ r hr).symm
    have n₅ : r ≠ qFr (K := K) := (nb _ r hr).symm
    subst hx₂
    wram_simp
  have x₂p3S : x₂.regs p3S = F := by
    have h₁ : p3S (K := K) ≠ qFr := nb _ _ (by simp) |>.symm
    have h₂ : p3S (K := K) ≠ qHalf := nb _ _ (by simp) |>.symm
    have h₃ : p3S (K := K) ≠ qBeta := nb _ _ (by simp) |>.symm
    have h₄ : p3S (K := K) ≠ qK := nb _ _ (by simp) |>.symm
    have h₅ : p3S (K := K) ≠ qG := nb _ _ (by simp) |>.symm
    subst hx₂; wram_simp
  have x₂fr : x₂.regs frontier = F₁ := by
    have h₁ : frontier (K := K) ≠ qFr := nb _ _ (by simp) |>.symm
    have h₂ : frontier (K := K) ≠ qHalf := nb _ _ (by simp) |>.symm
    have h₃ : frontier (K := K) ≠ qBeta := nb _ _ (by simp) |>.symm
    have h₄ : frontier (K := K) ≠ qK := nb _ _ (by simp) |>.symm
    have h₅ : frontier (K := K) ≠ qG := nb _ _ (by simp) |>.symm
    subst hx₂; wram_simp
  have hG : PermListAt w x₂.mem (x₂.regs (bank K (hCP K) K.CP.pG)) (S.map permOf3) F₁ := by
    have e : x₂.regs qG = F := by subst hx₂; wram_simp [d1.symm, d2.symm, d3.symm, d4.symm]
    show PermListAt w x₂.mem (x₂.regs qG) (S.map permOf3) F₁
    rw [e, em₂]
    exact hP₁'
  have hK : PermListAt w x₂.mem (x₂.regs (bank K (hCP K) K.CP.pK))
      ([] : List (Equiv.Perm (Fin (3 ^ d)))) F₁ := by
    have e : x₂.regs qK = x.regs pE := by subst hx₂; wram_simp [d5.symm, d6.symm, d7.symm]
    show PermListAt w x₂.mem (x₂.regs qK) _ F₁
    rw [e, em₂]
    exact (hE.mono_mem m₁).mono (by omega)
  have hfitP : Fits w (F₁ + citedPolyBound K.CP.c (permListsSize [S.map permOf3, []])) := by
    rw [RadicalRemovalW.RadicalGensW.permListsSize_pair_nil, List.length_map]
    exact hfit.of_le (by omega)
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hm₂, -, hframe₂⟩ :=
    K.CP.exec_rename (bank_injective K (hCP K)) x₂ hw
      (by show x₂.regs qBeta = radix w; subst hx₂; wram_simp [d8.symm, d9.symm])
      (by show x₂.regs qHalf = w / 2; subst hx₂; wram_simp [d10.symm])
      (by show x₂.regs qFr = F₁; subst hx₂; wram_simp)
      hG hK hfitP
  have hT16 : citedPolyBound K.CP.c (permListsSize [S.map permOf3, []]) =
      citedPolyBound K.CP.c (3 ^ d + S.length) := by
    rw [RadicalRemovalW.RadicalGensW.permListsSize_pair_nil, List.length_map]
  rw [hT16] at hy₂ hhi₂
  simp only [Data.comap_regs, Data.comap_mem] at hout₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs qFr = v := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₂.regs qRes = v := ⟨_, rfl⟩
  have hout₂' : PermListAt w y₂.mem R₂ (gRF P16 S) F₂ := by
    rw [← hR₂, ← hF₂]; exact hout₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + citedPolyBound K.CP.c (3 ^ d + S.length) := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₂.regs r = x₂.regs r :=
    fun r hr => hframe₂ r fun q => bank_ne K (hCP K) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  wram_exec [hR₂, hF₂]
  refine ⟨by unfold time2; omega, ⟨fun i hi hW => ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₃, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [k₂ p3S (by simp), x₂p3S]
    exact (hP₁'.mono_mem m₂).mono hlo₂'
  · wram_simp
    exact hout₂'
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

/-! ### Stage 3 -/

/-- **The state after stage 3** from `x` (initial frontier `F`). -/
structure Post3 (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [pTs, frontier]
  hTs : PermListListAt w y.mem (y.regs pTs) (TsF P16 O15 O11 O6 S) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc3 K S
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 3**: the socle factors (`SocleFactorsW`, [KL90] P15(i), P11(iii), P6(i)). -/
theorem stage3_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hn3 : x.regs n3 = 3 ^ d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (h3S : PermListAt w x.mem (x.regs p3S) (S.map permOf3) F)
    (hR : PermListAt w x.mem (x.regs pR) (gRF P16 S) F)
    (hfit : Fits w (F + alloc3 K S)) :
    ∃ y, ExecWithin w (stage3 K) x y (time3 K S) ∧ Post3 K w x S F y := by
  unfold stage3
  wram_exec [hn3, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ sG := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ sR := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ sNn := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    have n₄ : r ≠ sBeta := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    have n₅ : r ≠ sHalf := Fin.ne_of_val_ne (by show r.val ≠ 68; omega)
    have n₆ : r ≠ sFr := Fin.ne_of_val_ne (by show r.val ≠ 69; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hres₁, hP₁, -, hhi₁, hm₁, -, -, -, -, -, hout₁⟩ :=
    SocleFactorsW.exec_rename K.C15 K.C11 K.C6 (bank K (hSF K)) (bank_injective K (hSF K)) hw x₁
      (N := 3 ^ d) (f := F) (gG := S.map permOf3) (gR := gRF P16 S)
      (by show x₁.regs sFr = F; subst hx₁; wram_simp)
      (by show x₁.regs sNn = 3 ^ d; subst hx₁; wram_simp)
      (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs sHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs sG) _ F
          rw [em₁, show x₁.regs sG = x.regs p3S by subst hx₁; wram_simp]; exact h3S)
      (by show PermListAt w x₁.mem (x₁.regs sR) _ F
          rw [em₁, show x₁.regs sR = x.regs pR by subst hx₁; wram_simp]; exact hR)
      hfit
  have hres₁' : y₁.regs sRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs sFr = v := ⟨_, rfl⟩
  have hP₁' : PermListListAt w y₁.mem F (TsF P16 O15 O11 O6 S) F₁ := by rw [← hF₁]; exact hP₁
  have hhi₁' : F₁ ≤ F + alloc3 K S := by rw [← hF₁]; exact hhi₁
  have hlo₁' : F ≤ F₁ := by have := hP₁'.1; omega
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (hSF K) q r hr
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hF₁]
  refine ⟨by unfold time3; omega, ⟨fun i hi hW => ?_, by wram_simp; exact hP₁',
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]
  · wram_simp
    rw [hm₁ c hc, em₁]

/-! ### Stage 4 -/

/-- **The state after stage 4** from `x` (initial frontier `F`). -/
structure Post4 (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [pB, nB, pIB, frontier]
  hB : WordsAt y.mem (y.regs pB)
    ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) (y.regs frontier)
  nB_eq : y.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length
  hIB : PermListListAt w y.mem (y.regs pIB) (IBF M P16 O15 O11 O6 OL S) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc4 K S
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 4**: the indices `I_B` (`IbIdxW`: the alternating test of every factor, with the
membership and [LST26] codes) and the factors of `I_B` (`GatherW`, pointers shared). -/
theorem stage4_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hn3 : x.regs n3 = 3 ^ d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hTs : PermListListAt w x.mem (x.regs pTs) (TsF P16 O15 O11 O6 S) F)
    (hR : PermListAt w x.mem (x.regs pR) (gRF P16 S) F)
    (hfit : Fits w (F + alloc4 K S)) :
    ∃ y, ExecWithin w (stage4 K) x y (time4 K S) ∧ Post4 K w x S F y := by
  have hal : alloc4 K S = RemoveRadicalW.IbIdxW.alloc K.CM K.CQ (3 ^ d)
      (TsF P16 O15 O11 O6 S).length (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) +
      (1 + (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length) := rfl
  unfold stage4
  wram_exec [hn3, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ iT := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ iR := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ iNn := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    have n₄ : r ≠ iBeta := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    have n₅ : r ≠ iHalf := Fin.ne_of_val_ne (by show r.val ≠ 68; omega)
    have n₆ : r ≠ iFr := Fin.ne_of_val_ne (by show r.val ≠ 69; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hB₁, hcnt₁, hlo₁, hhi₁, hm₁, -, hout₁⟩ :=
    RemoveRadicalW.IbIdxW.exec_rename (OM := M) (OQ := OL) K.CM K.CQ (bank K (hIb K))
      (bank_injective K (hIb K)) hw x₁ (N := 3 ^ d) (f := F)
      (L := facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) (Ts := TsF P16 O15 O11 O6 S)
      (gR := gRF P16 S)
      (by show x₁.regs iFr = F; subst hx₁; wram_simp)
      (by show x₁.regs iNn = 3 ^ d; subst hx₁; wram_simp)
      (by show x₁.regs iBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs iHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListListAt w x₁.mem (x₁.regs iT) _ F
          rw [em₁, show x₁.regs iT = x.regs pTs by subst hx₁; wram_simp]; exact hTs)
      (by show PermListAt w x₁.mem (x₁.regs iR) _ F
          rw [em₁, show x₁.regs iR = x.regs pR by subst hx₁; wram_simp]; exact hR)
      (le_facL _ _) (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs iFr = v := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁r⟩ : ∃ v, y₁.regs iRes = v := ⟨_, rfl⟩
  have hB₁' : WordsAt y₁.mem B₁
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F₁ := by
    rw [← hB₁r, ← hF₁]; exact hB₁
  have hcnt₁' : y₁.regs iCnt = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length :=
    hcnt₁
  have hlo₁' : F ≤ B₁ := by rw [← hB₁r]; exact hlo₁
  have hhi₁' : F₁ ≤ F + RemoveRadicalW.IbIdxW.alloc K.CM K.CQ (3 ^ d)
      (TsF P16 O15 O11 O6 S).length (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) := by
    rw [← hF₁]; exact hhi₁
  have hBF := hB₁'.1
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (hIb K) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have y₁pTs : y₁.regs pTs = x.regs pTs := by rw [k₁ pTs (by simp), g₁ pTs (by simp)]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hB₁r, hcnt₁', hF₁, y₁pTs]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → r ≠ pB → r ≠ nB → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ gV := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ gI := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ gN := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    have n₄ : r ≠ gFr := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    subst hx₂
    wram_simp
  have x₂pB : x₂.regs pB = B₁ := by subst hx₂; wram_simp
  have x₂nB : x₂.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length := by
    subst hx₂; wram_simp
  have hTs₂ : PermListListAt w x₂.mem (x.regs pTs) (TsF P16 O15 O11 O6 S) F₁ := by
    rw [em₂]
    exact RemoveRadicalW.permListListAt_raise (hTs.mono_mem m₁) (by omega)
  obtain ⟨y₂, hy₂, hres₂, hP₂, hfr₂, hm₂, -, -, -, hout₂⟩ :=
    PermListGatherW.exec_rename (bank K (h16 K)) (bank_injective K (h16 K)) x₂ (w := w)
      (f := F₁) (V := TsF P16 O15 O11 O6 S)
      (l := (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val)
      (by show x₂.regs gFr = F₁; subst hx₂; wram_simp)
      (by show PermListListAt w x₂.mem (x₂.regs gV) _ F₁
          rw [show x₂.regs gV = x.regs pTs by subst hx₂; wram_simp]; exact hTs₂)
      (by show WordsAt x₂.mem (x₂.regs gI) _ F₁
          rw [em₂, show x₂.regs gI = B₁ by subst hx₂; wram_simp]; exact hB₁')
      (by show x₂.regs gN = _; subst hx₂; wram_simp; rw [List.length_map])
      (ibIdx_lt M OL _ _)
      (by rw [List.length_map]; exact hfit.of_le (by omega))
  rw [List.length_map] at hy₂ hfr₂
  have hres₂' : y₂.regs gRes = F₁ := hres₂
  have hfr₂' : y₂.regs gFr = F₁ + 1 +
      (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length := hfr₂
  have hP₂' : PermListListAt w y₂.mem F₁ (IBF M P16 O15 O11 O6 OL S) (y₂.regs gFr) := by
    show PermListListAt w y₂.mem F₁
      (Lemma10.ibGens M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)) (y₂.regs gFr)
    rw [ibGens_eq_map]; exact hP₂
  have k₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => bank_ne K (h16 K) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hres₂', hfr₂']
  refine ⟨by unfold time4; omega, ⟨fun i hi hW => ?_, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hW
    wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₂ h₄, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [k₂ pB (by simp), x₂pB]
    exact (hB₁'.mono_mem m₂).mono (by omega)
  · wram_simp
    rw [k₂ nB (by simp), x₂nB]
  · wram_simp
    rw [← hfr₂']
    exact hP₂'
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

/-! ### Stage 5 -/

/-- **The state after stage 5** from `x` (initial frontier `F`). -/
structure Post5 (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [pH3, pA, frontier]
  hH3 : PermListAt w y.mem (y.regs pH3) (gHF M P16 S) (y.regs frontier)
  hA : PairStabW.PairListAt w y.mem (y.regs pA)
    (PairStabilizer.assignment M OL (gRF P16 S) (IBF M P16 O15 O11 O6 OL S)) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc5 K S
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 5**: the permutation images of the generators of `H` (`PermOf3ListW`) and the
assignment of generating pairs (`AssignW`, [LST26] and membership). -/
theorem stage5_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d L F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hn3 : x.regs n3 = 3 ^ d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hHL : GLListAt w x.mem (x.regs pHL) (hT M P16 S).1 F)
    (hLH : ∀ g ∈ (hT M P16 S).1, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hIB : PermListListAt w x.mem (x.regs pIB) (IBF M P16 O15 O11 O6 OL S) F)
    (hR : PermListAt w x.mem (x.regs pR) (gRF P16 S) F)
    (hfit : Fits w (F + alloc5 K S)) :
    ∃ y, ExecWithin w (stage5 K) x y (time5 K S L) ∧ Post5 K w x S F y := by
  have hal : alloc5 K S = PermOf3ListW.alloc (hT M P16 S).1.length d +
      PairStabW.AssignW.alloc K.CM K.CQ (OL := OL) (gRF P16 S) (IBF M P16 O15 O11 O6 OL S) := rfl
  unfold stage5
  wram_exec [hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ aPl := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₂ : r ≠ aBeta := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    have n₃ : r ≠ aFr := Fin.ne_of_val_ne (by show r.val ≠ 98; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hres₁, hP₁, hlo₁, hhi₁, hm₁, -, -, hout₁⟩ :=
    PermOf3ListW.exec_rename (bank K (h42 K)) (bank_injective K (h42 K)) x₁
      (S := (hT M P16 S).1) (f := F) (L := L) (w := w)
      (by show x₁.regs aBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs aFr = F; subst hx₁; wram_simp [hf])
      (by show GLListAt w x₁.mem (x₁.regs aPl) _ F
          rw [em₁, show x₁.regs aPl = x.regs pHL by subst hx₁; wram_simp]; exact hHL)
      hLH (hfit.of_le (by omega))
  have hres₁' : y₁.regs aRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs aFr = v := ⟨_, rfl⟩
  have hP₁' : PermListAt w y₁.mem F (gHF M P16 S) F₁ := by rw [← hF₁]; exact hP₁
  have hlo₁' : F + 1 + (hT M P16 S).1.length ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + PermOf3ListW.alloc (hT M P16 S).1.length d := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (h42 K) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have y₁pIB : y₁.regs pIB = x.regs pIB := by rw [k₁ pIB (by simp), g₁ pIB (by simp)]
  have y₁pR : y₁.regs pR = x.regs pR := by rw [k₁ pR (by simp), g₁ pR (by simp)]
  have y₁n3 : y₁.regs n3 = 3 ^ d := by rw [k₁ n3 (by simp), g₁ n3 (by simp), hn3]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), g₁ beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), g₁ half (by simp), hhalf]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hF₁, y₁pIB, y₁pR, y₁n3, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → r ≠ pH3 → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ uIB := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ uR := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ uNn := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    have n₄ : r ≠ uBeta := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    have n₅ : r ≠ uHalf := Fin.ne_of_val_ne (by show r.val ≠ 68; omega)
    have n₆ : r ≠ uFr := Fin.ne_of_val_ne (by show r.val ≠ 69; omega)
    subst hx₂
    wram_simp
  have x₂pH3 : x₂.regs pH3 = F := by subst hx₂; wram_simp
  obtain ⟨y₂, hy₂, hA₂, hres₂, hhi₂, hm₂, -, hout₂⟩ :=
    PairStabW.AssignW.exec_rename (O := M) (OL := OL) K.CM K.CQ (bank K (hAs K))
      (bank_injective K (hAs K)) hw x₂ (N := 3 ^ d) (f := F₁) (gR := gRF P16 S)
      (IB := IBF M P16 O15 O11 O6 OL S)
      (by show x₂.regs uFr = F₁; subst hx₂; wram_simp)
      (by show x₂.regs uNn = 3 ^ d; subst hx₂; wram_simp)
      (by show x₂.regs uBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs uHalf = w / 2; subst hx₂; wram_simp)
      (by show PermListListAt w x₂.mem (x₂.regs uIB) _ F₁
          rw [em₂, show x₂.regs uIB = x.regs pIB by subst hx₂; wram_simp]
          exact RemoveRadicalW.permListListAt_raise (hIB.mono_mem m₁) (by omega))
      (by show PermListAt w x₂.mem (x₂.regs uR) _ F₁
          rw [em₂, show x₂.regs uR = x.regs pR by subst hx₂; wram_simp]
          exact (hR.mono_mem m₁).mono (by omega))
      (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs uFr = v := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂r⟩ : ∃ v, y₂.regs uRes = v := ⟨_, rfl⟩
  have hA₂' : PairStabW.PairListAt w y₂.mem A₂
      (PairStabilizer.assignment M OL (gRF P16 S) (IBF M P16 O15 O11 O6 OL S)) F₂ := by
    rw [← hA₂r, ← hF₂]; exact hA₂
  have hlo₂' : F₁ ≤ F₂ := by
    have h₁ := hA₂'.1
    have h₂ : A₂ = F₁ := by rw [← hA₂r]; exact hres₂
    omega
  have hhi₂' : F₂ ≤ F₁ + PairStabW.AssignW.alloc K.CM K.CQ (OL := OL) (gRF P16 S)
      (IBF M P16 O15 O11 O6 OL S) := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => bank_ne K (hAs K) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hA₂r, hF₂]
  refine ⟨by unfold time5; omega, ⟨fun i hi hW => ?_, ?_, by wram_simp; exact hA₂',
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₃, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [k₂ pH3 (by simp), x₂pH3]
    exact (hP₁'.mono_mem m₂).mono hlo₂'
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

/-! ### Stage 6 -/

/-- **The state after stage 6a** from `x` (initial frontier `F`). -/
structure Post6a (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [pPT, frontier]
  hPT : PermProgListAt w y.mem (y.regs pPT) (PTF M P16 O15 O11 O6 OL S) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc6a K S
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 6a**: the transversal of `H/J` with programs over `H` (`PairTransversalW`: the orbit
of the assignment under conjugation, compared modulo `R` by membership). `H` normalizes `R`
unconditionally (`normalizes_hT`). -/
theorem stage6a_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hn3 : x.regs n3 = 3 ^ d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hH3 : PermListAt w x.mem (x.regs pH3) (gHF M P16 S) F)
    (hA : PairStabW.PairListAt w x.mem (x.regs pA)
      (PairStabilizer.assignment M OL (gRF P16 S) (IBF M P16 O15 O11 O6 OL S)) F)
    (hR : PermListAt w x.mem (x.regs pR) (gRF P16 S) F)
    (hfit : Fits w (F + alloc6a K S)) :
    ∃ y, ExecWithin w (stage6a K) x y (time6a K S) ∧ Post6a K w x S F y := by
  unfold stage6a
  wram_exec [hn3, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ oS := Fin.ne_of_val_ne (by show r.val ≠ 84; omega)
    have n₂ : r ≠ oX := Fin.ne_of_val_ne (by show r.val ≠ 85; omega)
    have n₃ : r ≠ oC := Fin.ne_of_val_ne (by show r.val ≠ 86; omega)
    have n₄ : r ≠ oNn := Fin.ne_of_val_ne (by show r.val ≠ 87; omega)
    have n₅ : r ≠ oBeta := Fin.ne_of_val_ne (by show r.val ≠ 88; omega)
    have n₆ : r ≠ oHalf := Fin.ne_of_val_ne (by show r.val ≠ 89; omega)
    have n₇ : r ≠ oFr := Fin.ne_of_val_ne (by show r.val ≠ 90; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, ⟨hP₁, hlo₁, hhi₁, hm₁, -⟩, hout₁⟩ :=
    ExecWithin.rename_post (bank_injective K (hPT K))
      (PairStabW.PairTransversalW.exec (O := M) K.CM OL hw (x₁.comap (bank K (hPT K)))
        (N := 3 ^ d) (f := F) (gR := gRF P16 S) (gH := gHF M P16 S)
        (IB := IBF M P16 O15 O11 O6 OL S) (normalizes_hT M P16 O15 O11 O6 S)
        (by show x₁.regs oFr = F; subst hx₁; wram_simp)
        (by show x₁.regs oNn = 3 ^ d; subst hx₁; wram_simp)
        (by show x₁.regs oBeta = radix w; subst hx₁; wram_simp)
        (by show x₁.regs oHalf = w / 2; subst hx₁; wram_simp)
        (by show PermListAt w x₁.mem (x₁.regs oS) _ F
            rw [em₁, show x₁.regs oS = x.regs pH3 by subst hx₁; wram_simp]; exact hH3)
        (by show PairStabW.PairListAt w x₁.mem (x₁.regs oX) _ F
            rw [em₁, show x₁.regs oX = x.regs pA by subst hx₁; wram_simp]; exact hA)
        (by show PermListAt w x₁.mem (x₁.regs oC) _ F
            rw [em₁, show x₁.regs oC = x.regs pR by subst hx₁; wram_simp]; exact hR)
        hfit)
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs oFr = v := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁r⟩ : ∃ v, y₁.regs oRes = v := ⟨_, rfl⟩
  have hP₁' : PermProgListAt w y₁.mem P₁ (PTF M P16 O15 O11 O6 OL S) F₁ := by
    rw [← hP₁r, ← hF₁]; exact hP₁
  have hlo₁' : F ≤ P₁ := by rw [← hP₁r]; exact hlo₁
  have hhi₁' : F₁ ≤ F + alloc6a K S := by rw [← hF₁]; exact hhi₁
  have hPf := hP₁'.1
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (hPT K) q r hr
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hP₁r, hF₁]
  refine ⟨by unfold time6a PTF; omega, ⟨fun i hi hW => ?_, by wram_simp; exact hP₁',
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]
  · wram_simp
    have h := hm₁ c hc
    simp only [Data.comap_mem] at h
    rw [h, em₁]

/-- **The state after stage 6b** from `x` (initial frontier `F`). -/
structure Post6b (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [pPS, frontier]
  hPS : PermProgListAt w y.mem (y.regs pPS) (PSF M P16 O15 O11 O6 OL S) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc6b K S
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 6b**: the generators of `J = H_p` with programs over `H` (`PairStabGensW`: the
Schreier generators of the orbit of the assignment, pruned by membership). -/
theorem stage6b_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hn3 : x.regs n3 = 3 ^ d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hH3 : PermListAt w x.mem (x.regs pH3) (gHF M P16 S) F)
    (hA : PairStabW.PairListAt w x.mem (x.regs pA)
      (PairStabilizer.assignment M OL (gRF P16 S) (IBF M P16 O15 O11 O6 OL S)) F)
    (hR : PermListAt w x.mem (x.regs pR) (gRF P16 S) F)
    (hfit : Fits w (F + alloc6b K S)) :
    ∃ y, ExecWithin w (stage6b K) x y (time6b K S) ∧ Post6b K w x S F y := by
  unfold stage6b
  wram_exec [hn3, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ oS := Fin.ne_of_val_ne (by show r.val ≠ 84; omega)
    have n₂ : r ≠ oX := Fin.ne_of_val_ne (by show r.val ≠ 85; omega)
    have n₃ : r ≠ oC := Fin.ne_of_val_ne (by show r.val ≠ 86; omega)
    have n₄ : r ≠ oNn := Fin.ne_of_val_ne (by show r.val ≠ 87; omega)
    have n₅ : r ≠ oBeta := Fin.ne_of_val_ne (by show r.val ≠ 88; omega)
    have n₆ : r ≠ oHalf := Fin.ne_of_val_ne (by show r.val ≠ 89; omega)
    have n₇ : r ≠ oFr := Fin.ne_of_val_ne (by show r.val ≠ 90; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hP₁, hlo₁, hhi₁, hm₁, -, -, -, -, -, hout₁⟩ :=
    PairStabW.PairStabGensW.exec_rename (O := M) K.CM OL (bank K (hPT K))
      (bank_injective K (hPT K)) hw x₁ (N := 3 ^ d) (f := F) (gR := gRF P16 S)
      (gH := gHF M P16 S) (IB := IBF M P16 O15 O11 O6 OL S)
      (normalizes_hT M P16 O15 O11 O6 S)
      (by show x₁.regs oFr = F; subst hx₁; wram_simp)
      (by show x₁.regs oNn = 3 ^ d; subst hx₁; wram_simp)
      (by show x₁.regs oBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs oHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs oS) _ F
          rw [em₁, show x₁.regs oS = x.regs pH3 by subst hx₁; wram_simp]; exact hH3)
      (by show PairStabW.PairListAt w x₁.mem (x₁.regs oX) _ F
          rw [em₁, show x₁.regs oX = x.regs pA by subst hx₁; wram_simp]; exact hA)
      (by show PermListAt w x₁.mem (x₁.regs oC) _ F
          rw [em₁, show x₁.regs oC = x.regs pR by subst hx₁; wram_simp]; exact hR)
      hfit
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs oFr = v := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁r⟩ : ∃ v, y₁.regs oRes = v := ⟨_, rfl⟩
  have hP₁' : PermProgListAt w y₁.mem P₁ (PSF M P16 O15 O11 O6 OL S) F₁ := by
    rw [← hP₁r, ← hF₁]; exact hP₁
  have hlo₁' : F ≤ P₁ := by rw [← hP₁r]; exact hlo₁
  have hhi₁' : F₁ ≤ F + alloc6b K S := by rw [← hF₁]; exact hhi₁
  have hPf := hP₁'.1
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (hPT K) q r hr
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hP₁r, hF₁]
  refine ⟨by unfold time6b PTF; omega, ⟨fun i hi hW => ?_, by wram_simp; exact hP₁',
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]
  · wram_simp
    rw [hm₁ c hc, em₁]

/-! ### Stage 7 -/

/-- **The state after stage 7a** from `x` (initial frontier `F`). -/
structure Post7a (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F L : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [resGP, resG, frontier]
  hGP : GLPairListAt w y.mem (y.regs resGP) (GF M P16 O15 O11 O6 OL S) (y.regs frontier)
  hG : GLListAt w y.mem (y.regs resG) (GF M P16 O15 O11 O6 OL S) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc7a K S L
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 7a**: the generators of `J` as matrices: their programs evaluated on the generators
of `H` with inverses (`EvalProgsW`), then the list of their matrices (`PairFstListW`). -/
theorem stage7a_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d L F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hPS : PermProgListAt w x.mem (x.regs pPS) (PSF M P16 O15 O11 O6 OL S) F)
    (hH : GLPairListAt w x.mem (x.regs pH) (hT M P16 S).1 F)
    (hLb : ∀ g ∈ Subgroup.closure {u | u ∈ (hT M P16 S).1}, ∀ r c,
      digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (F + alloc7a K S L)) :
    ∃ y, ExecWithin w (stage7a K) x y (time7a K S L) ∧ Post7a K w x S F L y := by
  have hal : alloc7a K S L = EvalProgsW.alloc d L (PSF M P16 O15 O11 O6 OL S).length
      (progL (PSF M P16 O15 O11 O6 OL S)) +
      RemoveRadicalW.PairFstListW.alloc (PSF M P16 O15 O11 O6 OL S).length := rfl
  unfold stage7a
  wram_exec [hdd, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ ePl := Fin.ne_of_val_ne (by show r.val ≠ 162; omega)
    have n₂ : r ≠ eG := Fin.ne_of_val_ne (by show r.val ≠ 163; omega)
    have n₃ : r ≠ eDd := Fin.ne_of_val_ne (by show r.val ≠ 164; omega)
    have n₄ : r ≠ eBeta := Fin.ne_of_val_ne (by show r.val ≠ 165; omega)
    have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by show r.val ≠ 166; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hres₁, hV₁, hlo₁, hhi₁, hm₁, -, -, -, -, hout₁⟩ :=
    EvalProgsW.exec_rename (bank K (h120 K)) (bank_injective K (h120 K)) hw x₁ (f := F) (L := L)
      (B := progL (PSF M P16 O15 O11 O6 OL S)) (Ls := PSF M P16 O15 O11 O6 OL S)
      (H := (hT M P16 S).1)
      (by show x₁.regs eFr = F; subst hx₁; wram_simp)
      (by show x₁.regs eDd = d; subst hx₁; wram_simp)
      (by show x₁.regs eBeta = radix w; subst hx₁; wram_simp)
      (by show PermProgListAt w x₁.mem (x₁.regs ePl) _ F
          rw [em₁, show x₁.regs ePl = x.regs pPS by subst hx₁; wram_simp]; exact hPS)
      (by show GLPairListAt w x₁.mem (x₁.regs eG) _ F
          rw [em₁, show x₁.regs eG = x.regs pH by subst hx₁; wram_simp]; exact hH)
      (le_progL _) hLb (hfit.of_le (by omega))
  have hres₁' : y₁.regs eRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs eFr = v := ⟨_, rfl⟩
  have hV₁' : GLPairListAt w y₁.mem F (GF M P16 O15 O11 O6 OL S) F₁ := by
    rw [← hF₁]; exact hV₁
  have hlo₁' : F + 1 + (PSF M P16 O15 O11 O6 OL S).length ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + EvalProgsW.alloc d L (PSF M P16 O15 O11 O6 OL S).length
      (progL (PSF M P16 O15 O11 O6 OL S)) := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (h120 K) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have hGl : (GF M P16 O15 O11 O6 OL S).length = (PSF M P16 O15 O11 O6 OL S).length :=
    List.length_map _
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → r ≠ resGP → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ fPl := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ fFr := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    subst hx₂
    wram_simp
  have x₂GP : x₂.regs resGP = F := by subst hx₂; wram_simp
  obtain ⟨y₂, hy₂, hres₂, hG₂, hfr₂, hm₂, -, hout₂⟩ :=
    RemoveRadicalW.PairFstListW.exec_rename (bank K (h10 K)) (bank_injective K (h10 K)) x₂
      (w := w) (f := F₁) (l := GF M P16 O15 O11 O6 OL S)
      (by show x₂.regs fFr = F₁; subst hx₂; wram_simp)
      (by show GLPairListAt w x₂.mem (x₂.regs fPl) _ F₁
          rw [em₂, show x₂.regs fPl = F by subst hx₂; wram_simp]; exact hV₁')
      (by rw [hGl]; exact hfit.of_le (by omega))
  rw [hGl] at hy₂ hfr₂
  have hres₂' : y₂.regs fRes = F₁ := hres₂
  have hfr₂' : y₂.regs fFr = F₁ + 1 + (PSF M P16 O15 O11 O6 OL S).length := hfr₂
  have k₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => bank_ne K (h10 K) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hres₂', hfr₂']
  refine ⟨by unfold time7a; omega, ⟨fun i hi hW => ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; unfold RemoveRadicalW.PairFstListW.alloc at hal; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₃, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [k₂ resGP (by simp), x₂GP]
    exact (hV₁'.mono_mem m₂).mono (by omega)
  · wram_simp
    rw [← hfr₂']
    exact hG₂
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

/-- **The state after stage 7b** from `x` (initial frontier `F`). -/
structure Post7b (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F L : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [pT2, resT, frontier]
  hTT : GLPairListAt w y.mem (y.regs resT) (TF M P16 O15 O11 O6 OL S) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc7b K S L
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 7b**: the transversal of `H/J` as matrices (`EvalProgsW`) and the transversal of
`G/J`, the products with `T₁` (`ProdTransW`). -/
theorem stage7b_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d L F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hPT : PermProgListAt w x.mem (x.regs pPT) (PTF M P16 O15 O11 O6 OL S) F)
    (hH : GLPairListAt w x.mem (x.regs pH) (hT M P16 S).1 F)
    (hT1 : GLPairListAt w x.mem (x.regs pT1) (hT M P16 S).2 F)
    (hLb : ∀ g ∈ Subgroup.closure {u | u ∈ (hT M P16 S).1}, ∀ r c,
      digitLen w (g.1 r c).natAbs ≤ L)
    (hL₁ : ∀ t ∈ (hT M P16 S).2, ∀ r c,
      digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (F + alloc7b K S L)) :
    ∃ y, ExecWithin w (stage7b K) x y (time7b K S L) ∧ Post7b K w x S F L y := by
  have hal : alloc7b K S L = EvalProgsW.alloc d L (PTF M P16 O15 O11 O6 OL S).length
      (progL (PTF M P16 O15 O11 O6 OL S)) +
      RemoveRadicalW.ProdTransW.alloc (hT M P16 S).2.length (PTF M P16 O15 O11 O6 OL S).length
        d L := rfl
  have hL₂ : ∀ t ∈ T2F M P16 O15 O11 O6 OL S, ∀ r c,
      digitLen w (t.1 r c).natAbs ≤ L ∧ digitLen w (t⁻¹.1 r c).natAbs ≤ L := by
    intro t ht r c
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ht
    have hmem := SLP.eval_mem_closure (hT M P16 S).1 z.2
    exact ⟨hLb _ hmem r c, hLb _ (inv_mem hmem) r c⟩
  unfold stage7b
  wram_exec [hdd, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ ePl := Fin.ne_of_val_ne (by show r.val ≠ 162; omega)
    have n₂ : r ≠ eG := Fin.ne_of_val_ne (by show r.val ≠ 163; omega)
    have n₃ : r ≠ eDd := Fin.ne_of_val_ne (by show r.val ≠ 164; omega)
    have n₄ : r ≠ eBeta := Fin.ne_of_val_ne (by show r.val ≠ 165; omega)
    have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by show r.val ≠ 166; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hres₁, hV₁, hlo₁, hhi₁, hm₁, -, -, -, -, hout₁⟩ :=
    EvalProgsW.exec_rename (bank K (h120 K)) (bank_injective K (h120 K)) hw x₁ (f := F) (L := L)
      (B := progL (PTF M P16 O15 O11 O6 OL S)) (Ls := PTF M P16 O15 O11 O6 OL S)
      (H := (hT M P16 S).1)
      (by show x₁.regs eFr = F; subst hx₁; wram_simp)
      (by show x₁.regs eDd = d; subst hx₁; wram_simp)
      (by show x₁.regs eBeta = radix w; subst hx₁; wram_simp)
      (by show PermProgListAt w x₁.mem (x₁.regs ePl) _ F
          rw [em₁, show x₁.regs ePl = x.regs pPT by subst hx₁; wram_simp]; exact hPT)
      (by show GLPairListAt w x₁.mem (x₁.regs eG) _ F
          rw [em₁, show x₁.regs eG = x.regs pH by subst hx₁; wram_simp]; exact hH)
      (le_progL _) hLb (hfit.of_le (by omega))
  have hres₁' : y₁.regs eRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs eFr = v := ⟨_, rfl⟩
  have hV₁' : GLPairListAt w y₁.mem F (T2F M P16 O15 O11 O6 OL S) F₁ := by
    rw [← hF₁]; exact hV₁
  have hlo₁' : F + 1 + (PTF M P16 O15 O11 O6 OL S).length ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + EvalProgsW.alloc d L (PTF M P16 O15 O11 O6 OL S).length
      (progL (PTF M P16 O15 O11 O6 OL S)) := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (h120 K) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have hTl : (T2F M P16 O15 O11 O6 OL S).length = (PTF M P16 O15 O11 O6 OL S).length :=
    List.length_map _
  have y₁pT1 : y₁.regs pT1 = x.regs pT1 := by rw [k₁ pT1 (by simp), g₁ pT1 (by simp)]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), g₁ beta (by simp), hbeta]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hF₁, y₁pT1, y₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → r ≠ pT2 → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ tP1 := Fin.ne_of_val_ne (by show r.val ≠ 148; omega)
    have n₂ : r ≠ tP2 := Fin.ne_of_val_ne (by show r.val ≠ 149; omega)
    have n₃ : r ≠ tBeta := Fin.ne_of_val_ne (by show r.val ≠ 150; omega)
    have n₄ : r ≠ tFr := Fin.ne_of_val_ne (by show r.val ≠ 151; omega)
    subst hx₂
    wram_simp
  obtain ⟨y₂, hy₂, hres₂, hP₂, hhi₂, hm₂, -, -, -, hout₂⟩ :=
    RemoveRadicalW.ProdTransW.exec_rename (bank K (h101 K)) (bank_injective K (h101 K)) hw x₂
      (d := d) (L := L) (f := F₁) (T₁ := (hT M P16 S).2) (T₂ := T2F M P16 O15 O11 O6 OL S)
      (by show x₂.regs tFr = F₁; subst hx₂; wram_simp)
      (by show x₂.regs tBeta = radix w; subst hx₂; wram_simp)
      (by show GLPairListAt w x₂.mem (x₂.regs tP1) _ F₁
          rw [em₂, show x₂.regs tP1 = x.regs pT1 by subst hx₂; wram_simp]
          exact (hT1.mono_mem m₁).mono (by omega))
      (by show GLPairListAt w x₂.mem (x₂.regs tP2) _ F₁
          rw [em₂, show x₂.regs tP2 = F by subst hx₂; wram_simp]; exact hV₁')
      hL₁ hL₂ (by rw [hTl]; exact hfit.of_le (by omega))
  rw [hTl] at hy₂ hhi₂
  have hres₂' : y₂.regs tRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs tFr = v := ⟨_, rfl⟩
  have hP₂' : GLPairListAt w y₂.mem F₁ (TF M P16 O15 O11 O6 OL S) F₂ := by
    rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F₁ + RemoveRadicalW.ProdTransW.alloc (hT M P16 S).2.length
      (PTF M P16 O15 O11 O6 OL S).length d L := by rw [← hF₂]; exact hhi₂
  have hlo₂' : F₁ ≤ F₂ := by have := hP₂'.1; omega
  have k₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => bank_ne K (h101 K) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hres₂', hF₂]
  refine ⟨by unfold time7b; omega, ⟨fun i hi hW => ?_, by wram_simp; exact hP₂',
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃⟩ := hW
    wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₃, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

/-! ### Stage 8 -/

/-- **The state after stage 8a** from `x` (initial frontier `F`). -/
structure Post8a (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [pId, t, resM, frontier]
  resM_eq : y.regs resM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc8a K S
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 8a**: the degree `m = |Ω|` of the action, read off the permutation `ρ 1`
(`GLOneW`, then `RhoW` on the identity). -/
theorem stage8a_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d L F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hTs : PermListListAt w x.mem (x.regs pTs) (TsF P16 O15 O11 O6 S) F)
    (hR : PermListAt w x.mem (x.regs pR) (gRF P16 S) F)
    (hB : WordsAt x.mem (x.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F)
    (hnB : x.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length)
    (h1L : ∀ i j, digitLen w ((1 : GL (Fin d) ℤ).1 i j).natAbs ≤ L)
    (hfit : Fits w (F + alloc8a K S)) :
    ∃ y, ExecWithin w (stage8a K) x y (time8a K S L) ∧ Post8a K w x S F y := by
  have hal : alloc8a K S = GLOneW.alloc d + RemoveRadicalW.RhoW.alloc K.CM K.CQ d
      (TsF P16 O15 O11 O6 S).length (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) := rfl
  unfold stage8a
  wram_exec [hdd, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ lDd := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ lFr := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hres₁, hId₁, hfr₁, hm₁, -, hout₁⟩ :=
    GLOneW.exec_rename (bank K (h16 K)) (bank_injective K (h16 K)) hw x₁ (dim := d) (f := F)
      (by show x₁.regs lDd = d; subst hx₁; wram_simp)
      (by show x₁.regs lFr = F; subst hx₁; wram_simp)
      (hfit.of_le (by omega))
  have hres₁' : y₁.regs lRes = F := hres₁
  have hfr₁' : y₁.regs lFr = F + GLOneW.alloc d := hfr₁
  have hId : GLPairAt w y₁.mem F (1 : GL (Fin d) ℤ) (F + GLOneW.alloc d) :=
    hId₁ y₁.mem fun _ _ _ => rfl
  obtain ⟨V, hV⟩ : ∃ v, y₁.mem F = v := ⟨_, rfl⟩
  have hTab : IntMatTableAt w y₁.mem V (1 : GL (Fin d) ℤ).1 (F + GLOneW.alloc d) := by
    rw [← hV]; exact hId.2.1
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (h16 K) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have y₁pTs : y₁.regs pTs = x.regs pTs := by rw [k₁ pTs (by simp), g₁ pTs (by simp)]
  have y₁pR : y₁.regs pR = x.regs pR := by rw [k₁ pR (by simp), g₁ pR (by simp)]
  have y₁pB : y₁.regs pB = x.regs pB := by rw [k₁ pB (by simp), g₁ pB (by simp)]
  have y₁nB : y₁.regs nB = x.regs nB := by rw [k₁ nB (by simp), g₁ nB (by simp)]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), g₁ beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), g₁ half (by simp), hhalf]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hfr₁', hV, y₁pTs, y₁pR, y₁pB, y₁nB, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → r ≠ pId → r ≠ t → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ zPg := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ zT := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ zR := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    have n₄ : r ≠ zB := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    have n₅ : r ≠ zNB := Fin.ne_of_val_ne (by show r.val ≠ 68; omega)
    have n₆ : r ≠ zBeta := Fin.ne_of_val_ne (by show r.val ≠ 69; omega)
    have n₇ : r ≠ zHalf := Fin.ne_of_val_ne (by show r.val ≠ 70; omega)
    have n₈ : r ≠ zFr := Fin.ne_of_val_ne (by show r.val ≠ 71; omega)
    subst hx₂
    wram_simp
  have hBF := hB.1
  have hRF := hR.1
  have hTsF := hTs.1
  obtain ⟨y₂, hy₂, hρ₂, hge₂, hhi₂, hm₂, -, hout₂⟩ :=
    RemoveRadicalW.RhoW.exec_rename (OM := M) (OQ := OL) K.CM K.CQ (bank K (hRho K))
      (bank_injective K (hRho K)) hw x₂ (f := F + GLOneW.alloc d) (Lg := L)
      (L := facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) (PB := x.regs pB)
      (g := (1 : GL (Fin d) ℤ)) (Ts := TsF P16 O15 O11 O6 S) (gR := gRF P16 S)
      (by show x₂.regs zFr = F + GLOneW.alloc d; subst hx₂; wram_simp)
      (by show x₂.regs zBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs zHalf = w / 2; subst hx₂; wram_simp)
      (by show IntMatTableAt w x₂.mem (x₂.regs zPg) _ _
          rw [em₂, show x₂.regs zPg = V by subst hx₂; wram_simp]; exact hTab)
      h1L
      (by show PermListListAt w x₂.mem (x₂.regs zT) _ _
          rw [em₂, show x₂.regs zT = x.regs pTs by subst hx₂; wram_simp]
          exact RemoveRadicalW.permListListAt_raise (hTs.mono_mem m₁) (by omega))
      (by show PermListAt w x₂.mem (x₂.regs zR) _ _
          rw [em₂, show x₂.regs zR = x.regs pR by subst hx₂; wram_simp]
          exact (hR.mono_mem m₁).mono (by omega))
      (le_facL _ _)
      (by show x₂.regs zB = x.regs pB; subst hx₂; wram_simp)
      (by show x₂.regs zNB = _; subst hx₂; wram_simp [hnB])
      (by rw [em₂]; exact (hB.mono_mem m₁).mono (by omega))
      (hfit.of_le (by omega))
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₂.regs zRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs zFr = v := ⟨_, rfl⟩
  have hρ₂' : PermAt w y₂.mem R₂ (Lemma10.omegaPerm M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)
      (permOf3 (1 : GL (Fin d) ℤ))) F₂ := by rw [← hR₂, ← hF₂]; exact hρ₂
  have hdeg : y₂.mem R₂ = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m := hρ₂'.2.1
  have hhi₂' : F₂ ≤ F + GLOneW.alloc d + RemoveRadicalW.RhoW.alloc K.CM K.CQ d
      (TsF P16 O15 O11 O6 S).length (facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) := by
    rw [← hF₂]; exact hhi₂
  have hlo₂' : F + GLOneW.alloc d ≤ F₂ := by
    have h₁ := hρ₂'.1
    have h₂ : F + GLOneW.alloc d ≤ R₂ := by rw [← hR₂]; exact hge₂
    omega
  have k₂ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => bank_ne K (hRho K) q r hr
  have m₂ : ∀ c < F + GLOneW.alloc d, y₂.mem c = y₁.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hR₂, hdeg, hF₂]
  refine ⟨by unfold time8a; omega, ⟨fun i hi hW => ?_, by wram_simp, by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hW
    wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₂ h₄, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

/-- **The state after stage 8b** from `x` (initial frontier `F`). -/
structure Post8b (K : Codes M P16 O15 O11 O6 OL) (w : ℕ) (x : Data (64 + bkSize K)) {d : ℕ}
    (S : List (GL (Fin d) ℤ)) (F : ℕ) (y : Data (64 + bkSize K)) : Prop where
  keep : Keeps K x y [resP, frontier]
  hP : PermListAt w y.mem (y.regs resP) ((GF M P16 O15 O11 O6 OL S).map fun g =>
    Lemma10.omegaPerm M OL (TsF P16 O15 O11 O6 S) (gRF P16 S) (permOf3 g)) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + alloc8b K S
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 8b**: the images under `ρ` of the generators of `J` (`PermsW`). -/
theorem stage8b_exec (K : Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + bkSize K)) {d L F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : GLListAt w x.mem (x.regs resG) (GF M P16 O15 O11 O6 OL S) F)
    (hLg : ∀ g ∈ GF M P16 O15 O11 O6 OL S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hTs : PermListListAt w x.mem (x.regs pTs) (TsF P16 O15 O11 O6 S) F)
    (hR : PermListAt w x.mem (x.regs pR) (gRF P16 S) F)
    (hB : WordsAt x.mem (x.regs pB)
      ((Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).map Fin.val) F)
    (hnB : x.regs nB = (Lemma10.ibIdx M OL (TsF P16 O15 O11 O6 S) (gRF P16 S)).length)
    (hfit : Fits w (F + alloc8b K S)) :
    ∃ y, ExecWithin w (stage8b K) x y (time8b K S L) ∧ Post8b K w x S F y := by
  have hGl : (GF M P16 O15 O11 O6 OL S).length = (PSF M P16 O15 O11 O6 OL S).length :=
    List.length_map _
  unfold stage8b
  wram_exec [hbeta, hhalf, hnB, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ zPg := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ zT := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ zR := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    have n₄ : r ≠ zB := Fin.ne_of_val_ne (by show r.val ≠ 67; omega)
    have n₅ : r ≠ zNB := Fin.ne_of_val_ne (by show r.val ≠ 68; omega)
    have n₆ : r ≠ zBeta := Fin.ne_of_val_ne (by show r.val ≠ 69; omega)
    have n₇ : r ≠ zHalf := Fin.ne_of_val_ne (by show r.val ≠ 70; omega)
    have n₈ : r ≠ zFr := Fin.ne_of_val_ne (by show r.val ≠ 71; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hres₁, hP₁, hlo₁, hhi₁, hm₁, -, hout₁⟩ :=
    PermsW.exec_rename (OM := M) (OQ := OL) K.CM K.CQ (bank K (hPm K)) (bank_injective K (hPm K))
      hw x₁ (f := F) (Lg := L) (L := facL (TsF P16 O15 O11 O6 S) (gRF P16 S)) (PB := x.regs pB)
      (gs := GF M P16 O15 O11 O6 OL S) (Ts := TsF P16 O15 O11 O6 S) (gR := gRF P16 S)
      (by show x₁.regs zFr = F; subst hx₁; wram_simp)
      (by show x₁.regs zBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs zHalf = w / 2; subst hx₁; wram_simp)
      (by show GLListAt w x₁.mem (x₁.regs zPg) _ F
          rw [em₁, show x₁.regs zPg = x.regs resG by subst hx₁; wram_simp]; exact hG)
      hLg
      (by show PermListListAt w x₁.mem (x₁.regs zT) _ F
          rw [em₁, show x₁.regs zT = x.regs pTs by subst hx₁; wram_simp]; exact hTs)
      (by show PermListAt w x₁.mem (x₁.regs zR) _ F
          rw [em₁, show x₁.regs zR = x.regs pR by subst hx₁; wram_simp]; exact hR)
      (le_facL _ _)
      (by show x₁.regs zB = x.regs pB; subst hx₁; wram_simp)
      (by show x₁.regs zNB = _; subst hx₁; wram_simp)
      (by rw [em₁]; exact hB)
      (by rw [hGl]; exact hfit)
  rw [hGl] at hy₁ hhi₁
  have hres₁' : y₁.regs zRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs zFr = v := ⟨_, rfl⟩
  have hP₁' : PermListAt w y₁.mem F ((GF M P16 O15 O11 O6 OL S).map fun g =>
      Lemma10.omegaPerm M OL (TsF P16 O15 O11 O6 S) (gRF P16 S) (permOf3 g)) F₁ := by
    rw [← hF₁]; exact hP₁
  have hlo₁' : F ≤ F₁ := by
    have h : F + 1 + (GF M P16 O15 O11 O6 OL S).length ≤ F₁ := by rw [← hF₁]; exact hlo₁
    omega
  have hhi₁' : F₁ ≤ F + alloc8b K S := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (64 + bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bank_ne K (hPm K) q r hr
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hF₁]
  refine ⟨by unfold time8b; omega, ⟨fun i hi hW => ?_, by wram_simp; exact hP₁',
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]
  · wram_simp
    rw [hm₁ c hc, em₁]

end Stages

end SingleExponentialLIP.WordRAM.Lemma10W
