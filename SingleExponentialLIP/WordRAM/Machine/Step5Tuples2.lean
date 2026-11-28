import SingleExponentialLIP.WordRAM.Machine.Step5Tuples

/-!
# Step 5 of `Shell_D`: the tuple phase on the word RAM (the states and the called programs)

Step 5 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3, "Spanning stars", in the proof of Proposition 2)
ends with the tuple phase of the coroutine `step5Co` (`Algorithm/Step5Co.lean`): the table of the
cosets `M_{z,z'}` (Eq. (16)), the candidate tuples `w`, for each tuple the rank test, the named
gluing `G_w` (Lemma 5) and the star lattice request `L(π_{U⊥} J, π_{U'⊥} J')`, on resumption the
coset `C_w` of Eq. (17) (the point filter of Corollary 1 on `G_w ⊕ L_w`, then the rebase to
`spanBasis H X`), and the union of the kept cosets in compact form (Lemma 17). This file gives the
memory representation of its states and the called programs of the word-RAM transitions.

## Representations

* `MTabAt`: the table `Mt` of the cosets `M_{z,z'}` as a row-major array of `|zs| · |Z'|` pointers
  to optional cosets (`OptCosetAt`), for a table whose values are a function `M` of the keys
  (`mtKeys`): the cell `i · |Z'| + j` holds `M zs[i] Z'[j]`; a lookup by first match is `M`
  (`lookupCosetF_mtKeys`), and the table of the stored answers has this form
  (`step5CoMTable_eq_mtKeys`).
* `CtxAt`: the data of a frame computed once when the tuple phase is entered: the canonical
  indices `clF` of the eligible target pivots `Z'`, the radices `radF` of the tuple indices, the
  source stars, the integral basis `spanBasis H X'`, the source basis of the star lattice requests
  `projBasis H G (spanBasis H X) (starsOfF G X ρ s zs)`, the source records `pivotRecordsF X zs`,
  the singleton records of `X'` and the number of tuples `|jsF G' fr|`.
* `StarRecAt` (`starRep`): a state `star fr Mt Cs ws Gw rest` is the record
  `[→fr, →ctx, →Mt, t, →Cs, →Gw, →ws]` with the cursor `t` of the tuple `ws` among the tuples
  `jsF G' fr` (`rest` are the tuples after it), the kept cosets `Cs` as the array of `Cs.reverse`
  (`CosetListAt`), the named gluing `Gw` (`CosetAt`) and `ws` (`VecListAt`). The representation is
  first-order: no function is stored, the remaining tuples are recomputed from the cursor
  (`DecodeW`).

## Programs

* `TupStepW`: for the tuple of index `t` (decoded from the cursor, `DecodeW`), its target stars
  (`StarsW`), the rank test `dim U = dim U'` (`Step5CoW.RankW`), the named gluing `G_w` of Lemma 5
  with the cosets looked up in the table (`GlueW.GlueFoldW`), and the target basis
  `projBasis H G' (spanBasis H X') (starsOfF G' X' ρ' s' w)` of its star lattice request
  (`ProjBasisW`); its output (`Out`) is exactly `step5CoGlue PF MO HO G G' fr Mt w`.

The loop over the tuples is in `WordRAM/Machine/Step5Tuples3.lean`, the `TupleCode` in
`WordRAM/Machine/Step5Tuples4.lean`; the table itself is the parameter `MTabSpec` there.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

/-! ### The table of the cosets `M_{z,z'}` -/

section Table

/-- The keys of the table of the cosets `M_{z,z'}`: the pairs of a pivot and a target pivot, in the
order of `starTableF`. -/
abbrev mtKeys (zs : List (Vec n)) (Z' : List (Vec n')) : List (Vec n × Vec n') :=
  zs.flatMap fun z => Z'.map fun z' => (z, z')

/-- **The table of the cosets `M_{z,z'}`** at `q`: a table whose values are a function `M` of the
keys, held as `|zs| · |Z'|` pointers in row-major order, the cell `q + (i · |Z'| + j)` pointing to
`M zs[i] Z'[j]` (`OptCosetAt`), all below `f`. -/
def MTabAt (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (f : ℕ) : Prop :=
  ∃ M : Vec n → Vec n' → Option (CosetF n n'),
    Mt = (mtKeys fr.zs (tgtF G' fr)).map (fun p => (p, M p.1 p.2)) ∧
    q + fr.zs.length * (tgtF G' fr).length ≤ f ∧
    ∀ i < fr.zs.length, ∀ j < (tgtF G' fr).length,
      OptCosetAt w m (m (q + (i * (tgtF G' fr).length + j)))
        (M (fr.zs.getD i 0) ((tgtF G' fr).getD j 0)) f

/-- **Frame.** -/
theorem MTabAt.mono_mem {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} {m m' : ℕ → ℕ} {q f : ℕ}
    {fr : Step5CoFrame n n'} {Mt : Step5CoTable n n'} (h : MTabAt G' w m q fr Mt f)
    (hm : ∀ a < f, m' a = m a) : MTabAt G' w m' q fr Mt f := by
  obtain ⟨M, hM, hq, hc⟩ := h
  refine ⟨M, hM, hq, fun i hi j hj => ?_⟩
  have hlt : q + (i * (tgtF G' fr).length + j) < f := by
    have : i * (tgtF G' fr).length + j < fr.zs.length * (tgtF G' fr).length := by
      have := Nat.mul_le_mul_right (tgtF G' fr).length (show i + 1 ≤ fr.zs.length by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    omega
  rw [hm _ hlt]
  exact OptCosetAt.mono_mem (hc i hi j hj) hm

/-- Raising the bound keeps a table valid. -/
theorem MTabAt.mono {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} {m : ℕ → ℕ} {q f f' : ℕ}
    {fr : Step5CoFrame n n'} {Mt : Step5CoTable n n'} (h : MTabAt G' w m q fr Mt f)
    (hf : f ≤ f') : MTabAt G' w m q fr Mt f' := by
  obtain ⟨M, hM, hq, hc⟩ := h
  exact ⟨M, hM, by omega, fun i hi j hj => OptCosetAt.mono (hc i hi j hj) hf⟩

/-- **Looking up a table whose values are a function of the keys.** -/
theorem lookupCosetF_mtKeys {M : Vec n → Vec n' → Option (CosetF n n')} {zs : List (Vec n)}
    {Z' : List (Vec n')} {z : Vec n} {z' : Vec n'} (hz : z ∈ zs) (hz' : z' ∈ Z') :
    lookupCosetF ((mtKeys zs Z').map fun p => (p, M p.1 p.2)) z z' = M z z' := by
  rw [lookupCosetF, lookup_map_pair (fun p : Vec n × Vec n' => M p.1 p.2)
    (List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨z', hz', rfl⟩⟩)]
  rfl

/-- **The table of the stored answers** is a table of `MTabAt` form, with the values
`starCosetF … (step5CoSolver ans)`. -/
theorem step5CoMTable_eq_mtKeys (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (ans : Step5CoAnswers n n') :
    step5CoMTable PF MO HO G G' fr ans = (mtKeys fr.zs (tgtF G' fr)).map fun p =>
      (p, starCosetF PF MO HO (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2'
        (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') p.1 p.2) :=
  rfl

end Table

/-! ### The data of a frame computed on entering the tuple phase -/

section Ctx

/-- **The data of the tuple phase of a frame** at `q`: pointers to the canonical indices `clF G' fr`
of `Z'` (`WordsAt`, cell `q`), the radices `radF |Z'| |zs| m`, `m ≤ |zs|` (`q + 1`), the source
stars `zs.map (starF G X ρ s)` (`VecListListAt`, `q + 2`), the integral basis `spanBasis H X'`
(`q + 3`), the source basis `projBasis H G (spanBasis H X) (starsOfF G X ρ s zs)` of the star
lattice requests (`q + 4`), the source records `pivotRecordsF X zs` (`q + 5`), the singleton
records of `X'` (`q + 6`), and the number `|jsF G' fr|` of tuples (`q + 7`). -/
def CtxAt (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (fr : Step5CoFrame n n') (f : ℕ) : Prop :=
  q + 7 < f ∧ WordsAt m (m q) (clF G' fr) f ∧
    WordsAt m (m (q + 1))
      ((List.range (fr.zs.length + 1)).map (radF (tgtF G' fr).length fr.zs.length)) f ∧
    DichotomyW.VecListListAt w m (m (q + 2))
      (fr.zs.map (starF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2))) f ∧
    VecListAt w m (m (q + 3)) (spanBasis HO fr.X').get f ∧
    VecListAt w m (m (q + 4)) (projBasis HO G (spanBasis HO fr.X)
      (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs)).get f ∧
    ShellCoW.RecordListAt w m (m (q + 5)) (pivotRecordsF fr.X fr.zs) f ∧
    ShellCoW.RecordListAt w m (m (q + 6)) (singletonRecords fr.X') f ∧
    m (q + 7) = (jsF G' fr).length

variable {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {w : ℕ} {m m' : ℕ → ℕ} {q f : ℕ} {fr : Step5CoFrame n n'}

/-- **Frame.** -/
theorem CtxAt.mono_mem (h : CtxAt HO G G' w m q fr f) (hm : ∀ a < f, m' a = m a) :
    CtxAt HO G G' w m' q fr f := by
  obtain ⟨hq, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hm (q + 7) hq, h₇]⟩
  · rw [hm q (by omega)]; exact h₀.mono_mem hm
  · rw [hm (q + 1) (by omega)]; exact h₁.mono_mem hm
  · rw [hm (q + 2) (by omega)]; exact h₂.mono_mem hm
  · rw [hm (q + 3) (by omega)]; exact h₃.mono_mem hm
  · rw [hm (q + 4) (by omega)]; exact h₄.mono_mem hm
  · rw [hm (q + 5) (by omega)]; exact h₅.mono_mem hm
  · rw [hm (q + 6) (by omega)]; exact h₆.mono_mem hm

/-- Raising the bound keeps the data valid. -/
theorem CtxAt.mono {f' : ℕ} (h : CtxAt HO G G' w m q fr f) (hf : f ≤ f') :
    CtxAt HO G G' w m q fr f' := by
  obtain ⟨hq, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨by omega, h₀.mono hf, h₁.mono hf, vecListListAt_mono h₂ hf, Proj.vecListAt_mono h₃ hf,
    Proj.vecListAt_mono h₄ hf, h₅.mono hf, h₆.mono hf, h₇⟩

end Ctx

/-! ### The states of the tuple phase -/

section States

/-- **A state of the tuple phase** at `p`: the state `star fr Mt Cs ws Gw rest` is the record
`[→fr, →ctx, →Mt, t, →Cs, →Gw, →ws]`: the frame (`Step5CoW.FrameAt`), its data (`CtxAt`), the table
of the cosets `M_{z,z'}` (`MTabAt`), the cursor `t` with `ws :: rest` the tuples from `t` on, the
kept cosets as the array of `Cs.reverse` (`CosetListAt`), the named gluing `Gw` (`CosetAt`) and the
tuple `ws` (`VecListAt`). A state `level …` has no representation here. All below `f`. -/
def StarRecAt (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) :
    Step5CoState n n' → ℕ → Prop
  | .level _ _ _ _, _ => False
  | .star fr Mt Cs ws Gw rest, f => p + 6 < f ∧ Step5CoW.FrameAt G G' w m (m p) fr f ∧
      CtxAt HO G G' w m (m (p + 1)) fr f ∧ MTabAt G' w m (m (p + 2)) fr Mt f ∧
      ((jsF G' fr).drop (m (p + 3))).map (wsOf G' fr) = ws :: rest ∧
      CosetListAt w m (m (p + 4)) Cs.reverse f ∧ CosetAt w m (m (p + 5)) Gw f ∧
      VecListAt w m (m (p + 6)) ws.get f

variable {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Frame.** -/
theorem StarRecAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {s : Step5CoState n n'} {f : ℕ}
    (h : StarRecAt HO G G' w m p s f) (hm : ∀ a < f, m' a = m a) : StarRecAt HO G G' w m' p s f := by
  cases s with
  | level => exact h.elim
  | star fr Mt Cs ws Gw rest =>
    obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    refine ⟨hp, ?_, ?_, ?_, by rw [hm (p + 3) (by omega)]; exact h₃, ?_, ?_, ?_⟩
    · rw [hm p (by omega)]; exact h₀.mono_mem hm
    · rw [hm (p + 1) (by omega)]; exact h₁.mono_mem hm
    · rw [hm (p + 2) (by omega)]; exact h₂.mono_mem hm
    · rw [hm (p + 4) (by omega)]; exact h₄.mono_mem hm
    · rw [hm (p + 5) (by omega)]; exact h₅.mono_mem hm
    · rw [hm (p + 6) (by omega)]; exact h₆.mono_mem hm

/-- Raising the bound keeps a state valid. -/
theorem StarRecAt.mono {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {s : Step5CoState n n'} {f f' : ℕ}
    (h : StarRecAt HO G G' w m p s f) (hf : f ≤ f') : StarRecAt HO G G' w m p s f' := by
  cases s with
  | level => exact h.elim
  | star fr Mt Cs ws Gw rest =>
    obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    exact ⟨by omega, h₀.mono hf, h₁.mono hf, h₂.mono hf, h₃, h₄.mono hf, h₅.mono hf,
      Proj.vecListAt_mono h₆ hf⟩

/-- The states of the tuple phase as a `MemRep`. -/
def starRep (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : MemRep (Step5CoState n n') :=
  ⟨StarRecAt HO G G', StarRecAt.mono_mem, StarRecAt.mono⟩

end States

/-! ### One tuple: `TupStepW`

The rank test and the named gluing of the tuple of index `t` (`step5CoGlue`), with the target
basis of its star lattice request. The registers `0, …, 47` are those of the program; the called
programs run in the bank `48, …` (`bnk`). -/

namespace TupStepW

variable {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- The size of the bank of the called programs. -/
abbrev zoneT (K : GlueW.GlueCodes PF MO O) : ℕ := K.P.r + K.MC.r + K.CH.r + 500

/-- The bank of a called program of `k` registers. -/
def bnk (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneT K) : Fin k → Fin (48 + zoneT K) :=
  fun q => Fin.natAdd 48 (Fin.castLE h q)

theorem bnk_injective (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneT K) :
    (bnk K h).Injective := fun a b e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  exact Fin.ext (by omega)

theorem bnk_ne (K : GlueW.GlueCodes PF MO O) {k : ℕ} (h : k ≤ zoneT K) (q : Fin k)
    {j : Fin (48 + zoneT K)} (hj : j.val < 48) : bnk K h q ≠ j := fun e => by
  have := congrArg Fin.val e
  simp only [bnk, Fin.val_natAdd, Fin.val_castLE] at this
  omega

/-- Input: the frame (preserved). -/
abbrev pfr {z : ℕ} : Fin (48 + z) := ⟨0, by omega⟩
/-- Input: the data of the frame (`CtxAt`; preserved). -/
abbrev pctx {z : ℕ} : Fin (48 + z) := ⟨1, by omega⟩
/-- Input: the table (`MTabAt`; preserved). -/
abbrev pmt {z : ℕ} : Fin (48 + z) := ⟨2, by omega⟩
/-- Input: the index `t` of the tuple (preserved). -/
abbrev tt {z : ℕ} : Fin (48 + z) := ⟨3, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (48 + z) := ⟨4, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (48 + z) := ⟨5, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (48 + z) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (48 + z) := ⟨7, by omega⟩
/-- Output: `1` if the tuple passes the rank test with a nonempty named gluing. -/
abbrev flag {z : ℕ} : Fin (48 + z) := ⟨8, by omega⟩
/-- Output: the named gluing `G_w` (`CosetAt`). -/
abbrev pgw {z : ℕ} : Fin (48 + z) := ⟨9, by omega⟩
/-- Output: the tuple `w` (`VecListAt`). -/
abbrev pws {z : ℕ} : Fin (48 + z) := ⟨10, by omega⟩
/-- Output: the target basis of the star lattice request (`VecListAt`). -/
abbrev pB2 {z : ℕ} : Fin (48 + z) := ⟨11, by omega⟩
/-- `X'`. -/
abbrev pX2 {z : ℕ} : Fin (48 + z) := ⟨12, by omega⟩
/-- The correlation table of `X'`. -/
abbrev pT2 {z : ℕ} : Fin (48 + z) := ⟨13, by omega⟩
/-- The threshold `s'`. -/
abbrev ps2 {z : ℕ} : Fin (48 + z) := ⟨14, by omega⟩
/-- `Z'`. -/
abbrev pZ {z : ℕ} : Fin (48 + z) := ⟨15, by omega⟩
/-- The indices of `Z'` in `X'`. -/
abbrev pZI {z : ℕ} : Fin (48 + z) := ⟨16, by omega⟩
/-- `rankF (starsOfF G X ρ s zs)`. -/
abbrev rk0 {z : ℕ} : Fin (48 + z) := ⟨17, by omega⟩
/-- `G`. -/
abbrev pG {z : ℕ} : Fin (48 + z) := ⟨18, by omega⟩
/-- `G'`. -/
abbrev pG2 {z : ℕ} : Fin (48 + z) := ⟨19, by omega⟩
/-- `k = |zs|`. -/
abbrev kk {z : ℕ} : Fin (48 + z) := ⟨20, by omega⟩
/-- `N = |Z'|`. -/
abbrev nn {z : ℕ} : Fin (48 + z) := ⟨21, by omega⟩
/-- The canonical indices of `Z'`. -/
abbrev pcl {z : ℕ} : Fin (48 + z) := ⟨22, by omega⟩
/-- The radices. -/
abbrev prad {z : ℕ} : Fin (48 + z) := ⟨23, by omega⟩
/-- The source stars. -/
abbrev psrcL {z : ℕ} : Fin (48 + z) := ⟨24, by omega⟩
/-- `spanBasis H X'`. -/
abbrev pspX2 {z : ℕ} : Fin (48 + z) := ⟨25, by omega⟩
/-- The decoded tuple of canonical indices. -/
abbrev js {z : ℕ} : Fin (48 + z) := ⟨26, by omega⟩
/-- The indices of the tuple in `X'`. -/
abbrev tix {z : ℕ} : Fin (48 + z) := ⟨27, by omega⟩
/-- The cosets `M_{zᵢ,wᵢ}` (`OptCosetListAt`). -/
abbrev carr {z : ℕ} : Fin (48 + z) := ⟨28, by omega⟩
/-- The target stars. -/
abbrev ptgL {z : ℕ} : Fin (48 + z) := ⟨29, by omega⟩
/-- The concatenated target stars. -/
abbrev ptgC {z : ℕ} : Fin (48 + z) := ⟨30, by omega⟩
/-- The rank of the target stars. -/
abbrev rk {z : ℕ} : Fin (48 + z) := ⟨31, by omega⟩
/-- The optional named gluing. -/
abbrev ogw {z : ℕ} : Fin (48 + z) := ⟨32, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (48 + z) := ⟨33, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (48 + z) := ⟨34, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (48 + z) := ⟨35, by omega⟩
/-- The loop index. -/
abbrev i {z : ℕ} : Fin (48 + z) := ⟨36, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (48 + z) := ⟨37, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (48 + z) := ⟨38, by omega⟩
/-- `n'`. -/
abbrev nd2 {z : ℕ} : Fin (48 + z) := ⟨39, by omega⟩
/-- An entry of the tuple. -/
abbrev j {z : ℕ} : Fin (48 + z) := ⟨40, by omega⟩
/-- Constant three. -/
abbrev three {z : ℕ} : Fin (48 + z) := ⟨41, by omega⟩

/-- **The fields** of the frame, of its data and of the environment. -/
def fields {z : ℕ} : Code .standard (48 + z) := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3;
  ta ← #2; ta ← pfr + ta; pX2 ← *ta; ta ← #7; ta ← pfr + ta; pT2 ← *ta;
  ta ← #9; ta ← pfr + ta; ps2 ← *ta; ta ← #10; ta ← pfr + ta; pZ ← *ta;
  ta ← #12; ta ← pfr + ta; pZI ← *ta; ta ← #13; ta ← pfr + ta; rk0 ← *ta;
  ta ← #5; ta ← pfr + ta; ta ← *ta; kk ← *ta; nn ← *pZ; ta ← pZ + one; nd2 ← *ta;
  pcl ← *pctx; ta ← pctx + one; prad ← *ta; ta ← pctx + two; psrcL ← *ta; ta ← pctx + three;
  pspX2 ← *ta; pG ← *env; ta ← env + one; pG2 ← *ta ]

set_option maxHeartbeats 3200000 in
/-- **The fields on the word RAM**: each field register holds the corresponding cell; memory is
unchanged. -/
theorem fields_exec {w z : ℕ} (x : Data (48 + z)) {PF PC PE : ℕ} (hpfr : x.regs pfr = PF)
    (hpctx : x.regs pctx = PC) (henv : x.regs env = PE) (hfit : Fits w (PF + 14))
    (hfitC : Fits w (PC + 4)) (hfitE : Fits w (PE + 2)) (hZf : Fits w (x.mem (PF + 10) + 1)) :
    ∃ y, ExecWithin w fields x y 45 ∧ y.mem = x.mem ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs pX2 = x.mem (PF + 2) ∧
      y.regs pT2 = x.mem (PF + 7) ∧ y.regs ps2 = x.mem (PF + 9) ∧ y.regs pZ = x.mem (PF + 10) ∧
      y.regs pZI = x.mem (PF + 12) ∧ y.regs rk0 = x.mem (PF + 13) ∧
      y.regs kk = x.mem (x.mem (PF + 5)) ∧ y.regs nn = x.mem (x.mem (PF + 10)) ∧
      y.regs nd2 = x.mem (x.mem (PF + 10) + 1) ∧ y.regs pcl = x.mem PC ∧
      y.regs prad = x.mem (PC + 1) ∧ y.regs psrcL = x.mem (PC + 2) ∧
      y.regs pspX2 = x.mem (PC + 3) ∧ y.regs pG = x.mem PE ∧ y.regs pG2 = x.mem (PE + 1) ∧
      y.regs pfr = PF ∧ y.regs pctx = PC ∧ y.regs pmt = x.regs pmt ∧ y.regs tt = x.regs tt ∧
      y.regs env = PE ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧
      y.regs frontier = x.regs frontier := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h5 : Fits w 5 := hfit.of_le (by omega)
  have h7 : Fits w 7 := hfit.of_le (by omega)
  have h9 : Fits w 9 := hfit.of_le (by omega)
  have h10 : Fits w 10 := hfit.of_le (by omega)
  have h12 : Fits w 12 := hfit.of_le (by omega)
  have h13 : Fits w 13 := hfit.of_le (by omega)
  have f2 : Fits w (PF + 2) := hfit.of_le (by omega)
  have f5 : Fits w (PF + 5) := hfit.of_le (by omega)
  have f7 : Fits w (PF + 7) := hfit.of_le (by omega)
  have f9 : Fits w (PF + 9) := hfit.of_le (by omega)
  have f10 : Fits w (PF + 10) := hfit.of_le (by omega)
  have f12 : Fits w (PF + 12) := hfit.of_le (by omega)
  have f13 : Fits w (PF + 13) := hfit.of_le (by omega)
  have g1 : Fits w (PC + 1) := hfitC.of_le (by omega)
  have g2 : Fits w (PC + 2) := hfitC.of_le (by omega)
  have g3 : Fits w (PC + 3) := hfitC.of_le (by omega)
  have e1 : Fits w (PE + 1) := hfitE.of_le (by omega)
  have hpfr' := hpfr
  have hpctx' := hpctx
  have henv' := henv
  unfold fields
  wram_exec [hpfr, hpctx, henv]
  refine ⟨rfl, ?_⟩
  and_intros
  all_goals wram_simp
  all_goals first | exact hpfr' | exact hpctx' | exact henv'

/-- The bank of `DecodeW`. -/
def bD (K : GlueW.GlueCodes PF MO O) : Fin 29 → Fin (48 + zoneT K) := bnk K (by unfold zoneT; omega)
/-- The bank of `StarsW`. -/
def bS (K : GlueW.GlueCodes PF MO O) : Fin 120 → Fin (48 + zoneT K) :=
  bnk K (by unfold zoneT; omega)
/-- The bank of `RankW`. -/
def bR (K : GlueW.GlueCodes PF MO O) : Fin 180 → Fin (48 + zoneT K) :=
  bnk K (by unfold zoneT; omega)
/-- The bank of `GlueFoldW`. -/
def bG (K : GlueW.GlueCodes PF MO O) : Fin (GlueW.Glue2W.zone K + 70) → Fin (48 + zoneT K) :=
  bnk K (by unfold zoneT GlueW.Glue2W.zone; omega)
/-- The bank of `ProjBasisW`. -/
def bP (K : GlueW.GlueCodes PF MO O) : Fin (K.CH.r + 200) → Fin (48 + zoneT K) :=
  bnk K (by unfold zoneT; omega)

theorem bD_injective (K : GlueW.GlueCodes PF MO O) : (bD K).Injective := bnk_injective K _
theorem bS_injective (K : GlueW.GlueCodes PF MO O) : (bS K).Injective := bnk_injective K _
theorem bR_injective (K : GlueW.GlueCodes PF MO O) : (bR K).Injective := bnk_injective K _
theorem bG_injective (K : GlueW.GlueCodes PF MO O) : (bG K).Injective := bnk_injective K _
theorem bP_injective (K : GlueW.GlueCodes PF MO O) : (bP K).Injective := bnk_injective K _
theorem bD_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 29) {j : Fin (48 + zoneT K)}
    (hj : j.val < 48) : bD K q ≠ j := bnk_ne K _ q hj
theorem bS_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 120) {j : Fin (48 + zoneT K)}
    (hj : j.val < 48) : bS K q ≠ j := bnk_ne K _ q hj
theorem bR_ne (K : GlueW.GlueCodes PF MO O) (q : Fin 180) {j : Fin (48 + zoneT K)}
    (hj : j.val < 48) : bR K q ≠ j := bnk_ne K _ q hj
theorem bG_ne (K : GlueW.GlueCodes PF MO O) (q : Fin (GlueW.Glue2W.zone K + 70))
    {j : Fin (48 + zoneT K)} (hj : j.val < 48) : bG K q ≠ j := bnk_ne K _ q hj
theorem bP_ne (K : GlueW.GlueCodes PF MO O) (q : Fin (K.CH.r + 200)) {j : Fin (48 + zoneT K)}
    (hj : j.val < 48) : bP K q ≠ j := bnk_ne K _ q hj

/-- **Decoding** the tuple of index `tt` (`DecodeW`); result in `js`. -/
def dec1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneT K) :=
  .seq (.op (.copy (bD K DecodeW.pcl) pcl)) <| .seq (.op (.copy (bD K DecodeW.nn) nn)) <|
  .seq (.op (.copy (bD K DecodeW.kk) kk)) <| .seq (.op (.copy (bD K DecodeW.prad) prad)) <|
  .seq (.op (.copy (bD K DecodeW.tt) tt)) <|
  .seq (.op (.copy (bD K DecodeW.frontier) frontier)) <|
  .seq (DecodeW.program.rename (bD K)) <|
  .seq (.op (.copy js (bD K DecodeW.res))) <|
  .op (.copy frontier (bD K DecodeW.frontier))

set_option maxHeartbeats 1600000 in
/-- **Decoding on the word RAM.** -/
theorem dec1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (x : Data (48 + zoneT K))
    {L₀ : List ℕ} {k t f : ℕ} (hf : x.regs frontier = f) (hnn : x.regs nn = L₀.length)
    (hkk : x.regs kk = k) (htt : x.regs tt = t) (ht : t < L₀.length.descFactorial k)
    (hcl : WordsAt x.mem (x.regs pcl) L₀ f)
    (hrad : WordsAt x.mem (x.regs prad) ((List.range (k + 1)).map (radF L₀.length k)) f)
    (hfit : Fits w (f + k + k * L₀.length + L₀.length + t + 2)) :
    ∃ y, ExecWithin w (dec1 K) x y (DecodeW.time k L₀.length + 8) ∧
      WordsAt y.mem (y.regs js) (decodeF k L₀ t) (y.regs frontier) ∧ f + k ≤ y.regs frontier ∧
      y.regs frontier ≤ f + k + k * L₀.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ js → q ≠ frontier → y.regs q = x.regs q := by
  have o₁ : ∀ i, bD K i ≠ pcl := fun i => bD_ne K i (by simp)
  have o₂ : ∀ i, bD K i ≠ nn := fun i => bD_ne K i (by simp)
  have o₃ : ∀ i, bD K i ≠ kk := fun i => bD_ne K i (by simp)
  have o₄ : ∀ i, bD K i ≠ prad := fun i => bD_ne K i (by simp)
  have o₅ : ∀ i, bD K i ≠ tt := fun i => bD_ne K i (by simp)
  have o₆ : ∀ i, bD K i ≠ frontier := fun i => bD_ne K i (by simp)
  have o₇ : ∀ i, bD K i ≠ js := fun i => bD_ne K i (by simp)
  have hinj := bD_injective K
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pcl = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs prad = p := ⟨_, rfl⟩
  rw [hPC] at hcl
  rw [hPR] at hrad
  unfold dec1
  wram_exec [hPC, hnn, hkk, hPR, htt, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bD K DecodeW.pcl) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bD K DecodeW.nn) = L₀.length := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bD K DecodeW.kk) = k := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bD K DecodeW.prad) = PR := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bD K DecodeW.tt) = t := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bD K DecodeW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneT K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bD_ne K DecodeW.pcl hq
    have n₂ := bD_ne K DecodeW.nn hq
    have n₃ := bD_ne K DecodeW.kk hq
    have n₄ := bD_ne K DecodeW.prad hq
    have n₅ := bD_ne K DecodeW.tt hq
    have n₆ := bD_ne K DecodeW.frontier hq
    subst hx₁; wram_simp
  wram_call (DecodeW.exec (x₁.comap (bD K)) (L₀ := L₀) (k := k) (t := t) (f := f) a₆ a₂ a₃ a₅ ht
      (by show WordsAt x₁.mem (x₁.regs (bD K DecodeW.pcl)) L₀ f; rw [a₁, em₁]; exact hcl)
      (by show WordsAt x₁.mem (x₁.regs (bD K DecodeW.prad)) _ f; rw [a₄, em₁]; exact hrad) hfit)
    renamed (bD_injective K) with y₁ ⟨⟨hres₁, hW₁, hF0₁, hF1₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs (bD K DecodeW.res) = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bD K DecodeW.frontier) = F := ⟨_, rfl⟩
  have hW₁' : WordsAt y₁.mem f (decodeF k L₀ t) F₁ := by
    have := hW₁; rw [show y₁.regs (bD K DecodeW.frontier) = F₁ from hF₁] at this; exact this
  have hF0' : f + k ≤ F₁ := hF₁ ▸ hF0₁
  have hF1' : F₁ ≤ f + k + k * L₀.length := hF₁ ▸ hF1₁
  have hfr : ∀ q : Fin (48 + zoneT K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bD_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp; exact hW₁', by wram_simp; exact hF0', by wram_simp; exact hF1',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq e₁ e₂ => by wram_simp; exact hfr q hq⟩

/-- One entry `j = js[i]` of the tuple: its index in `X'`, its pointer in `Z'` and the pointer of
the coset `M_{zᵢ,Z'[j]}` of the table. -/
def mapBody {z : ℕ} : Code .standard (48 + z) := ram[
  j ← js + i; j ← *j;
  ta ← pZI + one; ta ← ta + j; ta ← *ta; tb ← tix + i; *tb ← ta;
  ta ← pZ + two; ta ← ta + j; ta ← *ta; tb ← pws + two; tb ← tb + i; *tb ← ta;
  ta ← i * nn; ta ← ta + j; ta ← pmt + ta; ta ← *ta; tb ← carr + one; tb ← tb + i; *tb ← ta;
  i ← i + one ]

/-- **The arrays of a tuple** at the frontier `F`: the indices in `X'` (`F`, `k` cells), the tuple
`w` (`F + k`, a `VecListAt` of `k` pointers into `Z'`) and the cosets `M_{zᵢ,wᵢ}`
(`F + 2k + 2`, an `OptCosetListAt` of `k` pointers into the table). -/
def mapLoop {z : ℕ} : Code .standard (48 + z) := ram[
  tix ← frontier; pws ← tix + kk; *pws ← kk; ta ← pws + one; *ta ← nd2; carr ← ta + one;
  carr ← carr + kk; *carr ← kk; ta ← carr + one; ta ← ta + kk; frontier ← ta; i ← #0;
  while i < kk do [ ⟪mapBody⟫ ] ]

/-- The invariant of the arrays of a tuple after `I` entries. -/
def MapInv {z : ℕ} (x₀ : Data (48 + z)) (jsl : List ℕ) (_JS PZI PZ PMT N k F nd I : ℕ)
    (y : Data (48 + z)) : Prop :=
  (∀ q : Fin (48 + z), q.val < 48 → q ≠ j → q ≠ ta → q ≠ tb → q ≠ i → y.regs q = x₀.regs q) ∧
    (∀ a, ¬(F ≤ a ∧ a < F + 3 * k + 3) → y.mem a = x₀.mem a) ∧
    y.mem (F + k) = k ∧ y.mem (F + k + 1) = nd ∧ y.mem (F + 2 * k + 2) = k ∧
    ∀ i' < I, y.mem (F + i') = x₀.mem (PZI + 1 + jsl.getD i' 0) ∧
      y.mem (F + k + 2 + i') = x₀.mem (PZ + 2 + jsl.getD i' 0) ∧
      y.mem (F + 2 * k + 2 + 1 + i') = x₀.mem (PMT + (i' * N + jsl.getD i' 0))

set_option maxHeartbeats 3200000 in
/-- **One entry of the arrays of a tuple.** -/
theorem mapBody_exec {w z : ℕ} (x₀ : Data (48 + z)) {jsl : List ℕ} {JS PZI PZ PMT N k F nd : ℕ}
    (hjs : x₀.regs js = JS) (hpZI : x₀.regs pZI = PZI) (hpZ : x₀.regs pZ = PZ)
    (hpmt : x₀.regs pmt = PMT) (hnn : x₀.regs nn = N) (htix : x₀.regs tix = F)
    (hpws : x₀.regs pws = F + k) (hcarr : x₀.regs carr = F + 2 * k + 2) (hone : x₀.regs one = 1)
    (htwo : x₀.regs two = 2) (hW : WordsAt x₀.mem JS jsl F) (hlen : jsl.length = k)
    (hlt : ∀ e ∈ jsl, e < N) (hPZI : PZI + 1 + N ≤ F) (hPZ : PZ + 2 + N ≤ F)
    (hPMT : PMT + k * N ≤ F) (hfit : Fits w (F + 3 * k + 3)) (y : Data (48 + z))
    (hy : MapInv x₀ jsl JS PZI PZ PMT N k F nd (y.regs i) y) (hI : y.regs i < k) :
    ∃ y', ExecWithin w mapBody y y' 23 ∧ MapInv x₀ jsl JS PZI PZ PMT N k F nd (y.regs i + 1) y' ∧
      y'.regs i = y.regs i + 1 := by
  obtain ⟨I, hIe⟩ : ∃ I, y.regs i = I := ⟨_, rfl⟩
  rw [hIe] at hy hI ⊢
  obtain ⟨hregs, hmem, hc₁, hc₂, hc₃, hcells⟩ := hy
  have rg : ∀ q : Fin (48 + z), q.val < 48 → q ≠ j → q ≠ ta → q ≠ tb → q ≠ i →
      y.regs q = x₀.regs q := hregs
  have r_js : y.regs js = JS := by rw [rg js (by simp) (by simp) (by simp) (by simp)
    (by simp), hjs]
  have r_pZI : y.regs pZI = PZI := by rw [rg pZI (by simp) (by simp) (by simp) (by simp)
    (by simp), hpZI]
  have r_pZ : y.regs pZ = PZ := by rw [rg pZ (by simp) (by simp) (by simp) (by simp)
    (by simp), hpZ]
  have r_pmt : y.regs pmt = PMT := by rw [rg pmt (by simp) (by simp) (by simp) (by simp)
    (by simp), hpmt]
  have r_nn : y.regs nn = N := by rw [rg nn (by simp) (by simp) (by simp) (by simp)
    (by simp), hnn]
  have r_tix : y.regs tix = F := by rw [rg tix (by simp) (by simp) (by simp) (by simp)
    (by simp), htix]
  have r_pws : y.regs pws = F + k := by rw [rg pws (by simp) (by simp) (by simp) (by simp)
    (by simp), hpws]
  have r_carr : y.regs carr = F + 2 * k + 2 := by rw [rg carr (by simp) (by simp) (by simp)
    (by simp) (by simp), hcarr]
  have r_one : y.regs one = 1 := by rw [rg one (by simp) (by simp) (by simp) (by simp)
    (by simp), hone]
  have r_two : y.regs two = 2 := by rw [rg two (by simp) (by simp) (by simp) (by simp)
    (by simp), htwo]
  have hJS : JS + k ≤ F := by have := hW.1; omega
  obtain ⟨E, hE⟩ : ∃ e, jsl.getD I 0 = e := ⟨_, rfl⟩
  have hEN : E < N := by
    rw [← hE, List.getD_eq_getElem _ _ (by omega)]; exact hlt _ (List.getElem_mem _)
  have hrJ : y.mem (JS + I) = E := by rw [hmem _ (by omega), hW.2 I (by omega), hE]
  have hrZI : y.mem (PZI + 1 + E) = x₀.mem (PZI + 1 + E) := hmem _ (by omega)
  have hrZ : y.mem (PZ + 2 + E) = x₀.mem (PZ + 2 + E) := hmem _ (by omega)
  have hIN : I * N + E < k * N := by
    have := Nat.mul_le_mul_right N (show I + 1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hrM : y.mem (PMT + (I * N + E)) = x₀.mem (PMT + (I * N + E)) := hmem _ (by omega)
  have hrM' : y.mem (PMT + (I * N + E)) = x₀.mem (PMT + (I * N + E)) := hrM
  have f₁ : Fits w (JS + I) := hfit.of_le (by omega)
  have f₂ : Fits w (PZI + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (PZI + 1 + E) := hfit.of_le (by omega)
  have f₄ : Fits w (F + I) := hfit.of_le (by omega)
  have f₅ : Fits w (PZ + 2) := hfit.of_le (by omega)
  have f₆ : Fits w (PZ + 2 + E) := hfit.of_le (by omega)
  have f₇ : Fits w (F + k + 2) := hfit.of_le (by omega)
  have f₈ : Fits w (F + k + 2 + I) := hfit.of_le (by omega)
  have f₉ : Fits w (I * N) := hfit.of_le (by omega)
  have f₁₀ : Fits w (I * N + E) := hfit.of_le (by omega)
  have f₁₁ : Fits w (PMT + (I * N + E)) := hfit.of_le (by omega)
  have f₁₂ : Fits w (F + 2 * k + 2 + 1) := hfit.of_le (by omega)
  have f₁₃ : Fits w (F + 2 * k + 2 + 1 + I) := hfit.of_le (by omega)
  have f₁₄ : Fits w (I + 1) := hfit.of_le (by omega)
  have d₁ : F + I ≠ F + k + 2 + I := by omega
  have d₂ : F + I ≠ F + 2 * k + 2 + 1 + I := by omega
  have d₃ : F + k + 2 + I ≠ F + 2 * k + 2 + 1 + I := by omega
  unfold mapBody
  wram_exec [r_js, hIe, hrJ, r_pZI, r_one, hrZI, r_tix, r_pZ, r_two, hrZ, r_pws, r_nn, r_pmt,
    hrM, r_carr]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => by wram_simp; exact rg q hq h₁ h₂ h₃ h₄, fun a ha => ?_, ?_,
    ?_, ?_, fun i' hi' => ?_⟩, by wram_simp⟩
  · have e₁ : a ≠ F + I := by omega
    have e₂ : a ≠ F + k + 2 + I := by omega
    have e₃ : a ≠ F + 2 * k + 2 + 1 + I := by omega
    wram_simp; exact hmem a ha
  · have e₁ : F + k ≠ F + I := by omega
    have e₂ : F + k ≠ F + k + 2 + I := by omega
    have e₃ : F + k ≠ F + 2 * k + 2 + 1 + I := by omega
    wram_simp; exact hc₁
  · have e₁ : F + k + 1 ≠ F + I := by omega
    have e₂ : F + k + 1 ≠ F + k + 2 + I := by omega
    have e₃ : F + k + 1 ≠ F + 2 * k + 2 + 1 + I := by omega
    wram_simp; exact hc₂
  · have e₁ : F + 2 * k + 2 ≠ F + I := by omega
    have e₂ : F + 2 * k + 2 ≠ F + k + 2 + I := by omega
    have e₃ : F + 2 * k + 2 ≠ F + 2 * k + 2 + 1 + I := by omega
    wram_simp; exact hc₃
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h' | h'
    · obtain ⟨c₁, c₂, c₃⟩ := hcells i' h'
      have e₁ : F + i' ≠ F + I := by omega
      have e₂ : F + i' ≠ F + k + 2 + I := by omega
      have e₃ : F + i' ≠ F + 2 * k + 2 + 1 + I := by omega
      have e₄ : F + k + 2 + i' ≠ F + I := by omega
      have e₅ : F + k + 2 + i' ≠ F + k + 2 + I := by omega
      have e₆ : F + k + 2 + i' ≠ F + 2 * k + 2 + 1 + I := by omega
      have e₇ : F + 2 * k + 2 + 1 + i' ≠ F + I := by omega
      have e₈ : F + 2 * k + 2 + 1 + i' ≠ F + k + 2 + I := by omega
      have e₉ : F + 2 * k + 2 + 1 + i' ≠ F + 2 * k + 2 + 1 + I := by omega
      exact ⟨by wram_simp; exact c₁, by wram_simp; exact c₂, by wram_simp; exact c₃⟩
    · rw [h', hE]
      exact ⟨by wram_simp, by wram_simp, by wram_simp⟩

set_option maxHeartbeats 3200000 in
/-- **The arrays of a tuple on the word RAM.** -/
theorem mapLoop_exec {w z : ℕ} (x : Data (48 + z)) {jsl : List ℕ} {JS PZI PZ PMT N k F nd : ℕ}
    (hjs : x.regs js = JS) (hpZI : x.regs pZI = PZI) (hpZ : x.regs pZ = PZ)
    (hpmt : x.regs pmt = PMT) (hnn : x.regs nn = N) (hkk : x.regs kk = k) (hnd : x.regs nd2 = nd)
    (hfr : x.regs frontier = F) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hW : WordsAt x.mem JS jsl F) (hlen : jsl.length = k) (hlt : ∀ e ∈ jsl, e < N)
    (hPZI : PZI + 1 + N ≤ F) (hPZ : PZ + 2 + N ≤ F) (hPMT : PMT + k * N ≤ F)
    (hfit : Fits w (F + 3 * k + 3)) :
    ∃ y, ExecWithin w mapLoop x y (k * 25 + 15) ∧
      (∀ a, ¬(F ≤ a ∧ a < F + 3 * k + 3) → y.mem a = x.mem a) ∧
      y.mem (F + k) = k ∧ y.mem (F + k + 1) = nd ∧ y.mem (F + 2 * k + 2) = k ∧
      (∀ i' < k, y.mem (F + i') = x.mem (PZI + 1 + jsl.getD i' 0) ∧
        y.mem (F + k + 2 + i') = x.mem (PZ + 2 + jsl.getD i' 0) ∧
        y.mem (F + 2 * k + 2 + 1 + i') = x.mem (PMT + (i' * N + jsl.getD i' 0))) ∧
      y.regs tix = F ∧ y.regs pws = F + k ∧ y.regs carr = F + 2 * k + 2 ∧
      y.regs frontier = F + 3 * k + 3 ∧
      ∀ q : Fin (48 + z), q.val < 48 → q ≠ tix → q ≠ pws → q ≠ carr → q ≠ frontier → q ≠ i →
        q ≠ j → q ≠ ta → q ≠ tb → y.regs q = x.regs q := by
  have f₁ : Fits w (F + k) := hfit.of_le (by omega)
  have f₂ : Fits w (F + k + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (F + k + 1 + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (F + k + 1 + 1 + k) := hfit.of_le (by omega)
  have f₅ : Fits w (F + k + 1 + 1 + k + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (F + k + 1 + 1 + k + 1 + k) := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold mapLoop
  wram_exec [hfr, hkk, hone, hnd]
  refine WP.name fun x₀ hx₀ => ?_
  have e_regs : ∀ q : Fin (48 + z), q ≠ tix → q ≠ pws → q ≠ ta → q ≠ carr → q ≠ frontier →
      q ≠ i → x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆; subst hx₀; wram_simp
  have e_tix : x₀.regs tix = F := by subst hx₀; wram_simp [hfr]
  have e_pws : x₀.regs pws = F + k := by subst hx₀; wram_simp [hfr, hkk]
  have e_carr : x₀.regs carr = F + 2 * k + 2 := by subst hx₀; wram_simp [hfr, hkk, hone]; omega
  have e_fr : x₀.regs frontier = F + 3 * k + 3 := by subst hx₀; wram_simp [hfr, hkk, hone]; omega
  have e_i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have e_m : ∀ a, a ≠ F + k → a ≠ F + k + 1 → a ≠ F + 2 * k + 2 → x₀.mem a = x.mem a := by
    intro a h₁ h₂ h₃
    have h₃' : a ≠ F + k + 1 + 1 + k := by omega
    subst hx₀; wram_simp
  have e_c₁ : x₀.mem (F + k) = k := by
    have : F + k ≠ F + k + 1 := by omega
    have : F + k ≠ F + k + 1 + 1 + k := by omega
    subst hx₀; wram_simp
  have e_c₂ : x₀.mem (F + k + 1) = nd := by
    have : F + k + 1 ≠ F + k + 1 + 1 + k := by omega
    subst hx₀; wram_simp
  have e_c₃ : x₀.mem (F + 2 * k + 2) = k := by
    rw [show F + 2 * k + 2 = F + k + 1 + 1 + k by omega]; subst hx₀; wram_simp
  have hW₀ : WordsAt x₀.mem JS jsl F :=
    ⟨hW.1, fun a ha => by rw [e_m _ (by have := hW.1; omega) (by have := hW.1; omega)
      (by have := hW.1; omega), hW.2 a ha]⟩
  obtain ⟨y, hrun, hInv, -⟩ := ExecWithin.loop_count (index := i) (limit := kk) (N := k) (T := 23)
    (body := mapBody) (x := x₀) (MapInv x₀ jsl JS PZI PZ PMT N k F nd)
    (fun y hy => by
      rw [hy.1 kk (by simp) (by simp) (by simp) (by simp) (by simp),
        e_regs kk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hkk])
    (mapBody_exec x₀ (by rw [e_regs js (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hjs]) (by rw [e_regs pZI (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hpZI]) (by rw [e_regs pZ (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hpZ]) (by rw [e_regs pmt (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hpmt]) (by rw [e_regs nn (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hnn]) e_tix e_pws e_carr (by rw [e_regs one (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), hone]) (by rw [e_regs two (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), htwo]) hW₀ hlen hlt hPZI hPZ hPMT hfit)
    (by rw [e_i]; omega)
    (by rw [e_i]; exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, e_c₁, e_c₂, e_c₃,
      fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩)
  rw [e_i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨hregs, hmem, hc₁, hc₂, hc₃, hcells⟩ := hInv
  have hx₀x : ∀ a < F, x₀.mem a = x.mem a := fun a ha => e_m a (by omega) (by omega) (by omega)
  refine ⟨by omega, fun a ha => ?_, hc₁, hc₂, hc₃, fun i' hi' => ?_, ?_, ?_, ?_, ?_,
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
  · rw [hmem a ha, e_m a (by omega) (by omega) (by omega)]
  · obtain ⟨c₁, c₂, c₃⟩ := hcells i' hi'
    have hlt' : jsl.getD i' 0 < N := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt _ (List.getElem_mem _)
    refine ⟨by rw [c₁, hx₀x _ (by omega)], by rw [c₂, hx₀x _ (by omega)], ?_⟩
    have hIN : i' * N + jsl.getD i' 0 < k * N := by
      have := Nat.mul_le_mul_right N (show i' + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [c₃, hx₀x _ (by omega)]
  · rw [hregs tix (by simp) (by simp) (by simp) (by simp) (by simp), e_tix]
  · rw [hregs pws (by simp) (by simp) (by simp) (by simp) (by simp), e_pws]
  · rw [hregs carr (by simp) (by simp) (by simp) (by simp) (by simp), e_carr]
  · rw [hregs frontier (by simp) (by simp) (by simp) (by simp) (by simp), e_fr]
  · rw [hregs q hq h₆ h₇ h₈ h₅, e_regs q h₁ h₂ h₇ h₃ h₄ h₅]

/-- **The target stars** (`StarsW` on `X'` at the indices `tix`); results in `ptgL`, `ptgC`. -/
def stars1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneT K) :=
  .seq (.op (.copy (bS K StarsW.pv) pX2)) <| .seq (.op (.copy (bS K StarsW.pt) pT2)) <|
  .seq (.op (.copy (bS K StarsW.ps) ps2)) <| .seq (.op (.copy (bS K StarsW.pidx) tix)) <|
  .seq (.op (.copy (bS K StarsW.kk) kk)) <| .seq (.op (.copy (bS K StarsW.beta) beta)) <|
  .seq (.op (.copy (bS K StarsW.frontier) frontier)) <|
  .seq (StarsW.program.rename (bS K)) <|
  .seq (.op (.copy ptgL (bS K StarsW.resL))) <| .seq (.op (.copy ptgC (bS K StarsW.resC))) <|
  .op (.copy frontier (bS K StarsW.frontier))

set_option maxHeartbeats 3200000 in
/-- **The target stars on the word RAM.** -/
theorem stars1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneT K))
    {G' : Matrix (Fin n') (Fin n') ℚ} {X' : List (Vec n')} {rho2' s' : ℚ} {I : List ℕ}
    {f ℓ L : ℕ} (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hX : VecListAt w x.mem (x.regs pX2) X'.get f)
    (hT : RatTableAt w x.mem (x.regs pT2) (ShellW.corrTable G' X' rho2') f)
    (hs : RatAt w x.mem (x.regs ps2) s' f) (hI : WordsAt x.mem (x.regs tix) I f)
    (hkk : x.regs kk = I.length) (hIX : ∀ j ∈ I, j < X'.length)
    (hXd : ∀ v ∈ X', ∀ k, ratDigits w (v k) ≤ ℓ) (hsd : ratDigits w s' ≤ L)
    (hTd : ∀ z ∈ X', ∀ x' ∈ X', ratDigits w (corrF G' rho2' z x') ≤ L)
    (hfit : Fits w (f + StarsW.alloc X'.length I.length ℓ L)) :
    ∃ y, ExecWithin w (stars1 K) x y (StarsW.time n' X'.length I.length ℓ L + 10) ∧
      DichotomyW.VecListListAt w y.mem (y.regs ptgL)
        ((StarsW.pivs X' I).map (starF G' X' rho2' s')) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs ptgC) (starsOfF G' X' rho2' s' (StarsW.pivs X' I)).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + StarsW.alloc X'.length I.length ℓ L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ ptgL → q ≠ ptgC → q ≠ frontier →
        y.regs q = x.regs q := by
  have o₁ : ∀ q, bS K q ≠ pX2 := fun q => bS_ne K q (by simp)
  have o₂ : ∀ q, bS K q ≠ pT2 := fun q => bS_ne K q (by simp)
  have o₃ : ∀ q, bS K q ≠ ps2 := fun q => bS_ne K q (by simp)
  have o₄ : ∀ q, bS K q ≠ tix := fun q => bS_ne K q (by simp)
  have o₅ : ∀ q, bS K q ≠ kk := fun q => bS_ne K q (by simp)
  have o₆ : ∀ q, bS K q ≠ beta := fun q => bS_ne K q (by simp)
  have o₇ : ∀ q, bS K q ≠ frontier := fun q => bS_ne K q (by simp)
  have o₈ : ∀ q, bS K q ≠ ptgL := fun q => bS_ne K q (by simp)
  have o₉ : ∀ q, bS K q ≠ ptgC := fun q => bS_ne K q (by simp)
  have hinj := bS_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pX2 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pT2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs ps2 = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs tix = p := ⟨_, rfl⟩
  rw [hP1] at hX
  rw [hP2] at hT
  rw [hP3] at hs
  rw [hP4] at hI
  unfold stars1
  wram_exec [hP1, hP2, hP3, hP4, hkk, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bS K StarsW.pv) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bS K StarsW.pt) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bS K StarsW.ps) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bS K StarsW.pidx) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bS K StarsW.kk) = I.length := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bS K StarsW.beta) = radix w := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bS K StarsW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneT K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bS_ne K StarsW.pv hq
    have n₂ := bS_ne K StarsW.pt hq
    have n₃ := bS_ne K StarsW.ps hq
    have n₄ := bS_ne K StarsW.pidx hq
    have n₅ := bS_ne K StarsW.kk hq
    have n₆ := bS_ne K StarsW.beta hq
    have n₇ := bS_ne K StarsW.frontier hq
    subst hx₁; wram_simp
  wram_call (StarsW.exec hw (x₁.comap (bS K)) (G := G') (X := X') (rho2 := rho2') (s' := s')
      (I := I) (f := f) (ℓ := ℓ) (L := L) a₆ a₇
      (by show VecListAt w x₁.mem (x₁.regs (bS K StarsW.pv)) X'.get f; rw [a₁, em₁]; exact hX)
      (by show RatTableAt w x₁.mem (x₁.regs (bS K StarsW.pt)) _ f; rw [a₂, em₁]; exact hT)
      (by show RatAt w x₁.mem (x₁.regs (bS K StarsW.ps)) s' f; rw [a₃, em₁]; exact hs)
      (by show WordsAt x₁.mem (x₁.regs (bS K StarsW.pidx)) I f; rw [a₄, em₁]; exact hI)
      a₅ hIX hXd hsd hTd hfit)
    renamed (bS_injective K) with y₁ ⟨⟨hL₁, hC₁, hF0₁, hF1₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨RL, hRL⟩ : ∃ p, y₁.regs (bS K StarsW.resL) = p := ⟨_, rfl⟩
  obtain ⟨RC, hRC⟩ : ∃ p, y₁.regs (bS K StarsW.resC) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bS K StarsW.frontier) = F := ⟨_, rfl⟩
  have hL₁' : DichotomyW.VecListListAt w y₁.mem RL ((StarsW.pivs X' I).map (starF G' X' rho2' s'))
      F₁ := by
    have := hL₁
    rw [show y₁.regs (bS K StarsW.resL) = RL from hRL,
      show y₁.regs (bS K StarsW.frontier) = F₁ from hF₁] at this
    exact this
  have hC₁' : VecListAt w y₁.mem RC (starsOfF G' X' rho2' s' (StarsW.pivs X' I)).get F₁ := by
    have := hC₁
    rw [show y₁.regs (bS K StarsW.resC) = RC from hRC,
      show y₁.regs (bS K StarsW.frontier) = F₁ from hF₁] at this
    exact this
  have hF0' : f ≤ F₁ := hF₁ ▸ hF0₁
  have hF1' : F₁ ≤ f + StarsW.alloc X'.length I.length ℓ L := hF₁ ▸ hF1₁
  have hfr : ∀ q : Fin (48 + zoneT K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bS_ne K j hq).trans (g₁ q hq)
  wram_exec [hRL, hRC, hF₁]
  refine ⟨by wram_simp; exact hL₁', by wram_simp; exact hC₁', by wram_simp; exact hF0',
    by wram_simp; exact hF1', fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ e₃ => by wram_simp; exact hfr q hq⟩

/-- **The rank of the target stars** (`RankW` on `ptgC`); result in `rk`. -/
def rank1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneT K) :=
  .seq (.op (.copy (bR K Step5CoW.RankW.pl) ptgC)) <|
  .seq (.op (.copy (bR K Step5CoW.RankW.beta) beta)) <|
  .seq (.op (.copy (bR K Step5CoW.RankW.half) half)) <|
  .seq (.op (.copy (bR K Step5CoW.RankW.frontier) frontier)) <|
  .seq (Step5CoW.RankW.program.rename (bR K)) <|
  .seq (.op (.copy rk (bR K Step5CoW.RankW.rk))) <|
  .op (.copy frontier (bR K Step5CoW.RankW.frontier))

set_option maxHeartbeats 1600000 in
/-- **The rank on the word RAM.** -/
theorem rank1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneT K))
    {L : List (Vec n')} {f N β : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpl : VecListAt w x.mem (x.regs ptgC) L.get f)
    (hN : L.length ≤ N) (hb : ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hfit : Fits w (f + Step5CoW.RankW.alloc n' N β)) :
    ∃ y, ExecWithin w (rank1 K) x y (Step5CoW.RankW.time n' N β + 6) ∧ y.regs rk = rankF L ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Step5CoW.RankW.alloc n' N β ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ rk → q ≠ frontier → y.regs q = x.regs q := by
  have o₁ : ∀ q, bR K q ≠ ptgC := fun q => bR_ne K q (by simp)
  have o₂ : ∀ q, bR K q ≠ beta := fun q => bR_ne K q (by simp)
  have o₃ : ∀ q, bR K q ≠ half := fun q => bR_ne K q (by simp)
  have o₄ : ∀ q, bR K q ≠ frontier := fun q => bR_ne K q (by simp)
  have o₅ : ∀ q, bR K q ≠ rk := fun q => bR_ne K q (by simp)
  have hinj := bR_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs ptgC = p := ⟨_, rfl⟩
  rw [hP1] at hpl
  unfold rank1
  wram_exec [hP1, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bR K Step5CoW.RankW.pl) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bR K Step5CoW.RankW.beta) = radix w := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bR K Step5CoW.RankW.half) = w / 2 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bR K Step5CoW.RankW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneT K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bR_ne K Step5CoW.RankW.pl hq
    have n₂ := bR_ne K Step5CoW.RankW.beta hq
    have n₃ := bR_ne K Step5CoW.RankW.half hq
    have n₄ := bR_ne K Step5CoW.RankW.frontier hq
    subst hx₁; wram_simp
  wram_call (Step5CoW.RankW.exec hw (x₁.comap (bR K)) (L := L) (f := f) (N := N) (β := β) a₂ a₃ a₄
      (by show VecListAt w x₁.mem (x₁.regs (bR K Step5CoW.RankW.pl)) L.get f
          rw [a₁, em₁]; exact hpl) hN hb hfit)
    renamed (bR_injective K) with y₁ ⟨⟨hrk₁, hF0₁, hF1₁, hmem₁, -, -, -⟩, hout₁⟩
  have hrk₁' : y₁.regs (bR K Step5CoW.RankW.rk) = rankF L := hrk₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bR K Step5CoW.RankW.frontier) = F := ⟨_, rfl⟩
  have hF0' : f ≤ F₁ := hF₁ ▸ hF0₁
  have hF1' : F₁ ≤ f + Step5CoW.RankW.alloc n' N β := hF₁ ▸ hF1₁
  have hfr : ∀ q : Fin (48 + zoneT K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bR_ne K j hq).trans (g₁ q hq)
  wram_exec [hrk₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hF0', by wram_simp; exact hF1',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq e₁ e₂ => by wram_simp; exact hfr q hq⟩

/-- **The named gluing** (`GlueFoldW` on the source stars `psrcL`, the target stars `ptgL` and the
cosets `carr`); result in `ogw`. -/
def glue1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneT K) :=
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pg) pG)) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pg') pG2)) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pP) psrcL)) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pP') ptgL)) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.pC) carr)) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.beta) beta)) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.half) half)) <|
  .seq (.op (.copy (bG K GlueW.GlueFoldW.frontier) frontier)) <|
  .seq ((GlueW.GlueFoldW.program K).rename (bG K)) <|
  .seq (.op (.copy ogw (bG K GlueW.GlueFoldW.res))) <|
  .op (.copy frontier (bG K GlueW.GlueFoldW.frontier))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- **The named gluing on the word RAM** (Lemma 5, `glueF`). -/
theorem glue1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneT K))
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ}
    {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {f : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pG) G f) (hG' : MatAt w x.mem (x.regs pG2) G' f)
    (hPs : DichotomyW.VecListListAt w x.mem (x.regs psrcL) (List.ofFn P) f)
    (hPs' : DichotomyW.VecListListAt w x.mem (x.regs ptgL) (List.ofFn P') f)
    (hCs : GlueW.OptCosetListAt w x.mem (x.regs carr) (List.ofFn C) f)
    (hfit : Fits w (f + GlueW.GlueFoldW.alloc K w G G' P P' C)) :
    ∃ y, ExecWithin w (glue1 K) x y (GlueW.GlueFoldW.time K w G G' P P' C + 10) ∧
      OptCosetAt w y.mem (y.regs ogw) (glueF PF MO (LatticeCoW.hermiteOf O) G G' k P P' C)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + GlueW.GlueFoldW.alloc K w G G' P P' C ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ ogw → q ≠ frontier → y.regs q = x.regs q := by
  have o₁ : ∀ q, bG K q ≠ pG := fun q => bG_ne K q (by simp)
  have o₂ : ∀ q, bG K q ≠ pG2 := fun q => bG_ne K q (by simp)
  have o₃ : ∀ q, bG K q ≠ psrcL := fun q => bG_ne K q (by simp)
  have o₄ : ∀ q, bG K q ≠ ptgL := fun q => bG_ne K q (by simp)
  have o₅ : ∀ q, bG K q ≠ carr := fun q => bG_ne K q (by simp)
  have o₆ : ∀ q, bG K q ≠ beta := fun q => bG_ne K q (by simp)
  have o₇ : ∀ q, bG K q ≠ half := fun q => bG_ne K q (by simp)
  have o₈ : ∀ q, bG K q ≠ frontier := fun q => bG_ne K q (by simp)
  have o₉ : ∀ q, bG K q ≠ ogw := fun q => bG_ne K q (by simp)
  have hinj := bG_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pG = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pG2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs psrcL = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs ptgL = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs carr = p := ⟨_, rfl⟩
  rw [hP1] at hG
  rw [hP2] at hG'
  rw [hP3] at hPs
  rw [hP4] at hPs'
  rw [hP5] at hCs
  unfold glue1
  wram_exec [hP1, hP2, hP3, hP4, hP5, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bG K GlueW.GlueFoldW.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bG K GlueW.GlueFoldW.pg') = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bG K GlueW.GlueFoldW.pP) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bG K GlueW.GlueFoldW.pP') = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bG K GlueW.GlueFoldW.pC) = P5 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bG K GlueW.GlueFoldW.beta) = radix w := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bG K GlueW.GlueFoldW.half) = w / 2 := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bG K GlueW.GlueFoldW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneT K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bG_ne K GlueW.GlueFoldW.pg hq
    have n₂ := bG_ne K GlueW.GlueFoldW.pg' hq
    have n₃ := bG_ne K GlueW.GlueFoldW.pP hq
    have n₄ := bG_ne K GlueW.GlueFoldW.pP' hq
    have n₅ := bG_ne K GlueW.GlueFoldW.pC hq
    have n₆ := bG_ne K GlueW.GlueFoldW.beta hq
    have n₇ := bG_ne K GlueW.GlueFoldW.half hq
    have n₈ := bG_ne K GlueW.GlueFoldW.frontier hq
    subst hx₁; wram_simp
  wram_call (GlueW.GlueFoldW.exec K hw (x₁.comap (bG K)) (G := G) (G' := G') (P := P) (P' := P')
      (C := C) (f := f) hGp hGp' a₆ a₇ a₈
      (by show MatAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pg)) G f; rw [a₁, em₁]; exact hG)
      (by show MatAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pg')) G' f; rw [a₂, em₁]; exact hG')
      (by show DichotomyW.VecListListAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pP)) _ f
          rw [a₃, em₁]; exact hPs)
      (by show DichotomyW.VecListListAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pP')) _ f
          rw [a₄, em₁]; exact hPs')
      (by show GlueW.OptCosetListAt w x₁.mem (x₁.regs (bG K GlueW.GlueFoldW.pC)) _ f
          rw [a₅, em₁]; exact hCs) hfit)
    renamed (bG_injective K) with y₁ ⟨⟨hO₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨RO, hRO⟩ : ∃ p, y₁.regs (bG K GlueW.GlueFoldW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bG K GlueW.GlueFoldW.frontier) = F := ⟨_, rfl⟩
  have hO₁' : OptCosetAt w y₁.mem RO (glueF PF MO (LatticeCoW.hermiteOf O) G G' k P P' C) F₁ := by
    have := hO₁
    rw [show y₁.regs (bG K GlueW.GlueFoldW.res) = RO from hRO,
      show y₁.regs (bG K GlueW.GlueFoldW.frontier) = F₁ from hF₁] at this
    exact this
  have hF0' : f ≤ F₁ := hF₁ ▸ hF0₁
  have hF1' : F₁ ≤ f + GlueW.GlueFoldW.alloc K w G G' P P' C := hF₁ ▸ hF1₁
  have hfr : ∀ q : Fin (48 + zoneT K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bG_ne K j hq).trans (g₁ q hq)
  wram_exec [hRO, hF₁]
  refine ⟨by wram_simp; exact hO₁', by wram_simp; exact hF0', by wram_simp; exact hF1',
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq e₁ e₂ => by wram_simp; exact hfr q hq⟩

/-- **The target basis of the star lattice request** (`ProjBasisW` on `G'`, `spanBasis H X'` at
`pspX2` and the target stars at `ptgC`); result in `pB2`. -/
def proj1 (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneT K) :=
  .seq (.op (.copy (bP K (ProjBasisW.pg K.CH)) pG2)) <|
  .seq (.op (.copy (bP K (ProjBasisW.pb K.CH)) pspX2)) <|
  .seq (.op (.copy (bP K (ProjBasisW.pw K.CH)) ptgC)) <|
  .seq (.op (.copy (bP K (ProjBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bP K (ProjBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bP K (ProjBasisW.frontier K.CH)) frontier)) <|
  .seq ((ProjBasisW.program K.CH).rename (bP K)) <|
  .seq (.op (.copy pB2 (bP K (ProjBasisW.res K.CH)))) <|
  .op (.copy frontier (bP K (ProjBasisW.frontier K.CH)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- **The target basis on the word RAM** (`projBasis`, Lemma 1). -/
theorem proj1_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneT K))
    {G' : Matrix (Fin n') (Fin n') ℚ} {B W : List (Vec n')} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pG2) G' f) (hpb : VecListAt w x.mem (x.regs pspX2) B.get f)
    (hpw : VecListAt w x.mem (x.regs ptgC) W.get f)
    (hfit : Fits w (f + LatticeCoW.quotCost K.CH G' B W)) :
    ∃ y, ExecWithin w (proj1 K) x y (LatticeCoW.quotCost K.CH G' B W + 8) ∧
      VecListAt w y.mem (y.regs pB2) (projBasis (LatticeCoW.hermiteOf O) G' B W).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + LatticeCoW.quotCost K.CH G' B W ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ pB2 → q ≠ frontier → y.regs q = x.regs q := by
  have hT : LatticeCoW.quotCost K.CH G' B W = ProjBasisW.time K.CH G' B W (LatticeCoW.quotH G' B W) +
      ProjBasisW.alloc K.CH G' B W (LatticeCoW.quotH G' B W) := rfl
  have hGH : ∀ i j, ht (G' i j) ≤ LatticeCoW.quotH G' B W := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hBH : ∀ b ∈ B, ∀ j, ht (b j) ≤ LatticeCoW.quotH G' B W := fun b hb j =>
    ((htPts_le_iff.1 le_rfl) b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hWH : ∀ v ∈ W, ∀ j, ht (v j) ≤ LatticeCoW.quotH G' B W := fun v hv j =>
    ((htPts_le_iff.1 le_rfl) v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have o₁ : ∀ q, bP K q ≠ pG2 := fun q => bP_ne K q (by simp)
  have o₂ : ∀ q, bP K q ≠ pspX2 := fun q => bP_ne K q (by simp)
  have o₃ : ∀ q, bP K q ≠ ptgC := fun q => bP_ne K q (by simp)
  have o₄ : ∀ q, bP K q ≠ beta := fun q => bP_ne K q (by simp)
  have o₅ : ∀ q, bP K q ≠ half := fun q => bP_ne K q (by simp)
  have o₆ : ∀ q, bP K q ≠ frontier := fun q => bP_ne K q (by simp)
  have o₇ : ∀ q, bP K q ≠ pB2 := fun q => bP_ne K q (by simp)
  have hinj := bP_injective K
  have u₁ : ((ProjBasisW.pg K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 170 := rfl
  have u₂ : ((ProjBasisW.pb K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 171 := rfl
  have u₃ : ((ProjBasisW.pw K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 172 := rfl
  have u₄ : ((ProjBasisW.beta K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 173 := rfl
  have u₅ : ((ProjBasisW.half K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 174 := rfl
  have u₆ : ((ProjBasisW.frontier K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 175 := rfl
  have u₇ : ((ProjBasisW.res K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 176 := rfl
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pG2 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pspX2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs ptgC = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpb
  rw [hP3] at hpw
  unfold proj1
  wram_exec [hP1, hP2, hP3, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bP K (ProjBasisW.pg K.CH)) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bP K (ProjBasisW.pb K.CH)) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bP K (ProjBasisW.pw K.CH)) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bP K (ProjBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bP K (ProjBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bP K (ProjBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (48 + zoneT K), q.val < 48 → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bP_ne K (ProjBasisW.pg K.CH) hq
    have n₂ := bP_ne K (ProjBasisW.pb K.CH) hq
    have n₃ := bP_ne K (ProjBasisW.pw K.CH) hq
    have n₄ := bP_ne K (ProjBasisW.beta K.CH) hq
    have n₅ := bP_ne K (ProjBasisW.half K.CH) hq
    have n₆ := bP_ne K (ProjBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (ProjBasisW.exec K.CH hw (x₁.comap (bP K)) (G := G') (B := B) (W := W) (f := f)
      (H := LatticeCoW.quotH G' B W) a₄ a₅ a₆
      (by show MatAt w x₁.mem (x₁.regs (bP K (ProjBasisW.pg K.CH))) G' f
          rw [a₁, em₁]; exact hpg)
      (by show VecListAt w x₁.mem (x₁.regs (bP K (ProjBasisW.pb K.CH))) B.get f
          rw [a₂, em₁]; exact hpb)
      (by show VecListAt w x₁.mem (x₁.regs (bP K (ProjBasisW.pw K.CH))) W.get f
          rw [a₃, em₁]; exact hpw)
      hGH hBH hWH (hfit.of_le (by rw [hT]; omega)))
    renamed (bP_injective K) with y₁ ⟨⟨hV₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨RV, hRV⟩ : ∃ p, y₁.regs (bP K (ProjBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bP K (ProjBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem RV (projBasis (LatticeCoW.hermiteOf O) G' B W).get F₁ := by
    have := hV₁
    rw [show y₁.regs (bP K (ProjBasisW.res K.CH)) = RV from hRV,
      show y₁.regs (bP K (ProjBasisW.frontier K.CH)) = F₁ from hF₁] at this
    exact this
  have hF0' : f ≤ F₁ := hF₁ ▸ hF0₁
  have hF1' : F₁ ≤ f + LatticeCoW.quotCost K.CH G' B W := by rw [hT]; have := hF₁ ▸ hF1₁; omega
  have hfr : ∀ q : Fin (48 + zoneT K), q.val < 48 → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bP_ne K j hq).trans (g₁ q hq)
  wram_exec [hRV, hF₁]
  refine ⟨by wram_simp; exact hV₁', by wram_simp; exact hF0',
    by wram_simp; exact hF1', fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr q hq⟩

/-! #### Level F: the data of the tuple of index `t` -/

/-- The source stars, as `glueF` takes them. -/
abbrev srcP (G : Matrix (Fin n) (Fin n) ℚ) (fr : Step5CoFrame n n') :
    Fin fr.zs.length → List (Vec n) :=
  fun i => starF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) (fr.zs.get i)

/-- The target stars of a tuple, as `glueF` takes them. -/
abbrev tgtP (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (ws : List (Vec n')) :
    Fin fr.zs.length → List (Vec n') :=
  fun i => starF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') (ws.getD i 0)

/-- The cosets `M_{zᵢ,wᵢ}` of a tuple, as `glueF` takes them. -/
abbrev cosP (fr : Step5CoFrame n n') (Mt : Step5CoTable n n') (ws : List (Vec n')) :
    Fin fr.zs.length → Option (CosetF n n') :=
  fun i => lookupCosetF Mt (fr.zs.get i) (ws.getD i 0)

/-- **The rank test and the named gluing** in the form of `glueF`. -/
theorem step5CoGlue_eq (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (ws : List (Vec n')) :
    step5CoGlue PF MO HO G G' fr Mt ws =
      if rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) ≠
          rankF (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws) then none
      else glueF PF MO HO G G' fr.zs.length (srcP G fr) (tgtP G' fr ws) (cosP fr Mt ws) :=
  rfl

/-- The source stars as a list. -/
theorem ofFn_srcP (G : Matrix (Fin n) (Fin n) ℚ) (fr : Step5CoFrame n n') :
    List.ofFn (srcP G fr) = fr.zs.map (starF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2)) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_map]
  show starF G fr.X fr.rho2 _ (fr.zs.get _) = _
  rw [List.get_eq_getElem]

/-- The target stars as a list. -/
theorem ofFn_tgtP (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') {ws : List (Vec n')}
    (h : ws.length = fr.zs.length) :
    List.ofFn (tgtP G' fr ws) = ws.map (starF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')) := by
  refine List.ext_getElem (by simp [h]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_map]
  show starF G' fr.X' fr.rho2' _ (ws.getD i 0) = _
  rw [List.getD_eq_getElem _ _ (by simp at h₁; omega)]

/-- An index array gives the entries of the sublist. -/
theorem idxArr_getD {m : ℕ → ℕ} {q f : ℕ} {X Z : List (Vec n)} (h : Step5CoW.IdxArrAt m q X Z f)
    {j : ℕ} (hj : j < Z.length) : m (q + 1 + j) < X.length ∧ X.getD (m (q + 1 + j)) 0 = Z.getD j 0 := by
  obtain ⟨hlt, he⟩ := h.2.2 j hj
  exact ⟨hlt, by rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hj, he]⟩

/-- **The pivots of the indices in `X'` are the tuple.** -/
theorem pivs_tix {m : ℕ → ℕ} {q f : ℕ} {X Z : List (Vec n)} (h : Step5CoW.IdxArrAt m q X Z f)
    {jsl : List ℕ} (hjs : ∀ e ∈ jsl, e < Z.length) :
    StarsW.pivs X (jsl.map fun e => m (q + 1 + e)) = jsl.map fun e => Z.getD e 0 := by
  simp only [StarsW.pivs, List.map_map]
  exact List.map_congr_left fun e he => (idxArr_getD h (hjs e he)).2

/-- The time and cells of the part of `TupStepW` before the rank test, for a tuple of index `t`. -/
def frontTime (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') (t : ℕ) : ℕ :=
  45 + (DecodeW.time fr.zs.length (tgtF G' fr).length + 8) +
    (fr.zs.length + fr.zs.length * (tgtF G' fr).length) + (fr.zs.length * 25 + 15) +
    (3 * fr.zs.length + 3) +
    (StarsW.time n' fr.X'.length fr.zs.length (Step5TriplesW.frβ G G' fr)
      (Step5TriplesW.cL n n' (Step5TriplesW.frβ G G' fr)) + 10) +
    StarsW.alloc fr.X'.length fr.zs.length (Step5TriplesW.frβ G G' fr)
      (Step5TriplesW.cL n n' (Step5TriplesW.frβ G G' fr)) +
    (Step5CoW.RankW.time n' (fr.zs.length * (fr.X'.length + 1)) (Step5TriplesW.frβ G G' fr) + 6) +
    Step5CoW.RankW.alloc n' (fr.zs.length * (fr.X'.length + 1)) (Step5TriplesW.frβ G G' fr) +
    (tgtF G' fr).length + t + 2

/-- The part of `TupStepW` before the rank test. -/
def front (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneT K) := ram[
  ⟪fields⟫; ⟪dec1 K⟫; ⟪mapLoop⟫; ⟪stars1 K⟫; ⟪rank1 K⟫ ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The part of `TupStepW` before the rank test on the word RAM**: the tuple `w` of index `t`
(`VecListAt`), the cosets `M_{zᵢ,wᵢ}` (`OptCosetListAt`), the target stars (as a list of lists and
concatenated) and their rank, with the fields of the frame, its data and the environment. -/
theorem front_exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneT K))
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'}
    {Mt : Step5CoTable n n'} {f t : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pctx) fr f)
    (hmt : MTabAt G' w x.mem (x.regs pmt) fr Mt f) (htt : x.regs tt = t)
    (ht : t < (jsF G' fr).length) (hfit : Fits w (f + frontTime G G' fr t)) :
    ∃ y, ExecWithin w (front K) x y (frontTime G G' fr t) ∧
      VecListAt w y.mem (y.regs pws) (wsOf G' fr (decodeF fr.zs.length (clF G' fr) t)).get
        (y.regs frontier) ∧
      GlueW.OptCosetListAt w y.mem (y.regs carr)
        (List.ofFn (cosP fr Mt (wsOf G' fr (decodeF fr.zs.length (clF G' fr) t))))
        (y.regs frontier) ∧
      DichotomyW.VecListListAt w y.mem (y.regs ptgL)
        (List.ofFn (tgtP G' fr (wsOf G' fr (decodeF fr.zs.length (clF G' fr) t))))
        (y.regs frontier) ∧
      VecListAt w y.mem (y.regs ptgC) (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')
        (wsOf G' fr (decodeF fr.zs.length (clF G' fr) t))).get (y.regs frontier) ∧
      y.regs rk = rankF (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')
        (wsOf G' fr (decodeF fr.zs.length (clF G' fr) t))) ∧
      y.regs rk0 = rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) ∧
      DichotomyW.VecListListAt w y.mem (y.regs psrcL) (List.ofFn (srcP G fr)) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs pspX2) (spanBasis (LatticeCoW.hermiteOf O) fr.X').get
        (y.regs frontier) ∧
      MatAt w y.mem (y.regs pG) G (y.regs frontier) ∧
      MatAt w y.mem (y.regs pG2) G' (y.regs frontier) ∧ y.regs one = 1 ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + frontTime G G' fr t ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pfr = x.regs pfr ∧ y.regs pctx = x.regs pctx ∧
      y.regs pmt = x.regs pmt ∧ y.regs tt = x.regs tt ∧ y.regs env = x.regs env ∧
      y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pctx = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  obtain ⟨PMT, hPMT⟩ : ∃ p, x.regs pmt = p := ⟨_, rfl⟩
  rw [hPF] at hfr
  rw [hPC] at hctx
  rw [hPE] at henv
  rw [hPMT] at hmt
  obtain ⟨hp13, -, -, -, hX', -, -, hZS, -, hT', -, hs', hZ', -, hZ'I, hrank⟩ := hfr
  obtain ⟨hq7, hCl, hRad, hSrc, hSpX', -, -, -, -⟩ := hctx
  obtain ⟨hp1, hG, hG', -, -⟩ := henv
  have hsz := Step5TriplesW.sizes_frβ G G' fr
  set β := Step5TriplesW.frβ G G' fr with hβ
  set k := fr.zs.length with hk
  set N := (tgtF G' fr).length with hN
  set jsl := decodeF k (clF G' fr) t with hjsl
  set ws := wsOf G' fr jsl with hws
  obtain ⟨hjslen, hjslt⟩ := decodeF_spec G' fr ht
  rw [← hk, ← hjsl] at hjslen hjslt
  have hwslen : ws.length = k := by rw [hws, List.length_map, hjslen]
  have hFT : frontTime G G' fr t = 45 + (DecodeW.time k N + 8) + (k + k * N) + (k * 25 + 15) +
      (3 * k + 3) + (StarsW.time n' fr.X'.length k β (Step5TriplesW.cL n n' β) + 10) +
      StarsW.alloc fr.X'.length k β (Step5TriplesW.cL n n' β) +
      (Step5CoW.RankW.time n' (k * (fr.X'.length + 1)) β + 6) +
      Step5CoW.RankW.alloc n' (k * (fr.X'.length + 1)) β + N + t + 2 := rfl
  rw [hFT] at hfit ⊢
  -- the frame and data cells
  have hZ'c := hZ'
  obtain ⟨hZf, hZn, hZk, hZV⟩ := hZ'c
  have hZS' := hZS
  obtain ⟨-, hzsn, -, -⟩ := hZS'
  have hZIc := hZ'I
  obtain ⟨hZIf, -, -⟩ := hZIc
  have hMTc := hmt
  obtain ⟨-, -, hMTf, -⟩ := hMTc
  have hZf' : x.mem (PF + 10) + 1 + N < f := hZf
  have hZn' : x.mem (x.mem (PF + 10)) = N := hZn
  have hZk' : x.mem (x.mem (PF + 10) + 1) = n' := hZk
  have hzsn' : x.mem (x.mem (PF + 5)) = k := hzsn
  have hZIf' : x.mem (PF + 12) + N < f := hZIf
  have hMTf' : PMT + k * N ≤ f := hMTf
  have hclN : (clF G' fr).length = N := length_canonF _
  unfold front
  wram_exec
  -- 1. the fields
  obtain ⟨y₁, hy₁, em₁, h1one, -, h1two, -, h1pX2, h1pT2, h1ps2, h1pZ, h1pZI, h1rk0, h1kk, h1nn,
    h1nd2, h1pcl, h1prad, h1psrcL, h1pspX2, h1pG, h1pG2, h1pfr, h1pctx, h1pmt, h1tt, h1env,
    h1beta, h1half, h1fr⟩ := fields_exec x hPF hPC hPE (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  -- 2. decoding
  obtain ⟨y₂, hy₂, h2js, h2F0, h2F1, h2mem, h2regs⟩ := dec1_exec K y₁ (L₀ := clF G' fr)
    (k := k) (t := t) (f := f) (by rw [h1fr, hf]) (by rw [h1nn, hZn', hclN])
    (by rw [h1kk, hzsn']) (by rw [h1tt, htt])
    (by have h := length_jsF G' fr; rw [hclN]; rw [h] at ht; exact ht)
    (by rw [h1pcl, em₁]; exact hCl) (by rw [h1prad, em₁, hclN]; exact hRad)
    (hfit.of_le (by rw [hclN]; omega))
  rw [hclN] at h2F1 hy₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨JS, hJS⟩ : ∃ p, y₂.regs js = p := ⟨_, rfl⟩
  rw [hF₂] at h2F0 h2F1
  rw [hJS, hF₂] at h2js
  have r₂ : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ js → q ≠ frontier →
      y₂.regs q = y₁.regs q := h2regs
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [h2mem a ha, em₁]
  -- 3. the arrays of the tuple
  obtain ⟨y₃, hy₃, h3mem, h3c₁, h3c₂, h3c₃, h3cells, h3tix, h3pws, h3carr, h3fr, h3regs⟩ :=
    mapLoop_exec y₂ (jsl := jsl) (JS := JS) (PZI := x.mem (PF + 12)) (PZ := x.mem (PF + 10))
      (PMT := PMT) (N := N) (k := k) (F := F₂) (nd := n') hJS
      (by rw [r₂ pZI (by simp) (by simp) (by simp), h1pZI])
      (by rw [r₂ pZ (by simp) (by simp) (by simp), h1pZ])
      (by rw [r₂ pmt (by simp) (by simp) (by simp), h1pmt, hPMT])
      (by rw [r₂ nn (by simp) (by simp) (by simp), h1nn, hZn'])
      (by rw [r₂ kk (by simp) (by simp) (by simp), h1kk, hzsn'])
      (by rw [r₂ nd2 (by simp) (by simp) (by simp), h1nd2, hZk']) hF₂
      (by rw [r₂ one (by simp) (by simp) (by simp), h1one])
      (by rw [r₂ two (by simp) (by simp) (by simp), h1two]) h2js hjslen hjslt
      (by omega) (by omega) (by omega) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  have r₃ : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ tix → q ≠ pws → q ≠ carr →
      q ≠ frontier → q ≠ i → q ≠ j → q ≠ ta → q ≠ tb → y₃.regs q = y₂.regs q := h3regs
  have m₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => h3mem a (by omega)
  have m₃x : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [m₃ a (by omega), m₂ a ha]
  -- the tuple, the indices in `X'` and the cosets
  set tixl := jsl.map fun e => x.mem (x.mem (PF + 12) + 1 + e) with htixl
  have hpivs : StarsW.pivs fr.X' tixl = ws := pivs_tix hZ'I hjslt
  have hjget : ∀ a < k, jsl.getD a 0 < N := fun a ha => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hjslt _ (List.getElem_mem _)
  have htixlen : tixl.length = k := by simp [htixl, hjslen]
  have htixW : WordsAt y₃.mem F₂ tixl (F₂ + 3 * k + 3) := by
    refine ⟨by rw [htixlen]; omega, fun a ha => ?_⟩
    rw [htixlen] at ha
    have hja := hjget a ha
    have ha' : a < jsl.length := by omega
    have ha'' : a < (jsl.map fun e => x.mem (x.mem (PF + 12) + 1 + e)).length := by
      rw [List.length_map]; exact ha'
    rw [(h3cells a ha).1, m₂ _ (by omega), htixl, List.getD_eq_getElem _ _ ha'',
      List.getElem_map, List.getD_eq_getElem jsl 0 ha']
  have htixX : ∀ e ∈ tixl, e < fr.X'.length := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact (idxArr_getD hZ'I (hjslt e' he')).1
  have hwsX : ∀ v ∈ ws, v ∈ fr.X' := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    have hlt := hjslt e he
    show (tgtF G' fr).getD e 0 ∈ fr.X'
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.mem_of_mem_filter (List.getElem_mem hlt)
  have rr₃ : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ tix → q ≠ pws → q ≠ carr →
      q ≠ frontier → q ≠ i → q ≠ j → q ≠ ta → q ≠ tb → q ≠ js → y₃.regs q = y₁.regs q :=
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by rw [r₃ q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, r₂ q hq h₉ h₄]
  -- 4. the target stars
  have hβX : ∀ v ∈ fr.X', ∀ i, ratDigits w (v i) ≤ β := hsz.X'd hw
  obtain ⟨y₄, hy₄, h4L, h4C, h4F0, h4F1, h4mem, h4regs⟩ := stars1_exec K hw y₃
    (G' := G') (X' := fr.X') (rho2' := fr.rho2') (s' := thresholdF G' fr.X' fr.rho2') (I := tixl)
    (f := F₂ + 3 * k + 3) (ℓ := β) (L := Step5TriplesW.cL n n' β)
    (by rw [rr₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), h1beta, hbeta]) h3fr
    (by rw [rr₃ pX2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), h1pX2]
        exact Proj.vecListAt_mono (hX'.mono_mem m₃x) (by omega))
    (by rw [rr₃ pT2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), h1pT2]
        exact (hT'.mono_mem m₃x).mono (by omega))
    (by rw [rr₃ ps2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), h1ps2]
        exact (hs'.mono_mem m₃x).mono (by omega))
    (by rw [h3tix]; exact htixW)
    (by rw [rr₃ kk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), h1kk, hzsn', htixlen]) htixX hβX (hsz.s'd hw) (hsz.T'd hw)
    (hfit.of_le (by rw [htixlen]; omega))
  rw [hpivs] at h4L h4C
  rw [htixlen] at h4F1 hy₄
  refine WP.of_execWithin hy₄ ?_
  have r₄ : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ ptgL → q ≠ ptgC → q ≠ frontier →
      y₄.regs q = y₃.regs q := h4regs
  have m₄ : ∀ a < F₂ + 3 * k + 3, y₄.mem a = y₃.mem a := h4mem
  -- 5. the rank of the target stars
  have hcatlen : (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws).length ≤
      k * (fr.X'.length + 1) := by
    have := Step5CoW.length_starsOfF_le (G := G') (X := fr.X') (rho2 := fr.rho2')
      (s := thresholdF G' fr.X' fr.rho2') ws
    rw [hwslen] at this; exact this
  have hcatb : ∀ v ∈ starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws, ∀ j,
      ratBits (v j) ≤ β := fun v hv j => hsz.X'b v (Step5CoW.mem_of_mem_starsOfF hwsX hv) j
  obtain ⟨y₅, hy₅, h5rk, h5F0, h5F1, h5mem, h5regs⟩ := rank1_exec K hw y₄
    (L := starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws)
    (N := k * (fr.X'.length + 1)) (β := β)
    (by rw [r₄ beta (by simp) (by simp) (by simp) (by simp), rr₃ beta (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h1beta,
      hbeta])
    (by rw [r₄ half (by simp) (by simp) (by simp) (by simp), rr₃ half (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h1half,
      hhalf]) rfl h4C hcatlen hcatb (hfit.of_le (by omega))
  refine WP.of_execWithin hy₅ ?_
  have r₅ : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ rk → q ≠ frontier →
      y₅.regs q = y₄.regs q := h5regs
  have m₅ : ∀ a < y₄.regs frontier, y₅.mem a = y₄.mem a := h5mem
  -- the registers and the memory at the end
  have R : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ rk → q ≠ frontier → q ≠ ptgL →
      q ≠ ptgC → q ≠ tix → q ≠ pws → q ≠ carr → q ≠ i → q ≠ j → q ≠ ta → q ≠ tb → q ≠ js →
      y₅.regs q = y₁.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => by
    rw [r₅ q hq h₁ h₂, r₄ q hq h₃ h₄ h₂, rr₃ q hq h₅ h₆ h₇ h₂ h₈ h₉ h₁₀ h₁₁ h₁₂]
  have M₅ : ∀ a < F₂ + 3 * k + 3, y₅.mem a = y₃.mem a := fun a ha => by
    rw [m₅ a (by omega), m₄ a ha]
  have M₅x : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by rw [M₅ a (by omega), m₃x a ha]
  have hF₅ : y₅.regs frontier ≤ f + frontTime G G' fr t := by
    rw [hFT]; omega
  have hF₄₅ : y₄.regs frontier ≤ y₅.regs frontier := h5F0
  have hF₃₄ : F₂ + 3 * k + 3 ≤ y₄.regs frontier := h4F0
  have hwsget : ∀ e (he : e < k), ws.getD e 0 = (tgtF G' fr).getD (jsl.getD e 0) 0 := by
    intro e he
    rw [hws, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map,
      List.getD_eq_getElem jsl 0 (by omega)]
  -- the tuple
  have hwsV : VecListAt w y₅.mem (F₂ + k) ws.get (y₅.regs frontier) := by
    refine ⟨by rw [hwslen]; omega, by rw [M₅ _ (by omega), h3c₁, hwslen],
      by rw [M₅ _ (by omega), h3c₂], fun jj => ?_⟩
    have hjj : (jj : ℕ) < k := by have := jj.isLt; omega
    have hjN := hjget jj hjj
    rw [M₅ _ (by omega), (h3cells jj hjj).2.1, m₂ _ (by omega)]
    have hv := hZV ⟨jsl.getD jj 0, hjN⟩
    have hwj : ws.get jj = (tgtF G' fr).get ⟨jsl.getD jj 0, hjN⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, ← List.getD_eq_getElem ws 0 jj.2, hwsget jj hjj,
        List.getD_eq_getElem _ _ hjN]
    rw [hwj]
    exact (hv.mono_mem M₅x).mono (by omega)
  -- the cosets
  have hcarrV : GlueW.OptCosetListAt w y₅.mem (F₂ + 2 * k + 2) (List.ofFn (cosP fr Mt ws))
      (y₅.regs frontier) := by
    obtain ⟨M, hM, -, hMc⟩ := hmt
    refine ⟨by simp only [List.length_ofFn]; omega,
      by rw [M₅ _ (by omega), h3c₃, List.length_ofFn], fun e he => ?_⟩
    have he' : e < k := by simpa using he
    have heN := hjget e he'
    have hIN : e * N + jsl.getD e 0 < k * N := by
      have := Nat.mul_le_mul_right N (show e + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [M₅ _ (by omega), (h3cells e he').2.2, m₂ _ (by omega), List.getElem_ofFn]
    have hc := hMc e he' (jsl.getD e 0) heN
    have hval : cosP fr Mt ws ⟨e, by omega⟩ =
        M (fr.zs.getD e 0) ((tgtF G' fr).getD (jsl.getD e 0) 0) := by
      show lookupCosetF Mt (fr.zs.get ⟨e, _⟩) (ws.getD e 0) = _
      rw [hM, lookupCosetF_mtKeys (List.get_mem _ _) (by
        rw [hwsget e he', List.getD_eq_getElem _ _ heN]; exact List.getElem_mem heN),
        hwsget e he', List.get_eq_getElem, List.getD_eq_getElem fr.zs 0 (by omega)]
    rw [hval]
    exact OptCosetAt.mono (OptCosetAt.mono_mem hc M₅x) (by omega)
  have r5 : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ rk → q ≠ frontier →
      y₅.regs q = y₃.regs q ∨ q = ptgL ∨ q = ptgC := fun q hq h₁ h₂ => by
    by_cases e₁ : q = ptgL
    · exact Or.inr (Or.inl e₁)
    · by_cases e₂ : q = ptgC
      · exact Or.inr (Or.inr e₂)
      · exact Or.inl (by rw [r₅ q hq h₁ h₂, r₄ q hq e₁ e₂ h₂])
  have y₅pws : y₅.regs pws = F₂ + k := by
    rw [r₅ pws (by simp) (by simp) (by simp), r₄ pws (by simp) (by simp) (by simp) (by simp), h3pws]
  have y₅carr : y₅.regs carr = F₂ + 2 * k + 2 := by
    rw [r₅ carr (by simp) (by simp) (by simp), r₄ carr (by simp) (by simp) (by simp) (by simp),
      h3carr]
  have y₅ptgL : y₅.regs ptgL = y₄.regs ptgL := r₅ ptgL (by simp) (by simp) (by simp)
  have y₅ptgC : y₅.regs ptgC = y₄.regs ptgC := r₅ ptgC (by simp) (by simp) (by simp)
  have m₄₅ : ∀ a < y₄.regs frontier, y₅.mem a = y₄.mem a := m₅
  refine ⟨by omega, by rw [y₅pws]; exact hwsV, by rw [y₅carr]; exact hcarrV, ?_, ?_, h5rk, ?_, ?_,
    ?_, ?_, ?_, ?_, by omega, by rw [hFT] at hF₅; exact hF₅, M₅x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [y₅ptgL, ofFn_tgtP G' fr hwslen]
    exact vecListListAt_mono (h4L.mono_mem m₄₅) hF₄₅
  · rw [y₅ptgC]
    exact Proj.vecListAt_mono (h4C.mono_mem m₄₅) hF₄₅
  · rw [R rk0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1rk0]
    exact hrank
  · rw [R psrcL (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1psrcL, ofFn_srcP]
    exact vecListListAt_mono (hSrc.mono_mem M₅x) (by omega)
  · rw [R pspX2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1pspX2]
    exact Proj.vecListAt_mono (hSpX'.mono_mem M₅x) (by omega)
  · rw [R pG (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1pG]
    exact RatVec.matAt_mono (hG.mono_mem M₅x) (by omega)
  · rw [R pG2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1pG2]
    exact RatVec.matAt_mono (hG'.mono_mem M₅x) (by omega)
  · rw [R one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1one]
  · rw [R pfr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1pfr, hPF]
  · rw [R pctx (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1pctx, hPC]
  · rw [R pmt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1pmt]
  · rw [R tt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1tt]
  · rw [R env (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1env, hPE]
  · rw [R beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1beta]
  · rw [R half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), h1half]

/-- The tuple of index `t` of a frame. -/
abbrev wsT (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (t : ℕ) : List (Vec n') :=
  wsOf G' fr (decodeF fr.zs.length (clF G' fr) t)

/-- **The program**: the part before the rank test, then the rank test, the named gluing
(`glue1`) and, for a nonempty gluing, its coset record and the target basis (`proj1`). -/
def program (K : GlueW.GlueCodes PF MO O) : Code .standard (48 + zoneT K) := ram[
  ⟪front K⟫; flag ← #0;
  if rk = rk0 then [
    ⟪glue1 K⟫; ta ← *ogw;
    if ta = one then [ ta ← ogw + one; pgw ← *ta; ⟪proj1 K⟫; flag ← one ] else [ ta ← ta ] ]
  else [ ta ← ta ] ]

/-- **The instruction bound of one tuple** (and its cells), at the actual tuple `t`: the part
before the rank test, the gluing `GlueFoldW` at its actual pieces, and the target basis
(`LatticeCoW.quotCost`). -/
def time (K : GlueW.GlueCodes PF MO O) (w : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (Mt : Step5CoTable n n') (t : ℕ) :
    ℕ :=
  frontTime G G' fr t +
    GlueW.GlueFoldW.time K w G G' (srcP G fr) (tgtP G' fr (wsT G' fr t)) (cosP fr Mt (wsT G' fr t)) +
    GlueW.GlueFoldW.alloc K w G G' (srcP G fr) (tgtP G' fr (wsT G' fr t))
      (cosP fr Mt (wsT G' fr t)) +
    2 * LatticeCoW.quotCost K.CH G' (spanBasis (LatticeCoW.hermiteOf O) fr.X')
      (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') (wsT G' fr t)) + 40

/-- **The outcome of one tuple** in the registers: `flag = 0` if the tuple fails the rank test or
has an empty named gluing; otherwise `flag = 1`, the named gluing `G_w` at `pgw` and the target
basis `projBasis H G' (spanBasis H X') (starsOfF G' X' ρ' s' w)` at `pB2`. -/
def Out (HO : HermiteOracle) (PF : PointFilter) (MO : MembershipOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (ws : List (Vec n')) (w : ℕ) {z : ℕ} (y : Data (48 + z)) : Prop :=
  match step5CoGlue PF MO HO G G' fr Mt ws with
  | none => y.regs flag = 0
  | some Gw => y.regs flag = 1 ∧ CosetAt w y.mem (y.regs pgw) Gw (y.regs frontier) ∧
      VecListAt w y.mem (y.regs pB2) (projBasis HO G' (spanBasis HO fr.X')
        (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws)).get (y.regs frontier)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **One tuple on the word RAM** (refines the rank test and the named gluing `step5CoGlue`, with
the target basis of the star lattice request). For a frame `fr` (`FrameAt`), its data (`CtxAt`), a
table `Mt` (`MTabAt`) and an index `t < |jsF G' fr|`, below the frontier `f`, the program writes the
tuple `w = wsT G' fr t` (`VecListAt`, at `pws`) and the outcome `Out` of `step5CoGlue … w`, within
`time` instructions and cells. Memory below `f` and the input registers are unchanged. -/
theorem exec (K : GlueW.GlueCodes PF MO O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + zoneT K))
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'}
    {Mt : Step5CoTable n n'} {f t : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (hfr : Step5CoW.FrameAt G G' w x.mem (x.regs pfr) fr f)
    (hctx : CtxAt (LatticeCoW.hermiteOf O) G G' w x.mem (x.regs pctx) fr f)
    (hmt : MTabAt G' w x.mem (x.regs pmt) fr Mt f) (htt : x.regs tt = t)
    (ht : t < (jsF G' fr).length) (hfit : Fits w (f + time K w G G' fr Mt t)) :
    ∃ y, ExecWithin w (program K) x y (time K w G G' fr Mt t) ∧
      VecListAt w y.mem (y.regs pws) (wsT G' fr t).get (y.regs frontier) ∧
      Out (LatticeCoW.hermiteOf O) PF MO G G' fr Mt (wsT G' fr t) w y ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + time K w G G' fr Mt t ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pfr = x.regs pfr ∧ y.regs pctx = x.regs pctx ∧
      y.regs pmt = x.regs pmt ∧ y.regs tt = x.regs tt ∧ y.regs env = x.regs env ∧
      y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  have hpos := henv
  obtain ⟨-, -, -, hGp, hGp'⟩ := hpos
  set ws := wsT G' fr t with hws
  obtain ⟨hjslen, -⟩ := decodeF_spec G' fr ht
  have hwslen : ws.length = fr.zs.length := by rw [hws, List.length_map, hjslen]
  obtain ⟨TG, hTG⟩ : ∃ T, GlueW.GlueFoldW.time K w G G' (srcP G fr) (tgtP G' fr ws)
      (cosP fr Mt ws) = T := ⟨_, rfl⟩
  obtain ⟨AG, hAG⟩ : ∃ A, GlueW.GlueFoldW.alloc K w G G' (srcP G fr) (tgtP G' fr ws)
      (cosP fr Mt ws) = A := ⟨_, rfl⟩
  obtain ⟨QC, hQC⟩ : ∃ Q, LatticeCoW.quotCost K.CH G' (spanBasis (LatticeCoW.hermiteOf O) fr.X')
      (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws) = Q := ⟨_, rfl⟩
  have hT : time K w G G' fr Mt t = frontTime G G' fr t + TG + AG + 2 * QC + 40 := by
    rw [← hTG, ← hAG, ← hQC]; rfl
  rw [hT] at hfit ⊢
  unfold program
  wram_exec
  obtain ⟨y₁, hy₁, hW₁, hC₁, hL₁, hcat₁, hrk₁, hrk0₁, hsrc₁, hsp₁, hG₁, hG'₁, hone₁, hF0₁, hF1₁,
    hm₁, hpfr₁, hpctx₁, hpmt₁, htt₁, henv₁, hbeta₁, hhalf₁⟩ :=
    front_exec K hw x hbeta hhalf hf henv hfr hctx hmt htt ht (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hW₁ hC₁ hL₁ hcat₁ hsrc₁ hsp₁ hG₁ hG'₁ hF0₁ hF1₁
  have hm₁' : ∀ a < f, y₁.mem a = x.mem a := hm₁
  by_cases hrk : rankF (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws) =
      rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs)
  · have hreq : y₁.regs rk = y₁.regs rk0 := by rw [hrk₁, hrk0₁, hrk]
    have hglue : step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr Mt ws =
        glueF PF MO (LatticeCoW.hermiteOf O) G G' fr.zs.length (srcP G fr) (tgtP G' fr ws)
          (cosP fr Mt ws) := by
      rw [step5CoGlue_eq, ite_eq_right (not_not.2 hrk.symm)]
    wram_exec [hreq]
    refine WP.name fun x₂ hx₂ => ?_
    have e₂ : ∀ q : Fin (48 + zoneT K), q ≠ flag → x₂.regs q = y₁.regs q := by
      intro q hq; subst hx₂; wram_simp
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have x₂flag : x₂.regs flag = 0 := by subst hx₂; wram_simp
    clear hx₂
    obtain ⟨y₂, hy₂, hO₂, hF0₂, hF1₂, hm₂, hr₂⟩ := glue1_exec K hw x₂ (G := G) (G' := G')
      (P := srcP G fr) (P' := tgtP G' fr ws) (C := cosP fr Mt ws) (f := F₁) hGp hGp'
      (by rw [e₂ beta (by simp), hbeta₁, hbeta]) (by rw [e₂ half (by simp), hhalf₁, hhalf])
      (by rw [e₂ frontier (by simp), hF₁])
      (by rw [e₂ pG (by simp), em₂]; exact hG₁) (by rw [e₂ pG2 (by simp), em₂]; exact hG'₁)
      (by rw [e₂ psrcL (by simp), em₂]; exact hsrc₁)
      (by rw [e₂ ptgL (by simp), em₂]; exact hL₁) (by rw [e₂ carr (by simp), em₂]; exact hC₁)
      (hfit.of_le (by rw [hAG]; omega))
    rw [hAG] at hF1₂
    rw [hTG] at hy₂
    refine WP.of_execWithin hy₂ ?_
    have r₂ : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ ogw → q ≠ frontier → q ≠ flag →
        y₂.regs q = y₁.regs q := fun q hq h₁ h₂ h₃ => by rw [hr₂ q hq h₁ h₂, e₂ q h₃]
    have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
    obtain ⟨PO, hPO⟩ : ∃ p, y₂.regs ogw = p := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
    rw [hPO, hF₂] at hO₂
    rw [hF₂] at hF0₂ hF1₂
    have y₂one : y₂.regs one = 1 := by
      rw [r₂ one (by simp) (by simp) (by simp) (by simp), hone₁]
    have y₂flag : y₂.regs flag = 0 := by
      rw [hr₂ flag (by simp) (by simp) (by simp), x₂flag]
    have hregs₂ : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ ogw → q ≠ frontier → q ≠ flag →
        y₂.regs q = x.regs q ∨ True := fun _ _ _ _ _ => Or.inr trivial
    clear hregs₂
    cases hg : glueF PF MO (LatticeCoW.hermiteOf O) G G' fr.zs.length (srcP G fr)
        (tgtP G' fr ws) (cosP fr Mt ws) with
    | none =>
      rw [hg] at hO₂
      obtain ⟨-, hz⟩ := hO₂
      have h01 : (0 : ℕ) ≠ 1 := by omega
      wram_exec [hPO, hz, y₂one, h01]
      refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega,
        fun a ha => by wram_simp; rw [m₂ a (by omega), hm₁' a ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · wram_simp
        rw [r₂ pws (by simp) (by simp) (by simp) (by simp), hF₂]
        exact Proj.vecListAt_mono (hW₁.mono_mem m₂) hF0₂
      · show Out (LatticeCoW.hermiteOf O) PF MO G G' fr Mt ws w _
        unfold Out; rw [hglue, hg]; wram_simp; exact y₂flag
      all_goals (wram_simp; first
        | (rw [r₂ pfr (by simp) (by simp) (by simp) (by simp), hpfr₁])
        | (rw [r₂ pctx (by simp) (by simp) (by simp) (by simp), hpctx₁])
        | (rw [r₂ pmt (by simp) (by simp) (by simp) (by simp), hpmt₁])
        | (rw [r₂ tt (by simp) (by simp) (by simp) (by simp), htt₁])
        | (rw [r₂ env (by simp) (by simp) (by simp) (by simp), henv₁])
        | (rw [r₂ beta (by simp) (by simp) (by simp) (by simp), hbeta₁])
        | (rw [r₂ half (by simp) (by simp) (by simp) (by simp), hhalf₁]))
    | some Gw =>
      rw [hg] at hO₂
      obtain ⟨hp2, hz1, hCw⟩ := hO₂
      have fP1 : Fits w (PO + 1) := hfit.of_le (by omega)
      wram_exec [hPO, hz1, y₂one]
      refine WP.name fun x₃ hx₃ => ?_
      have e₃ : ∀ q : Fin (48 + zoneT K), q ≠ ta → q ≠ pgw → x₃.regs q = y₂.regs q := by
        intro q h₁ h₂; subst hx₃; wram_simp
      have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
      have x₃pgw : x₃.regs pgw = y₂.mem (PO + 1) := by subst hx₃; wram_simp
      clear hx₃
      obtain ⟨y₃, hy₃, hV₃, hF0₃, hF1₃, hm₃, hr₃⟩ := proj1_exec K hw x₃ (G' := G')
        (B := spanBasis (LatticeCoW.hermiteOf O) fr.X')
        (W := starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws) (f := F₂)
        (by rw [e₃ beta (by simp) (by simp), r₂ beta (by simp) (by simp) (by simp) (by simp),
          hbeta₁, hbeta])
        (by rw [e₃ half (by simp) (by simp), r₂ half (by simp) (by simp) (by simp) (by simp),
          hhalf₁, hhalf])
        (by rw [e₃ frontier (by simp) (by simp), hF₂])
        (by rw [e₃ pG2 (by simp) (by simp), r₂ pG2 (by simp) (by simp) (by simp) (by simp), em₃]
            exact RatVec.matAt_mono (hG'₁.mono_mem m₂) hF0₂)
        (by rw [e₃ pspX2 (by simp) (by simp), r₂ pspX2 (by simp) (by simp) (by simp) (by simp),
            em₃]
            exact Proj.vecListAt_mono (hsp₁.mono_mem m₂) hF0₂)
        (by rw [e₃ ptgC (by simp) (by simp), r₂ ptgC (by simp) (by simp) (by simp) (by simp), em₃]
            exact Proj.vecListAt_mono (hcat₁.mono_mem m₂) hF0₂)
        (hfit.of_le (by rw [hQC]; omega))
      rw [hQC] at hy₃ hF1₃
      refine WP.of_execWithin hy₃ ?_
      have r₃ : ∀ q : Fin (48 + zoneT K), q.val < 48 → q ≠ pB2 → q ≠ frontier → q ≠ ta →
          q ≠ pgw → y₃.regs q = y₂.regs q := fun q hq h₁ h₂ h₃ h₄ => by
        rw [hr₃ q hq h₁ h₂, e₃ q h₃ h₄]
      have m₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hm₃ a ha, em₃]
      have y₃one : y₃.regs one = 1 := by
        rw [r₃ one (by simp) (by simp) (by simp) (by simp) (by simp), y₂one]
      wram_exec [y₃one]
      refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega,
        fun a ha => by wram_simp; rw [m₃ a (by omega), m₂ a (by omega), hm₁' a ha], ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · wram_simp
        rw [r₃ pws (by simp) (by simp) (by simp) (by simp) (by simp),
          r₂ pws (by simp) (by simp) (by simp) (by simp)]
        exact Proj.vecListAt_mono ((hW₁.mono_mem m₂).mono_mem fun a ha => m₃ a (by omega))
          (by omega)
      · show Out (LatticeCoW.hermiteOf O) PF MO G G' fr Mt ws w _
        unfold Out
        rw [hglue, hg]
        refine ⟨by wram_simp, ?_, ?_⟩
        · wram_simp
          rw [hr₃ pgw (by simp) (by simp) (by simp), x₃pgw]
          exact (hCw.mono_mem fun a ha => m₃ a ha).mono hF0₃
        · wram_simp
          exact hV₃
      all_goals (wram_simp; first
        | (rw [r₃ pfr (by simp) (by simp) (by simp) (by simp) (by simp),
            r₂ pfr (by simp) (by simp) (by simp) (by simp), hpfr₁])
        | (rw [r₃ pctx (by simp) (by simp) (by simp) (by simp) (by simp),
            r₂ pctx (by simp) (by simp) (by simp) (by simp), hpctx₁])
        | (rw [r₃ pmt (by simp) (by simp) (by simp) (by simp) (by simp),
            r₂ pmt (by simp) (by simp) (by simp) (by simp), hpmt₁])
        | (rw [r₃ tt (by simp) (by simp) (by simp) (by simp) (by simp),
            r₂ tt (by simp) (by simp) (by simp) (by simp), htt₁])
        | (rw [r₃ env (by simp) (by simp) (by simp) (by simp) (by simp),
            r₂ env (by simp) (by simp) (by simp) (by simp), henv₁])
        | (rw [r₃ beta (by simp) (by simp) (by simp) (by simp) (by simp),
            r₂ beta (by simp) (by simp) (by simp) (by simp), hbeta₁])
        | (rw [r₃ half (by simp) (by simp) (by simp) (by simp) (by simp),
            r₂ half (by simp) (by simp) (by simp) (by simp), hhalf₁]))
  · have hrne : y₁.regs rk ≠ y₁.regs rk0 := by rw [hrk₁, hrk0₁]; exact hrk
    have hnone : step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr Mt ws = none := by
      rw [step5CoGlue_eq, ite_eq_left (fun h => hrk h.symm)]
    wram_exec [hrne]
    refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; rw [hm₁' a ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [hF₁]; exact hW₁
    · show Out (LatticeCoW.hermiteOf O) PF MO G G' fr Mt ws w _
      unfold Out; rw [hnone]; wram_simp
    all_goals (wram_simp; first
      | exact hpfr₁
      | exact hpctx₁
      | exact hpmt₁
      | exact htt₁
      | exact henv₁
      | exact hbeta₁
      | exact hhalf₁)

end TupStepW

end Step5TuplesW

end SingleExponentialLIP.WordRAM
