import ShortestVectorLIP.WordRAM.SW19.ToolSubset

/-!
# [SW19] on the word RAM: the branches of the transitive cases, `branches` (M9, W1)

`Algorithm.SW19.branches O D B` (`Algorithm/SW19/Toolkit.lean`): for `D = (ρ, S)` and a set of
labels `B`, the orbit list `L = subsetOrbit S (ρ⁻¹(B))` of the set `ρ⁻¹(B)` under `Δ = ⟨S⟩`, the
pruned Schreier generators `K = subsetStabGens O S L` of its stabilizer, and for every entry
`e = (Y, p)` of `L` (with `u = eval S p`) the branch `branchOf D K e = (ρ u⁻¹, K.map (u · u⁻¹))`.
This file refines it on the word RAM. It proves no numbered statement of [SW19] or of the paper.

`BranchesW` (`96 + (C.r + 16)` registers; `PermInv`, `FinsetActW`, `PermMul`, `ConjGensW`,
`PermProgToListW` and the generic orbit search `ActOrbitW` with the codes of
`WordRAM/SW19/ToolSubset.lean` share the bank `28 + j`, `PruneW` is in the bank `96 + j`):

* `front`: `ρ⁻¹` (`PermInv`), `ρ⁻¹(B)` (`FinsetActW`), the orbit list (`ActOrbitW.program`), the
  Schreier generators (`ActOrbitW.schPhase`), their permutations (`PermProgToListW`), and `K`
  (`PruneW` with the membership code `C`);
* `back`: for each entry of `L`, its value `u` (stored by the orbit search), `u⁻¹` (`PermInv`),
  `ρ u⁻¹` (`PermMul`), `K.map (u · u⁻¹)` (`ConjGensW`) and the coset node, each branch in
  `elemAlloc N |K|` fresh cells; then the output list node and, in a second loop, its pointers to
  the coset nodes (at the computed addresses `nodeAddr`). Every write lands at or above the
  frontier, so the nodes already built stay valid (`LCosetAt.mono_mem`).

The costs are stated at the orbit length `ℓ = |L|` (at most `2^N`, `length_subsetOrbit_le_two_pow`;
at most `2^{|A|}` in the transitive cases, `length_subsetOrbit_le_choose`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19 PairStabW Algorithm.PairStabilizer

namespace BranchesW

open Algorithm.PermGroup

variable {O : MembershipOracle}

/-- The size of the bank of `PruneW`. -/
abbrev pk (C : MembershipCode O) : ℕ := C.r + 16

/-- Input: the address of `D` (`LCosetAt`; preserved). -/
abbrev pD {M : ℕ} : Fin (96 + M) := ⟨0, by omega⟩
/-- Input: the address of `B` (`VSetAt`; preserved). -/
abbrev pB {M : ℕ} : Fin (96 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (96 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (96 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (96 + M) := ⟨4, by omega⟩
/-- Output: the address of the list of branches (`LCosetListAt`). -/
abbrev res {M : ℕ} : Fin (96 + M) := ⟨5, by omega⟩
/-- The degree `N`. -/
abbrev nreg {M : ℕ} : Fin (96 + M) := ⟨6, by omega⟩
/-- The address of `ρ`. -/
abbrev rho {M : ℕ} : Fin (96 + M) := ⟨7, by omega⟩
/-- The address of `ρ⁻¹`. -/
abbrev rinv {M : ℕ} : Fin (96 + M) := ⟨8, by omega⟩
/-- The address of `ρ⁻¹(B)`. -/
abbrev y0 {M : ℕ} : Fin (96 + M) := ⟨9, by omega⟩
/-- The address of the orbit list. -/
abbrev lst {M : ℕ} : Fin (96 + M) := ⟨10, by omega⟩
/-- The address of the Schreier generators. -/
abbrev sch {M : ℕ} : Fin (96 + M) := ⟨11, by omega⟩
/-- The address of their permutations. -/
abbrev sp {M : ℕ} : Fin (96 + M) := ⟨12, by omega⟩
/-- The address of `K`. -/
abbrev kk {M : ℕ} : Fin (96 + M) := ⟨13, by omega⟩
/-- The length of the orbit list. -/
abbrev len {M : ℕ} : Fin (96 + M) := ⟨14, by omega⟩
/-- `res + 1`. -/
abbrev dst {M : ℕ} : Fin (96 + M) := ⟨15, by omega⟩
/-- The entry index. -/
abbrev k {M : ℕ} : Fin (96 + M) := ⟨16, by omega⟩
/-- The address of the value `u` of the current entry. -/
abbrev u {M : ℕ} : Fin (96 + M) := ⟨17, by omega⟩
/-- The address of `u⁻¹`. -/
abbrev ui {M : ℕ} : Fin (96 + M) := ⟨18, by omega⟩
/-- The address of `ρ u⁻¹`. -/
abbrev rep {M : ℕ} : Fin (96 + M) := ⟨19, by omega⟩
/-- The address of `K.map (u · u⁻¹)`. -/
abbrev gens {M : ℕ} : Fin (96 + M) := ⟨20, by omega⟩
/-- The address of the coset node of the current branch. -/
abbrev nd {M : ℕ} : Fin (96 + M) := ⟨21, by omega⟩
/-- Scratch. -/
abbrev t {M : ℕ} : Fin (96 + M) := ⟨22, by omega⟩
/-- Address scratch. -/
abbrev ad {M : ℕ} : Fin (96 + M) := ⟨23, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (96 + M) := ⟨24, by omega⟩
/-- Constant two. -/
abbrev two {M : ℕ} : Fin (96 + M) := ⟨25, by omega⟩
/-- Constant three. -/
abbrev three {M : ℕ} : Fin (96 + M) := ⟨26, by omega⟩
/-- The back: the frontier at its start (the register of `rinv`). -/
abbrev f0 {M : ℕ} : Fin (96 + M) := ⟨8, by omega⟩
/-- The back: the address of the next coset node (the register of `y0`). -/
abbrev cur {M : ℕ} : Fin (96 + M) := ⟨9, by omega⟩
/-- The back: the cells of one branch (the register of `sch`). -/
abbrev ee {M : ℕ} : Fin (96 + M) := ⟨11, by omega⟩
/-- The back: the number of generators of `K` (the register of `sp`). -/
abbrev klen {M : ℕ} : Fin (96 + M) := ⟨12, by omega⟩

/-- The shared bank: register `j` of a routine with at most `68` registers is register
`28 + j`. -/
def abank {M kk' : ℕ} (hk : kk' ≤ 68) (j : Fin kk') : Fin (96 + M) :=
  ⟨28 + j.val, by have := j.2; omega⟩

/-- The bank of `PruneW`: register `j` is register `96 + j`. -/
def pbank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (96 + pk C) :=
  ⟨96 + j.val, by have := j.2; unfold pk; omega⟩

/-- The register file of the orbit search has `68` registers. -/
theorem orb_regs : 52 + ActOrbitW.bk subsetActCode subsetEqCode = 68 := by rw [bk_subset]

/-- The 12-register routines in the shared bank. -/
abbrev s12 {M : ℕ} : Fin 12 → Fin (96 + M) := abank (by norm_num)
/-- `ConjGensW` in the shared bank. -/
abbrev s24 {M : ℕ} : Fin 24 → Fin (96 + M) := abank (by norm_num)
/-- The orbit search in the shared bank. -/
abbrev obank {M : ℕ} : Fin (52 + ActOrbitW.bk subsetActCode subsetEqCode) → Fin (96 + M) :=
  abank (le_of_eq orb_regs)

/-- Bank register `PermInv.pa`. -/
abbrev iPa {M : ℕ} : Fin (96 + M) := s12 PermInv.pa
/-- Bank register `PermInv.frontier`. -/
abbrev iFr {M : ℕ} : Fin (96 + M) := s12 PermInv.frontier
/-- Bank register `PermInv.res`. -/
abbrev iRes {M : ℕ} : Fin (96 + M) := s12 PermInv.res
/-- Bank register `FinsetActW.pg`. -/
abbrev fPg {M : ℕ} : Fin (96 + M) := s12 HalvingToolsW.FinsetActW.pg
/-- Bank register `FinsetActW.ps`. -/
abbrev fPs {M : ℕ} : Fin (96 + M) := s12 HalvingToolsW.FinsetActW.ps
/-- Bank register `FinsetActW.frontier`. -/
abbrev fFr {M : ℕ} : Fin (96 + M) := s12 HalvingToolsW.FinsetActW.frontier
/-- Bank register `FinsetActW.res`. -/
abbrev fRes {M : ℕ} : Fin (96 + M) := s12 HalvingToolsW.FinsetActW.res
/-- Bank register `PermMul.pa`. -/
abbrev mPa {M : ℕ} : Fin (96 + M) := s12 PermMul.pa
/-- Bank register `PermMul.pb`. -/
abbrev mPb {M : ℕ} : Fin (96 + M) := s12 PermMul.pb
/-- Bank register `PermMul.frontier`. -/
abbrev mFr {M : ℕ} : Fin (96 + M) := s12 PermMul.frontier
/-- Bank register `PermMul.res`. -/
abbrev mRes {M : ℕ} : Fin (96 + M) := s12 PermMul.res
/-- Bank register `PermProgToListW.pa`. -/
abbrev cPa {M : ℕ} : Fin (96 + M) := s12 PermProgToListW.pa
/-- Bank register `PermProgToListW.frontier`. -/
abbrev cFr {M : ℕ} : Fin (96 + M) := s12 PermProgToListW.frontier
/-- Bank register `PermProgToListW.res`. -/
abbrev cRes {M : ℕ} : Fin (96 + M) := s12 PermProgToListW.res
/-- Bank register `ConjGensW.ph`. -/
abbrev gPh {M : ℕ} : Fin (96 + M) := s24 ConjGensW.ph
/-- Bank register `ConjGensW.phi`. -/
abbrev gPhi {M : ℕ} : Fin (96 + M) := s24 ConjGensW.phi
/-- Bank register `ConjGensW.px`. -/
abbrev gPx {M : ℕ} : Fin (96 + M) := s24 ConjGensW.px
/-- Bank register `ConjGensW.frontier`. -/
abbrev gFr {M : ℕ} : Fin (96 + M) := s24 ConjGensW.frontier
/-- Bank register `ConjGensW.res`. -/
abbrev gRes {M : ℕ} : Fin (96 + M) := s24 ConjGensW.res
/-- Bank register `ActOrbitW.pS`. -/
abbrev oPS {M : ℕ} : Fin (96 + M) := obank ActOrbitW.pS
/-- Bank register `ActOrbitW.px0`. -/
abbrev oPx0 {M : ℕ} : Fin (96 + M) := obank ActOrbitW.px0
/-- Bank register `ActOrbitW.pc`. -/
abbrev oPc {M : ℕ} : Fin (96 + M) := obank ActOrbitW.pc
/-- Bank register `ActOrbitW.nn`. -/
abbrev oNn {M : ℕ} : Fin (96 + M) := obank ActOrbitW.nn
/-- Bank register `ActOrbitW.beta`. -/
abbrev oBeta {M : ℕ} : Fin (96 + M) := obank ActOrbitW.beta
/-- Bank register `ActOrbitW.half`. -/
abbrev oHalf {M : ℕ} : Fin (96 + M) := obank ActOrbitW.half
/-- Bank register `ActOrbitW.frontier`. -/
abbrev oFr {M : ℕ} : Fin (96 + M) := obank ActOrbitW.frontier
/-- Bank register `ActOrbitW.res`. -/
abbrev oRes {M : ℕ} : Fin (96 + M) := obank ActOrbitW.res
/-- Bank register `ActOrbitW.out`. -/
abbrev oOut {M : ℕ} : Fin (96 + M) := obank ActOrbitW.out

section Roles

variable {C : MembershipCode O}

/-- Bank register `PruneW.pl`. -/
abbrev qPl : Fin (96 + pk C) := pbank C (PruneW.pl (C := C))
/-- Bank register `PruneW.beta`. -/
abbrev qBeta : Fin (96 + pk C) := pbank C (PruneW.beta (C := C))
/-- Bank register `PruneW.half`. -/
abbrev qHalf : Fin (96 + pk C) := pbank C (PruneW.half (C := C))
/-- Bank register `PruneW.frontier`. -/
abbrev qFr : Fin (96 + pk C) := pbank C (PruneW.frontier (C := C))
/-- Bank register `PruneW.res`. -/
abbrev qRes : Fin (96 + pk C) := pbank C (PruneW.res (C := C))

end Roles

/-- `PermInv` in the shared bank. -/
def invCode {M : ℕ} : Code .standard (96 + M) := PermInv.program.rename s12
/-- `FinsetActW` in the shared bank. -/
def actCode {M : ℕ} : Code .standard (96 + M) := HalvingToolsW.FinsetActW.program.rename s12
/-- `PermMul` in the shared bank. -/
def mulCode {M : ℕ} : Code .standard (96 + M) := PermMul.program.rename s12
/-- `PermProgToListW` in the shared bank. -/
def convCode {M : ℕ} : Code .standard (96 + M) := PermProgToListW.program.rename s12
/-- `ConjGensW` in the shared bank. -/
def conjCode {M : ℕ} : Code .standard (96 + M) := ConjGensW.program.rename s24
/-- The orbit search in the shared bank. -/
def orbCode {M : ℕ} : Code .standard (96 + M) :=
  (ActOrbitW.program subsetActCode subsetEqCode).rename obank
/-- The Schreier phase in the shared bank. -/
def schCode {M : ℕ} : Code .standard (96 + M) :=
  (ActOrbitW.schPhase subsetActCode subsetEqCode).rename obank
/-- `PruneW` in its bank. -/
def pruneCode (C : MembershipCode O) : Code .standard (96 + pk C) :=
  (PruneW.program C).rename (pbank C)

/-- **The front**: `ρ⁻¹`, `ρ⁻¹(B)`, the orbit list, the Schreier generators, their permutations,
and the pruned generators `K` of the stabilizer. -/
def front (C : MembershipCode O) : Code .standard (96 + pk C) := ram[
  one ← #1; two ← #2; three ← #3; t ← pD + one; rho ← *t;
  iPa ← rho; iFr ← frontier; ⟪invCode⟫; rinv ← iRes; frontier ← iFr;
  fPg ← rinv; fPs ← pB; fFr ← frontier; ⟪actCode⟫; y0 ← fRes; frontier ← fFr;
  nreg ← *pB; t ← pD + two; t ← *t;
  oPS ← t; oPx0 ← y0; oPc ← y0; oNn ← nreg; oBeta ← beta; oHalf ← half; oFr ← frontier;
  ⟪orbCode⟫; lst ← oRes; frontier ← oFr; oFr ← frontier; ⟪schCode⟫; sch ← oOut; frontier ← oFr;
  cPa ← sch; cFr ← frontier; ⟪convCode⟫; sp ← cRes; frontier ← cFr;
  qPl ← sp; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪pruneCode C⟫; kk ← qRes;
  frontier ← qFr ]

/-- One branch: the value `u` of entry `k`, `u⁻¹`, `ρ u⁻¹`, `K.map (u · u⁻¹)`, and the coset
node. -/
def body {M : ℕ} : Code .standard (96 + M) := ram[
  ad ← k + k; ad ← ad + k; ad ← ad + lst; ad ← ad + three; u ← *ad;
  iPa ← u; iFr ← frontier; ⟪invCode⟫; ui ← iRes; frontier ← iFr;
  mPa ← rho; mPb ← ui; mFr ← frontier; ⟪mulCode⟫; rep ← mRes; frontier ← mFr;
  gPh ← u; gPhi ← ui; gPx ← kk; gFr ← frontier; ⟪conjCode⟫; gens ← gRes; frontier ← gFr;
  nd ← frontier; *nd ← one; t ← nd + one; *t ← rep; t ← t + one; *t ← gens; t ← t + one;
  frontier ← t; k ← k + one ]

/-- All branches. -/
def loop {M : ℕ} : Code .standard (96 + M) := .loop (.lt k len) body

/-- The pointer to the coset node of branch `k`. -/
def ptrBody {M : ℕ} : Code .standard (96 + M) := ram[
  ad ← dst + k; *ad ← cur; cur ← cur + ee; k ← k + one ]

/-- All pointers. -/
def ptrLoop {M : ℕ} : Code .standard (96 + M) := .loop (.lt k len) ptrBody

/-- **The back**: the cells `E` of one branch, all branch nodes (each branch takes `E` cells, its
node last), then the list node with the pointers. -/
def back {M : ℕ} : Code .standard (96 + M) := ram[
  len ← *lst; f0 ← frontier; klen ← *kk; t ← nreg + one; t ← t + t; ee ← klen * t;
  ee ← ee + klen; ee ← ee + one; ee ← ee + t; ee ← ee + three;
  k ← #0; ⟪loop⟫;
  res ← frontier; *res ← len; dst ← res + one; t ← dst + len; frontier ← t;
  cur ← f0 + ee; cur ← cur - three; k ← #0; ⟪ptrLoop⟫ ]

/-- **`branches O D B`**: the front, then the back. -/
def program (C : MembershipCode O) : Code .standard (96 + pk C) := ram[ ⟪front C⟫; ⟪back⟫ ]

/-! #### Costs -/

/-- The instruction bound of the front, for degree `N`, `s` generators and `ℓ` orbit entries. -/
def frontTime (C : MembershipCode O) (N s ℓ : ℕ) : ℕ :=
  PermInv.time N + HalvingToolsW.FinsetActW.time N +
    ActOrbitW.time subsetActCode subsetEqCode N s 0 0 ℓ +
    ActOrbitW.schTime subsetActCode subsetEqCode N s 0 0 ℓ (2 * ℓ) +
    PermProgToListW.time (ℓ * s) + PruneW.time C N (ℓ * s) + 60

/-- The cells used by the front. -/
def frontAlloc (C : MembershipCode O) (N s ℓ : ℕ) : ℕ :=
  PermInv.alloc N + HalvingToolsW.FinsetActW.alloc N +
    ActOrbitW.alloc subsetActCode subsetEqCode N 0 0 ℓ +
    ActOrbitW.schAlloc subsetActCode subsetEqCode N 0 0 (ℓ * s) (2 * ℓ) + (1 + ℓ * s) +
    PruneW.alloc C N (ℓ * s)

/-- The cells of one branch, for `m` generators of `K`. -/
def elemAlloc (N m : ℕ) : ℕ := 2 * (N + 1) + ConjGensW.alloc N m + 3

/-- The instruction bound of one branch, for `m` generators of `K`. -/
def bodyTime (N m : ℕ) : ℕ := PermInv.time N + PermMul.time N + ConjGensW.time N m + 40

/-- The instruction bound of the back. -/
def backTime (N m ℓ : ℕ) : ℕ := ℓ * (bodyTime N m + 2) + ℓ * 6 + 40

/-- The cells used by the back (one more branch's worth bounds the word `E`). -/
def backAlloc (N m ℓ : ℕ) : ℕ := (ℓ + 1) * elemAlloc N m + ℓ + 1

/-- **The instruction bound** for degree `N`, `s` generators of `D` and `ℓ` orbit entries (`K`
has at most `N²` generators). -/
def time (C : MembershipCode O) (N s ℓ : ℕ) : ℕ :=
  frontTime C N s ℓ + backTime N (N * N) ℓ

/-- **The cells used.** -/
def alloc (C : MembershipCode O) (N s ℓ : ℕ) : ℕ :=
  frontAlloc C N s ℓ + backAlloc N (N * N) ℓ

/-! #### Registers -/

theorem abank_injective {M kk' : ℕ} (hk : kk' ≤ 68) : (abank (M := M) hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne {M kk' : ℕ} (hk : kk' ≤ 68) (j : Fin kk') (i : Fin (96 + M))
    (hi : i.val < 28 ∨ 96 ≤ i.val) : abank hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [abank] at h₁
  omega

theorem pbank_injective (C : MembershipCode O) : (pbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [pbank] at this
  exact Fin.ext (by omega)

theorem pbank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (96 + pk C))
    (hi : i.val < 96) : pbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [pbank] at this
  omega

/-- The input roles of `PruneW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPl (C := C)) ≠ qBeta ∧ (qPl (C := C)) ≠ qHalf ∧ (qPl (C := C)) ≠ qFr ∧
      (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧ (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [pbank] at h

/-! #### Level F -/

/-- The orbit search of the codes is `subsetOrbit`. -/
theorem actOrbit_eq {N : ℕ} (S : List (Equiv.Perm (Fin N))) (Y : Finset (Fin N)) :
    actOrbit subsetAct ((fun _ : Unit => subsetEqB (N := N)) ()) S Y N.factorial =
      subsetOrbit S Y :=
  rfl

/-- The fuel of the orbit search is never used up. -/
theorem hfuel_subset {N : ℕ} (S : List (Equiv.Perm (Fin N))) (Y : Finset (Fin N)) :
    ∀ j, ActProductive subsetAct ((fun _ : Unit => subsetEqB (N := N)) ()) S [(Y, [])] j →
      j < N.factorial :=
  actProductive_lt_of_card (actSpec_subsetAct S) Y (nat_card_perm_le_factorial N)

/-- The orbit list is closed under the generators. -/
theorem hcl_subset {N : ℕ} (S : List (Equiv.Perm (Fin N))) (Y : Finset (Fin N)) :
    ∀ e ∈ subsetOrbit S Y, ∀ (i : ℕ) (hi : i < S.length),
      ∃ e' ∈ subsetOrbit S Y, (fun _ : Unit => subsetEqB (N := N)) () (subsetAct S[i] e.1) e'.1 =
        true :=
  actOrbit_closed (actSpec_subsetAct S) Y (nat_card_perm_le_factorial N)

/-- The programs of the orbit list are short and reference earlier instructions only. -/
theorem hP_subset {N : ℕ} (S : List (Equiv.Perm (Fin N))) (Y : Finset (Fin N)) :
    ∀ q ∈ subsetOrbit S Y, q.2.length ≤ 2 * (subsetOrbit S Y).length ∧
      SLPRefsLe q.2 q.2.length :=
  (actOK_actOrbit (act := subsetAct) (r := subsetEqB) (S := S) (sz := vsetRep.size)
    (fun _ _ => rfl) Y N.factorial).prog_le_length

/-- The number of Schreier generators. -/
theorem length_sch_subset {N : ℕ} (S : List (Equiv.Perm (Fin N))) (Y : Finset (Fin N)) :
    (actSchreierOf subsetAct subsetEqB S (subsetOrbit S Y)).length =
      (subsetOrbit S Y).length * S.length :=
  length_actSchreierOf_subsetAct S _

/-! #### The front -/

/-- **The state after the front** from `x` (frontier `f`, `D` at `Pd`, `B` at `Pb`): the orbit list
at `lst`, `K` at `kk`, `ρ` at `rho`, all below the frontier; the constants; the input registers;
memory below `f` unchanged. -/
structure FrontPost {M : ℕ} (w : ℕ) (C : MembershipCode O) {N : ℕ} (D : LCoset N)
    (B : Finset (Fin N)) (f Pd Pb : ℕ) (x y : Data (96 + M)) : Prop where
  orb : ActListAt vsetRep w y.mem (y.regs lst) D.2
    (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)) (y.regs frontier)
  stab : PermListAt w y.mem (y.regs kk)
    (subsetStabGens O D.2 (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding))) (y.regs frontier)
  rho_at : PermAt w y.mem (y.regs rho) D.1 f
  lo : f ≤ y.regs frontier
  hi : y.regs frontier ≤ f + frontAlloc C N D.2.length
    (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length
  mem_eq : ∀ a < f, y.mem a = x.mem a
  r_pD : y.regs pD = Pd
  r_pB : y.regs pB = Pb
  r_beta : y.regs beta = x.regs beta
  r_half : y.regs half = x.regs half
  r_one : y.regs one = 1
  r_three : y.regs three = 3
  r_nreg : y.regs nreg = N

set_option maxHeartbeats 4000000 in
/-- **The front on the word RAM**: the orbit list of `ρ⁻¹(B)`, and the pruned generators of its
stabilizer. -/
theorem front_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (96 + pk C))
    {N f : ℕ} {D : LCoset N} {B : Finset (Fin N)} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hD : LCosetAt w x.mem (x.regs pD) D f) (hB : VSetAt w x.mem (x.regs pB) B f)
    (hfit : Fits w (f + frontAlloc C N D.2.length
      (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length)) :
    ∃ y, ExecWithin w (front C) x y
        (frontTime C N D.2.length (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length) ∧
      FrontPost w C D B f (x.regs pD) (x.regs pB) x y := by
  obtain ⟨Pd, hPd⟩ : ∃ p, x.regs pD = p := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ p, x.regs pB = p := ⟨_, rfl⟩
  rw [hPd] at hD ⊢
  rw [hPb] at hB ⊢
  obtain ⟨hDf, -, hDρ, hDS⟩ := hD
  have hBf := hB.1
  have hBN := hB.2.1
  set Y := B.map D.1⁻¹.toEmbedding with hY
  set L := subsetOrbit D.2 Y with hL
  set ℓ := L.length with hℓ
  set s := D.2.length with hs
  have hal : frontAlloc C N s ℓ = PermInv.alloc N + HalvingToolsW.FinsetActW.alloc N +
      ActOrbitW.alloc subsetActCode subsetEqCode N 0 0 ℓ +
      ActOrbitW.schAlloc subsetActCode subsetEqCode N 0 0 (ℓ * s) (2 * ℓ) + (1 + ℓ * s) +
      PruneW.alloc C N (ℓ * s) := rfl
  have hIA : PermInv.alloc N = N + 1 := rfl
  have hFA : HalvingToolsW.FinsetActW.alloc N = N + 1 := rfl
  have hsch : (actSchreierOf subsetAct subsetEqB D.2 L).length = ℓ * s := length_sch_subset D.2 Y
  have hsch' : ((actSchreierOf subsetAct subsetEqB D.2 L).map Prod.fst).length = ℓ * s := by
    rw [List.length_map, hsch]
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩ := qroles C
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have fPd1 : Fits w (Pd + 1) := hfit.of_le (by omega)
  have fPd2 : Fits w (Pd + 2) := hfit.of_le (by omega)
  -- `ρ⁻¹`
  unfold front
  wram_exec [hPd, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (PermInv.exec (z₁.comap s12) (σ := D.1) (f := f)
      (by show z₁.regs iFr = f; subst hz₁; wram_simp)
      (by show PermAt w z₁.mem (z₁.regs iPa) D.1 f; rw [em₁]; subst hz₁; wram_simp; exact hDρ)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₁ ⟨⟨hres₁, hinv₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (96 + pk C), i.val < 28 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => abank_ne _ j i (Or.inl hi)
  have hinv₁r : PermAt w u₁.mem f D.1⁻¹ (u₁.regs iFr) := hinv₁
  have hfr₁r : u₁.regs iFr ≤ f + PermInv.alloc N := hfr₁
  have hF₁ : u₁.regs iFr = f + (N + 1) := by have := hinv₁r.1; rw [hIA] at hfr₁r; omega
  have hinv₁' : PermAt w u₁.mem f D.1⁻¹ (f + (N + 1)) := by rw [← hF₁]; exact hinv₁r
  have u₁low : ∀ a < f, u₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have u₁pB : u₁.regs pB = Pb := by rw [k₁ pB (by simp)]; subst hz₁; wram_simp [hPb]
  -- `ρ⁻¹(B)`
  wram_exec [hres₁, hF₁, u₁pB]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (HalvingToolsW.FinsetActW.exec (z₂.comap s12) (σ := D.1⁻¹) (s := B)
      (f := f + (N + 1))
      (by show z₂.regs fFr = f + (N + 1); subst hz₂; wram_simp)
      (by show PermAt w z₂.mem (z₂.regs fPg) D.1⁻¹ (f + (N + 1)); rw [em₂]; subst hz₂;
          wram_simp; exact hinv₁')
      (by show HalvingToolsW.FinsetAt z₂.mem (z₂.regs fPs) B (f + (N + 1)); rw [em₂]; subst hz₂;
          wram_simp; exact (hB.mono_mem u₁low).mono (by omega))
      (hfit.of_le (by rw [hal, hIA, hFA]; omega)))
    renamed (abank_injective _) with u₂ ⟨⟨hres₂, himg₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ i : Fin (96 + pk C), i.val < 28 → u₂.regs i = z₂.regs i :=
    fun i hi => hframe₂ i fun j => abank_ne _ j i (Or.inl hi)
  rw [← map_toEmbedding_eq_image, hfr₂, hFA] at himg₂
  set F₂ := f + (N + 1) + (N + 1) with hF₂def
  have hY₂ : VSetAt w u₂.mem (f + (N + 1)) Y F₂ := himg₂
  have u₂low : ∀ a < f, u₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, u₁low a ha]
  have u₂pB : u₂.regs pB = Pb := by rw [k₂ pB (by simp)]; subst hz₂; wram_simp [u₁pB]
  have u₂pD : u₂.regs pD = Pd := by
    rw [k₂ pD (by simp)]; subst hz₂; wram_simp; rw [k₁ pD (by simp)]; subst hz₁; wram_simp [hPd]
  have u₂beta : u₂.regs beta = radix w := by
    rw [k₂ beta (by simp)]; subst hz₂; wram_simp; rw [k₁ beta (by simp)]; subst hz₁
    wram_simp [hbeta]
  have u₂half : u₂.regs half = w / 2 := by
    rw [k₂ half (by simp)]; subst hz₂; wram_simp; rw [k₁ half (by simp)]; subst hz₁
    wram_simp [hhalf]
  have u₂two : u₂.regs two = 2 := by
    rw [k₂ two (by simp)]; subst hz₂; wram_simp; rw [k₁ two (by simp)]; subst hz₁; wram_simp
  have rBN : u₂.mem Pb = N := by rw [u₂low Pb (by omega), hBN]
  have rS : u₂.mem (Pd + 2) = x.mem (Pd + 2) := u₂low _ (by omega)
  -- the orbit list
  wram_exec [hres₂, hfr₂, hFA, u₂pB, rBN, u₂pD, u₂two, rS, u₂beta, u₂half]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  have hlenO : (actOrbit subsetAct ((fun _ : Unit => subsetEqB (N := N)) ()) D.2 Y
      N.factorial).length = ℓ := rfl
  wram_call (ActOrbitW.exec subsetActCode subsetEqCode hw (z₃.comap obank) (N := N) (f := F₂)
      (S := D.2) (c := ()) (x₀ := Y) (fuel := N.factorial)
      (by show z₃.regs oFr = F₂; subst hz₃; wram_simp; exact hF₂def.symm)
      (by show z₃.regs oNn = N; subst hz₃; wram_simp)
      (by show z₃.regs oBeta = radix w; subst hz₃; wram_simp)
      (by show z₃.regs oHalf = w / 2; subst hz₃; wram_simp)
      (by show PermListAt w z₃.mem (z₃.regs oPS) D.2 F₂; rw [em₃]; subst hz₃; wram_simp
          exact (hDS.mono_mem u₂low).mono (by omega))
      (by show VSetAt w z₃.mem (z₃.regs oPx0) Y F₂; rw [em₃]; subst hz₃; wram_simp; exact hY₂)
      trivial (hfuel_subset D.2 Y) (hfit.of_le (by
        show F₂ + ActOrbitW.alloc subsetActCode subsetEqCode N 0 0 _ ≤ _
        rw [hlenO, hal]; omega)))
    renamed (abank_injective _) with u₃ ⟨⟨hL₃, hlo₃, hhi₃, hmem₃, hpS₃, -, -, hnn₃, hbeta₃,
      hhalf₃⟩, hframe₃⟩
  have k₃ : ∀ i : Fin (96 + pk C), i.val < 28 → u₃.regs i = z₃.regs i :=
    fun i hi => hframe₃ i fun j => abank_ne _ j i (Or.inl hi)
  obtain ⟨F₃, hF₃⟩ : ∃ F, u₃.regs oFr = F := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ q, u₃.regs oRes = q := ⟨_, rfl⟩
  have hL₃' : ActListAt vsetRep w u₃.mem Q D.2 L F₃ := by
    rw [← hF₃, ← hQ]; exact hL₃
  have hhi₃' : F₃ ≤ F₂ + ActOrbitW.alloc subsetActCode subsetEqCode N 0 0 ℓ := by
    rw [← hF₃]; exact hhi₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have u₃low : ∀ a < f, u₃.mem a = x.mem a := fun a ha => by
    rw [hmem₃ a (by omega), em₃, u₂low a ha]
  -- the Schreier generators
  wram_exec [hQ, hF₃]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₃.mem := by subst hz₄; rfl
  wram_call (ActOrbitW.schExec subsetActCode subsetEqCode hw (z₄.comap obank) (N := N) (f := F₃)
      (S := D.2) (c := ()) (L := L) (s₀ := 0) (P := 2 * ℓ)
      (by show z₄.regs oFr = F₃; subst hz₄; wram_simp)
      (by show z₄.regs oNn = N; subst hz₄; wram_simp; exact hnn₃)
      (by show z₄.regs oBeta = radix w; subst hz₄; wram_simp; exact hbeta₃)
      (by show z₄.regs oHalf = w / 2; subst hz₄; wram_simp; exact hhalf₃)
      (by show PermListAt w z₄.mem (z₄.regs oPS) D.2 F₃; rw [em₄]; subst hz₄; wram_simp
          rw [hpS₃]; subst hz₃; wram_simp
          exact ((hDS.mono_mem u₃low).mono (by omega)))
      trivial
      (by show ActListAt vsetRep w z₄.mem (z₄.regs oRes) D.2 L F₃; rw [em₄]; subst hz₄;
          wram_simp [hQ]; exact hL₃')
      (hP_subset D.2 Y) (fun _ _ => rfl) (hcl_subset D.2 Y) (hfit.of_le (by
        show F₃ + ActOrbitW.schAlloc subsetActCode subsetEqCode N 0 0 (ℓ * s) (2 * ℓ) ≤ _
        rw [hal]; omega)))
    renamed (abank_injective _) with u₄ ⟨⟨hsch₄, hout₄, hhi₄, hmem₄, -, -, -, -, -⟩, hframe₄⟩
  have k₄ : ∀ i : Fin (96 + pk C), i.val < 28 → u₄.regs i = z₄.regs i :=
    fun i hi => hframe₄ i fun j => abank_ne _ j i (Or.inl hi)
  obtain ⟨F₄, hF₄⟩ : ∃ F, u₄.regs oFr = F := ⟨_, rfl⟩
  rw [hF₄] at hsch₄ hhi₄
  rw [hout₄] at hsch₄
  have hhi₄' : F₄ ≤ F₃ + ActOrbitW.schAlloc subsetActCode subsetEqCode N 0 0 (ℓ * s) (2 * ℓ) :=
    hhi₄
  have hsch₄' : PermProgListAt w u₄.mem F₃ (actSchreierOf subsetAct subsetEqB D.2 L) F₄ := hsch₄
  have hlo₄ : F₃ ≤ F₄ := by have := hsch₄'.1; omega
  -- their permutations
  wram_exec [hout₄, hF₄]
  refine WP.name fun z₅ hz₅ => ?_
  have em₅ : z₅.mem = u₄.mem := by subst hz₅; rfl
  wram_call (PermProgToListW.exec (z₅.comap s12) (N := N) (f := F₄)
      (L := actSchreierOf subsetAct subsetEqB D.2 L)
      (by show z₅.regs cFr = F₄; subst hz₅; wram_simp)
      (by show PermProgListAt w z₅.mem (z₅.regs cPa) _ F₄; rw [em₅]; subst hz₅; wram_simp;
          exact hsch₄')
      (hfit.of_le (by rw [hsch, hal]; omega)))
    renamed (abank_injective _) with u₅ ⟨⟨hres₅, hconv₅, hfr₅, hmem₅, -⟩, hframe₅⟩
  have k₅ : ∀ i : Fin (96 + pk C), i.val < 28 → u₅.regs i = z₅.regs i :=
    fun i hi => hframe₅ i fun j => abank_ne _ j i (Or.inl hi)
  rw [hsch] at hfr₅
  set F₅ := F₄ + 1 + ℓ * s with hF₅def
  have hconv₅' : PermListAt w u₅.mem F₄ ((actSchreierOf subsetAct subsetEqB D.2 L).map Prod.fst)
      F₅ := by rw [← hfr₅]; exact hconv₅
  -- the registers kept through the calls
  have u₅beta : u₅.regs beta = radix w := by
    rw [k₅ beta (by simp)]; subst hz₅; wram_simp; rw [k₄ beta (by simp)]; subst hz₄; wram_simp
    rw [k₃ beta (by simp)]; subst hz₃; wram_simp [u₂beta]
  have u₅half : u₅.regs half = w / 2 := by
    rw [k₅ half (by simp)]; subst hz₅; wram_simp; rw [k₄ half (by simp)]; subst hz₄; wram_simp
    rw [k₃ half (by simp)]; subst hz₃; wram_simp [u₂half]
  have u₅low : ∀ a < F₃, u₅.mem a = u₃.mem a := fun a ha => by
    rw [hmem₅ a (by omega), em₅, hmem₄ a ha, em₄]
  -- `K`
  have hfitP : Fits w (F₅ + PruneW.alloc C N
      ((actSchreierOf subsetAct subsetEqB D.2 L).map Prod.fst).length) :=
    hfit.of_le (by rw [hsch', hal]; omega)
  wram_exec [hres₅, hfr₅, u₅beta, u₅half]
  refine WP.name fun z₆ hz₆ => ?_
  have em₆ : z₆.mem = u₅.mem := by subst hz₆; rfl
  wram_call (PruneW.exec C hw (z₆.comap (pbank C)) (N := N)
      (ps := (actSchreierOf subsetAct subsetEqB D.2 L).map Prod.fst) (f := F₅)
      (by show z₆.regs qFr = F₅; subst hz₆; wram_simp)
      (by show z₆.regs qBeta = radix w; subst hz₆; wram_simp)
      (by show z₆.regs qHalf = w / 2; subst hz₆; wram_simp)
      (by show PermListAt w z₆.mem (z₆.regs qPl) _ F₅; rw [em₆]; subst hz₆; wram_simp;
          exact hconv₅')
      hfitP)
    renamed (pbank_injective C) with u₆ ⟨⟨hres₆, hK₆, -, -, hfr₆, hmem₆, -, -, -⟩, hframe₆⟩
  have k₆ : ∀ i : Fin (96 + pk C), i.val < 96 → u₆.regs i = z₆.regs i :=
    fun i hi => hframe₆ i fun j => pbank_ne C j i hi
  rw [hsch'] at hfr₆
  have u₆low : ∀ a < F₅, u₆.mem a = u₅.mem a := fun a ha => by rw [hmem₆ a ha, em₆]
  -- own registers at the end
  have own : ∀ i : Fin (96 + pk C), i.val < 28 → i ≠ kk → i ≠ frontier → i ≠ sp → i ≠ sch →
      i ≠ lst → u₆.regs i = u₂.regs i ∨ True := fun _ _ _ _ _ _ _ => Or.inr trivial
  clear own
  have u₆lst : u₆.regs lst = Q := by
    rw [k₆ lst (by simp)]; subst hz₆; wram_simp; rw [k₅ lst (by simp)]; subst hz₅; wram_simp
    rw [k₄ lst (by simp)]; subst hz₄; wram_simp [hQ]
  have u₆rho : u₆.regs rho = x.mem (Pd + 1) := by
    rw [k₆ rho (by simp)]; subst hz₆; wram_simp; rw [k₅ rho (by simp)]; subst hz₅; wram_simp
    rw [k₄ rho (by simp)]; subst hz₄; wram_simp; rw [k₃ rho (by simp)]; subst hz₃; wram_simp
    rw [k₂ rho (by simp)]; subst hz₂; wram_simp; rw [k₁ rho (by simp)]; subst hz₁; wram_simp
  have u₆pD : u₆.regs pD = Pd := by
    rw [k₆ pD (by simp)]; subst hz₆; wram_simp; rw [k₅ pD (by simp)]; subst hz₅; wram_simp
    rw [k₄ pD (by simp)]; subst hz₄; wram_simp; rw [k₃ pD (by simp)]; subst hz₃; wram_simp [u₂pD]
  have u₆pB : u₆.regs pB = Pb := by
    rw [k₆ pB (by simp)]; subst hz₆; wram_simp; rw [k₅ pB (by simp)]; subst hz₅; wram_simp
    rw [k₄ pB (by simp)]; subst hz₄; wram_simp; rw [k₃ pB (by simp)]; subst hz₃; wram_simp [u₂pB]
  have u₆one : u₆.regs one = 1 := by
    rw [k₆ one (by simp)]; subst hz₆; wram_simp; rw [k₅ one (by simp)]; subst hz₅; wram_simp
    rw [k₄ one (by simp)]; subst hz₄; wram_simp; rw [k₃ one (by simp)]; subst hz₃; wram_simp
    rw [k₂ one (by simp)]; subst hz₂; wram_simp; rw [k₁ one (by simp)]; subst hz₁; wram_simp
  have u₆three : u₆.regs three = 3 := by
    rw [k₆ three (by simp)]; subst hz₆; wram_simp; rw [k₅ three (by simp)]; subst hz₅; wram_simp
    rw [k₄ three (by simp)]; subst hz₄; wram_simp; rw [k₃ three (by simp)]; subst hz₃; wram_simp
    rw [k₂ three (by simp)]; subst hz₂; wram_simp; rw [k₁ three (by simp)]; subst hz₁; wram_simp
  have u₆nreg : u₆.regs nreg = N := by
    rw [k₆ nreg (by simp)]; subst hz₆; wram_simp; rw [k₅ nreg (by simp)]; subst hz₅; wram_simp
    rw [k₄ nreg (by simp)]; subst hz₄; wram_simp; rw [k₃ nreg (by simp)]; subst hz₃; wram_simp
  have u₆beta : u₆.regs beta = radix w := by rw [k₆ beta (by simp)]; subst hz₆; wram_simp [u₅beta]
  have u₆half : u₆.regs half = w / 2 := by rw [k₆ half (by simp)]; subst hz₆; wram_simp [u₅half]
  have hPAx : 2 + 2 * (ℓ * s) ≤ PruneW.alloc C N (ℓ * s) := by unfold PruneW.alloc; omega
  wram_exec [hres₆, hfr₆]
  refine ⟨?_, ⟨?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; rw [hal]; omega, fun a ha => ?_, by wram_simp [u₆pD], by wram_simp [u₆pB],
    by wram_simp [u₆beta, hbeta], by wram_simp [u₆half, hhalf], by wram_simp [u₆one],
    by wram_simp [u₆three], by wram_simp [u₆nreg]⟩⟩
  · have e1 : PruneW.time C N ((actSchreierOf subsetAct subsetEqB D.2 L).map Prod.fst).length =
        PruneW.time C N (ℓ * s) := by rw [hsch']
    have e2 : PermProgToListW.time (actSchreierOf subsetAct subsetEqB D.2 L).length =
        PermProgToListW.time (ℓ * s) := by rw [hsch]
    have e3 : ActOrbitW.schTime subsetActCode subsetEqCode N D.2.length
        (unitRep'.size (N := N) ()) 0 L.length (2 * ℓ) =
        ActOrbitW.schTime subsetActCode subsetEqCode N s 0 0 ℓ (2 * ℓ) := rfl
    have e4 : ActOrbitW.time subsetActCode subsetEqCode N D.2.length (unitRep'.size (N := N) ())
        (vsetRep.size Y) (actOrbit subsetAct subsetEqB D.2 Y N.factorial).length =
        ActOrbitW.time subsetActCode subsetEqCode N s 0 0 ℓ := rfl
    unfold frontTime
    omega
  · wram_simp
    rw [u₆lst]
    refine ((hL₃'.mono_mem fun a ha => ?_).mono (by omega))
    rw [u₆low a (by omega), u₅low a ha]
  · wram_simp
    rw [← hfr₆]
    exact hK₆
  · wram_simp
    rw [u₆rho]
    refine hDρ.mono_mem fun a ha => ?_
    rw [u₆low a (by omega), u₅low a (by omega), u₃low a ha]
  · wram_simp
    rw [u₆low a (by omega), u₅low a (by omega), u₃low a ha]

/-! #### The back -/

/-- The address of the coset node of branch `k'`, for the back starting at `F`: the branches take
`E = elemAlloc N m` cells each, the node last. -/
def nodeAddr (F N m k' : ℕ) : ℕ :=
  F + k' * elemAlloc N m + 2 * (N + 1) + ConjGensW.alloc N m

theorem nodeAddr_succ (F N m k' : ℕ) :
    nodeAddr F N m (k' + 1) = nodeAddr F N m k' + elemAlloc N m := by
  unfold nodeAddr
  rw [Nat.succ_mul]
  omega

/-- The invariant of the branch loop after `k₀` branches, from the memory `m₀` at the start of the
back (frontier `F`). -/
def BInv {M : ℕ} (w : ℕ) (y₀ : Data (96 + M)) (m₀ : ℕ → ℕ) {N : ℕ} (D : LCoset N)
    (L : List (Finset (Fin N) × SLP)) (K : List (Equiv.Perm (Fin N))) (Q R Kp F : ℕ) (k₀ : ℕ)
    (y : Data (96 + M)) : Prop :=
  y.regs lst = Q ∧ y.regs rho = R ∧ y.regs kk = Kp ∧ y.regs one = 1 ∧ y.regs three = 3 ∧
    y.regs len = L.length ∧ y.regs f0 = F ∧ y.regs ee = elemAlloc N K.length ∧
    y.regs pD = y₀.regs pD ∧ y.regs pB = y₀.regs pB ∧ y.regs beta = y₀.regs beta ∧
    y.regs half = y₀.regs half ∧
    y.regs frontier = F + k₀ * elemAlloc N K.length ∧ (∀ a < F, y.mem a = m₀ a) ∧
    ∀ k' (hk : k' < k₀) (hk' : k' < L.length),
      LCosetAt w y.mem (nodeAddr F N K.length k') (branchOf D K L[k']) (y.regs frontier)

set_option maxHeartbeats 4000000 in
theorem body_step {M w : ℕ} {y₀ : Data (96 + M)} {m₀ : ℕ → ℕ} {N : ℕ} {D : LCoset N}
    {L : List (Finset (Fin N) × SLP)} {K : List (Equiv.Perm (Fin N))} {Q R Kp F : ℕ}
    (hL : ActListAt vsetRep w m₀ Q D.2 L F) (hR : PermAt w m₀ R D.1 F)
    (hK : PermListAt w m₀ Kp K F) (hfit : Fits w (F + backAlloc N K.length L.length))
    (y : Data (96 + M)) (hy : BInv w y₀ m₀ D L K Q R Kp F (y.regs k) y)
    (hlt : y.regs k < L.length) :
    ∃ z, ExecWithin w body y z (bodyTime N K.length) ∧
      BInv w y₀ m₀ D L K Q R Kp F (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨k₀, hk⟩ : ∃ k₀, y.regs k = k₀ := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ylst, yrho, ykk, yone, ythree, ylen, yf0, yee, ypD, ypB, ybeta, yhalf, yfr, ymem,
    ycells⟩ := hy
  obtain ⟨E, hE⟩ : ∃ E, elemAlloc N K.length = E := ⟨_, rfl⟩
  rw [hE] at yfr yee
  obtain ⟨Fk, hFk⟩ : ∃ Fk, F + k₀ * E = Fk := ⟨_, rfl⟩
  rw [hFk] at yfr
  have hEe : E = 2 * (N + 1) + ConjGensW.alloc N K.length + 3 := by rw [← hE]; rfl
  have hBA : backAlloc N K.length L.length = (L.length + 1) * E + L.length + 1 := by
    rw [← hE]; rfl
  have hkE : (k₀ + 1) * E ≤ L.length * E := Nat.mul_le_mul_right _ (by omega)
  have hk1 : (k₀ + 1) * E = k₀ * E + E := Nat.succ_mul _ _
  have hl1 : (L.length + 1) * E = L.length * E + E := Nat.succ_mul _ _
  have hIA : PermInv.alloc N = N + 1 := rfl
  have hMA : PermMul.alloc N = N + 1 := rfl
  obtain ⟨hLq, -, hLc⟩ := hL
  obtain ⟨-, -, hval⟩ := hLc k₀ hlt
  obtain ⟨U, hU⟩ : ∃ U, m₀ (Q + 3 + 3 * k₀) = U := ⟨_, rfl⟩
  rw [hU] at hval
  have rU : y.mem (k₀ + k₀ + k₀ + Q + 3) = U := by
    rw [ymem _ (by omega), ← hU]; congr 1; omega
  have hval' : PermAt w y.mem U (SLP.eval D.2 L[k₀].2) Fk :=
    (hval.mono_mem ymem).mono (by omega)
  have hR' : PermAt w y.mem R D.1 Fk := (hR.mono_mem ymem).mono (by omega)
  have hK' : PermListAt w y.mem Kp K Fk := (hK.mono_mem ymem).mono (by omega)
  have f1 : Fits w (k₀ + k₀) := hfit.of_le (by omega)
  have f2 : Fits w (k₀ + k₀ + k₀) := hfit.of_le (by omega)
  have f3 : Fits w (k₀ + k₀ + k₀ + Q) := hfit.of_le (by omega)
  have f4 : Fits w (k₀ + k₀ + k₀ + Q + 3) := hfit.of_le (by omega)
  -- `u⁻¹`
  unfold body
  wram_exec [hk, ylst, ythree, rU, yfr]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (PermInv.exec (z₁.comap s12) (σ := SLP.eval D.2 L[k₀].2) (f := Fk)
      (by show z₁.regs iFr = Fk; subst hz₁; wram_simp)
      (by show PermAt w z₁.mem (z₁.regs iPa) _ Fk; rw [em₁]; subst hz₁; wram_simp; exact hval')
      (hfit.of_le (by rw [hBA, hIA]; omega)))
    renamed (abank_injective _) with v₁ ⟨⟨hres₁, hinv₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have hinv₁r : PermAt w v₁.mem Fk (SLP.eval D.2 L[k₀].2)⁻¹ (v₁.regs iFr) := hinv₁
  have hfr₁r : v₁.regs iFr ≤ Fk + PermInv.alloc N := hfr₁
  have hres₁r : v₁.regs iRes = Fk := hres₁
  have hF₁ : v₁.regs iFr = Fk + (N + 1) := by have := hinv₁r.1; rw [hIA] at hfr₁r; omega
  have hinv₁' : PermAt w v₁.mem Fk (SLP.eval D.2 L[k₀].2)⁻¹ (Fk + (N + 1)) := by
    rw [← hF₁]; exact hinv₁r
  have k₁ : ∀ i : Fin (96 + M), i.val < 28 → v₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => abank_ne _ j i (Or.inl hi)
  have m₁ : ∀ a < Fk, v₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have v₁rho : v₁.regs rho = R := by rw [k₁ rho (by simp)]; subst hz₁; wram_simp [yrho]
  -- `ρ u⁻¹`
  wram_exec [hres₁r, hF₁, v₁rho]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = v₁.mem := by subst hz₂; rfl
  wram_call (PermMul.exec (z₂.comap s12) (σ := D.1) (τ := (SLP.eval D.2 L[k₀].2)⁻¹)
      (f := Fk + (N + 1))
      (by show z₂.regs mFr = Fk + (N + 1); subst hz₂; wram_simp)
      (by show PermAt w z₂.mem (z₂.regs mPa) D.1 (Fk + (N + 1)); rw [em₂]; subst hz₂;
          wram_simp; exact (hR'.mono_mem m₁).mono (by omega))
      (by show PermAt w z₂.mem (z₂.regs mPb) _ (Fk + (N + 1)); rw [em₂]; subst hz₂;
          wram_simp; exact hinv₁')
      (hfit.of_le (by rw [hBA, hMA]; omega)))
    renamed (abank_injective _) with v₂ ⟨⟨hres₂, hmul₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have hmul₂r : PermAt w v₂.mem (Fk + (N + 1)) (D.1 * (SLP.eval D.2 L[k₀].2)⁻¹) (v₂.regs mFr) :=
    hmul₂
  have hfr₂r : v₂.regs mFr ≤ Fk + (N + 1) + PermMul.alloc N := hfr₂
  have hres₂r : v₂.regs mRes = Fk + (N + 1) := hres₂
  have hF₂ : v₂.regs mFr = Fk + (N + 1) + (N + 1) := by
    have := hmul₂r.1; rw [hMA] at hfr₂r; omega
  have hmul₂' : PermAt w v₂.mem (Fk + (N + 1)) (D.1 * (SLP.eval D.2 L[k₀].2)⁻¹)
      (Fk + (N + 1) + (N + 1)) := by rw [← hF₂]; exact hmul₂r
  have k₂ : ∀ i : Fin (96 + M), i.val < 28 → v₂.regs i = z₂.regs i :=
    fun i hi => hframe₂ i fun j => abank_ne _ j i (Or.inl hi)
  have m₂ : ∀ a < Fk + (N + 1), v₂.mem a = v₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have v₂u : v₂.regs u = U := by
    rw [k₂ u (by simp)]; subst hz₂; wram_simp; rw [k₁ u (by simp)]; subst hz₁; wram_simp
  have v₂ui : v₂.regs ui = Fk := by rw [k₂ ui (by simp)]; subst hz₂; wram_simp [hres₁r]
  have v₂kk : v₂.regs kk = Kp := by
    rw [k₂ kk (by simp)]; subst hz₂; wram_simp; rw [k₁ kk (by simp)]; subst hz₁; wram_simp [ykk]
  -- `K.map (u · u⁻¹)`
  have hCA : ConjGensW.alloc N K.length = 1 + K.length + K.length * (2 * (N + 1)) := rfl
  have aPh : PermAt w v₂.mem U (SLP.eval D.2 L[k₀].2) (Fk + (N + 1) + (N + 1)) :=
    (hval'.mono_mem fun a ha => by rw [m₂ a (by omega), m₁ a ha]).mono (by omega)
  have aPhi : PermAt w v₂.mem Fk (SLP.eval D.2 L[k₀].2)⁻¹ (Fk + (N + 1) + (N + 1)) :=
    (hinv₁'.mono_mem m₂).mono (by omega)
  have aK : PermListAt w v₂.mem Kp K (Fk + (N + 1) + (N + 1)) :=
    (hK'.mono_mem fun a ha => by rw [m₂ a (by omega), m₁ a ha]).mono (by omega)
  have aFit : Fits w (Fk + (N + 1) + (N + 1) + ConjGensW.alloc N K.length) :=
    hfit.of_le (by rw [hBA]; omega)
  wram_exec [hres₂r, hF₂, v₂u, v₂ui, v₂kk]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = v₂.mem := by subst hz₃; rfl
  wram_call (ConjGensW.exec (z₃.comap s24) (N := N) (f := Fk + (N + 1) + (N + 1)) (X := K)
      (h := SLP.eval D.2 L[k₀].2)
      (by show z₃.regs gFr = Fk + (N + 1) + (N + 1); subst hz₃; wram_simp)
      (by show PermAt w z₃.mem (z₃.regs gPh) _ _; rw [em₃]; subst hz₃; wram_simp; exact aPh)
      (by show PermAt w z₃.mem (z₃.regs gPhi) _ _; rw [em₃]; subst hz₃; wram_simp; exact aPhi)
      (by show PermListAt w z₃.mem (z₃.regs gPx) K _; rw [em₃]; subst hz₃; wram_simp; exact aK)
      aFit)
    renamed (abank_injective _) with v₃ ⟨⟨hres₃, hconj₃, hfr₃, hmem₃, -, -, -⟩, hframe₃⟩
  obtain ⟨Gk, hGk⟩ : ∃ G, Fk + (N + 1) + (N + 1) + ConjGensW.alloc N K.length = G := ⟨_, rfl⟩
  have hfr₃r : v₃.regs gFr = Gk := by rw [← hGk]; exact hfr₃
  have hres₃r : v₃.regs gRes = Fk + (N + 1) + (N + 1) := hres₃
  have hconj₃' : PermListAt w v₃.mem (Fk + (N + 1) + (N + 1))
      (K.map fun s => SLP.eval D.2 L[k₀].2 * s * (SLP.eval D.2 L[k₀].2)⁻¹) Gk := by
    rw [← hfr₃r]; exact hconj₃
  have k₃ : ∀ i : Fin (96 + M), i.val < 28 → v₃.regs i = z₃.regs i :=
    fun i hi => hframe₃ i fun j => abank_ne _ j i (Or.inl hi)
  have m₃ : ∀ a < Fk + (N + 1) + (N + 1), v₃.mem a = v₂.mem a := fun a ha => by
    rw [hmem₃ a ha, em₃]
  have hmul₃ : PermAt w v₃.mem (Fk + (N + 1)) (D.1 * (SLP.eval D.2 L[k₀].2)⁻¹) Gk :=
    (hmul₂'.mono_mem m₃).mono (by omega)
  have keep : ∀ i : Fin (96 + M), i.val < 28 → i ≠ ad → i ≠ u → i ≠ ui → i ≠ rep →
      i ≠ frontier → v₃.regs i = y.regs i := by
    intro i hi h₁ h₂ h₃ h₄ h₅
    rw [k₃ i hi]; subst hz₃; wram_simp; rw [k₂ i hi]; subst hz₂; wram_simp; rw [k₁ i hi]
    subst hz₁; wram_simp
  have v₃one : v₃.regs one = 1 := (keep one (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)).trans yone
  have v₃k : v₃.regs k = k₀ := (keep k (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)).trans hk
  have v₃rep : v₃.regs rep = Fk + (N + 1) := by
    rw [k₃ rep (by simp)]; subst hz₃; wram_simp [hres₂r]
  have hGfit : Fits w (Gk + 1 + 1 + 1) := hfit.of_le (by rw [hBA]; omega)
  have hGfit1 : Fits w (Gk + 1) := hfit.of_le (by rw [hBA]; omega)
  have hGfit2 : Fits w (Gk + 1 + 1) := hfit.of_le (by rw [hBA]; omega)
  have hP2 : Fits w (k₀ + 1) := hfit.of_le (by rw [hBA]; omega)
  have hlowG : ∀ a < Fk, v₃.mem a = y.mem a := fun a ha => by
    rw [m₃ a (by omega), m₂ a (by omega), m₁ a ha]
  -- the node
  wram_exec [hres₃r, hfr₃r, v₃one, v₃rep, v₃k]
  have hGe : Gk + 1 + 1 + 1 = F + (k₀ + 1) * E := by omega
  have hnode : nodeAddr F N K.length k₀ = Gk := by
    unfold nodeAddr; rw [hE]; omega
  refine ⟨by unfold bodyTime; omega, ?_, by wram_simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; rw [hE]; exact hGe,
    fun a ha => ?_, fun k' hk' hk'' => ?_⟩
  · wram_simp; rw [keep lst (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ylst]
  · wram_simp; rw [keep rho (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yrho]
  · wram_simp; rw [keep kk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ykk]
  · wram_simp; exact v₃one
  · wram_simp; rw [keep three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      ythree]
  · wram_simp; rw [keep len (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ylen]
  · wram_simp; rw [keep f0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yf0]
  · wram_simp; rw [keep ee (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yee, hE]
  · wram_simp; rw [keep pD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ypD]
  · wram_simp; rw [keep pB (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ypB]
  · wram_simp; rw [keep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ybeta]
  · wram_simp; rw [keep half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yhalf]
  · wram_simp
    rw [hlowG a (by omega)]
    exact ymem a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | hk'
    · have c2 := ycells k' hk' hk''
      rw [yfr] at c2
      wram_simp
      refine (c2.mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hlowG a ha]
    · have e : k₀ = k' := hk'.symm
      subst e
      rw [hnode]
      show LCosetAt w _ Gk (D.1 * (SLP.eval D.2 L[k₀].2)⁻¹,
        K.map fun s => SLP.eval D.2 L[k₀].2 * s * (SLP.eval D.2 L[k₀].2)⁻¹) _
      refine ⟨?_, ?_, ?_, ?_⟩
      · wram_simp; omega
      · wram_simp
      · wram_simp
        refine (hmul₃.mono_mem fun a ha => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · wram_simp
        refine (hconj₃'.mono_mem fun a ha => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]

/-- The invariant of the pointer loop after `k₀` pointers (list node at `P`, from the memory `m₁`
and the registers of `y₁` at its start). -/
def PInv {M : ℕ} (y₁ : Data (96 + M)) (m₁ : ℕ → ℕ) (F N m P ℓ : ℕ) (k₀ : ℕ)
    (y : Data (96 + M)) : Prop :=
  y.regs dst = P + 1 ∧ y.regs len = ℓ ∧ y.regs ee = elemAlloc N m ∧
    y.regs cur = nodeAddr F N m k₀ ∧
    (∀ r : Fin (96 + M), r ≠ ad → r ≠ cur → r ≠ k → y.regs r = y₁.regs r) ∧
    (∀ k' < k₀, y.mem (P + 1 + k') = nodeAddr F N m k') ∧
    ∀ a, ¬(P + 1 ≤ a ∧ a < P + 1 + k₀) → y.mem a = m₁ a

theorem ptr_step {M w : ℕ} {y₁ : Data (96 + M)} {m₁ : ℕ → ℕ} {F N m P ℓ : ℕ}
    (hone₁ : y₁.regs one = 1) (hfit₁ : Fits w (P + 1 + ℓ)) (hfit₂ : Fits w (nodeAddr F N m ℓ))
    (y : Data (96 + M))
    (hy : PInv y₁ m₁ F N m P ℓ (y.regs k) y) (hlt : y.regs k < ℓ) :
    ∃ z, ExecWithin w ptrBody y z 4 ∧ PInv y₁ m₁ F N m P ℓ (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨k₀, hk⟩ : ∃ k₀, y.regs k = k₀ := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ydst, ylen, yee, ycur, yregs, hdone, hrest⟩ := hy
  have hmono : nodeAddr F N m (k₀ + 1) ≤ nodeAddr F N m ℓ := by
    unfold nodeAddr
    have := Nat.mul_le_mul_right (elemAlloc N m) (show k₀ + 1 ≤ ℓ by omega)
    omega
  have hsucc := nodeAddr_succ F N m k₀
  have f1 : Fits w (P + 1 + k₀) := hfit₁.of_le (by omega)
  have f2 : Fits w (nodeAddr F N m k₀ + elemAlloc N m) := hfit₂.of_le (by omega)
  have f3 : Fits w (k₀ + 1) := hfit₁.of_le (by omega)
  have hone : y.regs one = 1 := (yregs one (by simp) (by simp) (by simp)).trans hone₁
  obtain ⟨hc', -⟩ := prefix_write_step (e := nodeAddr F N m) hdone hrest
    (z := Function.update y.mem (P + 1 + k₀) (nodeAddr F N m k₀)) rfl
  unfold ptrBody
  wram_exec [ydst, hk, ycur, yee, hone]
  refine ⟨⟨by wram_simp [ydst], by wram_simp [ylen], by wram_simp [yee], by wram_simp; rw [hsucc],
    fun r h₁ h₂ h₃ => by wram_simp; exact yregs r h₁ h₂ h₃, fun k' hk' => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp; exact hc' k' hk'
  · wram_simp; exact hrest a (by omega)

set_option maxHeartbeats 1000000 in
/-- **The back on the word RAM**: the coset nodes of all branches, then the list node. -/
theorem back_exec {M w : ℕ} (y : Data (96 + M)) {N F : ℕ} {D : LCoset N}
    {L : List (Finset (Fin N) × SLP)} {K : List (Equiv.Perm (Fin N))} {Q R Kp : ℕ}
    (hF : y.regs frontier = F) (hlst : y.regs lst = Q) (hrho : y.regs rho = R)
    (hkk : y.regs kk = Kp) (hone : y.regs one = 1) (hthree : y.regs three = 3)
    (hn : y.regs nreg = N)
    (hL : ActListAt vsetRep w y.mem Q D.2 L F) (hR : PermAt w y.mem R D.1 F)
    (hK : PermListAt w y.mem Kp K F) (hfit : Fits w (F + backAlloc N K.length L.length)) :
    ∃ z, ExecWithin w back y z (backTime N K.length L.length) ∧ F ≤ z.regs res ∧
      LCosetListAt w z.mem (z.regs res) (L.map (branchOf D K)) (z.regs frontier) ∧
      z.regs frontier = F + L.length * elemAlloc N K.length + 1 + L.length ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      z.regs pD = y.regs pD ∧ z.regs pB = y.regs pB ∧ z.regs beta = y.regs beta ∧
      z.regs half = y.regs half := by
  obtain ⟨E, hE⟩ : ∃ E, elemAlloc N K.length = E := ⟨_, rfl⟩
  have hBA : backAlloc N K.length L.length = (L.length + 1) * E + L.length + 1 := by
    rw [← hE]; rfl
  have hl1 : (L.length + 1) * E = L.length * E + E := Nat.succ_mul _ _
  have hEe : E = 2 * (N + 1) + (1 + K.length + K.length * (2 * (N + 1))) + 3 := by
    rw [← hE]; rfl
  have hCA : ConjGensW.alloc N K.length = 1 + K.length + K.length * (2 * (N + 1)) := rfl
  have hQf := hL.1
  have hQlen : y.mem Q = L.length := hL.2.1
  have hKlen : y.mem Kp = K.length := hK.2.1
  have hKf := hK.1
  have f1 : Fits w (N + 1) := hfit.of_le (by omega)
  have f2 : Fits w (N + 1 + (N + 1)) := hfit.of_le (by omega)
  have f3 : Fits w (K.length * (N + 1 + (N + 1))) := hfit.of_le (by
    have : K.length * (N + 1 + (N + 1)) = K.length * (2 * (N + 1)) := by ring
    omega)
  have f4 : Fits w (K.length * (N + 1 + (N + 1)) + K.length) := hfit.of_le (by
    have : K.length * (N + 1 + (N + 1)) = K.length * (2 * (N + 1)) := by ring
    omega)
  have f5 : Fits w (K.length * (N + 1 + (N + 1)) + K.length + 1) := hfit.of_le (by
    have : K.length * (N + 1 + (N + 1)) = K.length * (2 * (N + 1)) := by ring
    omega)
  have f6 : Fits w (K.length * (N + 1 + (N + 1)) + K.length + 1 + (N + 1 + (N + 1))) :=
    hfit.of_le (by
      have : K.length * (N + 1 + (N + 1)) = K.length * (2 * (N + 1)) := by ring
      omega)
  have hEv : K.length * (N + 1 + (N + 1)) + K.length + 1 + (N + 1 + (N + 1)) + 3 = E := by
    have : K.length * (N + 1 + (N + 1)) = K.length * (2 * (N + 1)) := by ring
    omega
  have f7 : Fits w E := hfit.of_le (by omega)
  unfold back
  wram_exec [hlst, hQlen, hF, hkk, hKlen, hn, hone, hthree]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hI₁ : BInv w y y₁.mem D L K Q R Kp F (y₁.regs k) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp [hlst], by wram_simp [hrho], by wram_simp [hkk], by wram_simp [hone],
      by wram_simp [hthree], by wram_simp, by wram_simp, ?_, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp; omega, fun a _ => rfl,
      fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
    wram_simp
    rw [hE, ← hEv]
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := k) (limit := len) (body := body)
    (BInv w y y₁.mem D L K Q R Kp F) (fun z hz => hz.2.2.2.2.2.1)
    (body_step (by rw [em₁]; exact hL) (by rw [em₁]; exact hR) (by rw [em₁]; exact hK) hfit)
    (by omega) hI₁
  rw [hy₁k, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨-, -, -, y₂one, y₂three, y₂len, y₂f0, y₂ee, y₂pD, y₂pB, y₂beta, y₂half, y₂fr, y₂mem,
    y₂cells⟩ := hI₂
  rw [hE] at y₂fr y₂ee
  obtain ⟨P, hP⟩ : ∃ P, F + L.length * E = P := ⟨_, rfl⟩
  rw [hP] at y₂fr
  rw [y₂fr] at y₂cells
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (P + 1 + L.length) := hfit.of_le (by omega)
  have fFE : Fits w (F + E) := hfit.of_le (by omega)
  have hn0 : nodeAddr F N K.length 0 = F + E - 3 := by
    unfold nodeAddr; rw [hE]; omega
  wram_exec [y₂fr, y₂len, y₂one, y₂f0, y₂ee, y₂three]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃k : y₃.regs k = 0 := by subst hy₃; wram_simp
  have hP₃ : PInv y₃ y₃.mem F N K.length P L.length (y₃.regs k) y₃ := by
    rw [hy₃k]
    subst hy₃
    refine ⟨by wram_simp, by wram_simp [y₂len], by wram_simp [y₂ee, hE], ?_, fun r _ _ _ => rfl,
      fun k' hk' => absurd hk' (Nat.not_lt_zero _), fun a _ => rfl⟩
    wram_simp
    rw [hn0]
  have hnN : nodeAddr F N K.length L.length ≤ P + E := by
    unfold nodeAddr; rw [hE]; omega
  obtain ⟨y₄, hy₄, ⟨-, -, -, -, y₄regs, hptrs, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := len) (body := ptrBody) (N := L.length) (T := 4)
      (PInv y₃ y₃.mem F N K.length P L.length) (fun z hz => hz.2.1)
      (ptr_step (by subst hy₃; wram_simp [y₂one]) (hfit.of_le (by omega)) (hfit.of_le (by omega)))
      (by omega) hP₃
  rw [hy₃k, Nat.sub_zero] at hy₄
  have hm₃ : ∀ a, a ≠ P → y₃.mem a = y₂.mem a := by
    intro a ha; subst hy₃; wram_simp [ha]
  have hm₃P : y₃.mem P = L.length := by subst hy₃; wram_simp [y₂len]
  have r₄ : ∀ r : Fin (96 + M), r ≠ ad → r ≠ cur → r ≠ k → y₄.regs r = y₃.regs r := y₄regs
  have y₄res : y₄.regs res = P := by
    rw [r₄ res (by simp) (by simp) (by simp)]; subst hy₃; wram_simp
  have y₄fr : y₄.regs frontier = P + 1 + L.length := by
    rw [r₄ frontier (by simp) (by simp) (by simp)]; subst hy₃; wram_simp
  have y₄pD : y₄.regs pD = y.regs pD := by
    rw [r₄ pD (by simp) (by simp) (by simp)]; subst hy₃; wram_simp [y₂pD]
  have y₄pB : y₄.regs pB = y.regs pB := by
    rw [r₄ pB (by simp) (by simp) (by simp)]; subst hy₃; wram_simp [y₂pB]
  have y₄beta : y₄.regs beta = y.regs beta := by
    rw [r₄ beta (by simp) (by simp) (by simp)]; subst hy₃; wram_simp [y₂beta]
  have y₄half : y₄.regs half = y.regs half := by
    rw [r₄ half (by simp) (by simp) (by simp)]; subst hy₃; wram_simp [y₂half]
  have hlow₄ : ∀ a < P, y₄.mem a = y₂.mem a := fun a ha => by
    rw [hrest a (by omega), hm₃ a (by omega)]
  refine WP.of_execWithin hy₄ ?_
  refine ⟨by unfold backTime; omega, by rw [y₄res]; omega, ?_, by rw [y₄fr, hE]; omega,
    fun a ha => by rw [hlow₄ a (by omega), y₂mem a ha, em₁], y₄pD, y₄pB, y₄beta, y₄half⟩
  rw [y₄res, y₄fr]
  refine ⟨by simp, by rw [hrest P (by omega), hm₃P, List.length_map], fun k' hk' => ?_⟩
  rw [List.length_map] at hk'
  rw [hptrs k' hk', List.getElem_map]
  exact ((y₂cells k' hk' hk').mono_mem hlow₄).mono (by omega)

set_option maxHeartbeats 1000000 in
/-- **The branches on the word RAM** (refines `branches`). With a labeling coset `D` at `pD`
(`LCosetAt`, degree `N`) and a set of labels `B` at `pB` (`VSetAt`) below the frontier `f`,
`radix w` in `beta`, `w / 2` in `half`, and `f + alloc C N |D.2| ℓ` fitting a word for the orbit
length `ℓ = |subsetOrbit D.2 ρ⁻¹(B)|`, the program writes `branches O D B` (`LCosetListAt`) at the
address in `res` (at least `f`), within `time C N |D.2| ℓ` instructions. The frontier ends in
`[f, f + alloc C N |D.2| ℓ]`; memory below `f` and the input registers are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (96 + pk C)) {N f : ℕ}
    {D : LCoset N} {B : Finset (Fin N)} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hD : LCosetAt w x.mem (x.regs pD) D f) (hB : VSetAt w x.mem (x.regs pB) B f)
    (hfit : Fits w (f + alloc C N D.2.length
      (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length)) :
    ∃ y, ExecWithin w (program C) x y
        (time C N D.2.length (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length) ∧
      f ≤ y.regs res ∧ LCosetListAt w y.mem (y.regs res) (branches O D B) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C N D.2.length
        (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pD = x.regs pD ∧ y.regs pB = x.regs pB ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hbr : branches O D B = (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).map
      (branchOf D (subsetStabGens O D.2 (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)))) := rfl
  rw [hbr]
  have hal : ∀ ℓ, alloc C N D.2.length ℓ = frontAlloc C N D.2.length ℓ + backAlloc N (N * N) ℓ :=
    fun _ => rfl
  have htm : ∀ ℓ, time C N D.2.length ℓ = frontTime C N D.2.length ℓ + backTime N (N * N) ℓ :=
    fun _ => rfl
  rw [hal] at hfit ⊢
  rw [htm]
  obtain ⟨y₁, hy₁, ⟨horb, hstab, hrho, hlo, hhi, hmem, hpD, hpB, hbeta₁, hhalf₁, hone,
    hthree, hnreg⟩⟩ := front_exec C hw x hf hbeta hhalf hD hB (hfit.of_le (by omega))
  generalize hLg : subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding) = L at horb hstab hhi hy₁ hfit ⊢
  have hK : (subsetStabGens O D.2 L).length ≤ N * N := length_prune_le_mul O _
  have hEA : elemAlloc N (subsetStabGens O D.2 L).length ≤ elemAlloc N (N * N) := by
    unfold elemAlloc ConjGensW.alloc
    have := Nat.mul_le_mul_right (2 * (N + 1)) hK
    omega
  have hBA : backAlloc N (subsetStabGens O D.2 L).length L.length ≤
      backAlloc N (N * N) L.length := by
    unfold backAlloc
    have := Nat.mul_le_mul_left (L.length + 1) hEA
    omega
  have hb1 : L.length * elemAlloc N (subsetStabGens O D.2 L).length + 1 + L.length ≤
      backAlloc N (subsetStabGens O D.2 L).length L.length := by
    unfold backAlloc
    have : (L.length + 1) * elemAlloc N (subsetStabGens O D.2 L).length =
        L.length * elemAlloc N (subsetStabGens O D.2 L).length +
          elemAlloc N (subsetStabGens O D.2 L).length := Nat.succ_mul _ _
    omega
  have hBT : backTime N (subsetStabGens O D.2 L).length L.length ≤
      backTime N (N * N) L.length := by
    unfold backTime bodyTime ConjGensW.time
    have := Nat.mul_le_mul_right (18 * N + 40) hK
    have : L.length * (PermInv.time N + PermMul.time N +
        ((subsetStabGens O D.2 L).length * (18 * N + 40) + 12) + 40 + 2) ≤
        L.length * (PermInv.time N + PermMul.time N + (N * N * (18 * N + 40) + 12) + 40 + 2) :=
      Nat.mul_le_mul_left L.length (by omega)
    omega
  obtain ⟨z, hz, hres, hout, hfr, hmem₂, hpD₂, hpB₂, hbeta₂, hhalf₂⟩ :=
    back_exec y₁ (N := N) (F := y₁.regs frontier) (D := D) rfl rfl rfl rfl hone hthree hnreg
      horb (hrho.mono hlo) hstab (hfit.of_le (by omega))
  refine ⟨z, (hy₁.seq hz).mono (by omega), by omega, hout, by omega, by omega,
    fun a ha => by rw [hmem₂ a (by omega), hmem a ha], by rw [hpD₂, hpD], by rw [hpB₂, hpB],
    by rw [hbeta₂, hbeta₁, hbeta], by rw [hhalf₂, hhalf₁, hhalf]⟩

/-- `BranchesW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (g : Fin (96 + pk C) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {D : LCoset N}
    {B : Finset (Fin N)} (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hD : LCosetAt w x.mem (x.regs (g pD)) D f)
    (hB : VSetAt w x.mem (x.regs (g pB)) B f)
    (hfit : Fits w (f + alloc C N D.2.length
      (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length)) :
    ∃ y, ExecWithin w ((program C).rename g) x y
        (time C N D.2.length (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length) ∧
      f ≤ y.regs (g res) ∧
      LCosetListAt w y.mem (y.regs (g res)) (branches O D B) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc C N D.2.length
        (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pD) = x.regs (g pD) ∧
      y.regs (g pB) = x.regs (g pB) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hbeta hhalf hD hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end BranchesW

end ShortestVectorLIP.WordRAM.SW19W
