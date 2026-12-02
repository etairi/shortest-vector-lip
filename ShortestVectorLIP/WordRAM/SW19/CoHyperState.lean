import ShortestVectorLIP.WordRAM.SW19.CoHyperSplit
import ShortestVectorLIP.WordRAM.SW19.CoHyper
import ShortestVectorLIP.WordRAM.SW19.CoSetClasses3

/-!
# [SW19, Lemma 12] on the word RAM: the states of CL_Hyper and its registers (M9, W4)

The representation `hyperStateAt O : MemRep HyperSt` of the states of the coroutine `hyperCo O`
of CL_Hyper (`WordRAM/SW19/CoHyper.lean`), and the register file of its two transitions. It proves
no numbered statement of [SW19] or of the paper.

## Frames (cell 0 is the procedure `3`, cell 1 the kind)

* `final N`: `[3, 0, N]`;
* `iterInt N rest`: `[3, 1, N, →chain, |rest|]`, the chain `[→T, →next]` of `rest`
  (`MatchChainAt`), with `|rest|` below the bound (a word);
* `iterHyp N rest`: `[3, 2, N, →chain, |rest|]`, the chain `[→x, →next]` of `rest` with `x` a
  `HyperInstAt` record (`HyperInstChainAt`);
* `branch st`: the frame of the branch loop with procedure `3` and kind `3`
  (`branchRankRep O 3 3 3`);
* `bund N D A₁ A₂ bs j acc`: `[3, 4, N, →D, →A₁, →A₂, →bs, j, →acc]`, the bundles `bs` as a list
  of hypergraphs (`HyperListListAt`, all nonempty), `j < |bs|`, the answers `acc` of the bundles
  before `j`, most recent first (`MatchChainAt`, `|acc| = j`).

## Registers (`7 + (41 + bkH C)`)

The seven roles of `ProcTrans`, the own registers `7, …, 47`, and one shared bank at `48 + j` for
every subroutine (`AnsGetW`, `HyperSplitW`, `MinOrbitW`, `HalfW`, `BranchesW`, `BranchStartW`,
`BranchResumeW`, `LiftLabelW`, `BundlesW`, `OrdClassesW`, `HyperEmbW`, `SerW`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### Chains of instances and lists of hypergraphs -/

section Layouts

/-- **A chain of CL_Hyper instances** at `q`: two-cell nodes `[→x, →next]` with `x` a
`HyperInstAt` record, all below `f`. -/
def HyperInstChainAt (w : ℕ) (m : ℕ → ℕ) {N : ℕ} : ℕ → List (HyperInst N) → ℕ → Prop
  | _, [], _ => True
  | q, x :: rest, f => q + 1 < f ∧ HyperInstAt w m (m q) x f ∧
      HyperInstChainAt w m (m (q + 1)) rest f

/-- **A list of hypergraphs** at `q`: the length at `q`, a pointer to the hypergraph `L[k]`
(`HyperListAt`) at `q + 1 + k`, all below `f`. -/
def HyperListListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ}
    (L : List (List (LCoset N × Finset (Fin N)))) (f : ℕ) : Prop :=
  q + 1 + L.length ≤ f ∧ m q = L.length ∧
    ∀ k (hk : k < L.length), HyperListAt w m (m (q + 1 + k)) L[k] f

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **Frame.** A chain of instances below `f` stays valid when memory below `f` is unchanged. -/
theorem HyperInstChainAt.mono_mem {q f : ℕ} {l : List (HyperInst N)}
    (h : HyperInstChainAt w m q l f) (hm : ∀ a < f, m' a = m a) : HyperInstChainAt w m' q l f := by
  induction l generalizing q with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨hq, hx, hr⟩ := h
    refine ⟨hq, ?_, ?_⟩
    · rw [hm q (by omega)]
      exact hx.mono_mem hm
    · rw [hm (q + 1) hq]
      exact ih hr

/-- Raising the bound keeps a chain of instances valid. -/
theorem HyperInstChainAt.mono {q f f' : ℕ} {l : List (HyperInst N)}
    (h : HyperInstChainAt w m q l f) (hf : f ≤ f') : HyperInstChainAt w m q l f' := by
  induction l generalizing q with
  | nil => trivial
  | cons x rest ih => exact ⟨by have := h.1; omega, h.2.1.mono hf, ih h.2.2⟩

/-- **Frame.** A list of hypergraphs below `f` stays valid when memory below `f` is unchanged. -/
theorem HyperListListAt.mono_mem {q f : ℕ} {L : List (List (LCoset N × Finset (Fin N)))}
    (h : HyperListListAt w m q L f) (hm : ∀ a < f, m' a = m a) : HyperListListAt w m' q L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hL k hk).mono_mem hm

/-- Raising the bound keeps a list of hypergraphs valid. -/
theorem HyperListListAt.mono {q f f' : ℕ} {L : List (List (LCoset N × Finset (Fin N)))}
    (h : HyperListListAt w m q L f) (hf : f ≤ f') : HyperListListAt w m q L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

end Layouts

/-! ### The states of CL_Hyper in memory -/

section State

/-- **A state of CL_Hyper** at `p` (see the module docstring for the frames). -/
def HyperFrameAt (O : MembershipOracle) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) : HyperSt → ℕ → Prop
  | .final N, f => p + 2 < f ∧ m p = 3 ∧ m (p + 1) = 0 ∧ m (p + 2) = N
  | .iterInt N rest, f => p + 4 < f ∧ m p = 3 ∧ m (p + 1) = 1 ∧ m (p + 2) = N ∧
      MatchChainAt w m (m (p + 3)) rest f ∧ m (p + 4) = rest.length ∧ rest.length < f
  | .iterHyp N rest, f => p + 4 < f ∧ m p = 3 ∧ m (p + 1) = 2 ∧ m (p + 2) = N ∧
      HyperInstChainAt w m (m (p + 3)) rest f ∧ m (p + 4) = rest.length ∧ rest.length < f
  | .branch st, f => (branchRankRep O 3 3 3).At w m p st f
  | .bund N D A₁ A₂ bs j acc, f => p + 8 < f ∧ m p = 3 ∧ m (p + 1) = 4 ∧ m (p + 2) = N ∧
      LCosetAt w m (m (p + 3)) D f ∧ VSetAt w m (m (p + 4)) A₁ f ∧ VSetAt w m (m (p + 5)) A₂ f ∧
      HyperListListAt w m (m (p + 6)) bs f ∧ m (p + 7) = j ∧ j < bs.length ∧
      (∀ b ∈ bs, b ≠ []) ∧ MatchChainAt w m (m (p + 8)) acc f ∧ acc.length = j

variable {O : MembershipOracle} {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ}

/-- **Frame.** A state below `f` stays valid when memory below `f` is unchanged. -/
theorem HyperFrameAt.mono_mem {s : HyperSt} (h : HyperFrameAt O w m p s f)
    (hm : ∀ a < f, m' a = m a) : HyperFrameAt O w m' p s f := by
  cases s with
  | final N =>
    obtain ⟨hp, h0, h1, h2⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) hp, h2]⟩
  | iterInt N rest =>
    obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], ?_, by rw [hm (p + 4) hp, h4], h5⟩
    rw [hm (p + 3) (by omega)]
    exact h3.mono_mem hm
  | iterHyp N rest =>
    obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], ?_, by rw [hm (p + 4) hp, h4], h5⟩
    rw [hm (p + 3) (by omega)]
    exact h3.mono_mem hm
  | branch st => exact (branchRankRep O 3 3 3).mono_mem h hm
  | bund N D A₁ A₂ bs j acc =>
    obtain ⟨hp, h0, h1, h2, hD, hA₁, hA₂, hbs, hj, hjlt, hne, hacc, hlen⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], ?_, ?_, ?_, ?_, by rw [hm (p + 7) (by omega), hj], hjlt,
      hne, ?_, hlen⟩
    · rw [hm (p + 3) (by omega)]; exact hD.mono_mem hm
    · rw [hm (p + 4) (by omega)]; exact hA₁.mono_mem hm
    · rw [hm (p + 5) (by omega)]; exact hA₂.mono_mem hm
    · rw [hm (p + 6) (by omega)]; exact hbs.mono_mem hm
    · rw [hm (p + 8) hp]; exact hacc.mono_mem hm

/-- Raising the bound keeps a state valid. -/
theorem HyperFrameAt.mono {s : HyperSt} (h : HyperFrameAt O w m p s f) {f' : ℕ} (hf : f ≤ f') :
    HyperFrameAt O w m p s f' := by
  cases s with
  | final N => exact ⟨by have := h.1; omega, h.2⟩
  | iterInt N rest =>
    exact ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.mono hf,
      h.2.2.2.2.2.1, by have := h.2.2.2.2.2.2; omega⟩
  | iterHyp N rest =>
    exact ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.mono hf,
      h.2.2.2.2.2.1, by have := h.2.2.2.2.2.2; omega⟩
  | branch st => exact (branchRankRep O 3 3 3).mono h hf
  | bund N D A₁ A₂ bs j acc =>
    obtain ⟨hp, h0, h1, h2, hD, hA₁, hA₂, hbs, hj, hjlt, hne, hacc, hlen⟩ := h
    exact ⟨by omega, h0, h1, h2, hD.mono hf, hA₁.mono hf, hA₂.mono hf, hbs.mono hf, hj, hjlt, hne,
      hacc.mono hf, hlen⟩

/-- **The states of CL_Hyper** as a memory representation. -/
def hyperStateAt (O : MembershipOracle) : MemRep HyperSt :=
  ⟨HyperFrameAt O, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

/-- The first cell of a state record is the procedure `3`. -/
theorem hyperStateAt_tag {s : HyperSt} (h : (hyperStateAt O).At w m p s f) : p < f ∧ m p = 3 := by
  cases s with
  | final N => exact ⟨by have := h.1; omega, h.2.1⟩
  | iterInt N rest => exact ⟨by have := h.1; omega, h.2.1⟩
  | iterHyp N rest => exact ⟨by have := h.1; omega, h.2.1⟩
  | branch st => exact ⟨by have := h.1.1; omega, h.1.2.1⟩
  | bund N D A₁ A₂ bs j acc => exact ⟨by have := h.1; omega, h.2.1⟩

/-- The kind cell of a state record. -/
def hyperKind : HyperSt → ℕ
  | .final _ => 0
  | .iterInt _ _ => 1
  | .iterHyp _ _ => 2
  | .branch _ => 3
  | .bund _ _ _ _ _ _ _ => 4

/-- The second cell of a state record is its kind. -/
theorem hyperStateAt_kind {s : HyperSt} (h : (hyperStateAt O).At w m p s f) :
    p + 1 < f ∧ m (p + 1) = hyperKind s := by
  cases s with
  | final N => exact ⟨by have := h.1; omega, h.2.2.1⟩
  | iterInt N rest => exact ⟨by have := h.1; omega, h.2.2.1⟩
  | iterHyp N rest => exact ⟨by have := h.1; omega, h.2.2.1⟩
  | branch st => exact ⟨by have := h.1.1; omega, h.1.2.2.1⟩
  | bund N D A₁ A₂ bs j acc => exact ⟨by have := h.1; omega, h.2.2.1⟩

end State

/-! ### The registers -/

namespace HyperW

variable {O : MembershipOracle}

/-- The registers of the shared bank. -/
abbrev bkH (C : MembershipCode O) : ℕ :=
  300 + LiftLabelW.bk C + BranchesW.pk C + (40 + BranchResumeW.bkB C hyperObjW) + SerTrans.rT C

/-- The degree `N`. -/
abbrev rN {M : ℕ} : Fin (7 + (41 + M)) := ⟨7, by omega⟩
/-- The instance record (start) or a record pointer. -/
abbrev rX {M : ℕ} : Fin (7 + (41 + M)) := ⟨8, by omega⟩
/-- The allowed labelings `Δρ`. -/
abbrev rD {M : ℕ} : Fin (7 + (41 + M)) := ⟨9, by omega⟩
/-- The hypergraph `K`. -/
abbrev rK {M : ℕ} : Fin (7 + (41 + M)) := ⟨10, by omega⟩
/-- The focus `A`. -/
abbrev rA {M : ℕ} : Fin (7 + (41 + M)) := ⟨11, by omega⟩
/-- Address scratch. -/
abbrev rt {M : ℕ} : Fin (7 + (41 + M)) := ⟨12, by omega⟩
/-- Value scratch. -/
abbrev ru {M : ℕ} : Fin (7 + (41 + M)) := ⟨13, by omega⟩
/-- Constant one. -/
abbrev rone {M : ℕ} : Fin (7 + (41 + M)) := ⟨14, by omega⟩
/-- Constant zero. -/
abbrev rzero {M : ℕ} : Fin (7 + (41 + M)) := ⟨15, by omega⟩
/-- Constant two. -/
abbrev rtwo {M : ℕ} : Fin (7 + (41 + M)) := ⟨16, by omega⟩
/-- Constant three. -/
abbrev rthree {M : ℕ} : Fin (7 + (41 + M)) := ⟨17, by omega⟩
/-- Constant four. -/
abbrev rfour {M : ℕ} : Fin (7 + (41 + M)) := ⟨18, by omega⟩
/-- `|K|`. -/
abbrev rtK {M : ℕ} : Fin (7 + (41 + M)) := ⟨19, by omega⟩
/-- A count. -/
abbrev rcnt {M : ℕ} : Fin (7 + (41 + M)) := ⟨20, by omega⟩
/-- The orbit `A₁`. -/
abbrev rA1 {M : ℕ} : Fin (7 + (41 + M)) := ⟨21, by omega⟩
/-- The rest `A₂`. -/
abbrev rA2 {M : ℕ} : Fin (7 + (41 + M)) := ⟨22, by omega⟩
/-- The canonical half. -/
abbrev rH {M : ℕ} : Fin (7 + (41 + M)) := ⟨23, by omega⟩
/-- The branches. -/
abbrev rB {M : ℕ} : Fin (7 + (41 + M)) := ⟨24, by omega⟩
/-- The request record. -/
abbrev rq {M : ℕ} : Fin (7 + (41 + M)) := ⟨25, by omega⟩
/-- The state record. -/
abbrev rfr {M : ℕ} : Fin (7 + (41 + M)) := ⟨26, by omega⟩
/-- The kind of a state. -/
abbrev rkd {M : ℕ} : Fin (7 + (41 + M)) := ⟨27, by omega⟩
/-- The answer read. -/
abbrev rlam {M : ℕ} : Fin (7 + (41 + M)) := ⟨28, by omega⟩
/-- A chain. -/
abbrev rch {M : ℕ} : Fin (7 + (41 + M)) := ⟨29, by omega⟩
/-- A length. -/
abbrev rlen {M : ℕ} : Fin (7 + (41 + M)) := ⟨30, by omega⟩
/-- Loop index. -/
abbrev rk {M : ℕ} : Fin (7 + (41 + M)) := ⟨31, by omega⟩
/-- A cursor. -/
abbrev rcur {M : ℕ} : Fin (7 + (41 + M)) := ⟨32, by omega⟩
/-- A node. -/
abbrev rnode {M : ℕ} : Fin (7 + (41 + M)) := ⟨33, by omega⟩
/-- The bundles or the classes. -/
abbrev rL {M : ℕ} : Fin (7 + (41 + M)) := ⟨34, by omega⟩
/-- The number of bundles or classes. -/
abbrev rs {M : ℕ} : Fin (7 + (41 + M)) := ⟨35, by omega⟩
/-- The keys. -/
abbrev rKs {M : ℕ} : Fin (7 + (41 + M)) := ⟨36, by omega⟩
/-- An index. -/
abbrev rj {M : ℕ} : Fin (7 + (41 + M)) := ⟨37, by omega⟩
/-- A next pointer. -/
abbrev rnx {M : ℕ} : Fin (7 + (41 + M)) := ⟨38, by omega⟩
/-- A value. -/
abbrev rv {M : ℕ} : Fin (7 + (41 + M)) := ⟨39, by omega⟩
/-- The wanted flag of a pass. -/
abbrev rwant {M : ℕ} : Fin (7 + (41 + M)) := ⟨40, by omega⟩
/-- A destination. -/
abbrev rdst {M : ℕ} : Fin (7 + (41 + M)) := ⟨41, by omega⟩
/-- The entries. -/
abbrev rE {M : ℕ} : Fin (7 + (41 + M)) := ⟨42, by omega⟩
/-- A key. -/
abbrev rkap {M : ℕ} : Fin (7 + (41 + M)) := ⟨43, by omega⟩
/-- Spare register. -/
abbrev rp1 {M : ℕ} : Fin (7 + (41 + M)) := ⟨44, by omega⟩
/-- Spare register. -/
abbrev rp2 {M : ℕ} : Fin (7 + (41 + M)) := ⟨45, by omega⟩
/-- Spare register. -/
abbrev rp3 {M : ℕ} : Fin (7 + (41 + M)) := ⟨46, by omega⟩
/-- Spare register. -/
abbrev rp4 {M : ℕ} : Fin (7 + (41 + M)) := ⟨47, by omega⟩

section Banks

variable (C : MembershipCode O)

/-- The shared bank: register `j` of a routine with at most `bkH C` registers is register
`48 + j` (the routines run one after the other). -/
def abank {kk : ℕ} (hk : kk ≤ bkH C) (j : Fin kk) : Fin (7 + (41 + bkH C)) :=
  ⟨48 + j.val, by have := j.2; omega⟩

theorem abank_injective {kk : ℕ} (hk : kk ≤ bkH C) : (abank C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abank] at this; exact Fin.ext (by omega)

theorem abank_ne {kk : ℕ} (hk : kk ≤ bkH C) (j : Fin kk) (r : Fin (7 + (41 + bkH C)))
    (hr : r.val < 48) : abank C hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [abank] at this; omega

theorem le_24 : 24 ≤ bkH C := by unfold bkH; omega
theorem le_28 : 28 ≤ bkH C := by unfold bkH; omega
theorem le_30 : 30 ≤ bkH C := by unfold bkH; omega
theorem le_40 : 40 ≤ bkH C := by unfold bkH; omega
theorem le_60 : 60 ≤ bkH C := by unfold bkH; omega
theorem le_80 : 80 ≤ bkH C := by unfold bkH; omega
theorem le_82 : 82 ≤ bkH C := by unfold bkH; omega
theorem le_br : 96 + BranchesW.pk C ≤ bkH C := by unfold bkH; omega
theorem le_rs : 40 + BranchResumeW.bkB C hyperObjW ≤ bkH C := by unfold bkH; omega
theorem le_ll : 26 + LiftLabelW.bk C ≤ bkH C := by unfold bkH; omega
theorem le_se : 14 + SerTrans.rT C ≤ bkH C := by unfold bkH; omega

/-- `HyperSplitW` in the bank. -/
abbrev b24 : Fin 24 → Fin (7 + (41 + bkH C)) := abank C (le_24 C)
/-- `AnsGetW` in the bank. -/
abbrev b28 : Fin 28 → Fin (7 + (41 + bkH C)) := abank C (le_28 C)
/-- `HalfW` in the bank. -/
abbrev b30 : Fin 30 → Fin (7 + (41 + bkH C)) := abank C (le_30 C)
/-- `BranchStartW` in the bank. -/
abbrev b40 : Fin 40 → Fin (7 + (41 + bkH C)) := abank C (le_40 C)
/-- `HyperEmbW` in the bank. -/
abbrev b60 : Fin 60 → Fin (7 + (41 + bkH C)) := abank C (le_60 C)
/-- `BundlesW`, `OrdClassesW` in the bank. -/
abbrev b80 : Fin 80 → Fin (7 + (41 + bkH C)) := abank C (le_80 C)
/-- `MinOrbitW` in the bank. -/
abbrev b82 : Fin 82 → Fin (7 + (41 + bkH C)) := abank C (le_82 C)
/-- `BranchesW` in the bank. -/
abbrev bbr : Fin (96 + BranchesW.pk C) → Fin (7 + (41 + bkH C)) := abank C (le_br C)
/-- `BranchResumeW` in the bank. -/
abbrev brs : Fin (40 + BranchResumeW.bkB C hyperObjW) → Fin (7 + (41 + bkH C)) :=
  abank C (le_rs C)
/-- `LiftLabelW` in the bank. -/
abbrev bll : Fin (26 + LiftLabelW.bk C) → Fin (7 + (41 + bkH C)) := abank C (le_ll C)
/-- `SerW` in the bank. -/
abbrev bse : Fin (14 + SerTrans.rT C) → Fin (7 + (41 + bkH C)) := abank C (le_se C)

end Banks

section Roles

variable {C : MembershipCode O}

/-- `HyperSplitW.pX` in the bank. -/
abbrev xPx : Fin (7 + (41 + bkH C)) := b24 C HyperSplitW.pX
/-- `HyperSplitW.pY` in the bank. -/
abbrev xPy : Fin (7 + (41 + bkH C)) := b24 C HyperSplitW.pY
/-- `HyperSplitW.frontier` in the bank. -/
abbrev xFr : Fin (7 + (41 + bkH C)) := b24 C HyperSplitW.frontier
/-- `HyperSplitW.res1` in the bank. -/
abbrev xR1 : Fin (7 + (41 + bkH C)) := b24 C HyperSplitW.res1
/-- `HyperSplitW.res2` in the bank. -/
abbrev xR2 : Fin (7 + (41 + bkH C)) := b24 C HyperSplitW.res2
/-- `HyperSplitW.c1` in the bank. -/
abbrev xC1 : Fin (7 + (41 + bkH C)) := b24 C HyperSplitW.c1
/-- `HyperSplitW.c2` in the bank. -/
abbrev xC2 : Fin (7 + (41 + bkH C)) := b24 C HyperSplitW.c2
/-- `HyperSplitW.c3` in the bank. -/
abbrev xC3 : Fin (7 + (41 + bkH C)) := b24 C HyperSplitW.c3
/-- `AnsGetW.pa` in the bank. -/
abbrev gPa : Fin (7 + (41 + bkH C)) := b28 C AnsGetW.pa
/-- `AnsGetW.nd` in the bank. -/
abbrev gNd : Fin (7 + (41 + bkH C)) := b28 C AnsGetW.nd
/-- `AnsGetW.frontier` in the bank. -/
abbrev gFr : Fin (7 + (41 + bkH C)) := b28 C AnsGetW.frontier
/-- `AnsGetW.res` in the bank. -/
abbrev gRes : Fin (7 + (41 + bkH C)) := b28 C AnsGetW.res
/-- `MinOrbitW.pD` in the bank. -/
abbrev oPd : Fin (7 + (41 + bkH C)) := b82 C MinOrbitW.pD
/-- `MinOrbitW.pA` in the bank. -/
abbrev oPa : Fin (7 + (41 + bkH C)) := b82 C MinOrbitW.pA
/-- `MinOrbitW.frontier` in the bank. -/
abbrev oFr : Fin (7 + (41 + bkH C)) := b82 C MinOrbitW.frontier
/-- `MinOrbitW.res` in the bank. -/
abbrev oRes : Fin (7 + (41 + bkH C)) := b82 C MinOrbitW.res
/-- `HalfW.pD` in the bank. -/
abbrev hPd : Fin (7 + (41 + bkH C)) := b30 C HalfW.pD
/-- `HalfW.pA` in the bank. -/
abbrev hPa : Fin (7 + (41 + bkH C)) := b30 C HalfW.pA
/-- `HalfW.frontier` in the bank. -/
abbrev hFr : Fin (7 + (41 + bkH C)) := b30 C HalfW.frontier
/-- `HalfW.res` in the bank. -/
abbrev hRes : Fin (7 + (41 + bkH C)) := b30 C HalfW.res
/-- `BranchesW.pD` in the bank. -/
abbrev bPd : Fin (7 + (41 + bkH C)) := bbr C BranchesW.pD
/-- `BranchesW.pB` in the bank. -/
abbrev bPb : Fin (7 + (41 + bkH C)) := bbr C BranchesW.pB
/-- `BranchesW.beta` in the bank. -/
abbrev bBeta : Fin (7 + (41 + bkH C)) := bbr C BranchesW.beta
/-- `BranchesW.half` in the bank. -/
abbrev bHalf : Fin (7 + (41 + bkH C)) := bbr C BranchesW.half
/-- `BranchesW.frontier` in the bank. -/
abbrev bFr : Fin (7 + (41 + bkH C)) := bbr C BranchesW.frontier
/-- `BranchesW.res` in the bank. -/
abbrev bRs : Fin (7 + (41 + bkH C)) := bbr C BranchesW.res
/-- `BranchStartW.pq` in the bank. -/
abbrev sPq : Fin (7 + (41 + bkH C)) := b40 C BranchStartW.pq
/-- `BranchStartW.pbs` in the bank. -/
abbrev sPbs : Fin (7 + (41 + bkH C)) := b40 C BranchStartW.pbs
/-- `BranchStartW.dg` in the bank. -/
abbrev sDg : Fin (7 + (41 + bkH C)) := b40 C BranchStartW.dg
/-- `BranchStartW.frontier` in the bank. -/
abbrev sFr : Fin (7 + (41 + bkH C)) := b40 C BranchStartW.frontier
/-- `BranchStartW.res` in the bank. -/
abbrev sRes : Fin (7 + (41 + bkH C)) := b40 C BranchStartW.res
/-- `BranchResumeW.pf` in the bank. -/
abbrev zPf : Fin (7 + (41 + bkH C)) := brs C BranchResumeW.pf
/-- `BranchResumeW.pa` in the bank. -/
abbrev zPa : Fin (7 + (41 + bkH C)) := brs C BranchResumeW.pa
/-- `BranchResumeW.beta` in the bank. -/
abbrev zBeta : Fin (7 + (41 + bkH C)) := brs C BranchResumeW.beta
/-- `BranchResumeW.half` in the bank. -/
abbrev zHalf : Fin (7 + (41 + bkH C)) := brs C BranchResumeW.half
/-- `BranchResumeW.frontier` in the bank. -/
abbrev zFr : Fin (7 + (41 + bkH C)) := brs C BranchResumeW.frontier
/-- `BranchResumeW.res` in the bank. -/
abbrev zRes : Fin (7 + (41 + bkH C)) := brs C BranchResumeW.res
/-- `LiftLabelW.pS` in the bank. -/
abbrev lPs : Fin (7 + (41 + bkH C)) := bll C LiftLabelW.pS
/-- `LiftLabelW.beta` in the bank. -/
abbrev lBeta : Fin (7 + (41 + bkH C)) := bll C LiftLabelW.beta
/-- `LiftLabelW.half` in the bank. -/
abbrev lHalf : Fin (7 + (41 + bkH C)) := bll C LiftLabelW.half
/-- `LiftLabelW.frontier` in the bank. -/
abbrev lFr : Fin (7 + (41 + bkH C)) := bll C LiftLabelW.frontier
/-- `LiftLabelW.res` in the bank. -/
abbrev lRes : Fin (7 + (41 + bkH C)) := bll C LiftLabelW.res
/-- `BundlesW.pe` (= `OrdClassesW.pe`) in the bank. -/
abbrev cPe : Fin (7 + (41 + bkH C)) := b80 C CoSet.BundlesW.pe
/-- `BundlesW.pk` in the bank. -/
abbrev cPk : Fin (7 + (41 + bkH C)) := b80 C CoSet.BundlesW.pk
/-- `BundlesW.frontier` in the bank. -/
abbrev cFr : Fin (7 + (41 + bkH C)) := b80 C CoSet.BundlesW.frontier
/-- `BundlesW.res` in the bank. -/
abbrev cRes : Fin (7 + (41 + bkH C)) := b80 C CoSet.BundlesW.res
/-- `HyperEmbW.px` in the bank. -/
abbrev ePx : Fin (7 + (41 + bkH C)) := b60 C HyperEmbW.px
/-- `HyperEmbW.pp` in the bank. -/
abbrev ePp : Fin (7 + (41 + bkH C)) := b60 C HyperEmbW.pp
/-- `HyperEmbW.frontier` in the bank. -/
abbrev eFr : Fin (7 + (41 + bkH C)) := b60 C HyperEmbW.frontier
/-- `HyperEmbW.res` in the bank. -/
abbrev eRes : Fin (7 + (41 + bkH C)) := b60 C HyperEmbW.res
/-- `SerW` pointer in the bank. -/
abbrev qPtr : Fin (7 + (41 + bkH C)) := bse C GMachineDriver.ptr
/-- `SerW` frontier in the bank. -/
abbrev qFr : Fin (7 + (41 + bkH C)) := bse C GMachineDriver.frontier
/-- `SerW` `radix w` in the bank. -/
abbrev qBeta : Fin (7 + (41 + bkH C)) := bse C (GMachineDriver.bank SerTrans.beta)
/-- `SerW` `w / 2` in the bank. -/
abbrev qHalf : Fin (7 + (41 + bkH C)) := bse C (GMachineDriver.bank SerTrans.half)

end Roles

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
