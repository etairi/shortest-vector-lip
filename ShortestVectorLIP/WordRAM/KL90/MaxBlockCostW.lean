import ShortestVectorLIP.WordRAM.KL90.FirstRepsW
import ShortestVectorLIP.WordRAM.KL90.MaxBlockW3
import ShortestVectorLIP.WordRAM.KL90.CostW

/-!
# [KL90] toolkit on the word RAM (stage W1): closed forms of the costs of block systems and class
representatives

Compositional `PolyB` lemmas (`@[fun_prop]`, `Cost/PolyB.lean`) for the cost functions of the
label programs of `WordRAM/KL90/PartitionW.lean` (`MergeLW`, `FindViolationW`, `BlockLoopW`,
`PairLabelsW`, `BlockLabelsW`), of `MaxBlockW` (`WordRAM/KL90/MaxBlockW*.lean`) and of
`FirstRepsW` (`WordRAM/KL90/FirstRepsW.lean`, for a test code whose time is `PolyB`), and closed
forms `∃ A e, ∀ …, cost ≤ A (size + 1)^e`. The permutation entries are single words, so every
bound is polynomial in the number of points and of generators. No result of the paper is proved
here.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

section PolyBLemmas

variable {α : Type*} {sz : SizeFun α}

/-- `MergeLW.time` is `PolyB`. -/
@[fun_prop]
theorem MergeLW.time_polyB {M : α → ℕ} (hM : PolyB sz M) :
    PolyB sz (fun a => MergeLW.time (M a)) := by
  unfold MergeLW.time; fun_prop

/-- `FindViolationW.time` is `PolyB`. -/
@[fun_prop]
theorem FindViolationW.time_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => FindViolationW.time (M a) (l a)) := by
  unfold FindViolationW.time; fun_prop

/-- `BlockLoopW.iterTime` is `PolyB`. -/
@[fun_prop]
theorem BlockLoopW.iterTime_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => BlockLoopW.iterTime (M a) (l a)) := by
  unfold BlockLoopW.iterTime; fun_prop

/-- `BlockLoopW.time` is `PolyB`. -/
@[fun_prop]
theorem BlockLoopW.time_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => BlockLoopW.time (M a) (l a)) := by
  unfold BlockLoopW.time; fun_prop

/-- `PairLabelsW.time` is `PolyB`. -/
@[fun_prop]
theorem PairLabelsW.time_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => PairLabelsW.time (M a) (l a)) := by
  unfold PairLabelsW.time; fun_prop

/-- `BlockLabelsW.time` is `PolyB`. -/
@[fun_prop]
theorem BlockLabelsW.time_polyB {M l q : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l)
    (hq : PolyB sz q) : PolyB sz (fun a => BlockLabelsW.time (M a) (l a) (q a)) := by
  unfold BlockLabelsW.time; fun_prop

/-- `MaxBlockW.candTime` is `PolyB`. -/
@[fun_prop]
theorem MaxBlockW.candTime_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => MaxBlockW.candTime (M a) (l a)) := by
  unfold MaxBlockW.candTime; fun_prop

/-- `MaxBlockW.roundTime` is `PolyB`. -/
@[fun_prop]
theorem MaxBlockW.roundTime_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => MaxBlockW.roundTime (M a) (l a)) := by
  unfold MaxBlockW.roundTime; fun_prop

/-- `MaxBlockW.time` is `PolyB`. -/
@[fun_prop]
theorem MaxBlockW.time_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => MaxBlockW.time (M a) (l a)) := by
  unfold MaxBlockW.time; fun_prop

/-- `MaxBlockW.alloc` is `PolyB`. -/
@[fun_prop]
theorem MaxBlockW.alloc_polyB {M l : α → ℕ} (hM : PolyB sz M) (hl : PolyB sz l) :
    PolyB sz (fun a => MaxBlockW.alloc (M a) (l a)) := by
  unfold MaxBlockW.alloc; fun_prop

variable {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → Fin N → Fin N → Bool}

/-- `FirstRepsW.pointTime` is `PolyB` for a `PolyB` test time. -/
theorem FirstRepsW.pointTime_polyB (Ce : EqvCode finRep RC rel) {N cs : α → ℕ}
    (hN : PolyB sz N) (hT : PolyB sz fun a => Ce.time (N a) (cs a) 0) :
    PolyB sz (fun a => FirstRepsW.pointTime Ce (N a) (cs a)) := by
  unfold FirstRepsW.pointTime; fun_prop

/-- `FirstRepsW.time` is `PolyB` for a `PolyB` test time. -/
theorem FirstRepsW.time_polyB (Ce : EqvCode finRep RC rel) {N cs : α → ℕ}
    (hN : PolyB sz N) (hT : PolyB sz fun a => Ce.time (N a) (cs a) 0) :
    PolyB sz (fun a => FirstRepsW.time Ce (N a) (cs a)) := by
  have := FirstRepsW.pointTime_polyB Ce hN hT
  unfold FirstRepsW.time; fun_prop

/-- `FirstRepsW.alloc` is `PolyB` for a `PolyB` test time. -/
theorem FirstRepsW.alloc_polyB (Ce : EqvCode finRep RC rel) {N cs : α → ℕ}
    (hN : PolyB sz N) (hT : PolyB sz fun a => Ce.time (N a) (cs a) 0) :
    PolyB sz (fun a => FirstRepsW.alloc Ce (N a) (cs a)) := by
  unfold FirstRepsW.alloc; fun_prop

end PolyBLemmas

/-! ### Closed forms -/

/-- **Closed form of the time of `MaxBlockW`**, in the number of points and of generators. -/
theorem maxBlock_time_closed : ∃ A e, ∀ M l, MaxBlockW.time M l ≤ A * (M + l + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => MaxBlockW.time p.1 p.2) := by
    have := kl90_pair_fst_polyB; have := kl90_pair_snd_polyB
    fun_prop
  exact ⟨A, e, fun M l => h (M, l)⟩

/-- **Closed form of the cells of `MaxBlockW`**, in the number of points and of generators. -/
theorem maxBlock_alloc_closed : ∃ A e, ∀ M l, MaxBlockW.alloc M l ≤ A * (M + l + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => MaxBlockW.alloc p.1 p.2) := by
    have := kl90_pair_fst_polyB; have := kl90_pair_snd_polyB
    fun_prop
  exact ⟨A, e, fun M l => h (M, l)⟩

/-- **Closed form of the time of `FirstRepsW` with `labEqCode`** (`classPts`), in the number of
points. -/
theorem firstReps_labEq_time_closed :
    ∃ A e, ∀ N cs, FirstRepsW.time labEqCode N cs ≤ A * (N + 1) ^ e := by
  refine ⟨44, 2, fun N cs => ?_⟩
  rw [FirstRepsW.time_labEqCode]
  nlinarith [Nat.zero_le N]

/-- **Closed form of the cells of `FirstRepsW` with `labEqCode`.** -/
theorem firstReps_labEq_alloc_closed :
    ∃ A e, ∀ N cs, FirstRepsW.alloc labEqCode N cs ≤ A * (N + 1) ^ e := by
  refine ⟨13, 1, fun N cs => ?_⟩
  rw [FirstRepsW.alloc_labEqCode, pow_one]
  omega

/-- **Closed form of the time of `FirstRepsW`** for a test time with a closed form `T N cs ≤
B (N + cs + 1)^d`, in the number of points and the size of the context. -/
theorem firstReps_time_closed {Cx : ℕ → Type} {RC : PtRep Cx}
    {rel : ∀ {N : ℕ}, Cx N → Fin N → Fin N → Bool} (Ce : EqvCode finRep RC rel) {B d : ℕ}
    (hT : ∀ N cs, Ce.time N cs 0 ≤ B * (N + cs + 1) ^ d) :
    ∃ A e, ∀ N cs, FirstRepsW.time Ce N cs ≤ A * (N + cs + 1) ^ e := by
  obtain ⟨A, e, h⟩ : PolyB (fun p : ℕ × ℕ => p.1 + p.2)
      (fun p => FirstRepsW.time Ce p.1 p.2) := by
    have h1 := kl90_pair_fst_polyB
    have h2 : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => Ce.time p.1 p.2 0) :=
      ⟨B, d, fun p => hT p.1 p.2⟩
    exact FirstRepsW.time_polyB Ce h1 h2
  exact ⟨A, e, fun N cs => h (N, cs)⟩

end ShortestVectorLIP.WordRAM.KL90W
