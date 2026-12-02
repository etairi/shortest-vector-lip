import ShortestVectorLIP.WordRAM.SW19.CoSet
import ShortestVectorLIP.WordRAM.SW19.CoApiLayout

/-!
# [SW19, Lemma 15] on the word RAM: the states of CL_Set in memory (M9, W5)

The representation `setStateRep O : MemRep SetCoSt` of the states of the coroutine `setCo O`
(`WordRAM/SW19/CoSet.lean`), following the frame conventions of the W-API
(`WordRAM/SW19/CoApiLayout.lean`): a frame is written once at the frontier, its cell `0` holds the
procedure `4` and its cell `1` the kind of the state. It proves no numbered statement of [SW19] or
of the paper.

## Lists

* `CoSet.SetInstListAt`, `CoSet.HyperInstListAt`, `CoSet.VSetListAt`: arrays of pointers to
  CL_Set instances (`SetInstAt`), CL_Hyper instances (`HyperInstAt`) and sets of vertices
  (`VSetAt`), the length first (the shape of `LCosetListAt`).

## Frames (`CoSet.SetStateAt O`)

* kind `0`, `iterInt N xs i`: `[4, 0, N, →xs, i]`, `xs` an `LCosetListAt`, `i < |xs|`;
* kind `1`, `iterSet N ys i`: `[4, 1, N, →ys, i]`, `ys` a `SetInstListAt`;
* kind `2`, `iterHyper N hs i`: `[4, 2, N, →hs, i]`, `hs` a `HyperInstListAt`;
* kind `3`, `trans N x D ys i acc`: `[4, 3, →r, →ys, i, →μ, →chain, |chain|]`, the cell layout of
  `BranchFrameAt` (so the phases of `BranchResumeW` apply): the request `r = .set N x D`
  (`CoReqAt`), the class instances, the index, the least key `μ` of the answers so far and the chain
  of the answers of least key `minSel (brKey O r) acc` (`MatchChainAt`);
* kind `4`, `eqMix N x D bs i acc`: `[4, 4, →r, →bis, i, →ans, →Γs, →A₁]`: the bundle instances
  `bs.map (eqBundleInst x)`, the chain of all answers so far (most recent first), the cosets
  `Γ_b = eqGamma b` (`LCosetListAt`) and the focus `A₁` of the class instances;
* kind `5`, `ne N x D bs i acc`: `[4, 5, →r, →bis, i, →ans, →Ss]`: the bundle instances
  `bs.map (neInst x)`, the chain of the answers, the vertex sets `S_b = minOrbit (firstPair b).2 A`
  of the hyperedges (`VSetListAt`).

In every frame of a collection the number of answers so far is the index (`acc.length = i`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Arrays of instances -/

section Lists

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **An array of CL_Set instances** at `q`: the length, then pointers to the instances. -/
def SetInstListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (ys : List (SetInst N)) (f : ℕ) : Prop :=
  q + 1 + ys.length ≤ f ∧ m q = ys.length ∧
    ∀ k (hk : k < ys.length), SetInstAt w m (m (q + 1 + k)) ys[k] f

/-- **An array of CL_Hyper instances** at `q`: the length, then pointers to the instances. -/
def HyperInstListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (hs : List (HyperInst N)) (f : ℕ) :
    Prop :=
  q + 1 + hs.length ≤ f ∧ m q = hs.length ∧
    ∀ k (hk : k < hs.length), HyperInstAt w m (m (q + 1 + k)) hs[k] f

/-- **An array of sets of vertices** at `q`: the length, then pointers to the sets. -/
def VSetListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (As : List (Finset (Fin N))) (f : ℕ) :
    Prop :=
  q + 1 + As.length ≤ f ∧ m q = As.length ∧
    ∀ k (hk : k < As.length), VSetAt w m (m (q + 1 + k)) As[k] f

theorem SetInstListAt.mono_mem {q f : ℕ} {ys : List (SetInst N)} (h : SetInstListAt w m q ys f)
    (hm : ∀ a < f, m' a = m a) : SetInstListAt w m' q ys f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

theorem SetInstListAt.mono {q f f' : ℕ} {ys : List (SetInst N)} (h : SetInstListAt w m q ys f)
    (hf : f ≤ f') : SetInstListAt w m q ys f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

theorem HyperInstListAt.mono_mem {q f : ℕ} {hs : List (HyperInst N)}
    (h : HyperInstListAt w m q hs f) (hm : ∀ a < f, m' a = m a) : HyperInstListAt w m' q hs f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

theorem HyperInstListAt.mono {q f f' : ℕ} {hs : List (HyperInst N)}
    (h : HyperInstListAt w m q hs f) (hf : f ≤ f') : HyperInstListAt w m q hs f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

theorem VSetListAt.mono_mem {q f : ℕ} {As : List (Finset (Fin N))} (h : VSetListAt w m q As f)
    (hm : ∀ a < f, m' a = m a) : VSetListAt w m' q As f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

theorem VSetListAt.mono {q f f' : ℕ} {As : List (Finset (Fin N))} (h : VSetListAt w m q As f)
    (hf : f ≤ f') : VSetListAt w m q As f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

end Lists

/-! ### The frames -/

section Frames

variable (O : MembershipOracle)

/-- **A state of CL_Set** at `p` (one frame per kind; see the module docstring). -/
def SetStateAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) : SetCoSt → ℕ → Prop
  | .iterInt N xs i, f =>
    p + 4 < f ∧ m p = 4 ∧ m (p + 1) = 0 ∧ m (p + 2) = N ∧ LCosetListAt w m (m (p + 3)) xs f ∧
      m (p + 4) = i ∧ i < xs.length
  | .iterSet N ys i, f =>
    p + 4 < f ∧ m p = 4 ∧ m (p + 1) = 1 ∧ m (p + 2) = N ∧ SetInstListAt w m (m (p + 3)) ys f ∧
      m (p + 4) = i ∧ i < ys.length
  | .iterHyper N hs i, f =>
    p + 4 < f ∧ m p = 4 ∧ m (p + 1) = 2 ∧ m (p + 2) = N ∧ HyperInstListAt w m (m (p + 3)) hs f ∧
      m (p + 4) = i ∧ i < hs.length
  | .trans N x D ys i acc, f =>
    p + 7 < f ∧ m p = 4 ∧ m (p + 1) = 3 ∧ CoReqAt w m (m (p + 2)) (.set N x D) f ∧
      SetInstListAt w m (m (p + 3)) ys f ∧ m (p + 4) = i ∧ i < ys.length ∧ acc.length = i ∧
      (acc ≠ [] → ∃ μ, WordListAt w m (m (p + 5)) μ f ∧
        (∀ a ∈ acc, μ ≤ brKey O (.set N x D) a) ∧ ∃ a ∈ acc, brKey O (.set N x D) a = μ) ∧
      MatchChainAt w m (m (p + 6)) (minSel (brKey O (.set N x D)) acc) f ∧
      m (p + 7) = (minSel (brKey O (.set N x D)) acc).length
  | .eqMix N x D bs i acc, f =>
    p + 7 < f ∧ m p = 4 ∧ m (p + 1) = 4 ∧ CoReqAt w m (m (p + 2)) (.set N x D) f ∧
      SetInstListAt w m (m (p + 3)) (bs.map (eqBundleInst minOrbit x)) f ∧ m (p + 4) = i ∧
      i < bs.length ∧ acc.length = i ∧ MatchChainAt w m (m (p + 5)) acc f ∧
      LCosetListAt w m (m (p + 6)) (bs.map (eqGamma minOrbit (liftRestr O) x)) f ∧
      VSetAt w m (m (p + 7)) (eqA1 minOrbit x) f
  | .ne N x D bs i acc, f =>
    p + 6 < f ∧ m p = 4 ∧ m (p + 1) = 5 ∧ CoReqAt w m (m (p + 2)) (.set N x D) f ∧
      SetInstListAt w m (m (p + 3)) (bs.map (neInst x)) f ∧ m (p + 4) = i ∧ i < bs.length ∧
      acc.length = i ∧ MatchChainAt w m (m (p + 5)) acc f ∧
      VSetListAt w m (m (p + 6)) (bs.map fun b => minOrbit (firstPair b).2 x.A) f

variable {O} {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ}

/-- **Frame.** A state below `f` stays valid when memory below `f` is unchanged. -/
theorem SetStateAt.mono_mem {s : SetCoSt} {f : ℕ} (h : SetStateAt O w m p s f)
    (hm : ∀ a < f, m' a = m a) : SetStateAt O w m' p s f := by
  cases s with
  | iterInt N xs i =>
    obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], ?_, by rw [hm (p + 4) (by omega), h4], h5⟩
    rw [hm (p + 3) (by omega)]
    exact h3.mono_mem hm
  | iterSet N ys i =>
    obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], ?_, by rw [hm (p + 4) (by omega), h4], h5⟩
    rw [hm (p + 3) (by omega)]
    exact h3.mono_mem hm
  | iterHyper N hs i =>
    obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], ?_, by rw [hm (p + 4) (by omega), h4], h5⟩
    rw [hm (p + 3) (by omega)]
    exact h3.mono_mem hm
  | trans N x D ys i acc =>
    obtain ⟨hp, h0, h1, hr, hys, hi, hlt, hlen, hμ, hch, hcnt⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1], ?_, ?_,
      by rw [hm (p + 4) (by omega), hi], hlt, hlen, fun hne => ?_, ?_,
      by rw [hm (p + 7) hp, hcnt]⟩
    · rw [hm (p + 2) (by omega)]
      exact hr.mono_mem hm
    · rw [hm (p + 3) (by omega)]
      exact hys.mono_mem hm
    · obtain ⟨μ, hμw, hle, hex⟩ := hμ hne
      refine ⟨μ, ?_, hle, hex⟩
      rw [hm (p + 5) (by omega)]
      exact hμw.mono_mem hm
    · rw [hm (p + 6) (by omega)]
      exact hch.mono_mem hm
  | eqMix N x D bs i acc =>
    obtain ⟨hp, h0, h1, hr, hys, hi, hlt, hlen, hch, hΓ, hA⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1], ?_, ?_,
      by rw [hm (p + 4) (by omega), hi], hlt, hlen, ?_, ?_, ?_⟩
    · rw [hm (p + 2) (by omega)]
      exact hr.mono_mem hm
    · rw [hm (p + 3) (by omega)]
      exact hys.mono_mem hm
    · rw [hm (p + 5) (by omega)]
      exact hch.mono_mem hm
    · rw [hm (p + 6) (by omega)]
      exact hΓ.mono_mem hm
    · rw [hm (p + 7) hp]
      exact hA.mono_mem hm
  | ne N x D bs i acc =>
    obtain ⟨hp, h0, h1, hr, hys, hi, hlt, hlen, hch, hS⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1], ?_, ?_,
      by rw [hm (p + 4) (by omega), hi], hlt, hlen, ?_, ?_⟩
    · rw [hm (p + 2) (by omega)]
      exact hr.mono_mem hm
    · rw [hm (p + 3) (by omega)]
      exact hys.mono_mem hm
    · rw [hm (p + 5) (by omega)]
      exact hch.mono_mem hm
    · rw [hm (p + 6) hp]
      exact hS.mono_mem hm

/-- Raising the bound keeps a state valid. -/
theorem SetStateAt.mono {s : SetCoSt} {f f' : ℕ} (h : SetStateAt O w m p s f) (hf : f ≤ f') :
    SetStateAt O w m p s f' := by
  cases s with
  | iterInt N xs i =>
    obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := h
    exact ⟨by omega, h0, h1, h2, h3.mono hf, h4, h5⟩
  | iterSet N ys i =>
    obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := h
    exact ⟨by omega, h0, h1, h2, h3.mono hf, h4, h5⟩
  | iterHyper N hs i =>
    obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := h
    exact ⟨by omega, h0, h1, h2, h3.mono hf, h4, h5⟩
  | trans N x D ys i acc =>
    obtain ⟨hp, h0, h1, hr, hys, hi, hlt, hlen, hμ, hch, hcnt⟩ := h
    refine ⟨by omega, h0, h1, hr.mono hf, hys.mono hf, hi, hlt, hlen, fun hne => ?_, hch.mono hf,
      hcnt⟩
    obtain ⟨μ, hμw, hle, hex⟩ := hμ hne
    exact ⟨μ, hμw.mono hf, hle, hex⟩
  | eqMix N x D bs i acc =>
    obtain ⟨hp, h0, h1, hr, hys, hi, hlt, hlen, hch, hΓ, hA⟩ := h
    exact ⟨by omega, h0, h1, hr.mono hf, hys.mono hf, hi, hlt, hlen, hch.mono hf, hΓ.mono hf,
      hA.mono hf⟩
  | ne N x D bs i acc =>
    obtain ⟨hp, h0, h1, hr, hys, hi, hlt, hlen, hch, hS⟩ := h
    exact ⟨by omega, h0, h1, hr.mono hf, hys.mono hf, hi, hlt, hlen, hch.mono hf, hS.mono hf⟩

/-- **The first cell of a state is the procedure `4`.** -/
theorem SetStateAt.tag {s : SetCoSt} {f : ℕ} (h : SetStateAt O w m p s f) : p < f ∧ m p = 4 := by
  cases s with
  | iterInt N xs i => exact ⟨by have := h.1; omega, h.2.1⟩
  | iterSet N ys i => exact ⟨by have := h.1; omega, h.2.1⟩
  | iterHyper N hs i => exact ⟨by have := h.1; omega, h.2.1⟩
  | trans N x D ys i acc => exact ⟨by have := h.1; omega, h.2.1⟩
  | eqMix N x D bs i acc => exact ⟨by have := h.1; omega, h.2.1⟩
  | ne N x D bs i acc => exact ⟨by have := h.1; omega, h.2.1⟩

/-- The kind of a state, the second cell of its frame. -/
def setKind : SetCoSt → ℕ
  | .iterInt .. => 0
  | .iterSet .. => 1
  | .iterHyper .. => 2
  | .trans .. => 3
  | .eqMix .. => 4
  | .ne .. => 5

/-- **The second cell of a state is its kind.** -/
theorem SetStateAt.kind {s : SetCoSt} {f : ℕ} (h : SetStateAt O w m p s f) :
    m (p + 1) = setKind s := by
  cases s with
  | iterInt N xs i => exact h.2.2.1
  | iterSet N ys i => exact h.2.2.1
  | iterHyper N hs i => exact h.2.2.1
  | trans N x D ys i acc => exact h.2.2.1
  | eqMix N x D bs i acc => exact h.2.2.1
  | ne N x D bs i acc => exact h.2.2.1

end Frames

/-- **The states of CL_Set as a memory representation.** -/
def setStateRep (O : MembershipOracle) : MemRep SetCoSt :=
  ⟨SetStateAt O, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
