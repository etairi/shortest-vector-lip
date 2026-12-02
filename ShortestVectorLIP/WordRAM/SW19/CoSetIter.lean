import ShortestVectorLIP.WordRAM.SW19.CoSetLayout
import ShortestVectorLIP.WordRAM.SW19.CoApiBranch

/-!
# [SW19, Lemma 15] on the word RAM: the iterated instances of CL_Set (M9, W5)

The iterated instances `CL(X₁, …, X_t; Δρ)` of CL_Set (`CoSet.iterStep`,
`WordRAM/SW19/CoSet.lean`; the states `iterInt`, `iterSet`, `iterHyper`, kinds `0, 1, 2`). It proves
no numbered statement of [SW19] or of the paper.

## `CoSet.IterStepW rk kd` (16 registers)

Interface `nn 0` (`N`), `pxs 1` (the items, an array of pointers), `idx 2` (the index `i`), `pD 3`
(the allowed coset `Λ`), `frontier 4`, `res 5`. The outcome record of `iterStep mk xs emb i Λ`: for
`i < |xs|` the request `[rk, N, →xs[i], →Λ]`, the frame `[4, kd, N, →xs, i]` and the call record
(12 cells); otherwise the done record `[1, →Λ]`. `exec` is generic in the item layout, the request
maker and the state constructor; `gYieldAt_iterInt`, `gYieldAt_iterSet`, `gYieldAt_iterHyper` (via
`exec_int`, `exec_set`, `exec_hyper`) instantiate it. Time `40`, cells `12`.

## `CoSet.IterResumeW rk kd` (60 registers)

Interface `pf 0` (the state), `pa 1` (the answer), `beta 2`, `half 3`, `frontier 4`, `res 5`; the
bank `16 + j` holds `AnsGetW` and `IterStepW`. Read `N`, `→xs`, `i` from the frame, `Λ = a.get N`
(`AnsGetW`), then `IterStepW` with the index `i + 1`: exactly `setCoResume O s a` for the iterated
states (`exec_iterInt`, `exec_iterSet`, `exec_iterHyper`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

/-! ### `IterStepW` -/

namespace IterStepW

/-- Input: the degree `N` (kept). -/
abbrev nn : Fin 16 := 0
/-- Input: the items (kept). -/
abbrev pxs : Fin 16 := 1
/-- Input: the index of the item requested (kept). -/
abbrev idx : Fin 16 := 2
/-- Input: the allowed coset (kept). -/
abbrev pD : Fin 16 := 3
/-- The frontier. -/
abbrev frontier : Fin 16 := 4
/-- Output: the outcome record. -/
abbrev res : Fin 16 := 5
/-- Constant one. -/
abbrev one : Fin 16 := 6
/-- The number of items. -/
abbrev len : Fin 16 := 7
/-- The request record. -/
abbrev rq : Fin 16 := 8
/-- The frame. -/
abbrev fr : Fin 16 := 9
/-- Address scratch. -/
abbrev t : Fin 16 := 10
/-- Value scratch. -/
abbrev u : Fin 16 := 11
/-- Address scratch. -/
abbrev s : Fin 16 := 12

/-- **One step of an iterated instance** for requests of rank `rk` and states of kind `kd`. -/
def program (rk kd : ℕ) : Code .standard 16 := ram[
  one ← #1; len ← *pxs;
  if idx < len then [
    rq ← frontier; u ← #rk; *rq ← u; t ← rq + one; *t ← nn;
    s ← pxs + one; s ← s + idx; u ← *s; t ← t + one; *t ← u; t ← t + one; *t ← pD;
    fr ← t + one; u ← #4; *fr ← u; t ← fr + one; u ← #kd; *t ← u; t ← t + one; *t ← nn;
    t ← t + one; *t ← pxs; t ← t + one; *t ← idx;
    res ← t + one; u ← #0; *res ← u; t ← res + one; *t ← rq; t ← t + one; *t ← fr;
    frontier ← t + one ]
  else [ res ← frontier; *res ← one; t ← res + one; *t ← pD; frontier ← t + one ] ]

/-- The instruction bound. -/
def time : ℕ := 40

/-- The cells used. -/
def alloc : ℕ := 12

variable {O : MembershipOracle}

set_option maxHeartbeats 4000000 in
/-- **One step of an iterated instance on the word RAM**, generic in the layout `LA` of the items
`xs` (at `pxs`), the request maker `mk` (requests of rank `rk`, written `[rk, N, →item, →Λ]`) and
the state constructor `emb` (frames `[4, kd, N, →xs, i]`): the outcome record of
`iterStep mk xs emb i Λ`, within `time` instructions and `alloc` cells. -/
theorem exec {I : Type} (rk kd : ℕ) (hrk : rk ≤ 5) (hkd : kd ≤ 5) {w : ℕ} (x : Data 16)
    {N f i : ℕ} {mk : I → LCoset N → Req} {xs : List I} {emb : ℕ → SetCoSt} {Λ : LCoset N}
    (LA : (ℕ → ℕ) → ℕ → ℕ → Prop)
    (hLAmm : ∀ {m m' : ℕ → ℕ} {q f : ℕ}, LA m q f → (∀ a < f, m' a = m a) → LA m' q f)
    (hLAmono : ∀ {m : ℕ → ℕ} {q f f' : ℕ}, LA m q f → f ≤ f' → LA m q f')
    (hLAlen : ∀ {m : ℕ → ℕ} {q f : ℕ}, LA m q f → q + 1 + xs.length ≤ f ∧ m q = xs.length)
    (hreq : ∀ {m : ℕ → ℕ} {q p f : ℕ} (k : ℕ) (hk : k < xs.length), LA m q f → p + 3 < f →
      m p = rk → m (p + 1) = N → m (p + 2) = m (q + 1 + k) → LCosetAt w m (m (p + 3)) Λ f →
      CoReqAt w m p (mk xs[k] Λ) f)
    (hst : ∀ {m : ℕ → ℕ} {p f : ℕ} (j : ℕ), p + 4 < f → m p = 4 → m (p + 1) = kd →
      m (p + 2) = N → LA m (m (p + 3)) f → m (p + 4) = j → j < xs.length →
      SetStateAt O w m p (emb j) f)
    (hf : x.regs frontier = f) (hnn : x.regs nn = N) (hxs : LA x.mem (x.regs pxs) f)
    (hidx : x.regs idx = i) (hD : LCosetAt w x.mem (x.regs pD) Λ f) (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w (program rk kd) x y time ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (iterStep mk xs emb i Λ)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc ∧ (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pxs = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ v, x.regs pD = v := ⟨_, rfl⟩
  rw [hQ] at hxs
  rw [hPd] at hD
  obtain ⟨hQf, hlenv⟩ := hLAlen hxs
  have hDf := hD.1
  have hal : alloc = 12 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f5 : Fits w 5 := hfit.of_le (by omega)
  have frk : Fits w rk := f5.of_le hrk
  have fkd : Fits w kd := f5.of_le hkd
  have f4 : Fits w 4 := f5.of_le (by omega)
  have f0 : Fits w 0 := f5.of_le (by omega)
  have fF : Fits w (f + 12) := by rw [← hal]; exact hfit
  unfold program
  by_cases hi : i < xs.length
  · obtain ⟨It, hIt⟩ : ∃ v, x.mem (Q + 1 + i) = v := ⟨_, rfl⟩
    have fQ : Fits w (Q + 1 + i) := hfit.of_le (by omega)
    rw [iterStep, dite_eq_left hi]
    wram_exec [hQ, hlenv, hidx, hi, hf, hIt, hnn, hPd]
    refine ⟨⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩, by wram_simp; omega,
      by wram_simp; omega, fun c hc => by wram_simp⟩
    · show CoReqAt w _ _ (mk xs[i] Λ) _
      refine hreq i hi (q := Q) (hLAmono (hLAmm hxs fun a ha => by wram_simp)
        (by wram_simp; omega)) (by wram_simp; omega) (by wram_simp) (by wram_simp) ?_ ?_
      · wram_simp
        rw [hIt]
      · wram_simp
        exact (hD.mono_mem fun a ha => by sw19co_upd).mono (by omega)
    · show SetStateAt O w _ _ (emb i) _
      refine hst i (by wram_simp; omega) (by wram_simp) (by wram_simp) (by wram_simp) ?_
        (by wram_simp) hi
      wram_simp
      exact hLAmono (hLAmm hxs fun a ha => by sw19co_upd) (by omega)
  · rw [iterStep, dite_eq_right hi]
    wram_exec [hQ, hlenv, hidx, hi, hf, hPd]
    refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp⟩
    show LCosetAt w _ _ Λ _
    wram_simp
    exact (hD.mono_mem fun a ha => by sw19co_upd).mono (by omega)

/-- `IterStepW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {I : Type} (rk kd : ℕ) (hrk : rk ≤ 5) (hkd : kd ≤ 5) {r' w : ℕ}
    (g : Fin 16 → Fin r') (hg : g.Injective) (x : Data r')
    {N f i : ℕ} {mk : I → LCoset N → Req} {xs : List I} {emb : ℕ → SetCoSt} {Λ : LCoset N}
    (LA : (ℕ → ℕ) → ℕ → ℕ → Prop)
    (hLAmm : ∀ {m m' : ℕ → ℕ} {q f : ℕ}, LA m q f → (∀ a < f, m' a = m a) → LA m' q f)
    (hLAmono : ∀ {m : ℕ → ℕ} {q f f' : ℕ}, LA m q f → f ≤ f' → LA m q f')
    (hLAlen : ∀ {m : ℕ → ℕ} {q f : ℕ}, LA m q f → q + 1 + xs.length ≤ f ∧ m q = xs.length)
    (hreq : ∀ {m : ℕ → ℕ} {q p f : ℕ} (k : ℕ) (hk : k < xs.length), LA m q f → p + 3 < f →
      m p = rk → m (p + 1) = N → m (p + 2) = m (q + 1 + k) → LCosetAt w m (m (p + 3)) Λ f →
      CoReqAt w m p (mk xs[k] Λ) f)
    (hst : ∀ {m : ℕ → ℕ} {p f : ℕ} (j : ℕ), p + 4 < f → m p = 4 → m (p + 1) = kd →
      m (p + 2) = N → LA m (m (p + 3)) f → m (p + 4) = j → j < xs.length →
      SetStateAt O w m p (emb j) f)
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = N) (hxs : LA x.mem (x.regs (g pxs)) f)
    (hidx : x.regs (g idx) = i) (hD : LCosetAt w x.mem (x.regs (g pD)) Λ f)
    (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w ((program rk kd).rename g) x y time ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs (g res)) (iterStep mk xs emb i Λ)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc ∧
      (∀ c < f, y.mem c = x.mem c) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec rk kd hrk hkd (x.comap g) LA hLAmm hLAmono hLAlen hreq hst
      hf hnn hxs hidx hD hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

/-! #### The three iterated instances -/

variable {w : ℕ} {N : ℕ}

/-- The hypotheses of `exec` for the iterated CL_Int instance (rank `2`, kind `0`). -/
theorem int_hyps (xs : List (LCoset N)) (Λ : LCoset N) :
    (∀ {m : ℕ → ℕ} {q p f : ℕ} (k : ℕ) (hk : k < xs.length), LCosetListAt w m q xs f →
      p + 3 < f → m p = 2 → m (p + 1) = N → m (p + 2) = m (q + 1 + k) →
      LCosetAt w m (m (p + 3)) Λ f → CoReqAt w m p (intMk N xs[k] Λ) f) ∧
    (∀ {m : ℕ → ℕ} {p f : ℕ} (j : ℕ), p + 4 < f → m p = 4 → m (p + 1) = 0 →
      m (p + 2) = N → LCosetListAt w m (m (p + 3)) xs f → m (p + 4) = j → j < xs.length →
      SetStateAt O w m p (.iterInt N xs j) f) := by
  refine ⟨fun k hk hxs hp h0 h1 h2 h3 => ⟨hp, h0, h1, ?_, h3⟩, fun j hp h0 h1 h2 h3 h4 h5 =>
    ⟨hp, h0, h1, h2, h3, h4, h5⟩⟩
  show LCosetAt w _ _ xs[k] _
  rw [h2]
  exact hxs.2.2 k hk

/-- The hypotheses of `exec` for the iterated CL_Set instance (rank `4`, kind `1`). -/
theorem set_hyps (ys : List (SetInst N)) (Λ : LCoset N) :
    (∀ {m : ℕ → ℕ} {q p f : ℕ} (k : ℕ) (hk : k < ys.length), SetInstListAt w m q ys f →
      p + 3 < f → m p = 4 → m (p + 1) = N → m (p + 2) = m (q + 1 + k) →
      LCosetAt w m (m (p + 3)) Λ f → CoReqAt w m p (setMk N ys[k] Λ) f) ∧
    (∀ {m : ℕ → ℕ} {p f : ℕ} (j : ℕ), p + 4 < f → m p = 4 → m (p + 1) = 1 →
      m (p + 2) = N → SetInstListAt w m (m (p + 3)) ys f → m (p + 4) = j → j < ys.length →
      SetStateAt O w m p (.iterSet N ys j) f) := by
  refine ⟨fun k hk hys hp h0 h1 h2 h3 => ⟨hp, h0, h1, ?_, h3⟩, fun j hp h0 h1 h2 h3 h4 h5 =>
    ⟨hp, h0, h1, h2, h3, h4, h5⟩⟩
  show SetInstAt w _ _ ys[k] _
  rw [h2]
  exact hys.2.2 k hk

/-- The hypotheses of `exec` for the iterated CL_Hyper instance (rank `3`, kind `2`). -/
theorem hyper_hyps (hs : List (HyperInst N)) (Λ : LCoset N) :
    (∀ {m : ℕ → ℕ} {q p f : ℕ} (k : ℕ) (hk : k < hs.length), HyperInstListAt w m q hs f →
      p + 3 < f → m p = 3 → m (p + 1) = N → m (p + 2) = m (q + 1 + k) →
      LCosetAt w m (m (p + 3)) Λ f → CoReqAt w m p (hyperMk N hs[k] Λ) f) ∧
    (∀ {m : ℕ → ℕ} {p f : ℕ} (j : ℕ), p + 4 < f → m p = 4 → m (p + 1) = 2 →
      m (p + 2) = N → HyperInstListAt w m (m (p + 3)) hs f → m (p + 4) = j → j < hs.length →
      SetStateAt O w m p (.iterHyper N hs j) f) := by
  refine ⟨fun k hk hhs hp h0 h1 h2 h3 => ⟨hp, h0, h1, ?_, h3⟩, fun j hp h0 h1 h2 h3 h4 h5 =>
    ⟨hp, h0, h1, h2, h3, h4, h5⟩⟩
  show HyperInstAt w _ _ hs[k] _
  rw [h2]
  exact hhs.2.2 k hk

end IterStepW

/-! ### `IterResumeW` -/

namespace IterResumeW

/-- Input: the state (kept). -/
abbrev pf : Fin 44 := 0
/-- Input: the answer (kept). -/
abbrev pa : Fin 44 := 1
/-- `radix w` (kept). -/
abbrev beta : Fin 44 := 2
/-- `w / 2` (kept). -/
abbrev half : Fin 44 := 3
/-- The frontier. -/
abbrev frontier : Fin 44 := 4
/-- Output: the outcome record. -/
abbrev res : Fin 44 := 5
/-- Constant one. -/
abbrev one : Fin 44 := 6
/-- The degree. -/
abbrev nn : Fin 44 := 7
/-- The items. -/
abbrev pxs : Fin 44 := 8
/-- The index of the item answered. -/
abbrev ii : Fin 44 := 9
/-- The index of the next item. -/
abbrev i1 : Fin 44 := 10
/-- Address scratch. -/
abbrev t : Fin 44 := 11
/-- The answer read over `Fin N`. -/
abbrev lam : Fin 44 := 12

/-- The bank of `AnsGetW`: register `j` is register `16 + j`. -/
def gb (j : Fin 28) : Fin 44 := ⟨16 + j.val, by have := j.2; omega⟩
/-- The bank of `IterStepW`: register `j` is register `16 + j`. -/
def sb (j : Fin 16) : Fin 44 := ⟨16 + j.val, by have := j.2; omega⟩

theorem gb_injective : gb.Injective := by
  intro a b h; have := congrArg Fin.val h; simp only [gb] at this; exact Fin.ext (by omega)
theorem sb_injective : sb.Injective := by
  intro a b h; have := congrArg Fin.val h; simp only [sb] at this; exact Fin.ext (by omega)
theorem gb_ne (j : Fin 28) (r : Fin 44) (hr : r.val < 16) : gb j ≠ r := by
  intro h; have := congrArg Fin.val h; simp only [gb] at this; omega
theorem sb_ne (j : Fin 16) (r : Fin 44) (hr : r.val < 16) : sb j ≠ r := by
  intro h; have := congrArg Fin.val h; simp only [sb] at this; omega

/-- Bank register `AnsGetW.pa`. -/
abbrev gPa : Fin 44 := gb AnsGetW.pa
/-- Bank register `AnsGetW.nd`. -/
abbrev gNd : Fin 44 := gb AnsGetW.nd
/-- Bank register `AnsGetW.frontier`. -/
abbrev gFr : Fin 44 := gb AnsGetW.frontier
/-- Bank register `AnsGetW.res`. -/
abbrev gRes : Fin 44 := gb AnsGetW.res
/-- Bank register `IterStepW.nn`. -/
abbrev sN : Fin 44 := sb IterStepW.nn
/-- Bank register `IterStepW.pxs`. -/
abbrev sXs : Fin 44 := sb IterStepW.pxs
/-- Bank register `IterStepW.idx`. -/
abbrev sIdx : Fin 44 := sb IterStepW.idx
/-- Bank register `IterStepW.pD`. -/
abbrev sD : Fin 44 := sb IterStepW.pD
/-- Bank register `IterStepW.frontier`. -/
abbrev sFr : Fin 44 := sb IterStepW.frontier
/-- Bank register `IterStepW.res`. -/
abbrev sRes : Fin 44 := sb IterStepW.res

/-- `AnsGetW` in its bank. -/
def getCode : Code .standard 44 := AnsGetW.program.rename gb
/-- `IterStepW` in its bank. -/
def stepCode (rk kd : ℕ) : Code .standard 44 := (IterStepW.program rk kd).rename sb

/-- **One resumption of an iterated instance** (requests of rank `rk`, states of kind `kd`). -/
def program (rk kd : ℕ) : Code .standard 44 := ram[
  one ← #1; t ← pf + one; t ← t + one; nn ← *t; t ← t + one; pxs ← *t; t ← t + one; ii ← *t;
  i1 ← ii + one;
  gPa ← pa; gNd ← nn; gFr ← frontier; ⟪getCode⟫; lam ← gRes; frontier ← gFr;
  sN ← nn; sXs ← pxs; sIdx ← i1; sD ← lam; sFr ← frontier; ⟪stepCode rk kd⟫; res ← sRes;
  frontier ← sFr ]

/-- The instruction bound, for the degree `N`. -/
def time (N : ℕ) : ℕ := AnsGetW.time N + IterStepW.time + 25

/-- The cells used, for the degree `N`. -/
def alloc (N : ℕ) : ℕ := AnsGetW.alloc N + IterStepW.alloc

theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by
  unfold time AnsGetW.time MergeNilW.time PermOne.time
  omega

theorem alloc_mono {N N' : ℕ} (h : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc AnsGetW.alloc MergeNilW.alloc
  omega

variable {O : MembershipOracle}

set_option maxHeartbeats 8000000 in
/-- **One resumption of an iterated instance on the word RAM**, generic as `IterStepW.exec`: from
a frame `[4, kd, N, →xs, i]` at `pf` and an answer `a` at `pa`, the outcome record of
`iterStep mk xs emb (i + 1) (a.get N)`. -/
theorem exec {I : Type} (rk kd : ℕ) (hrk : rk ≤ 5) (hkd : kd ≤ 5) {w : ℕ} (x : Data 44)
    {N f i : ℕ} {mk : I → LCoset N → Req} {xs : List I} {emb : ℕ → SetCoSt} {a : Ans}
    (LA : (ℕ → ℕ) → ℕ → ℕ → Prop)
    (hLAmm : ∀ {m m' : ℕ → ℕ} {q f : ℕ}, LA m q f → (∀ a < f, m' a = m a) → LA m' q f)
    (hLAmono : ∀ {m : ℕ → ℕ} {q f f' : ℕ}, LA m q f → f ≤ f' → LA m q f')
    (hLAlen : ∀ {m : ℕ → ℕ} {q f : ℕ}, LA m q f → q + 1 + xs.length ≤ f ∧ m q = xs.length)
    (hreq : ∀ {m : ℕ → ℕ} {q p f : ℕ} (k : ℕ) (hk : k < xs.length), LA m q f → p + 3 < f →
      m p = rk → m (p + 1) = N → m (p + 2) = m (q + 1 + k) →
      LCosetAt w m (m (p + 3)) (a.get N) f → CoReqAt w m p (mk xs[k] (a.get N)) f)
    (hst : ∀ {m : ℕ → ℕ} {p f : ℕ} (j : ℕ), p + 4 < f → m p = 4 → m (p + 1) = kd →
      m (p + 2) = N → LA m (m (p + 3)) f → m (p + 4) = j → j < xs.length →
      SetStateAt O w m p (emb j) f)
    (hf : x.regs frontier = f) (hp4 : x.regs pf + 4 < f) (hN : x.mem (x.regs pf + 2) = N)
    (hxs : LA x.mem (x.mem (x.regs pf + 3)) f) (hi : x.mem (x.regs pf + 4) = i)
    (hilt : i < xs.length) (ha : CoAnsAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program rk kd) x y (time N) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res)
        (iterStep mk xs emb (i + 1) (a.get N)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin 44, j.val < 4 → y.regs j = x.regs j := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs pf = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  rw [hP] at hp4 hN hi hxs
  rw [hQ] at hxs
  obtain ⟨hQf, hlenv⟩ := hLAlen hxs
  have hal : alloc N = AnsGetW.alloc N + IterStepW.alloc := rfl
  have hGA : AnsGetW.alloc N = N + 5 := rfl
  have hIA : IterStepW.alloc = 12 := rfl
  have htm : time N = AnsGetW.time N + IterStepW.time + 25 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fP : Fits w (P + 4) := hfit.of_le (by omega)
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hN, hQ, hi]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have x₁pa : x₁.regs gPa = x.regs pa := by subst hx₁; wram_simp
  have x₁nd : x₁.regs gNd = N := by subst hx₁; wram_simp
  have x₁fr : x₁.regs gFr = f := by subst hx₁; wram_simp [hf]
  have g₁ : ∀ j : Fin 44, j.val < 16 → j ≠ one → j ≠ t → j ≠ nn → j ≠ pxs → j ≠ ii → j ≠ i1 →
      x₁.regs j = x.regs j := by
    intro j hj h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : j ≠ gPa := (gb_ne _ j hj).symm
    have n₂ : j ≠ gNd := (gb_ne _ j hj).symm
    have n₃ : j ≠ gFr := (gb_ne _ j hj).symm
    subst hx₁; wram_simp
  have x₁nn : x₁.regs nn = N := by subst hx₁; wram_simp
  have x₁pxs : x₁.regs pxs = Q := by subst hx₁; wram_simp
  have x₁i1 : x₁.regs i1 = i + 1 := by subst hx₁; wram_simp
  wram_call (AnsGetW.exec_rename gb gb_injective x₁ (M := N) (f := f) (a := a) x₁fr x₁nd
    (by rw [x₁pa, em₁]; exact ha) (hfit.of_le (by omega)))
    with y₁ ⟨hΛ₁, hlo₁, hhi₁, hmem₁, -, -, hout₁⟩
  have k₁ : ∀ j : Fin 44, j.val < 16 → y₁.regs j = x₁.regs j :=
    fun j hj => hout₁ j fun l => gb_ne l j hj
  have hΛ₁' : LCosetAt w y₁.mem (y₁.regs gRes) (a.get N) (y₁.regs gFr) := hΛ₁
  have hlo₁' : f ≤ y₁.regs gFr := hlo₁
  have hhi₁' : y₁.regs gFr ≤ f + AnsGetW.alloc N := hhi₁
  have y₁low : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁nn : y₁.regs nn = N := by rw [k₁ nn (by decide), x₁nn]
  have y₁pxs : y₁.regs pxs = Q := by rw [k₁ pxs (by decide), x₁pxs]
  have y₁i1 : y₁.regs i1 = i + 1 := by rw [k₁ i1 (by decide), x₁i1]
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs gFr = v := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ v, y₁.regs gRes = v := ⟨_, rfl⟩
  rw [hF₁, hL₁] at hΛ₁'
  rw [hF₁] at hlo₁' hhi₁'
  wram_exec [hL₁, hF₁, y₁nn, y₁pxs, y₁i1]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂N : x₂.regs sN = N := by subst hx₂; wram_simp
  have x₂xs : x₂.regs sXs = Q := by subst hx₂; wram_simp
  have x₂idx : x₂.regs sIdx = i + 1 := by subst hx₂; wram_simp
  have x₂D : x₂.regs sD = L₁ := by subst hx₂; wram_simp
  have x₂fr : x₂.regs sFr = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ j : Fin 44, j.val < 4 → x₂.regs j = x.regs j := by
    intro j hj
    have n₁ : j ≠ sN := (sb_ne _ j (by omega)).symm
    have n₂ : j ≠ sXs := (sb_ne _ j (by omega)).symm
    have n₃ : j ≠ sIdx := (sb_ne _ j (by omega)).symm
    have n₄ : j ≠ sD := (sb_ne _ j (by omega)).symm
    have n₅ : j ≠ sFr := (sb_ne _ j (by omega)).symm
    have n₆ : j ≠ lam := fun h => by subst h; simp at hj
    have n₇ : j ≠ frontier := fun h => by subst h; simp at hj
    subst hx₂; wram_simp
    rw [k₁ j (by omega), g₁ j (by omega) (fun h => by subst h; simp at hj)
      (fun h => by subst h; simp at hj) (fun h => by subst h; simp at hj)
      (fun h => by subst h; simp at hj) (fun h => by subst h; simp at hj)
      (fun h => by subst h; simp at hj)]
  wram_call (IterStepW.exec_rename (O := O) rk kd hrk hkd sb sb_injective x₂ (f := F₁)
    (i := i + 1) (mk := mk) (xs := xs) (emb := emb) (Λ := a.get N) LA hLAmm hLAmono hLAlen hreq
    hst x₂fr x₂N (by rw [x₂xs, em₂]; exact hLAmono (hLAmm hxs y₁low) (by omega)) x₂idx
    (by rw [x₂D, em₂]; exact hΛ₁') (hfit.of_le (by omega)))
    with y₂ ⟨hY₂, hlo₂, hhi₂, hmem₂, hout₂⟩
  have k₂ : ∀ j : Fin 44, j.val < 16 → y₂.regs j = x₂.regs j :=
    fun j hj => hout₂ j fun l => sb_ne l j hj
  have hY₂' : GYieldAt coRep (setStateRep O) w y₂.mem (y₂.regs sRes)
      (iterStep mk xs emb (i + 1) (a.get N)) (y₂.regs sFr) := hY₂
  have hlo₂' : F₁ ≤ y₂.regs sFr := hlo₂
  have hhi₂' : y₂.regs sFr ≤ F₁ + IterStepW.alloc := hhi₂
  wram_exec
  refine ⟨by wram_simp; exact hY₂', by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hmem₂ c (by omega), em₂, y₁low c hc], fun j hj => ?_⟩
  have n₁ : j ≠ res := fun h => by subst h; simp at hj
  have n₂ : j ≠ frontier := fun h => by subst h; simp at hj
  wram_simp
  rw [k₂ j (by omega), g₂ j hj]

/-- **The iterated CL_Int states on the word RAM**: one resumption is `setCoResume O`. -/
theorem exec_iterInt {w : ℕ} (x : Data 44) {N f i : ℕ} {xs : List (LCoset N)} {a : Ans}
    (hf : x.regs frontier = f) (hst : SetStateAt O w x.mem (x.regs pf) (.iterInt N xs i) f)
    (ha : CoAnsAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program 2 0) x y (time N) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (setCoResume O (.iterInt N xs i) a)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin 44, j.val < 4 → y.regs j = x.regs j := by
  obtain ⟨hp, -, -, hN, hxs, hi, hilt⟩ := hst
  have h := IterStepW.int_hyps (O := O) (w := w) xs (a.get N)
  exact exec 2 0 (by omega) (by omega) x (LCosetListAt w · · xs ·)
    (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) h.1 h.2
    hf hp hN hxs hi hilt ha hfit

/-- **The iterated CL_Set states on the word RAM**: one resumption is `setCoResume O`. -/
theorem exec_iterSet {w : ℕ} (x : Data 44) {N f i : ℕ} {ys : List (SetInst N)} {a : Ans}
    (hf : x.regs frontier = f) (hst : SetStateAt O w x.mem (x.regs pf) (.iterSet N ys i) f)
    (ha : CoAnsAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program 4 1) x y (time N) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (setCoResume O (.iterSet N ys i) a)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin 44, j.val < 4 → y.regs j = x.regs j := by
  obtain ⟨hp, -, -, hN, hys, hi, hilt⟩ := hst
  have h := IterStepW.set_hyps (O := O) (w := w) ys (a.get N)
  exact exec 4 1 (by omega) (by omega) x (SetInstListAt w · · ys ·)
    (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) h.1 h.2
    hf hp hN hys hi hilt ha hfit

/-- **The iterated CL_Hyper states on the word RAM**: one resumption is `setCoResume O`. -/
theorem exec_iterHyper {w : ℕ} (x : Data 44) {N f i : ℕ} {hs : List (HyperInst N)} {a : Ans}
    (hf : x.regs frontier = f) (hst : SetStateAt O w x.mem (x.regs pf) (.iterHyper N hs i) f)
    (ha : CoAnsAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program 3 2) x y (time N) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (setCoResume O (.iterHyper N hs i) a)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin 44, j.val < 4 → y.regs j = x.regs j := by
  obtain ⟨hp, -, -, hN, hhs, hi, hilt⟩ := hst
  have h := IterStepW.hyper_hyps (O := O) (w := w) hs (a.get N)
  exact exec 3 2 (by omega) (by omega) x (HyperInstListAt w · · hs ·)
    (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) h.1 h.2
    hf hp hN hhs hi hilt ha hfit

end IterResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
