import ShortestVectorLIP.WordRAM.SW19.CoObj
import ShortestVectorLIP.WordRAM.SW19.CoApiGet
import ShortestVectorLIP.WordRAM.SW19.CoApiBranch

/-!
# [SW19, Theorem 17] on the word RAM: the states and the start of CL_Object (M9, W6)

The memory representation of the states of CL_Object (`objCo O`, `WordRAM/SW19/CoObj.lean`), the
interface of the last step of the set case (`ObjSetFin`), and the start transition `ObjStartW`. It
proves no numbered statement of [SW19] or of the paper.

## States (`ObjStateAt`, frames written once at the frontier, cell `0` = `5`, cell `1` = kind)

* `final N`: `[5, 0, N]`;
* `ent N X D i accRev`: `[5, 1, →r, i, →chain]`, `r` the request record of `.obj N X D` (`CoReqAt`),
  `i < |entries|`, the chain `[→Λ, →next]` of the answers so far, most recent first
  (`MatchChainAt`);
* `iterInt N rest`: `[5, 2, N, →Λs, j]`, `Λs` an `LCosetListAt` with `rest = Λs.drop j`;
* `iterSet N rest`: `[5, 3, N, →xs, j]`, `xs` an array of pointers to instances of CL_Set
  (`ObjInstListAt`) with `rest = xs.drop j`.

## The set case after the entries (`ObjSetFin`)

After the last entry of a set `{X₁, …, X_t}`, CL_Object computes the instances of CL_Set
`objSetInstsL (ser O) l Λs` (keys `cform (ser O)`, an ordered partition, `objClassInst`) and issues
the first request of the iterated instance. That step needs a general relabeling of stored objects
and the ordered partitions of stage W5; it is an interface here (`ObjSetFin O`: a program on the roles
`sfQ` (request), `sfArr` (the answers, `LCosetListAt`), `sfBeta`, `sfHalf`, `sfFr`, `sfRes`, with
its contract), so that the transitions of CL_Object are parametric in it.

## `ObjStartW`

From the request `[5, N, →X, →Δρ]`: a vertex `v` gives the request `[0, N, v, →Δρ]` of CL_Point and
the frame `[5, 0, N]`; a labeling coset (whose node is a coset node, `lcosetAt_iff_hfObjAt`) the request
`[2, N, →X, →Δρ]` of CL_Int and the frame `[5, 0, N]`; a tuple or set with entries the request
`[5, N, →X₁, →Δρ]` and the frame `[5, 1, →r, 0, 0]`; an empty tuple or set the done record
`[1, →Δρ]`.
Straight-line code, at most `startTime = 60` instructions and cells.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLObj

/-! ### Layouts -/

section Layout

/-- **A list of instances of CL_Set** at `q`: the length, then a pointer to the instance `xs[k]`
(`SetInstAt`) at `q + 1 + k`, all below `f`. -/
def ObjInstListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (xs : List (SetInst N)) (f : ℕ) : Prop :=
  q + 1 + xs.length ≤ f ∧ m q = xs.length ∧
    ∀ k (hk : k < xs.length), SetInstAt w m (m (q + 1 + k)) xs[k] f

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

theorem ObjInstListAt.mono_mem {q f : ℕ} {xs : List (SetInst N)} (h : ObjInstListAt w m q xs f)
    (hm : ∀ a < f, m' a = m a) : ObjInstListAt w m' q xs f := by
  obtain ⟨hq, hlen, hk⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk' => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hk k hk').mono_mem hm

theorem ObjInstListAt.mono {q f f' : ℕ} {xs : List (SetInst N)} (h : ObjInstListAt w m q xs f)
    (hf : f ≤ f') : ObjInstListAt w m q xs f' :=
  ⟨by have := h.1; omega, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- **The states of CL_Object in memory** (see the module docstring). -/
def ObjStateAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) : ObjSt → ℕ → Prop
  | .final N, f => p + 2 < f ∧ m p = 5 ∧ m (p + 1) = 0 ∧ m (p + 2) = N
  | .ent N X D i acc, f => p + 4 < f ∧ m p = 5 ∧ m (p + 1) = 1 ∧
      CoReqAt w m (m (p + 2)) (.obj N X D) f ∧ m (p + 3) = i ∧ i < (objEntries X).length ∧
      acc.length = i ∧ MatchChainAt w m (m (p + 4)) acc f
  | .iterInt N rest, f => p + 4 < f ∧ m p = 5 ∧ m (p + 1) = 2 ∧ m (p + 2) = N ∧
      ∃ Λs : List (LCoset N), LCosetListAt w m (m (p + 3)) Λs f ∧ m (p + 4) ≤ Λs.length ∧
        rest = Λs.drop (m (p + 4))
  | .iterSet N rest, f => p + 4 < f ∧ m p = 5 ∧ m (p + 1) = 3 ∧ m (p + 2) = N ∧
      ∃ xs : List (SetInst N), ObjInstListAt w m (m (p + 3)) xs f ∧ m (p + 4) ≤ xs.length ∧
        rest = xs.drop (m (p + 4))

/-- **Frame.** A state below `f` stays valid when memory below `f` is unchanged. -/
theorem ObjStateAt.mono_mem {p f : ℕ} {s : ObjSt} (h : ObjStateAt w m p s f)
    (hm : ∀ a < f, m' a = m a) : ObjStateAt w m' p s f := by
  cases s with
  | final N =>
    obtain ⟨hp, h0, h1, h2⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2]⟩
  | ent N X D i acc =>
    obtain ⟨hp, h0, h1, hr, h3, hi, hacc, hch⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1], ?_,
      by rw [hm (p + 3) (by omega), h3], hi, hacc, ?_⟩
    · rw [hm (p + 2) (by omega)]
      exact hr.mono_mem hm
    · rw [hm (p + 4) (by omega)]
      exact hch.mono_mem hm
  | iterInt N rest =>
    obtain ⟨hp, h0, h1, h2, Λs, hl, hj, hrest⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], Λs, ?_, ?_, ?_⟩
    · rw [hm (p + 3) (by omega)]
      exact hl.mono_mem hm
    · rw [hm (p + 4) (by omega)]
      exact hj
    · rw [hm (p + 4) (by omega)]
      exact hrest
  | iterSet N rest =>
    obtain ⟨hp, h0, h1, h2, xs, hl, hj, hrest⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], xs, ?_, ?_, ?_⟩
    · rw [hm (p + 3) (by omega)]
      exact hl.mono_mem hm
    · rw [hm (p + 4) (by omega)]
      exact hj
    · rw [hm (p + 4) (by omega)]
      exact hrest

/-- Raising the bound keeps a state valid. -/
theorem ObjStateAt.mono {p f f' : ℕ} {s : ObjSt} (h : ObjStateAt w m p s f) (hf : f ≤ f') :
    ObjStateAt w m p s f' := by
  cases s with
  | final N => exact ⟨by have := h.1; omega, h.2⟩
  | ent N X D i acc =>
    obtain ⟨hp, h0, h1, hr, h3, hi, hacc, hch⟩ := h
    exact ⟨by omega, h0, h1, hr.mono hf, h3, hi, hacc, hch.mono hf⟩
  | iterInt N rest =>
    obtain ⟨hp, h0, h1, h2, Λs, hl, hj, hrest⟩ := h
    exact ⟨by omega, h0, h1, h2, Λs, hl.mono hf, hj, hrest⟩
  | iterSet N rest =>
    obtain ⟨hp, h0, h1, h2, xs, hl, hj, hrest⟩ := h
    exact ⟨by omega, h0, h1, h2, xs, hl.mono hf, hj, hrest⟩

/-- The first cell of a state is `5`. -/
theorem ObjStateAt.tag {p f : ℕ} {s : ObjSt} (h : ObjStateAt w m p s f) : p < f ∧ m p = 5 := by
  cases s with
  | final N => exact ⟨by have := h.1; omega, h.2.1⟩
  | ent N X D i acc => exact ⟨by have := h.1; omega, h.2.1⟩
  | iterInt N rest => exact ⟨by have := h.1; omega, h.2.1⟩
  | iterSet N rest => exact ⟨by have := h.1; omega, h.2.1⟩

/-- The states of CL_Object as a memory representation. -/
def objStateRep (O : MembershipOracle) : MemRep (objCo O).σ :=
  ⟨ObjStateAt, fun h hm => ObjStateAt.mono_mem h hm, fun h hf => ObjStateAt.mono h hf⟩

end Layout

/-! ### The set case after the entries -/

section SetFin

/-- Set-final role: the request record (kept). -/
abbrev sfQ {M : ℕ} : Fin (6 + M) := ⟨0, by omega⟩
/-- Set-final role: the answers of the entries (`LCosetListAt`; kept). -/
abbrev sfArr {M : ℕ} : Fin (6 + M) := ⟨1, by omega⟩
/-- Set-final role: `radix w` (kept). -/
abbrev sfBeta {M : ℕ} : Fin (6 + M) := ⟨2, by omega⟩
/-- Set-final role: `w / 2` (kept). -/
abbrev sfHalf {M : ℕ} : Fin (6 + M) := ⟨3, by omega⟩
/-- Set-final role: the frontier. -/
abbrev sfFr {M : ℕ} : Fin (6 + M) := ⟨4, by omega⟩
/-- Set-final role: the outcome record. -/
abbrev sfRes {M : ℕ} : Fin (6 + M) := ⟨5, by omega⟩

/-- **Word-RAM code for the set case of CL_Object after the entries**: from the request record of
`.obj N (.set l) D` at `sfQ` and the answers `Λs` of the entries (`|Λs| = |l| > 0`) at `sfArr`, the
outcome record of `objSetIter N (objSetInstsL (ser O) l Λs) D` (the first request of the iterated
instance of CL_Set on the classes, with the frame of the state `iterSet`) at `sfRes`, written above
the initial frontier, within `time l Λs D` instructions and cells. -/
structure ObjSetFin (O : MembershipOracle) where
  /-- The registers beyond the six roles. -/
  rk : ℕ
  /-- The program. -/
  code : Code .standard (6 + rk)
  /-- The bound on instructions and cells. -/
  time : ∀ {N : ℕ}, List (HFObj N) → List (LCoset N) → LCoset N → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data (6 + rk)) {N f : ℕ} {l : List (HFObj N)} {Λs : List (LCoset N)}
    {D : LCoset N}, 2 ≤ w → x.regs sfBeta = radix w → x.regs sfHalf = w / 2 →
    x.regs sfFr = f → CoReqAt w x.mem (x.regs sfQ) (.obj N (.set l) D) f →
    LCosetListAt w x.mem (x.regs sfArr) Λs f → Λs.length = l.length → 0 < l.length →
    Fits w (f + time l Λs D) →
    ∃ y, ExecWithin w code x y (time l Λs D) ∧
      GYieldAt coRep (objStateRep O) w y.mem (y.regs sfRes)
        (objSetIter N (objSetInstsL (ser O) l Λs) D) (y.regs sfFr) ∧
      f ≤ y.regs sfFr ∧ y.regs sfFr ≤ f + time l Λs D ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs sfBeta = x.regs sfBeta ∧ y.regs sfHalf = x.regs sfHalf

end SetFin

/-! ### Registers of the transitions -/

namespace ObjW

/-- Constant one. -/
abbrev one {M : ℕ} : Fin (7 + (24 + M)) := ⟨7, by omega⟩
/-- Constant two. -/
abbrev two {M : ℕ} : Fin (7 + (24 + M)) := ⟨8, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (7 + (24 + M)) := ⟨9, by omega⟩
/-- Constant five. -/
abbrev five {M : ℕ} : Fin (7 + (24 + M)) := ⟨10, by omega⟩
/-- Address scratch. -/
abbrev t {M : ℕ} : Fin (7 + (24 + M)) := ⟨11, by omega⟩
/-- The degree `N`. -/
abbrev n {M : ℕ} : Fin (7 + (24 + M)) := ⟨12, by omega⟩
/-- The object `X`. -/
abbrev px {M : ℕ} : Fin (7 + (24 + M)) := ⟨13, by omega⟩
/-- The allowed coset `Δρ`. -/
abbrev pd {M : ℕ} : Fin (7 + (24 + M)) := ⟨14, by omega⟩
/-- The tag of `X`. -/
abbrev tg {M : ℕ} : Fin (7 + (24 + M)) := ⟨15, by omega⟩
/-- The request record of the state. -/
abbrev q {M : ℕ} : Fin (7 + (24 + M)) := ⟨16, by omega⟩
/-- The new request record. -/
abbrev rq {M : ℕ} : Fin (7 + (24 + M)) := ⟨17, by omega⟩
/-- The new frame. -/
abbrev fr {M : ℕ} : Fin (7 + (24 + M)) := ⟨18, by omega⟩
/-- Value scratch. -/
abbrev v {M : ℕ} : Fin (7 + (24 + M)) := ⟨19, by omega⟩
/-- The kind of a state. -/
abbrev kd {M : ℕ} : Fin (7 + (24 + M)) := ⟨20, by omega⟩
/-- The index `i` or `j` of a state. -/
abbrev ix {M : ℕ} : Fin (7 + (24 + M)) := ⟨21, by omega⟩
/-- The chain of answers. -/
abbrev ch {M : ℕ} : Fin (7 + (24 + M)) := ⟨22, by omega⟩
/-- The answer read at `N`. -/
abbrev lam {M : ℕ} : Fin (7 + (24 + M)) := ⟨23, by omega⟩
/-- A length. -/
abbrev len {M : ℕ} : Fin (7 + (24 + M)) := ⟨24, by omega⟩
/-- An array. -/
abbrev arr {M : ℕ} : Fin (7 + (24 + M)) := ⟨25, by omega⟩
/-- Loop counter. -/
abbrev k {M : ℕ} : Fin (7 + (24 + M)) := ⟨26, by omega⟩
/-- Scratch. -/
abbrev u {M : ℕ} : Fin (7 + (24 + M)) := ⟨27, by omega⟩
/-- Constant three. -/
abbrev three {M : ℕ} : Fin (7 + (24 + M)) := ⟨28, by omega⟩
/-- Constant four. -/
abbrev four {M : ℕ} : Fin (7 + (24 + M)) := ⟨29, by omega⟩
/-- The tag of the requests of the iterated instance (`2` or `4`). -/
abbrev rtg {M : ℕ} : Fin (7 + (24 + M)) := ⟨30, by omega⟩

end ObjW

/-! ### The start transition -/

namespace ObjStartW

open ObjW

variable {M : ℕ}

/-- **The start of CL_Object** (see the module docstring). -/
def startCode : Code .standard (7 + (24 + M)) := ram[
  one ← #1; two ← #2; zero ← #0; five ← #5;
  t ← coPa + one; n ← *t; t ← t + one; px ← *t; t ← t + one; pd ← *t; tg ← *px; rq ← coFr;
  if tg = zero then [
    t ← px + one; v ← *t;
    *rq ← zero; t ← rq + one; *t ← n; t ← t + one; *t ← v; t ← t + one; *t ← pd;
    fr ← t + one; *fr ← five; t ← fr + one; *t ← zero; t ← t + one; *t ← n;
    coRes ← t + one; *coRes ← zero; t ← coRes + one; *t ← rq; t ← t + one; *t ← fr;
    coFr ← t + one ]
  else [ if tg = one then [
    *rq ← two; t ← rq + one; *t ← n; t ← t + one; *t ← px; t ← t + one; *t ← pd;
    fr ← t + one; *fr ← five; t ← fr + one; *t ← zero; t ← t + one; *t ← n;
    coRes ← t + one; *coRes ← zero; t ← coRes + one; *t ← rq; t ← t + one; *t ← fr;
    coFr ← t + one ]
  else [ t ← px + one; len ← *t;
    if len = zero then [ coRes ← coFr; *coRes ← one; t ← coRes + one; *t ← pd; coFr ← t + one ]
    else [ t ← t + one; v ← *t;
      *rq ← five; t ← rq + one; *t ← n; t ← t + one; *t ← v; t ← t + one; *t ← pd;
      fr ← t + one; *fr ← five; t ← fr + one; *t ← one; t ← t + one; *t ← coPa;
      t ← t + one; *t ← zero; t ← t + one; *t ← zero;
      coRes ← t + one; *coRes ← zero; t ← coRes + one; *t ← rq; t ← t + one; *t ← fr;
      coFr ← t + one ] ] ] ]

/-- The bound on the instructions and cells of the start. -/
def startTime : ℕ := 60

variable {O : MembershipOracle}

set_option maxHeartbeats 8000000 in
/-- **The start of CL_Object on the word RAM**: from the request `.obj N X D` at `coPa`, the outcome
record of `(objCo O).start (.obj N X D)` at `coRes`, within `startTime` instructions and cells. -/
theorem exec {w : ℕ} (x : Data (7 + (24 + M))) {f N : ℕ} {X : HFObj N} {D : LCoset N}
    (hf : x.regs coFr = f) (hreq : CoReqAt w x.mem (x.regs coPa) (.obj N X D) f)
    (hfit : Fits w (f + startTime)) :
    CitedRun w startCode x coFr [coEnv, coBeta, coHalf] f startTime
      fun y => GYieldAt coRep (objStateRep O) w y.mem (y.regs coRes)
        ((objCo O).start (.obj N X D)) (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs coPa = p := ⟨_, rfl⟩
  rw [hP] at hreq
  have hreq0 := hreq
  obtain ⟨hPf, h0, h1, h2, h3⟩ := hreq
  obtain ⟨PX, hPX⟩ : ∃ p, x.mem (P + 2) = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.mem (P + 3) = p := ⟨_, rfl⟩
  have hN : x.mem (P + 1) = N := h1
  have hX : HFObjAt w x.mem PX X f := by rw [← hPX]; exact h2
  have hD : LCosetAt w x.mem PD D f := by rw [← hPD]; exact h3
  have hst : startTime = 60 := rfl
  rw [hst] at hfit ⊢
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f5 : Fits w 5 := hfit.of_le (by omega)
  have fP : Fits w (P + 1 + 1 + 1) := hfit.of_le (by omega)
  have fF : ∀ j ≤ 20, Fits w (f + j) := fun j hj => hfit.of_le (by omega)
  have f₁ := fF 1 (by omega)
  have f₂ : Fits w (f + 1 + 1) := fF 2 (by omega)
  have f₃ : Fits w (f + 1 + 1 + 1) := fF 3 (by omega)
  have f₄ : Fits w (f + 1 + 1 + 1 + 1) := fF 4 (by omega)
  have f₅ : Fits w (f + 1 + 1 + 1 + 1 + 1) := fF 5 (by omega)
  have f₆ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := fF 6 (by omega)
  have f₇ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fF 7 (by omega)
  have f₈ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fF 8 (by omega)
  have f₉ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fF 9 (by omega)
  have f₁₀ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fF 10 (by omega)
  have f₁₁ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fF 11 (by omega)
  have f₁₂ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fF 12 (by omega)
  have f₁₃ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fF 13 (by omega)
  have hDlow : ∀ (m : ℕ → ℕ), (∀ c < f, m c = x.mem c) → ∀ F, f ≤ F → LCosetAt w m PD D F :=
    fun m hm F hF => (hD.mono_mem hm).mono hF
  unfold startCode
  cases X with
  | vertex v =>
    obtain ⟨hpx, htag, hv⟩ : PX + 1 < f ∧ x.mem PX = 0 ∧ x.mem (PX + 1) = v := by
      cases hX with
      | vertex _ hp ht hv => exact ⟨hp, ht, hv⟩
    have fX : Fits w (PX + 1) := hfit.of_le (by omega)
    wram_exec [hP, hN, hPX, hPD, htag, hv, hf]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp, ?_⟩
    · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
      · show CoReqAt w _ _ (.point N v D) _
        refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
        · show _ = (v : ℕ)
          wram_simp
        · show LCosetAt w _ _ D _
          wram_simp
          exact hDlow _ (fun c hc => by sw19co_upd) _ (by omega)
      · show ObjStateAt w _ _ (.final N) _
        refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> wram_simp
  | coset ρ S =>
    obtain ⟨hpx, htag⟩ : PX + 2 < f ∧ x.mem PX = 1 := by
      cases hX with
      | coset _ _ hp ht _ _ => exact ⟨hp, ht⟩
    have hT : LCosetAt w x.mem PX (ρ, S) f := lcosetAt_iff_hfObjAt.2 hX
    wram_exec [hP, hN, hPX, hPD, htag, hf]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp, ?_⟩
    · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
      · show CoReqAt w _ _ (.int N (ρ, S) D) _
        refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
        · show LCosetAt w _ _ (ρ, S) _
          wram_simp
          exact (hT.mono_mem fun c hc => by sw19co_upd).mono (by omega)
        · show LCosetAt w _ _ D _
          wram_simp
          exact hDlow _ (fun c hc => by sw19co_upd) _ (by omega)
      · show ObjStateAt w _ _ (.final N) _
        refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> wram_simp
  | tuple l =>
    obtain ⟨hpx, htag, hlen, hent⟩ : PX + 1 + l.length < f ∧ x.mem PX = 2 ∧
        x.mem (PX + 1) = l.length ∧
        ∀ (i : ℕ) (hi : i < l.length), HFObjAt w x.mem (x.mem (PX + 2 + i)) l[i] f := by
      cases hX with
      | tuple _ hp ht hl he => exact ⟨hp, ht, hl, he⟩
    have fX : Fits w (PX + 1 + 1) := hfit.of_le (by omega)
    have ht0 : ¬(2 = 0) := by omega
    have ht1 : ¬(2 = 1) := by omega
    rcases l with _ | ⟨Y, l'⟩
    · have hl0 : x.mem (PX + 1) = 0 := hlen
      have e : (objCo O).start (.obj N (.tuple []) D) = .done ⟨N, D⟩ := by
        show objEntStart O N (.tuple []) D = _
        unfold objEntStart
        rw [dite_eq_right (by simp [objEntries])]
        rfl
      rw [e]
      wram_exec [hP, hN, hPX, hPD, htag, hl0, hf]
      refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp, ?_⟩
      · refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
        show LCosetAt w _ _ D _
        wram_simp
        exact hDlow _ (fun c hc => by sw19co_upd) _ (by omega)
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> wram_simp
    · have hlpos : x.mem (PX + 1) = l'.length + 1 := hlen
      have hY : HFObjAt w x.mem (x.mem (PX + 1 + 1)) Y f := by
        have := hent 0 (by simp)
        rwa [show PX + 2 + 0 = PX + 1 + 1 by omega] at this
      obtain ⟨PY, hPY⟩ : ∃ p, x.mem (PX + 1 + 1) = p := ⟨_, rfl⟩
      rw [hPY] at hY
      have hne : ¬(l'.length + 1 = 0) := by omega
      have e : (objCo O).start (.obj N (.tuple (Y :: l')) D) =
          .call (.obj N Y D) (.ent N (.tuple (Y :: l')) D 0 []) := by
        show objEntStart O N (.tuple (Y :: l')) D = _
        unfold objEntStart
        rw [dite_eq_left (by simp [objEntries])]
        rfl
      rw [e]
      wram_exec [hP, hN, hPX, hPD, htag, hlpos, hPY, hf]
      refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp, ?_⟩
      · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
        · show CoReqAt w _ _ (.obj N Y D) _
          refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
          · show HFObjAt w _ _ Y _
            wram_simp
            exact (show CoReqField w _ PY (.obj N Y D) _ from
              (show CoReqField w x.mem PY (.obj N Y D) f from hY).mono_mem
                fun c hc => by sw19co_upd).mono (by omega)
          · show LCosetAt w _ _ D _
            wram_simp
            exact hDlow _ (fun c hc => by sw19co_upd) _ (by omega)
        · show ObjStateAt w _ _ (.ent N (.tuple (Y :: l')) D 0 []) _
          refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, ?_, by wram_simp,
            by simp [objEntries], rfl, trivial⟩
          wram_simp
          exact (hreq0.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> wram_simp
  | set l =>
    obtain ⟨hpx, htag, hlen, hent⟩ : PX + 1 + l.length < f ∧ x.mem PX = 3 ∧
        x.mem (PX + 1) = l.length ∧
        ∀ (i : ℕ) (hi : i < l.length), HFObjAt w x.mem (x.mem (PX + 2 + i)) l[i] f := by
      cases hX with
      | set _ hp ht hl he => exact ⟨hp, ht, hl, he⟩
    have fX : Fits w (PX + 1 + 1) := hfit.of_le (by omega)
    have ht0 : ¬(3 = 0) := by omega
    have ht1 : ¬(3 = 1) := by omega
    rcases l with _ | ⟨Y, l'⟩
    · have hl0 : x.mem (PX + 1) = 0 := hlen
      have e : (objCo O).start (.obj N (.set []) D) = .done ⟨N, D⟩ := by
        show objEntStart O N (.set []) D = _
        unfold objEntStart
        rw [dite_eq_right (by simp [objEntries])]
        have e0 : objSetInstsL (ser O) ([] : List (HFObj N)) [] = [] := by
          simp [objSetInstsL, ordClasses, keyList]
        show objSetIter N (objSetInstsL (ser O) [] []) D = _
        rw [e0]
        rfl
      rw [e]
      wram_exec [hP, hN, hPX, hPD, htag, hl0, hf]
      refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp, ?_⟩
      · refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
        show LCosetAt w _ _ D _
        wram_simp
        exact hDlow _ (fun c hc => by sw19co_upd) _ (by omega)
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> wram_simp
    · have hlpos : x.mem (PX + 1) = l'.length + 1 := hlen
      have hY : HFObjAt w x.mem (x.mem (PX + 1 + 1)) Y f := by
        have := hent 0 (by simp)
        rwa [show PX + 2 + 0 = PX + 1 + 1 by omega] at this
      obtain ⟨PY, hPY⟩ : ∃ p, x.mem (PX + 1 + 1) = p := ⟨_, rfl⟩
      rw [hPY] at hY
      have hne : ¬(l'.length + 1 = 0) := by omega
      have e : (objCo O).start (.obj N (.set (Y :: l')) D) =
          .call (.obj N Y D) (.ent N (.set (Y :: l')) D 0 []) := by
        show objEntStart O N (.set (Y :: l')) D = _
        unfold objEntStart
        rw [dite_eq_left (by simp [objEntries])]
        rfl
      rw [e]
      wram_exec [hP, hN, hPX, hPD, htag, hlpos, hPY, hf]
      refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp, ?_⟩
      · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
        · show CoReqAt w _ _ (.obj N Y D) _
          refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
          · show HFObjAt w _ _ Y _
            wram_simp
            exact (show CoReqField w _ PY (.obj N Y D) _ from
              (show CoReqField w x.mem PY (.obj N Y D) f from hY).mono_mem
                fun c hc => by sw19co_upd).mono (by omega)
          · show LCosetAt w _ _ D _
            wram_simp
            exact hDlow _ (fun c hc => by sw19co_upd) _ (by omega)
        · show ObjStateAt w _ _ (.ent N (.set (Y :: l')) D 0 []) _
          refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, ?_, by wram_simp,
            by simp [objEntries], rfl, trivial⟩
          wram_simp
          exact (hreq0.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> wram_simp

end ObjStartW

end ShortestVectorLIP.WordRAM.SW19W
