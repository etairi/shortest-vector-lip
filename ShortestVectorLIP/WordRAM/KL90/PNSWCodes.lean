import ShortestVectorLIP.WordRAM.KL90.SolNormCodes
import ShortestVectorLIP.WordRAM.KL90.PreimageW
import ShortestVectorLIP.WordRAM.Groups.PairStabilizer
import ShortestVectorLIP.Algorithm.KL90.PNS

/-!
# [KL90] stage W4 on the word RAM: interfaces and records of Luks's simplicity test

Luks's PNS (`Algorithm/KL90/PNS.lean`: the halving loop of Luk87, Problem 5.1, around one round of
Problem 5.2, `Algorithm/KL90/PNSRound.lean`, with TEST_ACTION of p. 95, `Algorithm/KL90/PNSTest.lean`)
runs on the generic word-RAM driver `WordRAM/Machine/GDriver.lean` as the coroutine `pnsCo O`. This
file fixes the interfaces of the programs and the memory representations of the requests and
answers of the coroutine. No result of the paper is proved here.

## Code structures

As for SOL-NORM (`SolNormCodes.lean`), the parts of the test enter as word-RAM codes with a contract
in the shape `CitedRun` of `WordRAM/OracleContracts.lean` and a monotone instruction bound:

* `PnsRoundCode O`: one round, `pnsRound O T`, from generators `T` of degree `k` (in `nn`), as a tag
  (`0` simple, `1` normal, `2` smaller), the degree of a smaller action and a list (`RoundOutAt`);
* `PnsRestCode O`: Steps 2–7, `pnsRest O thr T` (the threshold `thr` in a register);
* `TestActCode O R RC rel`: TEST_ACTION, `testAction O thr (rel c) S x₀ fuel`, for an action of the
  permutations on points of a family `X N` represented by `R` (PairStabilizer's `PtRep`), with a
  decided invariant relation `rel c` for a context `c` represented by `RC` (`TestOutAt`); it also
  returns the flag of its guard (`2 ≤ |orbit|` and the enumeration closed within the fuel) and, if
  set, the images `S.map (primAct …)` of the generators on the blocks of the minimal block system
  (Step 1 of a round continues with them). Only under the guard are the images computable in
  polynomial time.

The concrete programs instantiate them; programs built on these structures read only their `code`
fields, so after instantiation there is one fixed program.

## Representations (for the generic driver), parameters `m` (degree) and `s` (generators)

* requests `⟨k, U⟩` (`PnsReqAt m s`): the record `[k, →U]` with `k ≤ m` and `|U| = s`;
* answers (`PnsAnsAt O m s`): `none` is `[0]`; `some ps` is a record `[1, k, →U, →N]` with
  `ps = N.map (progOf O U)`, `k ≤ m`, `|U| = s`, `|N| ≤ (m + m²)²`. The straight-line programs are
  never written: they are the oracle's programs for the entries of `N` over `U`, recomputed by the
  final evaluation (`slpMap`, `SLPMapListW`);
* the environment and the suspended states (`σ = Unit`): the trivial representation `gTrueRep`.

## Record writers (`PnsRecW`)

`ansSome` (the answer `[1, k, →U, →N]` and the outcome `done`), `callReq` (the request `[k', →U']`
and the outcome `call`), `doneAns` (the outcome `done a` for an answer at a given address); with
the lemmas stating the written cells as outcomes (`gYieldAt_pnsDoneNone`, `gYieldAt_ansSome`,
`gYieldAt_callReq`, `gYieldAt_doneAns`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Outcomes of a round and of TEST_ACTION in registers -/

section OutRegs

/-- **The outcome of a round in registers**: tag `0` for `simple`; tag `1` and the list `N` at `p`
for `normal N`; tag `2`, the degree `k'` in `dg` and the list `U` at `p` for `smaller k' U`. -/
def RoundOutAt (w : ℕ) (m : ℕ → ℕ) (tg dg p : ℕ) {k : ℕ} : RoundOut k → ℕ → Prop
  | .simple, _ => tg = 0
  | .normal N, f => tg = 1 ∧ PermListAt w m p N f
  | .smaller k' U, f => tg = 2 ∧ dg = k' ∧ PermListAt w m p U f

/-- **The outcome of TEST_ACTION in registers**: tag `0` for `pass`; tag `1` and the list at `p` for
`normal N`; tag `2`, the degree in `dg` and the list at `p` for `smaller k' U`. -/
def TestOutAt (w : ℕ) (m : ℕ → ℕ) (tg dg p : ℕ) {k : ℕ} : TestOut k → ℕ → Prop
  | .pass, _ => tg = 0
  | .normal N, f => tg = 1 ∧ PermListAt w m p N f
  | .smaller k' U, f => tg = 2 ∧ dg = k' ∧ PermListAt w m p U f

variable {w : ℕ} {m m' : ℕ → ℕ} {tg dg p f : ℕ} {k : ℕ}

theorem RoundOutAt.mono_mem {o : RoundOut k} (h : RoundOutAt w m tg dg p o f)
    (hm : ∀ a < f, m' a = m a) : RoundOutAt w m' tg dg p o f := by
  cases o with
  | simple => exact h
  | normal N => exact ⟨h.1, h.2.mono_mem hm⟩
  | smaller k' U => exact ⟨h.1, h.2.1, h.2.2.mono_mem hm⟩

theorem RoundOutAt.mono {o : RoundOut k} {f' : ℕ} (h : RoundOutAt w m tg dg p o f) (hf : f ≤ f') :
    RoundOutAt w m tg dg p o f' := by
  cases o with
  | simple => exact h
  | normal N => exact ⟨h.1, h.2.mono hf⟩
  | smaller k' U => exact ⟨h.1, h.2.1, h.2.2.mono hf⟩

theorem TestOutAt.mono_mem {o : TestOut k} (h : TestOutAt w m tg dg p o f)
    (hm : ∀ a < f, m' a = m a) : TestOutAt w m' tg dg p o f := by
  cases o with
  | pass => exact h
  | normal N => exact ⟨h.1, h.2.mono_mem hm⟩
  | smaller k' U => exact ⟨h.1, h.2.1, h.2.2.mono_mem hm⟩

theorem TestOutAt.mono {o : TestOut k} {f' : ℕ} (h : TestOutAt w m tg dg p o f) (hf : f ≤ f') :
    TestOutAt w m tg dg p o f' := by
  cases o with
  | pass => exact h
  | normal N => exact ⟨h.1, h.2.mono hf⟩
  | smaller k' U => exact ⟨h.1, h.2.1, h.2.2.mono hf⟩

end OutRegs

/-! ### Code structures -/

/-- **One round of Luks's simplicity test on the word RAM**: a program computing `pnsRound O T`
(`Algorithm/KL90/PNSRound.lean`, Luk87, Problem 5.2) as `RoundOutAt`, within `time k |T|`
instructions (which also bound the allocation). -/
structure PnsRoundCode (O : MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `T` (`PermListAt`). -/
  pT : Fin r
  /-- Input: the degree `k`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: the tag of the outcome. -/
  tag : Fin r
  /-- Output: the degree of a smaller action. -/
  deg : Fin r
  /-- Output: a pointer to the list of the outcome. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pT, nn, beta, half, frontier, tag, deg, res].Nodup
  /-- The instruction bound (degree, number of generators). -/
  time : ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {k k' s s' : ℕ}, k ≤ k' → s ≤ s' → time k s ≤ time k' s'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {k f : ℕ} {T : List (Equiv.Perm (Fin k))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = k →
    PermListAt w x.mem (x.regs pT) T f → Fits w (f + time k T.length) →
    CitedRun w code x frontier [pT, nn, beta, half] f (time k T.length) fun y =>
      RoundOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (pnsRound O T) (y.regs frontier)

/-- `PnsRoundCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem PnsRoundCode.exec_rename {O : MembershipOracle} (R : PnsRoundCode O) {r' : ℕ}
    {g : Fin R.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {k f : ℕ}
    {T : List (Equiv.Perm (Fin k))} (hw : 2 ≤ w) (hbeta : x.regs (g R.beta) = radix w)
    (hhalf : x.regs (g R.half) = w / 2) (hf : x.regs (g R.frontier) = f)
    (hnn : x.regs (g R.nn) = k) (hT : PermListAt w x.mem (x.regs (g R.pT)) T f)
    (hfit : Fits w (f + R.time k T.length)) :
    CitedRunIn g w R.code x R.frontier [R.pT, R.nn, R.beta, R.half] f (R.time k T.length)
      fun y => RoundOutAt w y.mem (y.regs R.tag) (y.regs R.deg) (y.regs R.res) (pnsRound O T)
        (y.regs R.frontier) :=
  (R.exec (x.comap g) hw hbeta hhalf hf hnn hT hfit).rename hg

/-- **Steps 2–7 of a round on the word RAM**: a program computing `pnsRest O thr T`
(`Algorithm/KL90/PNSRound.lean`) as `RoundOutAt`, within `time k |T|` instructions. -/
structure PnsRestCode (O : MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `T` (`PermListAt`). -/
  pT : Fin r
  /-- Input: the degree `k`. -/
  nn : Fin r
  /-- Input: the threshold `thr`. -/
  thr : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: the tag of the outcome. -/
  tag : Fin r
  /-- Output: the degree of a smaller action. -/
  deg : Fin r
  /-- Output: a pointer to the list of the outcome. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pT, nn, thr, beta, half, frontier, tag, deg, res].Nodup
  /-- The instruction bound (degree, number of generators). -/
  time : ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {k k' s s' : ℕ}, k ≤ k' → s ≤ s' → time k s ≤ time k' s'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {k f h : ℕ} {T : List (Equiv.Perm (Fin k))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = k →
    x.regs thr = h → PermListAt w x.mem (x.regs pT) T f → Fits w (f + time k T.length) →
    CitedRun w code x frontier [pT, nn, thr, beta, half] f (time k T.length) fun y =>
      RoundOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (pnsRest O h T) (y.regs frontier)

/-- `PnsRestCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem PnsRestCode.exec_rename {O : MembershipOracle} (R : PnsRestCode O) {r' : ℕ}
    {g : Fin R.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {k f h : ℕ}
    {T : List (Equiv.Perm (Fin k))} (hw : 2 ≤ w) (hbeta : x.regs (g R.beta) = radix w)
    (hhalf : x.regs (g R.half) = w / 2) (hf : x.regs (g R.frontier) = f)
    (hnn : x.regs (g R.nn) = k) (hthr : x.regs (g R.thr) = h)
    (hT : PermListAt w x.mem (x.regs (g R.pT)) T f) (hfit : Fits w (f + R.time k T.length)) :
    CitedRunIn g w R.code x R.frontier [R.pT, R.nn, R.thr, R.beta, R.half] f (R.time k T.length)
      fun y => RoundOutAt w y.mem (y.regs R.tag) (y.regs R.deg) (y.regs R.res) (pnsRest O h T)
        (y.regs R.frontier) :=
  (R.exec (x.comap g) hw hbeta hhalf hf hnn hthr hT hfit).rename hg

section TestAct

open PairStabW

variable {X : ℕ → Type} [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]

/-- The images of the generators on the blocks of the minimal block system of the orbit, when the
guard of TEST_ACTION holds (the orbit has at least two points and its enumeration is closed within
the fuel; flag `1`, the degree in `dg`, the list at `p`), and the flag `0` otherwise. -/
def PrimImgAt (w : ℕ) (m : ℕ → ℕ) (g2 dg p : ℕ) {N : ℕ} (r : X N → X N → Bool)
    (S : List (Equiv.Perm (Fin N))) (x₀ : X N) (fuel f : ℕ) : Prop :=
  if h : 2 ≤ (orbitPts r S [x₀] fuel).length ∧ (actOrbit r S [x₀] fuel).length ≤ fuel then
    g2 = 1 ∧ dg = (primPts r S x₀ fuel (Nat.lt_of_lt_of_le Nat.zero_lt_two h.1)).length ∧
      PermListAt w m p (S.map (primAct r S x₀ fuel (Nat.lt_of_lt_of_le Nat.zero_lt_two h.1))) f
  else g2 = 0

theorem PrimImgAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {g2 dg p : ℕ} {N : ℕ} {r : X N → X N → Bool}
    {S : List (Equiv.Perm (Fin N))} {x₀ : X N} {fuel f : ℕ} (h : PrimImgAt w m g2 dg p r S x₀ fuel f)
    (hm : ∀ a < f, m' a = m a) : PrimImgAt w m' g2 dg p r S x₀ fuel f := by
  unfold PrimImgAt at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨h.1, h.2.1, h.2.2.mono_mem hm⟩
  · exact h

theorem PrimImgAt.mono {w : ℕ} {m : ℕ → ℕ} {g2 dg p : ℕ} {N : ℕ} {r : X N → X N → Bool}
    {S : List (Equiv.Perm (Fin N))} {x₀ : X N} {fuel f f' : ℕ}
    (h : PrimImgAt w m g2 dg p r S x₀ fuel f) (hf : f ≤ f') :
    PrimImgAt w m g2 dg p r S x₀ fuel f' := by
  unfold PrimImgAt at h ⊢
  split_ifs at h ⊢ with h2
  · exact ⟨h.1, h.2.1, h.2.2.mono hf⟩
  · exact h

/-- **TEST_ACTION on the word RAM** (Luk87, p. 95; `Algorithm/KL90/PNSTest.lean`) for the action
of the permutations on the points `X N` (represented by `R`) modulo the decided relation `rel c`
(context `c` represented by `RC`): a program computing `testAction O thr (rel c) S x₀ fuel` as
`TestOutAt`, and the images of the generators on the blocks of the minimal block system
(`PrimImgAt`), within `time N |S| (size c) (size x₀) fuel` instructions. -/
structure TestActCode (O : MembershipOracle) (R : PtRep X) {Cx : ℕ → Type} (RC : PtRep Cx)
    (rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `S` (`PermListAt`). -/
  pS : Fin r
  /-- Input: a pointer to the context `c`. -/
  pc : Fin r
  /-- Input: a pointer to the start point `x₀`. -/
  px : Fin r
  /-- Input: the degree `N`. -/
  nn : Fin r
  /-- Input: the threshold `thr`. -/
  thr : Fin r
  /-- Input: the fuel of the orbit enumeration. -/
  fl : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: the tag of the outcome. -/
  tag : Fin r
  /-- Output: the number of blocks. -/
  deg : Fin r
  /-- Output: a pointer to the list of the outcome. -/
  res : Fin r
  /-- Output: `1` iff the guard of TEST_ACTION holds. -/
  g2 : Fin r
  /-- Output: a pointer to the images of the generators on the blocks. -/
  img : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pS, pc, px, nn, thr, fl, beta, half, frontier, tag, deg, res, g2, img].Nodup
  /-- The instruction bound (degree, generators, size of the context, size of the point, fuel). -/
  time : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {N N' s s' c c' z z' u u' : ℕ}, N ≤ N' → s ≤ s' → c ≤ c' → z ≤ z' → u ≤ u' →
    time N s c z u ≤ time N' s' c' z' u'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f h u : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N}
    {x₀ : X N}, 2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    x.regs nn = N → x.regs thr = h → x.regs fl = u → PermListAt w x.mem (x.regs pS) S f →
    RC.At w x.mem (x.regs pc) c f → R.At w x.mem (x.regs px) x₀ f →
    Fits w (f + time N S.length (RC.size c) (R.size x₀) u) →
    CitedRun w code x frontier [pS, pc, px, nn, thr, fl, beta, half] f
      (time N S.length (RC.size c) (R.size x₀) u) fun y =>
      TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (testAction O h (rel c) S x₀ u)
        (y.regs frontier) ∧
      PrimImgAt w y.mem (y.regs g2) (y.regs deg) (y.regs img) (rel c) S x₀ u (y.regs frontier)

/-- `TestActCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem TestActCode.exec_rename {O : MembershipOracle} {R : PtRep X} {Cx : ℕ → Type}
    {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool} (A : TestActCode O R RC rel)
    {r' : ℕ} {g : Fin A.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {N f h u : ℕ}
    {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N} (hw : 2 ≤ w)
    (hbeta : x.regs (g A.beta) = radix w) (hhalf : x.regs (g A.half) = w / 2)
    (hf : x.regs (g A.frontier) = f) (hnn : x.regs (g A.nn) = N) (hthr : x.regs (g A.thr) = h)
    (hfl : x.regs (g A.fl) = u) (hS : PermListAt w x.mem (x.regs (g A.pS)) S f)
    (hc : RC.At w x.mem (x.regs (g A.pc)) c f) (hx : R.At w x.mem (x.regs (g A.px)) x₀ f)
    (hfit : Fits w (f + A.time N S.length (RC.size c) (R.size x₀) u)) :
    CitedRunIn g w A.code x A.frontier [A.pS, A.pc, A.px, A.nn, A.thr, A.fl, A.beta, A.half] f
      (A.time N S.length (RC.size c) (R.size x₀) u) fun y =>
      TestOutAt w y.mem (y.regs A.tag) (y.regs A.deg) (y.regs A.res)
        (testAction O h (rel c) S x₀ u) (y.regs A.frontier) ∧
      PrimImgAt w y.mem (y.regs A.g2) (y.regs A.deg) (y.regs A.img) (rel c) S x₀ u
        (y.regs A.frontier) :=
  (A.exec (x.comap g) hw hbeta hhalf hf hnn hthr hfl hS hc hx hfit).rename hg

end TestAct

/-! ### Representations of the halving loop -/

section Reps

variable (O : MembershipOracle) (m s : ℕ)

/-- **A request** `⟨k, U⟩` at `p`: the record `[k, →U]` (`PermListAt`), with the run bounds
`k ≤ m` and `|U| = s`, all below `f`. -/
def PnsReqAt (w : ℕ) (mem : ℕ → ℕ) (p : ℕ) : PnsReq → ℕ → Prop
  | ⟨k, U⟩, f => p + 1 < f ∧ mem p = k ∧ k ≤ m ∧ U.length = s ∧
      PermListAt w mem (mem (p + 1)) U f

/-- **An answer** at `p`: `none` is `[0]`; `some ps` is a record `[1, k, →U, →N]` with
`ps = N.map (progOf O U)` (the oracle's programs for the entries of `N` over `U`), `k ≤ m`,
`|U| = s` and `|N| ≤ (m + m²)²`, all below `f`. -/
def PnsAnsAt (w : ℕ) (mem : ℕ → ℕ) (p : ℕ) : Option (List SLP) → ℕ → Prop
  | none, f => p < f ∧ mem p = 0
  | some ps, f => p + 3 < f ∧ mem p = 1 ∧
      ∃ (k : ℕ) (U N : List (Equiv.Perm (Fin k))), ps = N.map (progOf O U) ∧ mem (p + 1) = k ∧
        k ≤ m ∧ U.length = s ∧ N.length ≤ (m + m * m) * (m + m * m) ∧
        PermListAt w mem (mem (p + 2)) U f ∧ PermListAt w mem (mem (p + 3)) N f

variable {O m s}

theorem PnsReqAt.mono_mem {w : ℕ} {mem mem' : ℕ → ℕ} {p : ℕ} {q : PnsReq} {f : ℕ}
    (h : PnsReqAt m s w mem p q f) (hm : ∀ a < f, mem' a = mem a) : PnsReqAt m s w mem' p q f := by
  obtain ⟨k, U⟩ := q
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, by rw [hm p (by omega), h2], h3, h4, ?_⟩
  rw [hm (p + 1) h1]
  exact h5.mono_mem hm

theorem PnsReqAt.mono {w : ℕ} {mem : ℕ → ℕ} {p : ℕ} {q : PnsReq} {f f' : ℕ}
    (h : PnsReqAt m s w mem p q f) (hf : f ≤ f') : PnsReqAt m s w mem p q f' := by
  obtain ⟨k, U⟩ := q
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by omega, h2, h3, h4, h5.mono hf⟩

theorem PnsAnsAt.mono_mem {w : ℕ} {mem mem' : ℕ → ℕ} {p : ℕ} {a : Option (List SLP)} {f : ℕ}
    (h : PnsAnsAt O m s w mem p a f) (hm : ∀ a < f, mem' a = mem a) :
    PnsAnsAt O m s w mem' p a f := by
  cases a with
  | none => exact ⟨h.1, by rw [hm p h.1, h.2]⟩
  | some ps =>
    obtain ⟨h1, h2, k, U, N, h3, h4, h5, h6, h7, h8, h9⟩ := h
    refine ⟨h1, by rw [hm p (by omega), h2], k, U, N, h3, by rw [hm (p + 1) (by omega), h4], h5,
      h6, h7, ?_, ?_⟩
    · rw [hm (p + 2) (by omega)]; exact h8.mono_mem hm
    · rw [hm (p + 3) h1]; exact h9.mono_mem hm

theorem PnsAnsAt.mono {w : ℕ} {mem : ℕ → ℕ} {p : ℕ} {a : Option (List SLP)} {f f' : ℕ}
    (h : PnsAnsAt O m s w mem p a f) (hf : f ≤ f') : PnsAnsAt O m s w mem p a f' := by
  cases a with
  | none => exact ⟨by have := h.1; omega, h.2⟩
  | some ps =>
    obtain ⟨h1, h2, k, U, N, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨by omega, h2, k, U, N, h3, h4, h5, h6, h7, h8.mono hf, h9.mono hf⟩

variable (O m s)

/-- Requests of the halving loop. -/
def pnsReqRep : MemRep PnsReq where
  At w mem p q f := PnsReqAt m s w mem p q f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf

/-- Answers of the halving loop. -/
def pnsAnsRep : MemRep (Option (List SLP)) where
  At w mem p a f := PnsAnsAt O m s w mem p a f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf

/-- **The representations of the halving loop** for the generic driver (trivial environment). -/
def pnsRep : GCoRep PnsReq (Option (List SLP)) :=
  ⟨pnsReqRep m s, pnsAnsRep O m s, GMachineDriver.gTrueRep Unit⟩

end Reps

/-! ### Record writers -/

namespace PnsRecW

variable {r : ℕ}

/-- The answer `[1, k, →U, →N]` at `F` (from `one`, `kd`, `a`, `b`) and the outcome `done`
(`[1, →F]`) at `F + 4`; frontier `F + 6`. -/
def ansSome (frontier res t one kd a b : Fin r) : Code .standard r := ram[
  *frontier ← one; t ← frontier + one; *t ← kd; t ← t + one; *t ← a; t ← t + one; *t ← b;
  res ← t + one; *res ← one; t ← res + one; *t ← frontier; frontier ← t + one ]

/-- The request `[k', →U']` at `F` (from `kd`, `a`) and the outcome `call` (`[0, →F, →F]`, the
state pointer arbitrary) at `F + 2`; frontier `F + 5`. -/
def callReq (frontier res t one zero kd a : Fin r) : Code .standard r := ram[
  *frontier ← kd; t ← frontier + one; *t ← a; res ← t + one; *res ← zero; t ← res + one;
  *t ← frontier; t ← t + one; *t ← frontier; frontier ← t + one ]

/-- The outcome `done` (`[1, →a]`) at `F` for the answer at the address in `a`; frontier `F + 2`. -/
def doneAns (frontier res t one a : Fin r) : Code .standard r := ram[
  res ← frontier; *res ← one; t ← res + one; *t ← a; frontier ← t + one ]

theorem ansSome_exec {frontier res t one kd a b : Fin r}
    (hd : [frontier, res, t, one, kd, a, b].Nodup) {w : ℕ} (x : Data r) {F : ℕ}
    (hF : x.regs frontier = F) (h1 : x.regs one = 1) (hfit : Fits w (F + 6)) :
    ∃ y, ExecWithin w (ansSome frontier res t one kd a b) x y 12 ∧ y.regs res = F + 4 ∧
      y.regs frontier = F + 6 ∧ y.mem F = 1 ∧ y.mem (F + 1) = x.regs kd ∧
      y.mem (F + 2) = x.regs a ∧ y.mem (F + 3) = x.regs b ∧ y.mem (F + 4) = 1 ∧
      y.mem (F + 5) = F ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q, q ≠ res → q ≠ t → q ≠ frontier → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, ⟨d7, d8, d9, d10, d11⟩, ⟨d12, d13, d14, d15⟩,
    ⟨d16, d17, d18⟩, ⟨d19, d20⟩, d21⟩ := hd
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  have f5 : Fits w (F + 5) := hfit.of_le (by omega)
  unfold ansSome
  wram_exec [hF, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, fun c hc => by wram_simp, fun q hq1 hq2 hq3 => by wram_simp⟩

theorem callReq_exec {frontier res t one zero kd a : Fin r}
    (hd : [frontier, res, t, one, zero, kd, a].Nodup) {w : ℕ} (x : Data r) {F : ℕ}
    (hF : x.regs frontier = F) (h1 : x.regs one = 1) (h0 : x.regs zero = 0)
    (hfit : Fits w (F + 5)) :
    ∃ y, ExecWithin w (callReq frontier res t one zero kd a) x y 10 ∧ y.regs res = F + 2 ∧
      y.regs frontier = F + 5 ∧ y.mem F = x.regs kd ∧ y.mem (F + 1) = x.regs a ∧
      y.mem (F + 2) = 0 ∧ y.mem (F + 3) = F ∧ y.mem (F + 4) = F ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q, q ≠ res → q ≠ t → q ≠ frontier → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, ⟨d7, d8, d9, d10, d11⟩, ⟨d12, d13, d14, d15⟩,
    ⟨d16, d17, d18⟩, ⟨d19, d20⟩, d21⟩ := hd
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  unfold callReq
  wram_exec [hF, h1, h0]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun c hc => by wram_simp, fun q hq1 hq2 hq3 => by wram_simp⟩

theorem doneAns_exec {frontier res t one a : Fin r} (hd : [frontier, res, t, one, a].Nodup)
    {w : ℕ} (x : Data r) {F : ℕ} (hF : x.regs frontier = F) (h1 : x.regs one = 1)
    (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w (doneAns frontier res t one a) x y 5 ∧ y.regs res = F ∧
      y.regs frontier = F + 2 ∧ y.mem F = 1 ∧ y.mem (F + 1) = x.regs a ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q, q ≠ res → q ≠ t → q ≠ frontier → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7⟩, ⟨d8, d9⟩, d10⟩ := hd
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  unfold doneAns
  wram_exec [hF, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun c hc => by wram_simp,
    fun q hq1 hq2 hq3 => by wram_simp⟩

end PnsRecW

/-! ### The written records as outcomes of transitions -/

section Outcomes

variable {O : MembershipOracle} {m s : ℕ} {w F : ℕ} {mem : ℕ → ℕ}

/-- The cells of `RecW.doneNone` form the outcome `done none`. -/
theorem gYieldAt_pnsDoneNone (h0 : mem F = 0) (h1 : mem (F + 1) = 1) (h2 : mem (F + 2) = F) :
    GYieldAt (pnsRep O m s) (GMachineDriver.gTrueRep Unit) w mem (F + 1) (.done none) (F + 3) := by
  refine ⟨by omega, h1, ?_⟩
  show PnsAnsAt O m s w mem (mem (F + 1 + 1)) none (F + 3)
  rw [show F + 1 + 1 = F + 2 by omega, h2]
  exact ⟨by omega, h0⟩

/-- The cells of `ansSome` form the outcome `done (some (N.map (progOf O U)))`. -/
theorem gYieldAt_ansSome {k : ℕ} {U N : List (Equiv.Perm (Fin k))} {a b : ℕ} (h0 : mem F = 1)
    (h1 : mem (F + 1) = k) (h2 : mem (F + 2) = a) (h3 : mem (F + 3) = b) (h4 : mem (F + 4) = 1)
    (h5 : mem (F + 5) = F) (hk : k ≤ m) (hU : U.length = s)
    (hN : N.length ≤ (m + m * m) * (m + m * m)) (hUa : PermListAt w mem a U (F + 6))
    (hNb : PermListAt w mem b N (F + 6)) :
    GYieldAt (pnsRep O m s) (GMachineDriver.gTrueRep Unit) w mem (F + 4)
      (.done (some (N.map (progOf O U)))) (F + 6) := by
  refine ⟨by omega, h4, ?_⟩
  show PnsAnsAt O m s w mem (mem (F + 4 + 1)) (some (N.map (progOf O U))) (F + 6)
  rw [show F + 4 + 1 = F + 5 by omega, h5]
  refine ⟨by omega, h0, k, U, N, rfl, h1, hk, hU, hN, by rw [h2]; exact hUa, ?_⟩
  rw [h3]; exact hNb

/-- The cells of `callReq` form the outcome `call ⟨k', U'⟩ ()`. -/
theorem gYieldAt_callReq {k' : ℕ} {U' : List (Equiv.Perm (Fin k'))} {a : ℕ} (h0 : mem F = k')
    (h1 : mem (F + 1) = a) (h2 : mem (F + 2) = 0) (h3 : mem (F + 3) = F) (hk : k' ≤ m)
    (hU : U'.length = s) (hUa : PermListAt w mem a U' (F + 5)) :
    GYieldAt (pnsRep O m s) (GMachineDriver.gTrueRep Unit) w mem (F + 2)
      (.call ⟨k', U'⟩ ()) (F + 5) := by
  refine ⟨by omega, h2, ?_, trivial⟩
  show PnsReqAt m s w mem (mem (F + 2 + 1)) ⟨k', U'⟩ (F + 5)
  rw [show F + 2 + 1 = F + 3 by omega, h3]
  exact ⟨by omega, h0, hk, hU, by rw [h1]; exact hUa⟩

/-- The cells of `doneAns` form the outcome `done a` for an answer at `q`. -/
theorem gYieldAt_doneAns {a : Option (List SLP)} {q f : ℕ} (h0 : mem F = 1) (h1 : mem (F + 1) = q)
    (hF : F + 2 ≤ f) (ha : PnsAnsAt O m s w mem q a f) :
    GYieldAt (pnsRep O m s) (GMachineDriver.gTrueRep Unit) w mem F (.done a) f := by
  refine ⟨by omega, h0, ?_⟩
  show PnsAnsAt O m s w mem (mem (F + 1)) a f
  rw [h1]; exact ha

end Outcomes

end ShortestVectorLIP.WordRAM.KL90W
