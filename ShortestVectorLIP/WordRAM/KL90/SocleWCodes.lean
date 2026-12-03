import ShortestVectorLIP.WordRAM.KL90.SolNormCodes
import ShortestVectorLIP.Algorithm.KL90.ChiefSeries
import ShortestVectorLIP.Algorithm.KL90.SocleSpec

/-!
# [KL90] stage W5 on the word RAM: interfaces of the socle-factor and chief-series codes

The socle factors of a group with trivial solvable radical, P15(i) for `K = Rad G` and the chain of
Luk87 §6 for P11(iii) (`Algorithm/KL90/{SocleSearch, SocleConj, Socle, SocleSpec, ChiefMax,
ChiefSeries}.lean`) call procedures whose word-RAM code is written elsewhere: Luks's simplicity test
(Luk87, Problem 5.1, stage W4) and the coset action of Luk87 §6 (the coset trick `ctSub`, the coset
enumeration and the induced permutations, stage W6). As for SOL-NORM (`SolNormCodes.lean`), they
enter as word-RAM codes with a contract in the shape `CitedRun` of `WordRAM/OracleContracts.lean` and
a monotone instruction bound; programs built on these structures read only their `code` fields, so
after instantiation there is one fixed program. No result of the paper is proved here.

## Code structures

* `PnsFnCodeW p`: a simplicity test `p : PNSFn` (Luk87, Problem 5.1), from generators `T` of degree
  `m` (in `nn`), the answer `p m T` (`OptListAt`: `none` is `[0]`, `some N` is `[1, →N]`).
* `MnActCodeW O`: from generators `S`, `M` of degree `n`, the flag `repGuard O S M` (`⟨M⟩ ⊴ ⟨S⟩`,
  `⟨M⟩ < ⟨S⟩`) and, if it is set, the degree `(mnPts O S M).length` of the action of `⟨S⟩` on the
  cosets of `ctSub O S M` (in `dg`) and the images `mnImgs O S M` of the generators.
* `SocleFactorsCodeW O sf`: a socle-factor procedure `sf : SocleFactorsFn`, from generators `S` of
  degree `d` (in `nn`), the list `sf d S` of generator lists (`PermListListAt`); the interface of
  stage W9 (P16(i) for every `K`), instantiated by `SfLoopW.lean`.

The centralizer of a normalized subgroup enters as `CentralizerCodeW O` (`SolNormCodes.lean`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### The simplicity test -/

/-- **A simplicity test on the word RAM** (Luk87, Problem 5.1): a program computing `p m T` within
`time m |T|` instructions (which also bound the allocation). -/
structure PnsFnCodeW (p : PNSFn) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `T` (`PermListAt`). -/
  pT : Fin r
  /-- Input: the degree `m`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the answer `p m T` (`OptListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pT, nn, beta, half, frontier, res].Nodup
  /-- The instruction bound (degree, `|T|`). -/
  time : ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {m m' s s' : ℕ}, m ≤ m' → s ≤ s' → time m s ≤ time m' s'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {m f : ℕ} {T : List (Equiv.Perm (Fin m))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = m →
    PermListAt w x.mem (x.regs pT) T f → Fits w (f + time m T.length) →
    CitedRun w code x frontier [pT, nn, beta, half] f (time m T.length) fun y =>
      OptListAt w y.mem (y.regs res) (p m T) (y.regs frontier)

/-- `PnsFnCodeW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem PnsFnCodeW.exec_rename {p : PNSFn} (P : PnsFnCodeW p) {r' : ℕ} {g : Fin P.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {m f : ℕ} {T : List (Equiv.Perm (Fin m))}
    (hw : 2 ≤ w) (hbeta : x.regs (g P.beta) = radix w) (hhalf : x.regs (g P.half) = w / 2)
    (hf : x.regs (g P.frontier) = f) (hnn : x.regs (g P.nn) = m)
    (hT : PermListAt w x.mem (x.regs (g P.pT)) T f) (hfit : Fits w (f + P.time m T.length)) :
    CitedRunIn g w P.code x P.frontier [P.pT, P.nn, P.beta, P.half] f (P.time m T.length)
      fun y => OptListAt w y.mem (y.regs P.res) (p m T) (y.regs P.frontier) :=
  (P.exec (x.comap g) hw hbeta hhalf hf hnn hT hfit).rename hg

/-! ### The coset action of Luk87 §6 -/

/-- The output of the coset action in registers: the flag of the guard and, under the guard, the
degree of the action and the images of the generators. -/
def MnActOut (O : MembershipOracle) (w : ℕ) (m : ℕ → ℕ) (fl dg p : ℕ) {n : ℕ}
    (S M : List (Equiv.Perm (Fin n))) (f : ℕ) : Prop :=
  fl = (if repGuard O S M = true then 1 else 0) ∧
    (repGuard O S M = true → dg = (mnPts O S M).length ∧ PermListAt w m p (mnImgs O S M) f)

/-- **The coset action of Luk87 §6 on the word RAM**: a program computing the guard
`repGuard O S M` and, under it, the action of `⟨S⟩` on the left cosets of `ctSub O S M` (its degree
and the images of the generators), within `time n |S| |M|` instructions. -/
structure MnActCodeW (O : MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `S` (`PermListAt`). -/
  pS : Fin r
  /-- Input: a pointer to the generators `M` (`PermListAt`). -/
  pM : Fin r
  /-- Input: the degree `n`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: `1` iff `repGuard O S M`. -/
  flag : Fin r
  /-- Output (under the guard): the degree `(mnPts O S M).length`. -/
  dg : Fin r
  /-- Output (under the guard): a pointer to `mnImgs O S M` (`PermListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pS, pM, nn, beta, half, frontier, flag, dg, res].Nodup
  /-- The instruction bound (degree, `|S|`, `|M|`). -/
  time : ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {n n' s s' t t' : ℕ}, n ≤ n' → s ≤ s' → t ≤ t' → time n s t ≤ time n' s' t'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n f : ℕ} {S M : List (Equiv.Perm (Fin n))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = n →
    PermListAt w x.mem (x.regs pS) S f → PermListAt w x.mem (x.regs pM) M f →
    Fits w (f + time n S.length M.length) →
    CitedRun w code x frontier [pS, pM, nn, beta, half] f (time n S.length M.length) fun y =>
      MnActOut O w y.mem (y.regs flag) (y.regs dg) (y.regs res) S M (y.regs frontier)

/-- `MnActCodeW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem MnActCodeW.exec_rename {O : MembershipOracle} (A : MnActCodeW O) {r' : ℕ}
    {g : Fin A.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {n f : ℕ}
    {S M : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs (g A.beta) = radix w)
    (hhalf : x.regs (g A.half) = w / 2) (hf : x.regs (g A.frontier) = f)
    (hnn : x.regs (g A.nn) = n) (hS : PermListAt w x.mem (x.regs (g A.pS)) S f)
    (hM : PermListAt w x.mem (x.regs (g A.pM)) M f)
    (hfit : Fits w (f + A.time n S.length M.length)) :
    CitedRunIn g w A.code x A.frontier [A.pS, A.pM, A.nn, A.beta, A.half] f
      (A.time n S.length M.length) fun y =>
        MnActOut O w y.mem (y.regs A.flag) (y.regs A.dg) (y.regs A.res) S M (y.regs A.frontier) :=
  (A.exec (x.comap g) hw hbeta hhalf hf hnn hS hM hfit).rename hg

/-! ### Socle factors -/

/-- **A socle-factor procedure on the word RAM**: a program computing `sf d S` (a list of generator
lists, `PermListListAt`) within `time d |S|` instructions (which also bound the allocation). -/
structure SocleFactorsCodeW (O : MembershipOracle) (sf : SocleFactorsFn) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `S` (`PermListAt`). -/
  pS : Fin r
  /-- Input: the degree `d`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to `sf d S` (`PermListListAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pS, nn, beta, half, frontier, res].Nodup
  /-- The instruction bound (degree, `|S|`). -/
  time : ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {d d' s s' : ℕ}, d ≤ d' → s ≤ s' → time d s ≤ time d' s'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {d f : ℕ} {S : List (Equiv.Perm (Fin d))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = d →
    PermListAt w x.mem (x.regs pS) S f → Fits w (f + time d S.length) →
    CitedRun w code x frontier [pS, nn, beta, half] f (time d S.length) fun y =>
      PermListListAt w y.mem (y.regs res) (sf d S) (y.regs frontier)

/-- `SocleFactorsCodeW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem SocleFactorsCodeW.exec_rename {O : MembershipOracle} {sf : SocleFactorsFn}
    (F : SocleFactorsCodeW O sf) {r' : ℕ} {g : Fin F.r → Fin r'} (hg : g.Injective) {w : ℕ}
    (x : Data r') {d f : ℕ} {S : List (Equiv.Perm (Fin d))} (hw : 2 ≤ w)
    (hbeta : x.regs (g F.beta) = radix w) (hhalf : x.regs (g F.half) = w / 2)
    (hf : x.regs (g F.frontier) = f) (hnn : x.regs (g F.nn) = d)
    (hS : PermListAt w x.mem (x.regs (g F.pS)) S f) (hfit : Fits w (f + F.time d S.length)) :
    CitedRunIn g w F.code x F.frontier [F.pS, F.nn, F.beta, F.half] f (F.time d S.length)
      fun y => PermListListAt w y.mem (y.regs F.res) (sf d S) (y.regs F.frontier) :=
  (F.exec (x.comap g) hw hbeta hhalf hf hnn hS hfit).rename hg

end ShortestVectorLIP.WordRAM.KL90W
