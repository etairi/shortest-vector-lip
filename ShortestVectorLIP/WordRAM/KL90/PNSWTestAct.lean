import ShortestVectorLIP.WordRAM.KL90.PrimActW
import ShortestVectorLIP.WordRAM.KL90.PNSWCodes
import ShortestVectorLIP.WordRAM.KL90.CentralizerW

/-!
# [KL90] stage W4 on the word RAM: TEST_ACTION (generic)

Luks's TEST_ACTION (`Algorithm/KL90/PNSTest.lean`, `testAction`, Luk87, p. 95) on the word RAM,
for any layout of points `R`, action code `Ca : ActCode R act` (with `act g x = g • x`), test code
`Ce : EqvCode R RC rel` (a decided relation `rel c` for a context `c`) and membership code `C`,
for points of size `0`. It is an instance of `TestActCode O R RC rel` (`PNSWCodes.lean`). No result
of the paper is proved here.

## Level F

* `monoEnv5` (the monotone envelope of a bound in five arguments), `le_monoEnv5`,
  `monoEnv5_mono`, `monoEnv5_le`;
* `testGuard_iff`: the guard of `testAction` (`2 ≤ |orbitPts|` and `|actOrbit| ≤ fuel`) holds iff
  the capped search of `ActOrbitFW` with fuel and cap `fuel` has between `2` and `fuel` entries;
* `testAction_of_not_guard`, `testAction_of_guard`; `length_primPts_le_of_pos`.

## The program (`TestActW.code Ca Ce C`, `32 + KB Ca Ce C` registers)

`ActOrbitFW` (fuel and cap `fuel`) and the length `ℓ` of the capped search; for `ℓ < 2` or
`fuel < ℓ` the outcome `pass` and the flag `g2 = 0`. Otherwise `PrimActW` (the images `U` of the
generators on the blocks of a minimal block system, and the number of blocks `b`), `KernelGensW C`
(`K = kernelGens O S U`), `TrivBW`; the flag `g2 = 1`, the degree `b` and the images `U`; the outcome
`normal K` if `K` is not trivial, else `smaller b U` if `2b ≤ thr`, else `pass`.

## Main results

* `TestActW.exec`: the program computes `testAction O thr (rel c) S x₀ fuel` (`TestOutAt`) and
  `PrimImgAt` within `time Ca Ce C N |S| |c| |x₀| fuel`.
* `TestActW.testCode Ca Ce C hact hR0 : TestActCode O R RC rel`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Monotone envelopes in five arguments -/

section Env5

/-- The monotone envelope of a bound in five size arguments. -/
def monoEnv5 (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (a b c d e : ℕ) : ℕ :=
  (Finset.range (a + 1)).sup fun a' => (Finset.range (b + 1)).sup fun b' =>
    (Finset.range (c + 1)).sup fun c' => (Finset.range (d + 1)).sup fun d' =>
      (Finset.range (e + 1)).sup fun e' => T a' b' c' d' e'

theorem le_monoEnv5_of_le (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {a b c d e a' b' c' d' e' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') (he : e ≤ e') :
    T a b c d e ≤ monoEnv5 T a' b' c' d' e' := by
  unfold monoEnv5
  refine le_trans ?_ (le_sup_range (T := fun x => (Finset.range (b' + 1)).sup fun y =>
    (Finset.range (c' + 1)).sup fun z => (Finset.range (d' + 1)).sup fun v =>
      (Finset.range (e' + 1)).sup fun q => T x y z v q) ha)
  refine le_trans ?_ (le_sup_range (T := fun y =>
    (Finset.range (c' + 1)).sup fun z => (Finset.range (d' + 1)).sup fun v =>
      (Finset.range (e' + 1)).sup fun q => T a y z v q) hb)
  refine le_trans ?_ (le_sup_range (T := fun z => (Finset.range (d' + 1)).sup fun v =>
      (Finset.range (e' + 1)).sup fun q => T a b z v q) hc)
  refine le_trans ?_ (le_sup_range (T := fun v =>
      (Finset.range (e' + 1)).sup fun q => T a b c v q) hd)
  exact le_sup_range (T := fun q => T a b c d q) he

theorem le_monoEnv5 (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (a b c d e : ℕ) :
    T a b c d e ≤ monoEnv5 T a b c d e :=
  le_monoEnv5_of_le T le_rfl le_rfl le_rfl le_rfl le_rfl

theorem monoEnv5_le (T P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hP : ∀ {a a' b b' c c' d d' e e'}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' → e ≤ e' →
      P a b c d e ≤ P a' b' c' d' e')
    (hTP : ∀ a b c d e, T a b c d e ≤ P a b c d e) (a b c d e : ℕ) :
    monoEnv5 T a b c d e ≤ P a b c d e := by
  unfold monoEnv5
  refine Finset.sup_le fun a' ha => Finset.sup_le fun b' hb => Finset.sup_le fun c' hc =>
    Finset.sup_le fun d' hd => Finset.sup_le fun e' he => ?_
  simp only [Finset.mem_range] at ha hb hc hd he
  exact (hTP _ _ _ _ _).trans (hP (by omega) (by omega) (by omega) (by omega) (by omega))

theorem monoEnv5_mono (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {a a' b b' c c' d d' e e' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') (he : e ≤ e') :
    monoEnv5 T a b c d e ≤ monoEnv5 T a' b' c' d' e' := by
  conv_lhs => unfold monoEnv5
  refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => Finset.sup_le fun z hz =>
    Finset.sup_le fun v hv => Finset.sup_le fun q hq => ?_
  simp only [Finset.mem_range] at hx hy hz hv hq
  exact le_monoEnv5_of_le T (by omega) (by omega) (by omega) (by omega) (by omega)

end Env5

/-! ### Level F -/

section LevelF

variable {N : ℕ} {Y : Type*} [MulAction (Equiv.Perm (Fin N)) Y]

/-- **The guard of TEST_ACTION from the capped search.** -/
theorem testGuard_iff (act : Equiv.Perm (Fin N) → Y → Y) (hact : ∀ g x, act g x = g • x)
    (r : Y → Y → Bool) (S : List (Equiv.Perm (Fin N))) (x₀ : Y) (u : ℕ) :
    (2 ≤ (KL90.orbitPts r S [x₀] u).length ∧ (KL90.actOrbit r S [x₀] u).length ≤ u) ↔
      (2 ≤ (actIterCap act r S u u [(x₀, [])]).length ∧
        (actIterCap act r S u u [(x₀, [])]).length ≤ u) := by
  rw [← length_actOrbitCap_eq act hact r S x₀ u u, KL90.length_orbitPts]
  constructor
  · rintro ⟨h1, h2⟩
    rw [actOrbitCap_eq_of_le h2]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have e := actOrbitCap_eq_of_length_le h2
    rw [e] at h1 h2
    exact ⟨h1, h2⟩

theorem testAction_of_not_guard (O : MembershipOracle) {thr : ℕ} {r : Y → Y → Bool}
    {S : List (Equiv.Perm (Fin N))} {x₀ : Y} {u : ℕ}
    (hg : ¬(2 ≤ (KL90.orbitPts r S [x₀] u).length ∧ (KL90.actOrbit r S [x₀] u).length ≤ u)) :
    KL90.testAction O thr r S x₀ u = .pass := by
  unfold KL90.testAction; rw [dite_eq_right hg]

theorem testAction_of_guard (O : MembershipOracle) {thr : ℕ} {r : Y → Y → Bool}
    {S : List (Equiv.Perm (Fin N))} {x₀ : Y} {u : ℕ}
    (hg : 2 ≤ (KL90.orbitPts r S [x₀] u).length ∧ (KL90.actOrbit r S [x₀] u).length ≤ u)
    (hpos : 0 < (KL90.orbitPts r S [x₀] u).length) :
    KL90.testAction O thr r S x₀ u =
      if KL90.trivB (KL90.kernelGens O S (S.map (KL90.primAct r S x₀ u hpos))) then
        (if 2 * (KL90.primPts r S x₀ u hpos).length ≤ thr then
          .smaller _ (S.map (KL90.primAct r S x₀ u hpos)) else .pass)
      else .normal (KL90.kernelGens O S (S.map (KL90.primAct r S x₀ u hpos))) := by
  unfold KL90.testAction; rw [dite_eq_left hg]

theorem primImgAt_of_guard {X : ℕ → Type} [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]
    {w : ℕ} {m : ℕ → ℕ} {g2 dg p : ℕ} {M : ℕ} {r : X M → X M → Bool}
    {S : List (Equiv.Perm (Fin M))} {x₀ : X M} {u f : ℕ}
    (hg : 2 ≤ (KL90.orbitPts r S [x₀] u).length ∧ (KL90.actOrbit r S [x₀] u).length ≤ u)
    (hpos : 0 < (KL90.orbitPts r S [x₀] u).length) (h1 : g2 = 1)
    (h2 : dg = (KL90.primPts r S x₀ u hpos).length)
    (h3 : PermListAt w m p (S.map (KL90.primAct r S x₀ u hpos)) f) :
    PrimImgAt w m g2 dg p r S x₀ u f := by
  unfold PrimImgAt; rw [dite_eq_left hg]; exact ⟨h1, h2, h3⟩

theorem primImgAt_of_not_guard {X : ℕ → Type} [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]
    {w : ℕ} {m : ℕ → ℕ} {g2 dg p : ℕ} {M : ℕ} {r : X M → X M → Bool}
    {S : List (Equiv.Perm (Fin M))} {x₀ : X M} {u f : ℕ}
    (hg : ¬(2 ≤ (KL90.orbitPts r S [x₀] u).length ∧ (KL90.actOrbit r S [x₀] u).length ≤ u))
    (h1 : g2 = 0) : PrimImgAt w m g2 dg p r S x₀ u f := by
  unfold PrimImgAt; rw [dite_eq_right hg]; exact h1

/-- The number of blocks is at most the number of orbit points. -/
theorem length_primPts_le_of_pos (r : Y → Y → Bool) (S : List (Equiv.Perm (Fin N))) (x₀ : Y)
    (u : ℕ) (hpos : 0 < (KL90.orbitPts r S [x₀] u).length) :
    (KL90.primPts r S x₀ u hpos).length ≤ (KL90.orbitPts r S [x₀] u).length := by
  rw [PrimActW.primPts_eq_firstReps]
  exact (length_firstReps_le _ _).trans (by rw [List.length_finRange])

end LevelF

namespace TestActW

variable {O : MembershipOracle} {X : ℕ → Type} {R : PtRep X}
  {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PtRep Cx}
  {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}

/-! ### Registers and banks -/

section Regs

variable {M : ℕ}

/-- Input: the generators `S`. -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the context. -/
abbrev pc : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the start point. -/
abbrev px : Fin (32 + M) := ⟨2, by omega⟩
/-- Input: the degree `N`. -/
abbrev nn : Fin (32 + M) := ⟨3, by omega⟩
/-- Input: the threshold. -/
abbrev thr : Fin (32 + M) := ⟨4, by omega⟩
/-- Input: the fuel. -/
abbrev fl : Fin (32 + M) := ⟨5, by omega⟩
/-- Holds `radix w`. -/
abbrev beta : Fin (32 + M) := ⟨6, by omega⟩
/-- Holds `w / 2`. -/
abbrev half : Fin (32 + M) := ⟨7, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨8, by omega⟩
/-- Output: the tag. -/
abbrev tag : Fin (32 + M) := ⟨9, by omega⟩
/-- Output: the number of blocks. -/
abbrev deg : Fin (32 + M) := ⟨10, by omega⟩
/-- Output: the list of the outcome. -/
abbrev res : Fin (32 + M) := ⟨11, by omega⟩
/-- Output: the flag of the guard. -/
abbrev g2 : Fin (32 + M) := ⟨12, by omega⟩
/-- Output: the images on the blocks. -/
abbrev img : Fin (32 + M) := ⟨13, by omega⟩
/-- The length of the capped search. -/
abbrev ln : Fin (32 + M) := ⟨14, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + M) := ⟨15, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨16, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨17, by omega⟩
/-- The capped search. -/
abbrev pq : Fin (32 + M) := ⟨18, by omega⟩
/-- The number of blocks. -/
abbrev mb : Fin (32 + M) := ⟨19, by omega⟩
/-- The images. -/
abbrev pU : Fin (32 + M) := ⟨20, by omega⟩
/-- The kernel. -/
abbrev pK : Fin (32 + M) := ⟨21, by omega⟩
/-- `[K = 1]`. -/
abbrev tf : Fin (32 + M) := ⟨22, by omega⟩
/-- Twice the number of blocks. -/
abbrev m2 : Fin (32 + M) := ⟨23, by omega⟩

end Regs

/-- The registers of the orbit enumeration. -/
abbrev RO (Ca : ActCode R act) (Ce : EqvCode R RC rel) : ℕ := 52 + ActOrbitW.bk Ca Ce + 3

/-- The size of the shared bank. -/
abbrev KB (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) : ℕ :=
  max (RO Ca Ce) (max (32 + PrimActW.KB Ca Ce) (max (16 + KernelGensW.bk C) 16))

section Le

variable (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)

theorem le_KB_o : RO Ca Ce ≤ KB Ca Ce C := le_max_left _ _
theorem le_KB_a : 32 + PrimActW.KB Ca Ce ≤ KB Ca Ce C := (le_max_left _ _).trans (le_max_right _ _)
theorem le_KB_k : 16 + KernelGensW.bk C ≤ KB Ca Ce C :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem le_KB_v : 16 ≤ KB Ca Ce C :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

end Le

/-- The bank at `32`. -/
def gB {M r : ℕ} (hr : r ≤ M) (j : Fin r) : Fin (32 + M) := ⟨32 + j.val, by have := j.2; omega⟩

theorem gB_injective {M r : ℕ} (hr : r ≤ M) : (gB hr).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [gB] at this; exact Fin.ext (by omega)

theorem gB_ne {M r : ℕ} (hr : r ≤ M) (j : Fin r) (i : Fin (32 + M)) (hi : i.val < 32) :
    gB hr j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [gB] at this; omega

section BRegs

variable {Ca : ActCode R act} {Ce : EqvCode R RC rel} {C : MembershipCode O}

/-- `ActOrbitFW.pS`. -/
abbrev o0 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.pS
/-- `ActOrbitFW.px0`. -/
abbrev o1 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.px0
/-- `ActOrbitFW.pc`. -/
abbrev o2 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.pc
/-- `ActOrbitFW.nn`. -/
abbrev o3 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.nn
/-- `ActOrbitFW.beta`. -/
abbrev o4 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.beta
/-- `ActOrbitFW.half`. -/
abbrev o5 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.half
/-- `ActOrbitFW.frontier`. -/
abbrev o6 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.frontier
/-- `ActOrbitFW.fl`. -/
abbrev o7 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.fl
/-- `ActOrbitFW.cp`. -/
abbrev o8 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.cp
/-- `ActOrbitFW.res`. -/
abbrev o9 : Fin (32 + KB Ca Ce C) := gB (le_KB_o Ca Ce C) ActOrbitFW.res
/-- `PrimActW.pS`. -/
abbrev a0 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.pS
/-- `PrimActW.px0`. -/
abbrev a1 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.px0
/-- `PrimActW.pc`. -/
abbrev a2 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.pc
/-- `PrimActW.nn`. -/
abbrev a3 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.nn
/-- `PrimActW.beta`. -/
abbrev a4 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.beta
/-- `PrimActW.half`. -/
abbrev a5 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.half
/-- `PrimActW.frontier`. -/
abbrev a6 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.frontier
/-- `PrimActW.res`. -/
abbrev a7 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.res
/-- `PrimActW.fc`. -/
abbrev a8 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.fc
/-- `PrimActW.mb`. -/
abbrev a15 : Fin (32 + KB Ca Ce C) := gB (le_KB_a Ca Ce C) PrimActW.mb
/-- `KernelGensW.pS`. -/
abbrev k0 : Fin (32 + KB Ca Ce C) := gB (le_KB_k Ca Ce C) KernelGensW.pS
/-- `KernelGensW.pT`. -/
abbrev k1 : Fin (32 + KB Ca Ce C) := gB (le_KB_k Ca Ce C) KernelGensW.pT
/-- `KernelGensW.nn`. -/
abbrev k2 : Fin (32 + KB Ca Ce C) := gB (le_KB_k Ca Ce C) KernelGensW.nn
/-- `KernelGensW.mm`. -/
abbrev k3 : Fin (32 + KB Ca Ce C) := gB (le_KB_k Ca Ce C) KernelGensW.mm
/-- `KernelGensW.beta`. -/
abbrev k4 : Fin (32 + KB Ca Ce C) := gB (le_KB_k Ca Ce C) KernelGensW.beta
/-- `KernelGensW.half`. -/
abbrev k5 : Fin (32 + KB Ca Ce C) := gB (le_KB_k Ca Ce C) KernelGensW.half
/-- `KernelGensW.frontier`. -/
abbrev k6 : Fin (32 + KB Ca Ce C) := gB (le_KB_k Ca Ce C) KernelGensW.frontier
/-- `KernelGensW.res`. -/
abbrev k7 : Fin (32 + KB Ca Ce C) := gB (le_KB_k Ca Ce C) KernelGensW.res
/-- `TrivBW.pL`. -/
abbrev v0 : Fin (32 + KB Ca Ce C) := gB (le_KB_v Ca Ce C) TrivBW.pL
/-- `TrivBW.nn`. -/
abbrev v1 : Fin (32 + KB Ca Ce C) := gB (le_KB_v Ca Ce C) TrivBW.nn
/-- `TrivBW.flag`. -/
abbrev v2 : Fin (32 + KB Ca Ce C) := gB (le_KB_v Ca Ce C) TrivBW.flag

end BRegs

/-! ### The program and its bound -/

section Prog

variable (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)

/-- **TEST_ACTION** (`testAction O thr (rel c) S x₀ fuel`). -/
def code : Code .standard (32 + KB Ca Ce C) := ram[
  zero ← #0; one ← #1; two ← #2; tag ← zero; g2 ← zero;
  o0 ← pS; o1 ← px; o2 ← pc; o3 ← nn; o4 ← beta; o5 ← half; o6 ← frontier; o7 ← fl; o8 ← fl;
  ⟪(ActOrbitFW.program Ca Ce).rename (gB (le_KB_o Ca Ce C))⟫; pq ← o9; ln ← *pq;
  if ln < two then [ tag ← zero ] else [
    if fl < ln then [ tag ← zero ] else [
      a0 ← pS; a1 ← px; a2 ← pc; a3 ← nn; a4 ← beta; a5 ← half; a6 ← frontier; a8 ← fl;
      ⟪(PrimActW.program Ca Ce).rename (gB (le_KB_a Ca Ce C))⟫; pU ← a7; mb ← a15;
      frontier ← a6;
      k0 ← pS; k1 ← pU; k2 ← nn; k3 ← mb; k4 ← beta; k5 ← half; k6 ← frontier;
      ⟪(KernelGensW.program C).rename (gB (le_KB_k Ca Ce C))⟫; pK ← k7; frontier ← k6;
      v0 ← pK; v1 ← nn; ⟪TrivBW.program.rename (gB (le_KB_v Ca Ce C))⟫; tf ← v2;
      g2 ← one; deg ← mb; img ← pU;
      if tf = zero then [ tag ← one; res ← pK ] else [
        m2 ← mb + mb; if thr < m2 then [ tag ← zero ] else [ tag ← two; res ← pU ] ] ] ] ]

/-- The length bound of the capped search. -/
def lenB (u s : ℕ) : ℕ := u * (s + 1) + 1

/-- The cost of the kernel and its test, over the possible numbers `m ≤ u` of blocks. -/
def kerB (N s u : ℕ) : ℕ :=
  (Finset.range (u + 1)).sup fun m => KernelGensW.time C N m s + KernelGensW.alloc C N m s +
    TrivBW.time N ((N + m) * (N + m)) + (N + m) * (N + m) * N

/-- The raw instruction bound (degree `N`, `s` generators, context size `c`, point size `z`,
fuel `u`); it also bounds the cells. -/
def rawTime (N s c z u : ℕ) : ℕ :=
  ActOrbitFW.time Ca Ce N s c z (lenB u s) + ActOrbitFW.alloc Ca Ce N c z (lenB u s) +
    PrimActW.time Ca Ce N s c u u u + PrimActW.alloc Ca Ce N s c u u u + kerB C N s u +
    2 * u + 100

/-- **The instruction bound**: the monotone envelope of `rawTime`. -/
def time (N s c z u : ℕ) : ℕ := monoEnv5 (rawTime Ca Ce C) N s c z u

theorem time_mono {N N' s s' c c' z z' u u' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hc : c ≤ c')
    (hz : z ≤ z') (hu : u ≤ u') : time Ca Ce C N s c z u ≤ time Ca Ce C N' s' c' z' u' :=
  monoEnv5_mono _ hN hs hc hz hu

end Prog

/-! ### TEST_ACTION -/

section Exec

variable (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)

set_option maxHeartbeats 32000000 in
/-- **TEST_ACTION on the word RAM.** For points of size `0` and `act g x = g • x`: with the
generators `S`, the context `c` and the start point `x₀` at `pS`, `pc`, `px` below the frontier
`f`, `N`, the threshold `h` and the fuel `u` in `nn`, `thr`, `fl`, the program computes
`testAction O h (rel c) S x₀ u` (`TestOutAt`) and `PrimImgAt` within `time Ca Ce C N |S| |c| |x₀| u`
instructions, in the shape of `TestActCode.exec`. -/
theorem exec [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]
    (hact : ∀ {N : ℕ} (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q)
    (hR0 : ∀ {N : ℕ} (q : X N), R.size q = 0) {w : ℕ} (x : Data (32 + KB Ca Ce C))
    {N f h u : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnn : x.regs nn = N) (hthr : x.regs thr = h) (hfl : x.regs fl = u)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hx : R.At w x.mem (x.regs px) x₀ f)
    (hfit : Fits w (f + time Ca Ce C N S.length (RC.size c) (R.size x₀) u)) :
    CitedRun w (code Ca Ce C) x frontier [pS, pc, px, nn, thr, fl, beta, half] f
      (time Ca Ce C N S.length (RC.size c) (R.size x₀) u) fun y =>
      TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res)
        (KL90.testAction O h (rel c) S x₀ u) (y.regs frontier) ∧
      PrimImgAt w y.mem (y.regs g2) (y.regs deg) (y.regs img) (rel c) S x₀ u (y.regs frontier) := by
  have hact' : ∀ (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q := fun g q => hact g q
  obtain ⟨PS, hPS⟩ : ∃ v, x.regs pS = v := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ v, x.regs pc = v := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  rw [hPS] at hS
  rw [hPC] at hc
  rw [hPX] at hx
  set Lc := actIterCap act (rel c) S u u [(x₀, [])] with hLc
  have hlenL : Lc.length ≤ lenB u S.length :=
    (length_actIterCap_le act hact' (rel c) S x₀ u u).trans
      (max_le (by unfold lenB; omega) (by unfold lenB; omega))
  obtain ⟨TM, hTM⟩ : ∃ v, time Ca Ce C N S.length (RC.size c) (R.size x₀) u = v := ⟨_, rfl⟩
  have hraw : rawTime Ca Ce C N S.length (RC.size c) (R.size x₀) u ≤ TM :=
    hTM ▸ le_monoEnv5 _ _ _ _ _ _
  obtain ⟨OT, hOT⟩ : ∃ v, ActOrbitFW.time Ca Ce N S.length (RC.size c) (R.size x₀)
      (lenB u S.length) = v := ⟨_, rfl⟩
  obtain ⟨OA, hOA⟩ : ∃ v, ActOrbitFW.alloc Ca Ce N (RC.size c) (R.size x₀)
      (lenB u S.length) = v := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ v, PrimActW.time Ca Ce N S.length (RC.size c) u u u = v := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ v, PrimActW.alloc Ca Ce N S.length (RC.size c) u u u = v := ⟨_, rfl⟩
  obtain ⟨KQ, hKQ⟩ : ∃ v, kerB C N S.length u = v := ⟨_, rfl⟩
  have hR : rawTime Ca Ce C N S.length (RC.size c) (R.size x₀) u =
      OT + OA + PT + PA + KQ + 2 * u + 100 := by
    unfold rawTime; rw [hOT, hOA, hPT, hPA, hKQ]
  rw [hR] at hraw
  rw [hTM] at hfit ⊢
  have hfu : Fits w (f + 2 * u + 100) := hfit.of_le (by omega)
  unfold CitedRun code
  refine WP.exists_execWithin ?_
  wram_exec []
  -- the capped search
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hL₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -, -, hframe₂⟩ :=
    ActOrbitFW.exec_rename Ca Ce (gB (le_KB_o Ca Ce C)) (gB_injective _) hw y₁ (N := N) (f := f)
      (S := S) (c := c) (x₀ := x₀) (fuel := u) (cap := u) (ℓ := lenB u S.length)
      (by show y₁.regs o6 = f; subst hy₁; wram_simp [hf, gB])
      (by show y₁.regs o3 = N; subst hy₁; wram_simp [hnn, gB])
      (by show y₁.regs o4 = radix w; subst hy₁; wram_simp [hbeta, gB])
      (by show y₁.regs o5 = w / 2; subst hy₁; wram_simp [hhalf, gB])
      (by show y₁.regs o7 = u; subst hy₁; wram_simp [hfl, gB])
      (by show y₁.regs o8 = u; subst hy₁; wram_simp [hfl, gB])
      (by
        show PermListAt w y₁.mem (y₁.regs o0) S f
        rw [e₁, show y₁.regs o0 = PS by subst hy₁; wram_simp [hPS, gB]]; exact hS)
      (by
        show R.At w y₁.mem (y₁.regs o1) x₀ f
        rw [e₁, show y₁.regs o1 = PX by subst hy₁; wram_simp [hPX, gB]]; exact hx)
      (by
        show RC.At w y₁.mem (y₁.regs o2) c f
        rw [e₁, show y₁.regs o2 = PC by subst hy₁; wram_simp [hPC, gB]]; exact hc)
      hlenL (hfit.of_le (by rw [hOA]; omega))
  rw [hOT] at hy₂
  rw [hOA] at hhi₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨QP, hQP⟩ : ∃ v, y₂.regs o9 = v := ⟨_, rfl⟩
  have hlen₂ : y₂.mem QP = Lc.length := by rw [← hQP]; exact hL₂.2.1
  have k₂ : ∀ q : Fin (32 + KB Ca Ce C), q.val < 32 → y₂.regs q = y₁.regs q := fun q hq =>
    hframe₂ q fun i => gB_ne _ i q hq
  have v₂ : y₂.regs pS = PS ∧ y₂.regs pc = PC ∧ y₂.regs px = PX ∧ y₂.regs nn = N ∧
      y₂.regs thr = h ∧ y₂.regs fl = u ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧
      y₂.regs frontier = f ∧ y₂.regs two = 2 ∧ y₂.regs one = 1 ∧ y₂.regs zero = 0 ∧
      y₂.regs tag = 0 ∧ y₂.regs g2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [k₂ _ (by simp)] <;> subst hy₁ <;>
      wram_simp [hPS, hPC, hPX, hnn, hthr, hfl, hbeta, hhalf, hf]
  obtain ⟨y₂pS, y₂pc, y₂px, y₂nn, y₂thr, y₂fl, y₂beta, y₂half, y₂fr, y₂two, y₂one, y₂zero,
    y₂tag, y₂g2⟩ := v₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, e₁]
  have hfQ : Fits w QP := hfit.of_le (by have := hL₂.1; rw [hQP] at this; omega)
  have keepL : ∀ (z : Data (32 + KB Ca Ce C)), z.regs pS = PS → z.regs pc = PC →
      z.regs px = PX → z.regs nn = N → z.regs thr = h → z.regs fl = u →
      z.regs beta = radix w → z.regs half = w / 2 →
      ∀ i ∈ [pS, pc, px, nn, thr, fl, beta, half], z.regs i = x.regs i := by
    intro z h1 h2 h3 h4 h5 h6 h7 h8 i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h1, hPS]
    · rw [h2, hPC]
    · rw [h3, hPX]
    · rw [h4, hnn]
    · rw [h5, hthr]
    · rw [h6, hfl]
    · rw [h7, hbeta]
    · rw [h8, hhalf]
  by_cases hg : 2 ≤ Lc.length ∧ Lc.length ≤ u
  swap
  · -- the guard fails: `pass`
    have hg' : ¬(2 ≤ (KL90.orbitPts (rel c) S [x₀] u).length ∧
        (KL90.actOrbit (rel c) S [x₀] u).length ≤ u) := fun h' =>
      hg ((testGuard_iff act hact' (rel c) S x₀ u).1 h')
    by_cases h2 : Lc.length < 2
    · wram_exec [hQP, hlen₂, h2, y₂two, y₂zero]
      refine ⟨⟨?_, ?_⟩, by wram_simp [y₂fr]; omega, by wram_simp [y₂fr]; omega,
        fun a ha => by wram_simp; exact m₂ a ha, keepL _ (by wram_simp [y₂pS])
        (by wram_simp [y₂pc]) (by wram_simp [y₂px]) (by wram_simp [y₂nn]) (by wram_simp [y₂thr])
        (by wram_simp [y₂fl]) (by wram_simp [y₂beta]) (by wram_simp [y₂half])⟩
      · rw [testAction_of_not_guard O hg']; show _ = 0; wram_simp
      · exact primImgAt_of_not_guard hg' (by wram_simp [y₂g2])
    · have h3 : u < Lc.length := by omega
      wram_exec [hQP, hlen₂, h2, h3, y₂two, y₂zero, y₂fl]
      refine ⟨⟨?_, ?_⟩, by wram_simp [y₂fr]; omega, by wram_simp [y₂fr]; omega,
        fun a ha => by wram_simp; exact m₂ a ha, keepL _ (by wram_simp [y₂pS])
        (by wram_simp [y₂pc]) (by wram_simp [y₂px]) (by wram_simp [y₂nn]) (by wram_simp [y₂thr])
        (by wram_simp [y₂fl]) (by wram_simp [y₂beta]) (by wram_simp [y₂half])⟩
      · rw [testAction_of_not_guard O hg']; show _ = 0; wram_simp
      · exact primImgAt_of_not_guard hg' (by wram_simp [y₂g2])
  -- the guard holds
  have hg' := (testGuard_iff act hact' (rel c) S x₀ u).2 hg
  have hpos : 0 < (KL90.orbitPts (rel c) S [x₀] u).length := by omega
  have hnlt : ¬Lc.length < 2 := by omega
  have hnlt' : ¬u < Lc.length := by omega
  have hlenO : (KL90.orbitPts (rel c) S [x₀] u).length ≤ u := by
    rw [KL90.length_orbitPts]; exact hg'.2
  have hMBu' : (KL90.primPts (rel c) S x₀ u hpos).length ≤ u :=
    (length_primPts_le_of_pos _ S x₀ u hpos).trans hlenO
  wram_exec [hQP, hlen₂, hnlt, hnlt', y₂two, y₂fl, y₂pS, y₂px, y₂pc, y₂nn, y₂beta, y₂half, y₂fr]
  -- the action on the blocks
  refine WP.name fun y₃ hy₃ => ?_
  have e₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (PrimActW.exec Ca Ce hact hR0 hw (y₃.comap (gB (le_KB_a Ca Ce C))) (N := N) (f := f)
      (F := u) (S := S) (c := c) (x₀ := x₀)
      (by show y₃.regs a6 = f; subst hy₃; wram_simp [y₂fr, gB])
      (by show y₃.regs a3 = N; subst hy₃; wram_simp [y₂nn, gB])
      (by show y₃.regs a4 = radix w; subst hy₃; wram_simp [y₂beta, gB])
      (by show y₃.regs a5 = w / 2; subst hy₃; wram_simp [y₂half, gB])
      (by show y₃.regs a8 = u; subst hy₃; wram_simp [y₂fl, gB])
      (by
        show PermListAt w y₃.mem (y₃.regs a0) S f
        rw [e₃, show y₃.regs a0 = PS by subst hy₃; wram_simp [y₂pS, gB]]
        exact hS.mono_mem m₂)
      (by
        show R.At w y₃.mem (y₃.regs a1) x₀ f
        rw [e₃, show y₃.regs a1 = PX by subst hy₃; wram_simp [y₂px, gB]]
        exact R.mono_mem hx m₂)
      (by
        show RC.At w y₃.mem (y₃.regs a2) c f
        rw [e₃, show y₃.regs a2 = PC by subst hy₃; wram_simp [y₂pc, gB]]
        exact RC.mono_mem hc m₂)
      hg'.2 (hfit.of_le (by rw [hPA]; omega)))
    renamed (gB_injective (le_KB_a Ca Ce C)) with y₄ ⟨⟨hP₄, -, hlo₄, hhi₄, hmem₄, -⟩, hout₄⟩
  obtain ⟨-, hmb₄, hU₄⟩ := hP₄ hg'.1
  obtain ⟨U, hUdef⟩ : ∃ U, S.map (KL90.primAct (rel c) S x₀ u hpos) = U := ⟨_, rfl⟩
  obtain ⟨RU, hRU⟩ : ∃ v, y₄.regs a7 = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs a6 = v := ⟨_, rfl⟩
  have hmb₄' : y₄.regs a15 = (KL90.primPts (rel c) S x₀ u hpos).length := hmb₄
  have hU₄' : PermListAt w y₄.mem RU U F₄ := by rw [← hRU, ← hF₄, ← hUdef]; exact hU₄
  have hlo₄' : f ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ f + PA := by rw [← hF₄, ← hPA]; exact hhi₄
  have k₄ : ∀ q : Fin (32 + KB Ca Ce C), q.val < 32 → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q fun i => gB_ne _ i q hq
  have v₄ : y₄.regs pS = PS ∧ y₄.regs nn = N ∧ y₄.regs beta = radix w ∧
      y₄.regs half = w / 2 ∧ y₄.regs thr = h ∧ y₄.regs fl = u ∧ y₄.regs pc = PC ∧
      y₄.regs px = PX ∧ y₄.regs one = 1 ∧ y₄.regs zero = 0 ∧ y₄.regs two = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [k₄ _ (by simp)] <;> subst hy₃ <;>
      wram_simp [y₂pS, y₂nn, y₂beta, y₂half, y₂thr, y₂fl, y₂pc, y₂px, y₂one, y₂zero, y₂two]
  obtain ⟨y₄pS, y₄nn, y₄beta, y₄half, y₄thr, y₄fl, y₄pc, y₄px, y₄one, y₄zero, y₄two⟩ := v₄
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [hmem₄ a ha, e₃, m₂ a ha]
  -- the kernel
  have hMBu : (KL90.primPts (rel c) S x₀ u hpos).length ≤ u := hMBu'
  have hKsup : KernelGensW.time C N (KL90.primPts (rel c) S x₀ u hpos).length S.length + KernelGensW.alloc C N (KL90.primPts (rel c) S x₀ u hpos).length S.length +
      TrivBW.time N ((N + (KL90.primPts (rel c) S x₀ u hpos).length) * (N + (KL90.primPts (rel c) S x₀ u hpos).length)) + (N + (KL90.primPts (rel c) S x₀ u hpos).length) * (N + (KL90.primPts (rel c) S x₀ u hpos).length) * N ≤ KQ := by
    rw [← hKQ]
    exact le_sup_range (T := fun m => KernelGensW.time C N m S.length +
      KernelGensW.alloc C N m S.length + TrivBW.time N ((N + m) * (N + m)) +
      (N + m) * (N + m) * N) hMBu
  have hminU : min S.length U.length = S.length := by rw [← hUdef, List.length_map, min_self]
  wram_exec [hRU, hmb₄', hF₄, y₄pS, y₄nn, y₄beta, y₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have e₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (KernelGensW.exec C hw (y₅.comap (gB (le_KB_k Ca Ce C))) (n := N) (m := (KL90.primPts (rel c) S x₀ u hpos).length)
      (f := F₄) (S := S) (T := U)
      (by show y₅.regs k6 = F₄; subst hy₅; wram_simp [gB])
      (by show y₅.regs k2 = N; subst hy₅; wram_simp [y₄nn, gB])
      (by show y₅.regs k3 = (KL90.primPts (rel c) S x₀ u hpos).length; subst hy₅; wram_simp [gB])
      (by show y₅.regs k4 = radix w; subst hy₅; wram_simp [y₄beta, gB])
      (by show y₅.regs k5 = w / 2; subst hy₅; wram_simp [y₄half, gB])
      (by
        show PermListAt w y₅.mem (y₅.regs k0) S F₄
        rw [e₅, show y₅.regs k0 = PS by subst hy₅; wram_simp [y₄pS, gB]]
        exact (hS.mono_mem m₄).mono hlo₄')
      (by
        show PermListAt w y₅.mem (y₅.regs k1) U F₄
        rw [e₅, show y₅.regs k1 = RU by subst hy₅; wram_simp [gB]]
        exact hU₄')
      (hfit.of_le (by rw [hminU]; omega)))
    renamed (gB_injective (le_KB_k Ca Ce C)) with y₆ ⟨⟨hK₆, hlo₆, hhi₆, hmem₆, -, -, -, -, -, -⟩, hout₆⟩
  rw [hminU] at *
  obtain ⟨K, hKdef⟩ : ∃ K, KL90.kernelGens O S U = K := ⟨_, rfl⟩
  obtain ⟨RK, hRK⟩ : ∃ v, y₆.regs k7 = v := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs k6 = v := ⟨_, rfl⟩
  have hK₆' : PermListAt w y₆.mem RK K F₆ := by rw [← hRK, ← hF₆, ← hKdef]; exact hK₆
  have hhi₆' : F₆ ≤ F₄ + KernelGensW.alloc C N (KL90.primPts (rel c) S x₀ u hpos).length S.length := by rw [← hF₆]; exact hhi₆
  have hlo₆' : F₄ ≤ F₆ := by
    have h1 : F₄ ≤ RK := by rw [← hRK]; exact hlo₆
    have := hK₆'.1
    omega
  have k₆ : ∀ q : Fin (32 + KB Ca Ce C), q.val < 32 → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q fun i => gB_ne _ i q hq
  have hlK : K.length ≤ (N + (KL90.primPts (rel c) S x₀ u hpos).length) * (N + (KL90.primPts (rel c) S x₀ u hpos).length) := by
    rw [← hKdef]; exact KL90.length_kernelGens_le O S U
  have hKN : K.length * N ≤ (N + (KL90.primPts (rel c) S x₀ u hpos).length) * (N + (KL90.primPts (rel c) S x₀ u hpos).length) * N := Nat.mul_le_mul_right _ hlK
  have v₆ : y₆.regs pS = PS ∧ y₆.regs nn = N ∧ y₆.regs beta = radix w ∧
      y₆.regs half = w / 2 ∧ y₆.regs thr = h ∧ y₆.regs fl = u ∧ y₆.regs pc = PC ∧
      y₆.regs px = PX ∧ y₆.regs one = 1 ∧ y₆.regs zero = 0 ∧ y₆.regs two = 2 ∧
      y₆.regs mb = (KL90.primPts (rel c) S x₀ u hpos).length ∧ y₆.regs pU = RU := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [k₆ _ (by simp)] <;>
      subst hy₅ <;> wram_simp [y₄pS, y₄nn, y₄beta, y₄half, y₄thr, y₄fl, y₄pc, y₄px, y₄one,
        y₄zero, y₄two, hmb₄', hRU]
  obtain ⟨y₆pS, y₆nn, y₆beta, y₆half, y₆thr, y₆fl, y₆pc, y₆px, y₆one, y₆zero, y₆two, y₆mb,
    y₆pU⟩ := v₆
  wram_exec [hRK, hF₆, y₆nn]
  refine WP.name fun y₇ hy₇ => ?_
  obtain ⟨y₈, hy₈, htf₈, hm₈, -, -, hframe₈⟩ :=
    TrivBW.exec_rename (gB (le_KB_v Ca Ce C)) (gB_injective _) y₇ (N := N) (f := F₆) (L := K)
      (by rw [show y₇.regs v0 = RK by subst hy₇; wram_simp [gB]]; subst hy₇; exact hK₆')
      (by subst hy₇; wram_simp [y₆nn, gB]) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₈ ?_
  have k₈ : ∀ q : Fin (32 + KB Ca Ce C), q.val < 32 → y₈.regs q = y₇.regs q := fun q hq =>
    hframe₈ q fun i => gB_ne _ i q hq
  have v₈ : y₈.regs pS = PS ∧ y₈.regs nn = N ∧ y₈.regs beta = radix w ∧
      y₈.regs half = w / 2 ∧ y₈.regs thr = h ∧ y₈.regs fl = u ∧ y₈.regs pc = PC ∧
      y₈.regs px = PX ∧ y₈.regs one = 1 ∧ y₈.regs zero = 0 ∧ y₈.regs two = 2 ∧
      y₈.regs mb = (KL90.primPts (rel c) S x₀ u hpos).length ∧ y₈.regs pU = RU ∧ y₈.regs pK = RK ∧ y₈.regs frontier = F₆ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [k₈ _ (by simp)] <;>
      subst hy₇ <;> wram_simp [y₆pS, y₆nn, y₆beta, y₆half, y₆thr, y₆fl, y₆pc, y₆px, y₆one,
        y₆zero, y₆two, y₆mb, y₆pU, hRK, hF₆]
  obtain ⟨y₈pS, y₈nn, y₈beta, y₈half, y₈thr, y₈fl, y₈pc, y₈px, y₈one, y₈zero, y₈two, y₈mb,
    y₈pU, y₈pK, y₈fr⟩ := v₈
  have em₈ : y₈.mem = y₆.mem := by rw [hm₈]; subst hy₇; rfl
  have m₈ : ∀ a < f, y₈.mem a = x.mem a := fun a ha => by
    rw [em₈, hmem₆ a (by omega), e₅, m₄ a ha]
  have hU₈ : PermListAt w y₈.mem RU U F₆ := by
    rw [em₈]; exact (hU₄'.mono_mem fun a ha => by rw [hmem₆ a ha, e₅]).mono hlo₆'
  have hK₈ : PermListAt w y₈.mem RK K F₆ := by rw [em₈]; exact hK₆'
  have hTT : TrivBW.time N K.length ≤ TrivBW.time N ((N + (KL90.primPts (rel c) S x₀ u hpos).length) * (N + (KL90.primPts (rel c) S x₀ u hpos).length)) := by
    unfold TrivBW.time
    have := Nat.mul_le_mul_right 14 (Nat.mul_le_mul_right N hlK)
    omega
  have hkeep := keepL
  cases htb : KL90.trivB K with
  | false =>
    have htf : y₈.regs v2 = 0 := by rw [htf₈, htb]; rfl
    wram_exec [htf, y₈zero, y₈one, y₈mb, y₈pU, y₈pK]
    refine ⟨⟨?_, ?_⟩, by wram_simp [y₈fr]; omega, by wram_simp [y₈fr]; omega,
      fun a ha => by wram_simp; exact m₈ a ha, keepL _ (by wram_simp [y₈pS])
      (by wram_simp [y₈pc]) (by wram_simp [y₈px]) (by wram_simp [y₈nn]) (by wram_simp [y₈thr])
      (by wram_simp [y₈fl]) (by wram_simp [y₈beta]) (by wram_simp [y₈half])⟩
    · rw [testAction_of_guard O hg' hpos, hUdef, hKdef, htb]
      exact ⟨by wram_simp, by wram_simp [y₈fr]; exact hK₈⟩
    · exact primImgAt_of_guard hg' hpos (by wram_simp) (by wram_simp)
        (by wram_simp [y₈fr]; rw [hUdef]; exact hU₈)
  | true =>
    have htf : y₈.regs v2 = 1 := by rw [htf₈, htb]; rfl
    have f2 : Fits w ((KL90.primPts (rel c) S x₀ u hpos).length + (KL90.primPts (rel c) S x₀ u hpos).length) := hfit.of_le (by omega)
    by_cases hth : h < (KL90.primPts (rel c) S x₀ u hpos).length + (KL90.primPts (rel c) S x₀ u hpos).length
    · wram_exec [htf, y₈zero, y₈one, y₈mb, y₈pU, y₈pK, y₈thr, hth]
      refine ⟨⟨?_, ?_⟩, by wram_simp [y₈fr]; omega, by wram_simp [y₈fr]; omega,
        fun a ha => by wram_simp; exact m₈ a ha, keepL _ (by wram_simp [y₈pS])
        (by wram_simp [y₈pc]) (by wram_simp [y₈px]) (by wram_simp [y₈nn]) (by wram_simp [y₈thr])
        (by wram_simp [y₈fl]) (by wram_simp [y₈beta]) (by wram_simp [y₈half])⟩
      · have hn : ¬(2 * (KL90.primPts (rel c) S x₀ u hpos).length ≤ h) := by omega
        rw [testAction_of_guard O hg' hpos, hUdef, hKdef, htb, ite_eq_left rfl, ite_eq_right hn]
        show _ = 0
        wram_simp
      · exact primImgAt_of_guard hg' hpos (by wram_simp) (by wram_simp)
          (by wram_simp [y₈fr]; rw [hUdef]; exact hU₈)
    · wram_exec [htf, y₈zero, y₈one, y₈mb, y₈pU, y₈pK, y₈thr, y₈two, hth]
      refine ⟨⟨?_, ?_⟩, by wram_simp [y₈fr]; omega, by wram_simp [y₈fr]; omega,
        fun a ha => by wram_simp; exact m₈ a ha, keepL _ (by wram_simp [y₈pS])
        (by wram_simp [y₈pc]) (by wram_simp [y₈px]) (by wram_simp [y₈nn]) (by wram_simp [y₈thr])
        (by wram_simp [y₈fl]) (by wram_simp [y₈beta]) (by wram_simp [y₈half])⟩
      · have hn : 2 * (KL90.primPts (rel c) S x₀ u hpos).length ≤ h := by omega
        rw [testAction_of_guard O hg' hpos, hUdef, hKdef, htb, ite_eq_left rfl, ite_eq_left hn]
        exact ⟨by wram_simp, by wram_simp, by wram_simp [y₈fr]; exact hU₈⟩
      · exact primImgAt_of_guard hg' hpos (by wram_simp) (by wram_simp)
          (by wram_simp [y₈fr]; rw [hUdef]; exact hU₈)

/-- **TEST_ACTION as a code**, for points of size `0` and an action code of `g • x`. -/
def testCode [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]
    (hact : ∀ {N : ℕ} (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q)
    (hR0 : ∀ {N : ℕ} (q : X N), R.size q = 0) : TestActCode O R RC rel where
  r := 32 + KB Ca Ce C
  code := code Ca Ce C
  pS := pS
  pc := pc
  px := px
  nn := nn
  thr := thr
  fl := fl
  beta := beta
  half := half
  frontier := frontier
  tag := tag
  deg := deg
  res := res
  g2 := g2
  img := img
  roles_nodup := by simp [Fin.ext_iff]
  time := time Ca Ce C
  time_mono := time_mono Ca Ce C
  exec {_} x {_ _ _ _} {_} {_} {_} hw hbeta hhalf hf hnn hthr hfl hS hc hx hfit :=
    exec Ca Ce C hact hR0 x hw hbeta hhalf hf hnn hthr hfl hS hc hx hfit

theorem testCode_code [∀ N, MulAction (Equiv.Perm (Fin N)) (X N)]
    (hact : ∀ {N : ℕ} (g : Equiv.Perm (Fin N)) (q : X N), act g q = g • q)
    (hR0 : ∀ {N : ℕ} (q : X N), R.size q = 0) :
    (testCode Ca Ce C hact hR0).code = code Ca Ce C := rfl

end Exec

end TestActW

end ShortestVectorLIP.WordRAM.KL90W
