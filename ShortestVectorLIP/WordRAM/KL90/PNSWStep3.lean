import ShortestVectorLIP.WordRAM.KL90.PNSWStep5
import ShortestVectorLIP.WordRAM.KL90.NormalClosureW
import ShortestVectorLIP.WordRAM.KL90.RadicalGensW

/-!
# [KL90] stage W4 on the word RAM: Step 3 of a round of Luks's simplicity test

Step 3 of a round (`Algorithm/KL90/PNSRound.lean`, `step3`, Luk87, p. 95: "`A :=` any subset of
`G` of size `n + 1`; for all `σ, τ ∈ A`, `σ ≠ τ`: `N := Ncl_G(⟨στ⁻¹⟩)`; if `N ≠ G` then (output
`N`; halt)") for a membership code `C`. `A` is the first `k + 1` listed elements
(`step3Elems T = (elementsList T (k + 1)).take (k + 1)`). No result of the paper is proved here.

## Level F

* `s3o`, `firstOut_s3o`: `findSome?` of an optional normal subgroup is `firstOut` of the outcome
  `normal N` (so the loop `FoLoopW` computes Step 3);
* `orbitLoopCap_take`, `step3Elems_eq`: `A` is the first `k + 1` points of the capped
  enumeration of `ActOrbitFW elemActCode permEqCode` from `1` with fuel and cap `k + 1`;
* `length_listPairs`, `getElem_listPairs`: the pair `t` of `A` is `(A[t / |A|], A[t % |A|])`;
* `step3Cand_of_eq`, `step3Cand_of_sub`, `step3Cand_of_ne`.

## The program (`PnsStep3W.code C`, `32 + KB C` registers)

The identity (`PermOne`); the capped enumeration (`ActOrbitFW`, fuel and cap `k + 1`, its entries
`ActListAt permRep`); `ne = min (|L|, k + 1)`; `FoLoopW` over `t < ne²` with the candidate `cand`:
`σ = A[t / ne]`, `τ = A[t % ne]`, `PermEq`; if `σ ≠ τ`: `PermInv`, `PermMul`, the list `[στ⁻¹]`,
`NormalClosureW C`, `SubBW C` (`⟨T⟩ ≤ N`); the outcome `normal N` if not. The flag is the tag.

## Main results

* `PnsStep3W.exec`: the program computes `step3 O T` (`Step3CodeW` shape) within `time C k |T|`.
* `PnsStep3W.stepCode C : Step3CodeW O`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90 PairStabW

/-! ### Level F -/

section LevelF

variable {O : MembershipOracle} {k : ℕ}

/-- An optional normal subgroup as an outcome of a loop. -/
def s3o : Option (List (Equiv.Perm (Fin k))) → TestOut k
  | none => .pass
  | some N => .normal N

/-- **`findSome?` is `firstOut`** of the outcomes `normal`. -/
theorem firstOut_s3o {α : Type*} (f : α → Option (List (Equiv.Perm (Fin k)))) :
    ∀ l : List α, firstOut (fun a => s3o (f a)) l = s3o (l.findSome? f)
  | [] => rfl
  | a :: l => by
    rw [firstOut.eq_2, List.findSome?_cons]
    cases h : f a with
    | none => exact firstOut_s3o f l
    | some N => rfl

/-- The capped rounds agree with the rounds on their first `cap` entries. -/
theorem orbitLoopCap_take {n : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin n)) X]
    (r : X → X → Bool) (S : List (Equiv.Perm (Fin n))) (cap : ℕ) :
    ∀ (m : ℕ) (L : List (X × Equiv.Perm (Fin n))),
      (orbitLoopCap r S cap m L).take cap = (KL90.orbitLoop r S m L).take cap
  | 0, _ => rfl
  | m + 1, L => by
    by_cases hc : cap < L.length
    · rw [orbitLoopCap, ite_eq_left hc]
      obtain ⟨l, hl⟩ := orbitLoop_eq_append (r := r) (S := S) (m + 1) L
      rw [hl, List.take_append_of_le_length hc.le]
    · rw [orbitLoopCap, ite_eq_right hc, KL90.orbitLoop]
      by_cases h : (KL90.orbitRound r S L).length = L.length
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
        exact orbitLoopCap_take r S cap m _

/-- **The `k + 1` elements of Step 3** are the first `k + 1` points of the capped enumeration
from `1` (left multiplication) with fuel and cap `k + 1`. -/
theorem step3Elems_eq (T : List (Equiv.Perm (Fin k))) :
    step3Elems T = ((actIterCap (fun (g h : Equiv.Perm (Fin k)) => g * h) KL90.eqRel T (k + 1)
      (k + 1) [(1, [])]).map Prod.fst).take (k + 1) := by
  have h1 := actOrbitCap_eq_map (fun (g h : Equiv.Perm (Fin k)) => g * h) (fun _ _ => rfl)
    KL90.eqRel T (1 : Equiv.Perm (Fin k)) (k + 1) (k + 1)
  have h2 : (actOrbitCap KL90.eqRel T [(1 : Equiv.Perm (Fin k))] (k + 1) (k + 1)).take (k + 1) =
      (KL90.actOrbit KL90.eqRel T [1] (k + 1)).take (k + 1) :=
    orbitLoopCap_take _ _ _ _ _
  unfold step3Elems elementsList orbitPts
  conv_lhs => rw [← List.map_take]
  rw [← h2, h1]
  simp only [← List.map_take, List.map_map]
  rfl

theorem length_listPairs {α : Type*} (A : List α) :
    (listPairs A).length = A.length * A.length := by
  unfold listPairs
  rw [length_flatMap_const _ (c := A.length) (fun _ => by simp)]

/-- **The pair `t` of `A`.** -/
theorem getElem_listPairs {α : Type*} (A : List α) {t : ℕ} (ht : t < (listPairs A).length) :
    (listPairs A)[t] = (A[t / A.length]'(by
        rw [length_listPairs] at ht; exact Nat.div_lt_of_lt_mul ht),
      A[t % A.length]'(Nat.mod_lt _ (by
        rw [length_listPairs] at ht
        exact Nat.pos_of_ne_zero fun h => by rw [h] at ht; omega))) := by
  have ht' := ht
  rw [length_listPairs] at ht'
  have hc : 0 < A.length := Nat.pos_of_ne_zero fun h => by rw [h] at ht'; omega
  have hq : t / A.length < A.length := Nat.div_lt_of_lt_mul ht'
  have hr : t % A.length < A.length := Nat.mod_lt _ hc
  have h := getElem?_flatMap_const (fun σ => A.map fun τ => (σ, τ)) (c := A.length)
    (fun _ => by simp) hc A t
  rw [List.getElem?_eq_getElem hq] at h
  simp only [Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem hr,
    Option.map_some] at h
  unfold listPairs at ht ⊢
  rw [List.getElem?_eq_getElem ht] at h
  exact Option.some.inj h

theorem step3Cand_of_eq {T : List (Equiv.Perm (Fin k))} {σ τ : Equiv.Perm (Fin k)} (h : σ = τ) :
    step3Cand O T (σ, τ) = none := by
  simp [step3Cand, h]

theorem step3Cand_of_sub {T : List (Equiv.Perm (Fin k))} {σ τ : Equiv.Perm (Fin k)}
    (h : subB O T (normalClosureGens O T [σ * τ⁻¹]) = true) : step3Cand O T (σ, τ) = none := by
  simp [step3Cand, h]

theorem step3Cand_of_ne {T : List (Equiv.Perm (Fin k))} {σ τ : Equiv.Perm (Fin k)} (h1 : σ ≠ τ)
    (h2 : subB O T (normalClosureGens O T [σ * τ⁻¹]) = false) :
    step3Cand O T (σ, τ) = some (normalClosureGens O T [σ * τ⁻¹]) := by
  simp [step3Cand, h1, h2]

end LevelF

namespace PnsStep3W

variable {O : MembershipOracle}

/-! ### Registers and banks -/

section Regs

variable {M : ℕ}

/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the degree `k` (kept). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: the flag. -/
abbrev flag : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the normal subgroup. -/
abbrev res : Fin (32 + M) := ⟨6, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨8, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + M) := ⟨9, by omega⟩
/-- Constant three. -/
abbrev three : Fin (32 + M) := ⟨10, by omega⟩
/-- The tag of the loop. -/
abbrev tag : Fin (32 + M) := ⟨11, by omega⟩
/-- Not used (the degree of the loop's outcome). -/
abbrev deg : Fin (32 + M) := ⟨12, by omega⟩
/-- The index of the pair. -/
abbrev idx : Fin (32 + M) := ⟨13, by omega⟩
/-- `1` after a decisive outcome. -/
abbrev done : Fin (32 + M) := ⟨14, by omega⟩
/-- The number of pairs. -/
abbrev lim : Fin (32 + M) := ⟨15, by omega⟩
/-- The orbit list (`ActListAt`). -/
abbrev pq : Fin (32 + M) := ⟨16, by omega⟩
/-- `min (|L|, k + 1)`. -/
abbrev ne : Fin (32 + M) := ⟨17, by omega⟩
/-- `k + 1`. -/
abbrev k1 : Fin (32 + M) := ⟨18, by omega⟩
/-- The identity. -/
abbrev p1 : Fin (32 + M) := ⟨19, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨20, by omega⟩
/-- The first index. -/
abbrev aa : Fin (32 + M) := ⟨21, by omega⟩
/-- The second index. -/
abbrev bb : Fin (32 + M) := ⟨22, by omega⟩
/-- `σ`. -/
abbrev sg : Fin (32 + M) := ⟨23, by omega⟩
/-- `τ`. -/
abbrev tg : Fin (32 + M) := ⟨24, by omega⟩
/-- `[σ = τ]`. -/
abbrev ef : Fin (32 + M) := ⟨25, by omega⟩
/-- `τ⁻¹`. -/
abbrev ti : Fin (32 + M) := ⟨26, by omega⟩
/-- `στ⁻¹`. -/
abbrev gg : Fin (32 + M) := ⟨27, by omega⟩
/-- The list `[στ⁻¹]`. -/
abbrev cg : Fin (32 + M) := ⟨28, by omega⟩
/-- The normal closure. -/
abbrev pN : Fin (32 + M) := ⟨29, by omega⟩
/-- `[⟨T⟩ ≤ N]`. -/
abbrev sf : Fin (32 + M) := ⟨30, by omega⟩

end Regs

/-- The registers of the enumeration of elements. -/
abbrev RO : ℕ := 52 + ActOrbitW.bk elemActCode permEqCode + 3

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) : ℕ := max (32 + NormalClosureW.bk C) (max (C.r + 16) (max RO 12))

theorem le_KB_n (C : MembershipCode O) : 32 + NormalClosureW.bk C ≤ KB C := le_max_left _ _
theorem le_KB_u (C : MembershipCode O) : C.r + 16 ≤ KB C :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_KB_o (C : MembershipCode O) : RO ≤ KB C :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem le_KB_p (C : MembershipCode O) : 12 ≤ KB C :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- The bank at `32`. -/
def gB {M r : ℕ} (hr : r ≤ M) (j : Fin r) : Fin (32 + M) := ⟨32 + j.val, by have := j.2; omega⟩

theorem gB_injective {M r : ℕ} (hr : r ≤ M) : (gB hr).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [gB] at this; exact Fin.ext (by omega)

theorem gB_ne {M r : ℕ} (hr : r ≤ M) (j : Fin r) (i : Fin (32 + M)) (hi : i.val < 32) :
    gB hr j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [gB] at this; omega

/-- The registers kept by a candidate. -/
theorem keep_ne {M : ℕ} {q : Fin (32 + M)}
    (hq : q.val < 4 ∨ (7 ≤ q.val ∧ q.val < 11) ∨ (13 ≤ q.val ∧ q.val < 20)) :
    q ≠ frontier ∧ q ≠ res ∧ q ≠ tag ∧ q ≠ t ∧ q ≠ aa ∧ q ≠ bb ∧ q ≠ sg ∧ q ≠ tg ∧ q ≠ ef ∧
      q ≠ ti ∧ q ≠ gg ∧ q ≠ cg ∧ q ≠ pN ∧ q ≠ sf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Fin.ne_of_val_ne (by simp; omega)

section BRegs

variable {C : MembershipCode O}

/-- `PermOne.frontier`. -/
abbrev pFr : Fin (32 + KB C) := gB (le_KB_p C) PermOne.frontier
/-- `PermOne.res`. -/
abbrev pRes : Fin (32 + KB C) := gB (le_KB_p C) PermOne.res
/-- `PermOne.n`. -/
abbrev pNn : Fin (32 + KB C) := gB (le_KB_p C) PermOne.n
/-- `PermEq.pa`. -/
abbrev e0 : Fin (32 + KB C) := gB (le_KB_p C) PermEq.pa
/-- `PermEq.pb`. -/
abbrev e1 : Fin (32 + KB C) := gB (le_KB_p C) PermEq.pb
/-- `PermEq.flag`. -/
abbrev e3 : Fin (32 + KB C) := gB (le_KB_p C) PermEq.flag
/-- `PermInv.pa`. -/
abbrev i0 : Fin (32 + KB C) := gB (le_KB_p C) PermInv.pa
/-- `PermInv.frontier`. -/
abbrev i2 : Fin (32 + KB C) := gB (le_KB_p C) PermInv.frontier
/-- `PermInv.res`. -/
abbrev i3 : Fin (32 + KB C) := gB (le_KB_p C) PermInv.res
/-- `PermMul.pa`. -/
abbrev u0 : Fin (32 + KB C) := gB (le_KB_p C) PermMul.pa
/-- `PermMul.pb`. -/
abbrev u1 : Fin (32 + KB C) := gB (le_KB_p C) PermMul.pb
/-- `PermMul.frontier`. -/
abbrev u2 : Fin (32 + KB C) := gB (le_KB_p C) PermMul.frontier
/-- `PermMul.res`. -/
abbrev u3 : Fin (32 + KB C) := gB (le_KB_p C) PermMul.res
/-- `ActOrbitFW.pS`. -/
abbrev o0 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.pS
/-- `ActOrbitFW.px0`. -/
abbrev o1 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.px0
/-- `ActOrbitFW.pc`. -/
abbrev o2 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.pc
/-- `ActOrbitFW.nn`. -/
abbrev o3 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.nn
/-- `ActOrbitFW.beta`. -/
abbrev o4 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.beta
/-- `ActOrbitFW.half`. -/
abbrev o5 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.half
/-- `ActOrbitFW.frontier`. -/
abbrev o6 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.frontier
/-- `ActOrbitFW.fl`. -/
abbrev o7 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.fl
/-- `ActOrbitFW.cp`. -/
abbrev o8 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.cp
/-- `ActOrbitFW.res`. -/
abbrev o9 : Fin (32 + KB C) := gB (le_KB_o C) ActOrbitFW.res
/-- `NormalClosureW.pX`. -/
abbrev n0 : Fin (32 + KB C) := gB (le_KB_n C) NormalClosureW.pX
/-- `NormalClosureW.pY`. -/
abbrev n1 : Fin (32 + KB C) := gB (le_KB_n C) NormalClosureW.pY
/-- `NormalClosureW.nn`. -/
abbrev n2 : Fin (32 + KB C) := gB (le_KB_n C) NormalClosureW.nn
/-- `NormalClosureW.beta`. -/
abbrev n3 : Fin (32 + KB C) := gB (le_KB_n C) NormalClosureW.beta
/-- `NormalClosureW.half`. -/
abbrev n4 : Fin (32 + KB C) := gB (le_KB_n C) NormalClosureW.half
/-- `NormalClosureW.frontier`. -/
abbrev n5 : Fin (32 + KB C) := gB (le_KB_n C) NormalClosureW.frontier
/-- `NormalClosureW.res`. -/
abbrev n6 : Fin (32 + KB C) := gB (le_KB_n C) NormalClosureW.res
/-- `SubBW.pS`. -/
abbrev uS : Fin (32 + KB C) := gB (le_KB_u C) SubBW.pS
/-- `SubBW.pT`. -/
abbrev uT : Fin (32 + KB C) := gB (le_KB_u C) SubBW.pT
/-- `SubBW.beta`. -/
abbrev uBeta : Fin (32 + KB C) := gB (le_KB_u C) SubBW.beta
/-- `SubBW.half`. -/
abbrev uHalf : Fin (32 + KB C) := gB (le_KB_u C) SubBW.half
/-- `SubBW.frontier`. -/
abbrev uFr : Fin (32 + KB C) := gB (le_KB_u C) SubBW.frontier
/-- `SubBW.flag`. -/
abbrev uFlag : Fin (32 + KB C) := gB (le_KB_u C) SubBW.flag

end BRegs

/-! ### The program -/

section Prog

variable (C : MembershipCode O)

/-- **One pair `idx`** `(σ, τ) = (A[idx / ne], A[idx % ne])`: `pass` if `σ = τ`; otherwise the
normal closure `N` of `στ⁻¹`, and `normal N` unless `⟨T⟩ ≤ N`. -/
def cand : Code .standard (32 + KB C) := ram[
  aa ← idx / ne; bb ← idx % ne;
  t ← aa * three; t ← t + pq; t ← t + one; sg ← *t;
  t ← bb * three; t ← t + pq; t ← t + one; tg ← *t;
  e0 ← sg; e1 ← tg; ⟪PermEq.program.rename (gB (le_KB_p C))⟫; ef ← e3;
  if ef = one then [ tag ← zero ] else [
    i0 ← tg; i2 ← frontier; ⟪PermInv.program.rename (gB (le_KB_p C))⟫; ti ← i3; frontier ← i2;
    u0 ← sg; u1 ← ti; u2 ← frontier; ⟪PermMul.program.rename (gB (le_KB_p C))⟫; gg ← u3;
    frontier ← u2;
    cg ← frontier; *cg ← one; t ← cg + one; *t ← gg; frontier ← cg + two;
    n0 ← pT; n1 ← cg; n2 ← nn; n3 ← beta; n4 ← half; n5 ← frontier;
    ⟪(NormalClosureW.program C).rename (gB (le_KB_n C))⟫; pN ← n6; frontier ← n5;
    uS ← pT; uT ← pN; uBeta ← beta; uHalf ← half; uFr ← frontier;
    ⟪(SubBW.program C).rename (gB (le_KB_u C))⟫; sf ← uFlag;
    if sf = one then [ tag ← zero ] else [ tag ← one; res ← pN ] ] ]

/-- The loop over the pairs and the flag. -/
def tail : Code .standard (32 + KB C) := ram[
  lim ← ne * ne; idx ← #0; done ← #0;
  ⟪FoLoopW.loop (cand C) idx lim done tag zero one⟫; flag ← tag ]

/-- **Step 3** (`step3 O T`). -/
def code : Code .standard (32 + KB C) := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; tag ← zero; flag ← zero;
  pFr ← frontier; pNn ← nn; ⟪PermOne.program.rename (gB (le_KB_p C))⟫; p1 ← pRes;
  frontier ← pFr; k1 ← nn + one;
  o0 ← pT; o1 ← p1; o2 ← p1; o3 ← nn; o4 ← beta; o5 ← half; o6 ← frontier; o7 ← k1; o8 ← k1;
  ⟪(ActOrbitFW.program elemActCode permEqCode).rename (gB (le_KB_o C))⟫; pq ← o9;
  frontier ← o6; ne ← *pq;
  if k1 < ne then [ ne ← k1 ] else [ ne ← ne ];
  ⟪tail C⟫ ]

/-- The instruction bound of one pair (it also bounds the cells). -/
def candTime (k s : ℕ) : ℕ :=
  PermEq.time k + PermInv.time k + PermInv.alloc k + PermMul.time k + PermMul.alloc k +
    NormalClosureW.time C k s 1 + NormalClosureW.alloc C k s 1 + SubBW.time C k s (k * k) +
    citedPolyBound C.c (k + k * k) + 80

/-- The length bound of the enumeration of elements. -/
def lenB (k s : ℕ) : ℕ := (k + 1) * (s + 1) + 1

/-- The raw instruction bound (degree `k`, `s` generators). -/
def rawTime (k s : ℕ) : ℕ :=
  PermOne.time k + PermOne.alloc k +
    ActOrbitFW.time elemActCode permEqCode k s 0 0 (lenB k s) +
    ActOrbitFW.alloc elemActCode permEqCode k 0 0 (lenB k s) +
    (k + 1) * (k + 1) * (candTime C k s + 8) + 80

/-- **The instruction bound** of Step 3: the monotone envelope of `rawTime`. -/
def time (k s : ℕ) : ℕ := monoEnv (rawTime C) k s

theorem time_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') : time C k s ≤ time C k' s' :=
  monoEnv_mono _ hk hs

end Prog

/-! ### The invariant of the loop -/

/-- The inputs, the constants, the list `QP` of elements, `ne = m` and memory below `F₀`. -/
def Q3 {M : ℕ} (w k PT QP m F₀ : ℕ) (m₀ : ℕ → ℕ) (y : Data (32 + M)) : Prop :=
  y.regs pT = PT ∧ y.regs nn = k ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs pq = QP ∧ y.regs ne = m ∧
    ∀ a < F₀, y.mem a = m₀ a

theorem q3_frame {M w k PT QP m F₀ : ℕ} {m₀ : ℕ → ℕ} (y z : Data (32 + M))
    (hy : Q3 w k PT QP m F₀ m₀ y) (hm : z.mem = y.mem)
    (hr : ∀ q, q ≠ idx → q ≠ done → z.regs q = y.regs q) : Q3 w k PT QP m F₀ m₀ z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hy
  refine ⟨(hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h1,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h2,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h3,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h4,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h5,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h6,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h7,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h8, fun a ha => ?_⟩
  rw [hm]; exact h9 a ha

theorem q3_of_keep {M w k PT QP m F₀ : ℕ} {m₀ : ℕ → ℕ} (y z : Data (32 + M))
    (hy : Q3 w k PT QP m F₀ m₀ y) (hm : ∀ a < F₀, z.mem a = y.mem a)
    (hr : ∀ q : Fin (32 + M), (q.val < 4 ∨ (7 ≤ q.val ∧ q.val < 11) ∨ (13 ≤ q.val ∧ q.val < 20)) →
      z.regs q = y.regs q) : Q3 w k PT QP m F₀ m₀ z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hy
  refine ⟨(hr _ (by simp)).trans h1, (hr _ (by simp)).trans h2, (hr _ (by simp)).trans h3,
    (hr _ (by simp)).trans h4, (hr _ (by simp)).trans h5, (hr _ (by simp)).trans h6,
    (hr _ (by simp)).trans h7, (hr _ (by simp)).trans h8, fun a ha => ?_⟩
  rw [hm a ha]; exact h9 a ha

/-! ### One pair -/

section Cand

variable (C : MembershipCode O)

set_option maxHeartbeats 32000000 in
/-- **One pair.** -/
theorem cand_exec {w : ℕ} (hw : 2 ≤ w) {k PT QP F₀ : ℕ} {T : List (Equiv.Perm (Fin k))}
    {L : List (Equiv.Perm (Fin k) × SLP)} {m₀ : ℕ → ℕ}
    (hT : PermListAt w m₀ PT T F₀) (hL : ActListAt permRep w m₀ QP T L F₀) {j : ℕ}
    (hj : j < ((L.map Prod.fst).take (k + 1)).length * ((L.map Prod.fst).take (k + 1)).length)
    (y : Data (32 + KB C)) (hQ : Q3 w k PT QP ((L.map Prod.fst).take (k + 1)).length F₀ m₀ y)
    (hidx : y.regs idx = j) (hzero : y.regs zero = 0) (hone : y.regs one = 1)
    (hlo : F₀ ≤ y.regs frontier) (hfit : Fits w (y.regs frontier + candTime C k T.length)) :
    ∃ z, ExecWithin w (cand C) y z (candTime C k T.length) ∧
      Q3 w k PT QP ((L.map Prod.fst).take (k + 1)).length F₀ m₀ z ∧
      TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res)
        (s3o (step3Cand O T ((listPairs ((L.map Prod.fst).take (k + 1)))[j]'(by
          rw [length_listPairs]; exact hj)))) (z.regs frontier) ∧
      y.regs frontier ≤ z.regs frontier ∧
      z.regs frontier ≤ y.regs frontier + candTime C k T.length ∧
      ∀ q : Fin (32 + KB C), (q.val < 4 ∨ (7 ≤ q.val ∧ q.val < 11) ∨ (13 ≤ q.val ∧ q.val < 20)) → z.regs q = y.regs q := by
  set A := (L.map Prod.fst).take (k + 1) with hA
  have hQ' := hQ
  obtain ⟨hPT, hnn, hbeta, hhalf, htwo, hthree, hpq, hne, hmem⟩ := hQ'
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hlo hfit ⊢
  obtain ⟨NT, hNT⟩ : ∃ v, NormalClosureW.time C k T.length 1 = v := ⟨_, rfl⟩
  obtain ⟨NA, hNA⟩ : ∃ v, NormalClosureW.alloc C k T.length 1 = v := ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ v, SubBW.time C k T.length (k * k) = v := ⟨_, rfl⟩
  obtain ⟨CP, hCP⟩ : ∃ v, citedPolyBound C.c (k + k * k) = v := ⟨_, rfl⟩
  have hct : candTime C k T.length = (10 * k + 8) + (7 * k + 10) + (k + 1) + (9 * k + 11) +
      (k + 1) + NT + NA + ST + CP + 80 := by
    unfold candTime; rw [hNT, hNA, hST, hCP]; rfl
  rw [hct] at hfit ⊢
  have hPE : PermEq.time k = 10 * k + 8 := rfl
  have hPI : PermInv.time k = 7 * k + 10 := rfl
  have hPM : PermMul.time k = 9 * k + 11 := rfl
  have hLA : A.length = min (k + 1) L.length := by rw [hA, List.length_take, List.length_map]
  have hm0 : 0 < A.length := Nat.pos_of_ne_zero fun h => by rw [h] at hj; omega
  have ha : j / A.length < A.length := Nat.div_lt_of_lt_mul hj
  have hb : j % A.length < A.length := Nat.mod_lt _ hm0
  have haL : j / A.length < L.length := by omega
  have hbL : j % A.length < L.length := by omega
  have hpair : (listPairs A)[j]'(by rw [length_listPairs]; exact hj) =
      (L[j / A.length].1, L[j % A.length].1) := by
    rw [getElem_listPairs]
    simp [hA, List.getElem_take]
  rw [hpair]
  obtain ⟨hLf, -, hLk⟩ := hL
  obtain ⟨hpa, -, -⟩ := hLk (j / A.length) haL
  obtain ⟨hpb, -, -⟩ := hLk (j % A.length) hbL
  obtain ⟨SG, hSG⟩ : ∃ v, m₀ (QP + 1 + 3 * (j / A.length)) = v := ⟨_, rfl⟩
  obtain ⟨TG, hTG⟩ : ∃ v, m₀ (QP + 1 + 3 * (j % A.length)) = v := ⟨_, rfl⟩
  rw [hSG] at hpa
  rw [hTG] at hpb
  have hpa' : PermAt w m₀ SG L[j / A.length].1 F₀ := hpa
  have hpb' : PermAt w m₀ TG L[j % A.length].1 F₀ := hpb
  have r1 : y.mem (j / A.length * 3 + QP + 1) = SG := by
    rw [hmem _ (by omega), show j / A.length * 3 + QP + 1 = QP + 1 + 3 * (j / A.length) by ring,
      hSG]
  have r2 : y.mem (j % A.length * 3 + QP + 1) = TG := by
    rw [hmem _ (by omega), show j % A.length * 3 + QP + 1 = QP + 1 + 3 * (j % A.length) by ring,
      hTG]
  have f1 : Fits w (j / A.length * 3 + QP + 1) := hfit.of_le (by omega)
  have f2 : Fits w (j % A.length * 3 + QP + 1) := hfit.of_le (by omega)
  have hmemF : ∀ a < F₀, y.mem a = m₀ a := hmem
  unfold cand
  refine WP.exists_execWithin ?_
  wram_exec [hidx, hne, hthree, hpq, hone, r1, r2]
  -- `σ = τ`?
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin (32 + KB C), (q.val < 4 ∨ (7 ≤ q.val ∧ q.val < 11) ∨ (13 ≤ q.val ∧ q.val < 20)) → y₁.regs q = y.regs q := by
    intro q hq
    have hq32 : q.val < 32 := by omega
    obtain ⟨-, -, -, n4, n5, n6, n7, n8, -⟩ := keep_ne hq
    have := fun (r : ℕ) (hr : r ≤ KB C) (i : Fin r) => gB_ne hr i q hq32
    subst hy₁; wram_simp
  have y₁fr : y₁.regs frontier = F := by subst hy₁; wram_simp [hF]
  have y₁sg : y₁.regs sg = SG := by subst hy₁; wram_simp [hidx, hne, hthree, hpq, hone, r1]
  have y₁tg : y₁.regs tg = TG := by subst hy₁; wram_simp [hidx, hne, hthree, hpq, hone, r2]
  obtain ⟨y₂, hy₂, hef₂, hm₂, -, -, hfr₂⟩ :=
    PermEq.exec_rename (gB (le_KB_p C)) (gB_injective _) y₁ (σ := L[j / A.length].1)
      (τ := L[j % A.length].1) (f := F)
      (by
        show PermAt w y₁.mem (y₁.regs e0) _ F
        rw [show y₁.regs e0 = SG by subst hy₁; wram_simp [hidx, hne, hthree, hpq, hone, r1, gB]]
        exact (hpa'.mono_mem fun a ha => by rw [e₁, hmemF a ha]).mono hlo)
      (by
        show PermAt w y₁.mem (y₁.regs e1) _ F
        rw [show y₁.regs e1 = TG by subst hy₁; wram_simp [hidx, hne, hthree, hpq, hone, r2, gB]]
        exact (hpb'.mono_mem fun a ha => by rw [e₁, hmemF a ha]).mono hlo)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q := fun q hq =>
    hfr₂ q fun i => gB_ne _ i q hq
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), k₁ one (by simp), hone]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp), k₁ zero (by simp), hzero]
  have y₂fr : y₂.regs frontier = F := by rw [k₂ frontier (by simp), y₁fr]
  have k₂' : ∀ q : Fin (32 + KB C), (q.val < 4 ∨ (7 ≤ q.val ∧ q.val < 11) ∨ (13 ≤ q.val ∧ q.val < 20)) → y₂.regs q = y.regs q := fun q hq => by
    rw [k₂ q (by omega), k₁ q hq]
  by_cases heq : L[j / A.length].1 = L[j % A.length].1
  · have hef : y₂.regs e3 = 1 := by rw [hef₂, ite_eq_left heq]
    wram_exec [hef, y₂one, y₂zero]
    refine ⟨q3_of_keep y _ hQ (fun a ha => by wram_simp; rw [hm₂, e₁]) (fun q hq => ?_), ?_,
      by wram_simp [y₂fr]; omega, by wram_simp [y₂fr]; omega, fun q hq => ?_⟩
    · obtain ⟨-, -, n3, -, -, -, -, -, n9, -⟩ := keep_ne hq
      wram_simp; exact k₂' q hq
    · rw [step3Cand_of_eq heq]
      show _ = 0
      wram_simp
    · obtain ⟨-, -, n3, -, -, -, -, -, n9, -⟩ := keep_ne hq
      wram_simp; exact k₂' q hq
  -- `τ⁻¹`, `στ⁻¹`
  have hef : y₂.regs e3 = 0 := by rw [hef₂, ite_eq_right heq]
  have y₂tg : y₂.regs tg = TG := by rw [k₂ tg (by simp), y₁tg]
  have y₂sg : y₂.regs sg = SG := by rw [k₂ sg (by simp), y₁sg]
  wram_exec [hef, y₂one, y₂fr, y₂tg]
  refine WP.name fun y₃ hy₃ => ?_
  have e₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have m₂ : ∀ a, y₂.mem a = y.mem a := fun a => by rw [hm₂, e₁]
  obtain ⟨y₄, hy₄, hres₄, hP₄, hfr₄, hmem₄, -, hframe₄⟩ :=
    PermInv.exec_rename (gB (le_KB_p C)) (gB_injective _) y₃ (σ := L[j % A.length].1) (f := F)
      (by subst hy₃; wram_simp [y₂fr, gB])
      (by
        show PermAt w y₃.mem (y₃.regs i0) _ F
        rw [show y₃.regs i0 = TG by subst hy₃; wram_simp [y₂tg, gB], e₃]
        exact (hpb'.mono_mem fun a ha => by rw [m₂ a, hmemF a ha]).mono hlo)
      (hfit.of_le (by unfold PermInv.alloc; omega))
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs i2 = v := ⟨_, rfl⟩
  have hres₄' : y₄.regs i3 = F := hres₄
  have hP₄' : PermAt w y₄.mem F (L[j % A.length].1)⁻¹ F₄ := by rw [← hF₄]; exact hP₄
  have hfr₄' : F₄ ≤ F + (k + 1) := by rw [← hF₄]; exact hfr₄
  have hFF₄ : F + 1 + k ≤ F₄ := by have := hP₄'.1; omega
  have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q := fun q hq =>
    hframe₄ q fun i => gB_ne _ i q hq
  have y₄sg : y₄.regs sg = SG := by rw [k₄ sg (by simp)]; subst hy₃; wram_simp [y₂sg]
  wram_exec [hres₄', hF₄, y₄sg]
  refine WP.name fun y₅ hy₅ => ?_
  have e₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  obtain ⟨y₆, hy₆, hres₆, hP₆, hfr₆, hmem₆, -, -, hframe₆⟩ :=
    PermMul.exec_rename (gB (le_KB_p C)) (gB_injective _) y₅ (σ := L[j / A.length].1)
      (τ := (L[j % A.length].1)⁻¹) (f := F₄)
      (by subst hy₅; wram_simp [gB])
      (by
        show PermAt w y₅.mem (y₅.regs u0) _ F₄
        rw [show y₅.regs u0 = SG by subst hy₅; wram_simp [y₄sg, gB], e₅]
        refine (hpa'.mono_mem fun a ha => ?_).mono (by omega)
        rw [hmem₄ a (by omega), e₃, m₂ a, hmemF a ha])
      (by
        show PermAt w y₅.mem (y₅.regs u1) _ F₄
        rw [show y₅.regs u1 = F by subst hy₅; wram_simp [hres₄', gB], e₅]
        exact hP₄')
      (hfit.of_le (by unfold PermMul.alloc; omega))
  refine WP.of_execWithin hy₆ ?_
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs u2 = v := ⟨_, rfl⟩
  have hres₆' : y₆.regs u3 = F₄ := hres₆
  have hP₆' : PermAt w y₆.mem F₄ (L[j / A.length].1 * (L[j % A.length].1)⁻¹) F₆ := by
    rw [← hF₆]; exact hP₆
  have hfr₆' : F₆ ≤ F₄ + (k + 1) := by rw [← hF₆]; exact hfr₆
  have hF₄F₆ : F₄ + 1 + k ≤ F₆ := by have := hP₆'.1; omega
  have k₆ : ∀ q : Fin (32 + KB C), q.val < 32 → y₆.regs q = y₅.regs q := fun q hq =>
    hframe₆ q fun i => gB_ne _ i q hq
  have k₆' : ∀ q : Fin (32 + KB C), (q.val < 4 ∨ (7 ≤ q.val ∧ q.val < 11) ∨ (13 ≤ q.val ∧ q.val < 20)) → y₆.regs q = y.regs q := fun q hq => by
    have hq32 : q.val < 32 := by omega
    obtain ⟨n1, -, -, -, -, -, -, -, n9, n10, -⟩ := keep_ne hq
    rw [k₆ q hq32]
    have h5 : y₅.regs q = y₄.regs q := by
      have := fun (r : ℕ) (hr : r ≤ KB C) (i : Fin r) => gB_ne hr i q hq32
      subst hy₅; wram_simp
    have h3 : y₃.regs q = y₂.regs q := by
      have := fun (r : ℕ) (hr : r ≤ KB C) (i : Fin r) => gB_ne hr i q hq32
      subst hy₃; wram_simp
    rw [h5, k₄ q hq32, h3, k₂' q hq]
  have y₆nn : y₆.regs nn = k := (k₆' nn (by simp)).trans hnn
  have y₆pT : y₆.regs pT = PT := (k₆' pT (by simp)).trans hPT
  have y₆beta : y₆.regs beta = radix w := (k₆' beta (by simp)).trans hbeta
  have y₆half : y₆.regs half = w / 2 := (k₆' half (by simp)).trans hhalf
  have y₆one : y₆.regs one = 1 := (k₆' one (by simp)).trans hone
  have y₆two : y₆.regs two = 2 := (k₆' two (by simp)).trans htwo
  have f6 : Fits w (F₆ + 2) := hfit.of_le (by omega)
  wram_exec [hres₆', hF₆, y₆one, y₆two, y₆nn, y₆pT, y₆beta, y₆half]
  -- the normal closure of `στ⁻¹`
  refine WP.name fun y₇ hy₇ => ?_
  have m₇ : ∀ a < F₆, y₇.mem a = y₆.mem a := fun a ha => by
    have e0 : a ≠ F₆ := by omega
    have e1 : a ≠ F₆ + 1 := by omega
    subst hy₇; wram_simp
  have hY₇ : PermListAt w y₇.mem F₆ [L[j / A.length].1 * (L[j % A.length].1)⁻¹] (F₆ + 2) := by
    refine ⟨by simp, by subst hy₇; wram_simp; rfl, fun i hi => ?_⟩
    simp only [List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [show y₇.mem (F₆ + 1 + 0) = F₄ by subst hy₇; wram_simp [hres₆']]
    exact (hP₆'.mono_mem m₇).mono (by omega)
  have hlN := KL90.length_normalClosureGens_le O T [L[j / A.length].1 * (L[j % A.length].1)⁻¹]
  have m₇' : ∀ a < F, y₇.mem a = y.mem a := fun a ha => by
    rw [m₇ a (by omega), hmem₆ a (by omega), e₅, hmem₄ a (by omega), e₃, m₂ a]
  obtain ⟨y₈, hy₈, hN₈, hlo₈, hhi₈, hmem₈, -, -, -, -, -, hframe₈⟩ :=
    NormalClosureW.exec_rename C (gB (le_KB_n C)) (gB_injective _) hw y₇ (n := k) (f := F₆ + 2)
      (X := T) (Y := [L[j / A.length].1 * (L[j % A.length].1)⁻¹])
      (by subst hy₇; wram_simp [hF₆, y₆two, gB])
      (by subst hy₇; wram_simp [y₆nn, gB])
      (by subst hy₇; wram_simp [y₆beta, gB])
      (by subst hy₇; wram_simp [y₆half, gB])
      (by
        rw [show y₇.regs (gB (le_KB_n C) NormalClosureW.pX) = PT by
          subst hy₇; wram_simp [y₆pT, gB]]
        exact (hT.mono_mem fun a ha => by rw [m₇' a (by omega), hmemF a ha]).mono (by omega))
      (by
        rw [show y₇.regs (gB (le_KB_n C) NormalClosureW.pY) = F₆ by
          subst hy₇; wram_simp [hF₆, gB]]
        exact hY₇)
      (hfit.of_le (by rw [List.length_singleton, hNA]; omega))
  refine WP.of_execWithin hy₈ ?_
  rw [List.length_singleton, hNT] at *
  rw [hNA] at hhi₈
  obtain ⟨R₈, hR₈⟩ : ∃ v, y₈.regs n6 = v := ⟨_, rfl⟩
  obtain ⟨F₈, hF₈⟩ : ∃ v, y₈.regs n5 = v := ⟨_, rfl⟩
  set N := normalClosureGens O T [L[j / A.length].1 * (L[j % A.length].1)⁻¹] with hNdef
  have hN₈' : PermListAt w y₈.mem R₈ N F₈ := by rw [← hR₈, ← hF₈]; exact hN₈
  have hlo₈' : F₆ + 2 ≤ F₈ := by rw [← hF₈]; exact hlo₈
  have hhi₈' : F₈ ≤ F₆ + 2 + NA := by rw [← hF₈]; exact hhi₈
  have k₈ : ∀ q : Fin (32 + KB C), q.val < 32 → y₈.regs q = y₇.regs q := fun q hq =>
    hframe₈ q fun i => gB_ne _ i q hq
  have k₈' : ∀ q : Fin (32 + KB C), (q.val < 4 ∨ (7 ≤ q.val ∧ q.val < 11) ∨ (13 ≤ q.val ∧ q.val < 20)) → y₈.regs q = y.regs q := fun q hq => by
    have hq32 : q.val < 32 := by omega
    obtain ⟨n1, -, -, n4, -, -, -, -, -, -, n11, n12, -⟩ := keep_ne hq
    rw [k₈ q hq32]
    have h7 : y₇.regs q = y₆.regs q := by
      have := fun (r : ℕ) (hr : r ≤ KB C) (i : Fin r) => gB_ne hr i q hq32
      subst hy₇; wram_simp
    rw [h7, k₆' q hq]
  have y₈pT : y₈.regs pT = PT := (k₈' pT (by simp)).trans hPT
  have y₈beta : y₈.regs beta = radix w := (k₈' beta (by simp)).trans hbeta
  have y₈half : y₈.regs half = w / 2 := (k₈' half (by simp)).trans hhalf
  have bu1 : uS (C := C) ≠ uT := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu2 : uS (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu3 : uS (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu4 : uS (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu5 : uT (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu6 : uT (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu7 : uT (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu8 : uBeta (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu9 : uBeta (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have bu10 : uHalf (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [gB] at this
  have hbp := gB_ne (le_KB_u C) SubBW.pS pT (by simp)
  wram_exec [hR₈, hF₈, y₈pT, y₈beta, y₈half]
  -- `⟨T⟩ ≤ N`?
  refine WP.name fun y₉ hy₉ => ?_
  have e₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have hST' : SubBW.time C k T.length N.length ≤ ST := by
    rw [← hST]; exact SubBW.time_mono C (le_refl k) (le_refl _) hlN
  have hCP' : citedPolyBound C.c (k + N.length) ≤ CP := by
    rw [← hCP]; exact membership_citedPolyBound_le C.c (by omega)
  obtain ⟨y₁₀, hy₁₀, hfl₁₀, hmem₁₀, -, -, -, -, -, hframe₁₀⟩ :=
    SubBW.exec_rename C (gB (le_KB_u C)) (gB_injective _) hw y₉ (N := k) (f := F₈)
      (S := T) (T := N)
      (by show y₉.regs uFr = F₈; subst hy₉; wram_simp)
      (by show y₉.regs uBeta = radix w; subst hy₉; wram_simp)
      (by show y₉.regs uHalf = w / 2; subst hy₉; wram_simp)
      (by
        show PermListAt w y₉.mem (y₉.regs uS) T F₈
        rw [e₉, show y₉.regs uS = PT by subst hy₉; wram_simp]
        exact (hT.mono_mem fun a ha => by
          rw [hmem₈ a (by omega), m₇' a (by omega), hmemF a ha]).mono (by omega))
      (by
        show PermListAt w y₉.mem (y₉.regs uT) N F₈
        rw [e₉, show y₉.regs uT = R₈ by subst hy₉; wram_simp]
        exact hN₈')
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁₀ ?_
  have k₁₀ : ∀ q : Fin (32 + KB C), q.val < 32 → y₁₀.regs q = y₉.regs q := fun q hq =>
    hframe₁₀ q fun i => gB_ne _ i q hq
  have k₁₀' : ∀ q : Fin (32 + KB C), (q.val < 4 ∨ (7 ≤ q.val ∧ q.val < 11) ∨ (13 ≤ q.val ∧ q.val < 20)) → y₁₀.regs q = y.regs q := fun q hq => by
    have hq32 : q.val < 32 := by omega
    obtain ⟨n1, -, -, -, -, -, -, -, -, -, -, -, n13, -⟩ := keep_ne hq
    rw [k₁₀ q hq32]
    have h9 : y₉.regs q = y₈.regs q := by
      have := fun (r : ℕ) (hr : r ≤ KB C) (i : Fin r) => gB_ne hr i q hq32
      subst hy₉; wram_simp
    rw [h9, k₈' q hq]
  have y₁₀one : y₁₀.regs one = 1 := (k₁₀' one (by simp)).trans hone
  have y₁₀zero : y₁₀.regs zero = 0 := (k₁₀' zero (by simp)).trans hzero
  have y₁₀fr : y₁₀.regs frontier = F₈ := by
    rw [k₁₀ frontier (by simp)]; subst hy₉; wram_simp [hF₈]
  have y₁₀pN : y₁₀.regs pN = R₈ := by
    rw [k₁₀ pN (by simp)]; subst hy₉; wram_simp [hR₈]
  have m₁₀ : ∀ a < F, y₁₀.mem a = y.mem a := fun a ha => by
    rw [hmem₁₀ a (by omega), e₉, hmem₈ a (by omega), m₇' a ha]
  cases hsb : subB O T N with
  | true =>
    have hfl : y₁₀.regs uFlag = 1 := by rw [hfl₁₀, hsb]; rfl
    wram_exec [hfl, y₁₀one, y₁₀zero]
    refine ⟨q3_of_keep y _ hQ (fun a ha => by wram_simp; exact m₁₀ a (by omega))
      (fun q hq => ?_), ?_, by wram_simp [y₁₀fr]; omega, by wram_simp [y₁₀fr]; omega,
      fun q hq => ?_⟩
    · obtain ⟨-, n2, n3, -, -, -, -, -, -, -, -, -, -, n14⟩ := keep_ne hq
      wram_simp; exact k₁₀' q hq
    · rw [step3Cand_of_sub hsb]
      show _ = 0
      wram_simp
    · obtain ⟨-, n2, n3, -, -, -, -, -, -, -, -, -, -, n14⟩ := keep_ne hq
      wram_simp; exact k₁₀' q hq
  | false =>
    have hfl : y₁₀.regs uFlag = 0 := by rw [hfl₁₀, hsb]; rfl
    wram_exec [hfl, y₁₀one, y₁₀zero, y₁₀pN]
    refine ⟨q3_of_keep y _ hQ (fun a ha => by wram_simp; exact m₁₀ a (by omega))
      (fun q hq => ?_), ?_, by wram_simp [y₁₀fr]; omega, by wram_simp [y₁₀fr]; omega,
      fun q hq => ?_⟩
    · obtain ⟨-, n2, n3, -, -, -, -, -, -, -, -, -, -, n14⟩ := keep_ne hq
      wram_simp; exact k₁₀' q hq
    · rw [step3Cand_of_ne heq hsb]
      refine ⟨by wram_simp, ?_⟩
      wram_simp [y₁₀fr]
      exact hN₈'.mono_mem fun a ha => by rw [hmem₁₀ a ha, e₉]
    · obtain ⟨-, n2, n3, -, -, -, -, -, -, -, -, -, -, n14⟩ := keep_ne hq
      wram_simp; exact k₁₀' q hq

end Cand


/-! ### The loop over the pairs -/

section Tail

variable (C : MembershipCode O)

set_option maxHeartbeats 16000000 in
/-- **The loop over the pairs of `A`** and the flag. -/
theorem tail_exec {w : ℕ} (hw : 2 ≤ w) {k PT QP F₀ : ℕ} {T : List (Equiv.Perm (Fin k))}
    {L : List (Equiv.Perm (Fin k) × SLP)} (hLd : step3Elems T = (L.map Prod.fst).take (k + 1))
    (y : Data (32 + KB C))
    (hQ : Q3 w k PT QP ((L.map Prod.fst).take (k + 1)).length F₀ y.mem y)
    (hT : PermListAt w y.mem PT T F₀) (hL : ActListAt permRep w y.mem QP T L F₀)
    (hzero : y.regs zero = 0) (hone : y.regs one = 1) (htag : y.regs tag = 0)
    (hF : y.regs frontier = F₀)
    (hfit : Fits w (F₀ + (k + 1) * (k + 1) * (candTime C k T.length + 8) + 8)) :
    ∃ z, ExecWithin w (tail C) y z ((k + 1) * (k + 1) * (candTime C k T.length + 8) + 8) ∧
      (match step3 O T with
        | none => z.regs flag = 0
        | some N => z.regs flag = 1 ∧ PermListAt w z.mem (z.regs res) N (z.regs frontier)) ∧
      F₀ ≤ z.regs frontier ∧
      z.regs frontier ≤ F₀ + (k + 1) * (k + 1) * candTime C k T.length ∧
      Q3 w k PT QP ((L.map Prod.fst).take (k + 1)).length F₀ y.mem z := by
  set A := (L.map Prod.fst).take (k + 1) with hA
  obtain ⟨CT, hCT⟩ : ∃ v, candTime C k T.length = v := ⟨_, rfl⟩
  rw [hCT] at hfit ⊢
  have hAk : A.length ≤ k + 1 := by rw [hA, List.length_take]; omega
  have hAA : A.length * A.length ≤ (k + 1) * (k + 1) := Nat.mul_le_mul hAk hAk
  have hAC : A.length * A.length * (CT + 8) ≤ (k + 1) * (k + 1) * (CT + 8) :=
    Nat.mul_le_mul_right _ hAA
  have hAC' : A.length * A.length * CT ≤ (k + 1) * (k + 1) * CT := Nat.mul_le_mul_right _ hAA
  have hdist : (k + 1) * (k + 1) * (CT + 8) = (k + 1) * (k + 1) * CT + 8 * ((k + 1) * (k + 1)) := by
    ring
  have hQ' := hQ
  obtain ⟨hPT, hnn, hbeta, hhalf, htwo, hthree, hpq, hne, hmem⟩ := hQ'
  have fA : Fits w (A.length * A.length) := hfit.of_le (by omega)
  unfold tail
  refine WP.exists_execWithin ?_
  wram_exec [hne]
  refine WP.name fun y₁ hy₁ => ?_
  have hcand : ∀ (j : ℕ) (hj : j < (listPairs A).length) (z : Data (32 + KB C)),
      Q3 w k PT QP A.length F₀ y.mem z → (fun _ => True) z → z.regs idx = j →
      z.regs lim = (listPairs A).length → z.regs done = 0 → z.regs zero = 0 → z.regs one = 1 →
      F₀ ≤ z.regs frontier → z.regs frontier ≤ F₀ + j * CT →
      ∃ z', ExecWithin w (cand C) z z' CT ∧ Q3 w k PT QP A.length F₀ y.mem z' ∧
        TestOutAt w z'.mem (z'.regs tag) (z'.regs deg) (z'.regs res)
          ((fun p => s3o (step3Cand O T p)) (listPairs A)[j]) (z'.regs frontier) ∧
        ((fun p => s3o (step3Cand O T p)) (listPairs A)[j] = .pass → (fun _ => True) z') ∧
        z.regs frontier ≤ z'.regs frontier ∧ z'.regs frontier ≤ z.regs frontier + CT ∧
        z'.regs idx = j ∧ z'.regs lim = (listPairs A).length ∧ z'.regs done = 0 ∧
        z'.regs zero = 0 ∧ z'.regs one = 1 := by
    intro j hj z hQz _ hidx hlim hdone hzero hone hlo hhi
    have hj' : j < A.length * A.length := by rwa [length_listPairs] at hj
    have hjT : (j + 1) * CT ≤ (k + 1) * (k + 1) * CT :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hAC'
    rw [Nat.succ_mul] at hjT
    obtain ⟨z', hz', hQz', houtz, hloz, hhiz, hkz⟩ :=
      cand_exec C hw hT hL hj' z hQz hidx hzero hone hlo (hfit.of_le (by rw [hCT]; omega))
    rw [hCT] at hz' hhiz
    exact ⟨z', hz', hQz', houtz, fun _ => trivial, hloz, hhiz, (hkz idx (by simp)).trans hidx,
      (hkz lim (by simp)).trans hlim, (hkz done (by simp)).trans hdone,
      (hkz zero (by simp)).trans hzero, (hkz one (by simp)).trans hone⟩
  have hQ₁ : Q3 w k PT QP A.length F₀ y.mem y₁ := by
    subst hy₁
    exact ⟨by wram_simp [hPT], by wram_simp [hnn], by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp [htwo], by wram_simp [hthree], by wram_simp [hpq], by wram_simp [hne],
      fun a ha => by wram_simp⟩
  have hlenP : (listPairs A).length = A.length * A.length := length_listPairs A
  obtain ⟨y₂, hy₂, hQ₂, hout₂, hlo₂, hhi₂⟩ :=
    FoLoopW.exec (cand := cand C) (idx := idx) (lim := lim) (done := done) (tag := tag)
      (deg := deg) (res := res) (frontier := frontier) (zero := zero) (one := one) (w := w)
      (fo := fun p => s3o (step3Cand O T p)) (l := listPairs A)
      (Q := Q3 w k PT QP A.length F₀ y.mem) (Rd := fun _ => True) (Tc := CT) (F₀ := F₀)
      (by simp [Fin.ext_iff]) q3_frame (fun _ _ _ _ _ => trivial)
      (by rw [hlenP]; exact fA) hcand y₁ hQ₁ trivial
      (by subst hy₁; wram_simp)
      (by rw [hlenP]; subst hy₁; wram_simp [hne])
      (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp [htag])
      (by subst hy₁; wram_simp [hzero])
      (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [hF])
  rw [hlenP] at hy₂ hhi₂
  refine WP.of_execWithin hy₂ ?_
  have hst : firstOut (fun p => s3o (step3Cand O T p)) (listPairs A) = s3o (step3 O T) := by
    rw [firstOut_s3o, step3, hLd]
  rw [hst] at hout₂
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hQ₂
  wram_exec []
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
    ⟨by wram_simp [q1], by wram_simp [q2], by wram_simp [q3], by wram_simp [q4], by wram_simp [q5],
      by wram_simp [q6], by wram_simp [q7], by wram_simp [q8], fun a ha => by wram_simp [q9 a ha]⟩⟩
  cases h3 : step3 O T with
  | none =>
    rw [h3] at hout₂
    have : y₂.regs tag = 0 := hout₂
    show _ = 0
    wram_simp [this]
  | some N =>
    rw [h3] at hout₂
    obtain ⟨h1, h2⟩ := hout₂
    exact ⟨by wram_simp [h1], by wram_simp; exact h2⟩

end Tail

/-! ### Step 3 -/

section Main

variable (C : MembershipCode O)

set_option maxHeartbeats 32000000 in
/-- **Step 3 on the word RAM.** With generators `T` (`PermListAt`, degree `k` in `nn`) at `pT`
below the frontier `f`, `radix w` and `w / 2` in `beta`, `half`, the program computes `step3 O T`
(`flag = 0` for `none`; `flag = 1` and the list at `res` for `some N`) within `time C k |T|`
instructions, in the shape of `Step3CodeW.exec`. -/
theorem exec {w : ℕ} (x : Data (32 + KB C)) {k f : ℕ} {T : List (Equiv.Perm (Fin k))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = k) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + time C k T.length)) :
    CitedRun w (code C) x frontier [pT, nn, beta, half] f (time C k T.length) fun y =>
      match step3 O T with
      | none => y.regs flag = 0
      | some N => y.regs flag = 1 ∧ PermListAt w y.mem (y.regs res) N (y.regs frontier) := by
  obtain ⟨PT, hPT⟩ : ∃ v, x.regs pT = v := ⟨_, rfl⟩
  rw [hPT] at hT
  have hraw := le_monoEnv (rawTime C) k T.length
  obtain ⟨TM, hTM⟩ : ∃ v, time C k T.length = v := ⟨_, rfl⟩
  obtain ⟨CT, hCT⟩ : ∃ v, candTime C k T.length = v := ⟨_, rfl⟩
  obtain ⟨OT, hOT⟩ : ∃ v, ActOrbitFW.time elemActCode permEqCode k T.length
      (unitCtxRep.size (N := k) ()) (permRep.size (1 : Equiv.Perm (Fin k))) (lenB k T.length) = v :=
    ⟨_, rfl⟩
  obtain ⟨OA, hOA⟩ : ∃ v, ActOrbitFW.alloc elemActCode permEqCode k (unitCtxRep.size (N := k) ())
      (permRep.size (1 : Equiv.Perm (Fin k))) (lenB k T.length) = v := ⟨_, rfl⟩
  have hR : rawTime C k T.length =
      (5 * k + 8) + (k + 1) + OT + OA + (k + 1) * (k + 1) * (CT + 8) + 80 := by
    unfold rawTime
    rw [show ActOrbitFW.time elemActCode permEqCode k T.length 0 0 (lenB k T.length) = OT from hOT,
      show ActOrbitFW.alloc elemActCode permEqCode k 0 0 (lenB k T.length) = OA from hOA, hCT]
    rfl
  have hle : (5 * k + 8) + (k + 1) + OT + OA + (k + 1) * (k + 1) * (CT + 8) + 80 ≤ TM := by
    rw [← hR, ← hTM]; exact hraw
  rw [hTM] at hfit ⊢
  have hdist : (k + 1) * (k + 1) * (CT + 8) = (k + 1) * (k + 1) * CT + 8 * ((k + 1) * (k + 1)) := by
    ring
  have hPOT : PermOne.time k = 5 * k + 8 := rfl
  have f1 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  unfold CitedRun code
  refine WP.exists_execWithin ?_
  wram_exec [hnn, hf]
  -- the identity
  refine WP.name fun y₁ hy₁ => ?_
  obtain ⟨y₂, hy₂, hres₂, hI₂, hfr₂, hmem₂, -, hframe₂⟩ :=
    PermOne.exec_rename (gB (le_KB_p C)) (gB_injective _) y₁ (N := k) (f := f)
      (by subst hy₁; wram_simp [hf, gB]) (by subst hy₁; wram_simp [hnn, gB])
      (hfit.of_le (by unfold PermOne.alloc; omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs pFr = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs pRes = f := hres₂
  have hI₂' : PermAt w y₂.mem f (1 : Equiv.Perm (Fin k)) F₂ := by rw [← hF₂]; exact hI₂
  have hfr₂' : F₂ ≤ f + (k + 1) := by rw [← hF₂]; exact hfr₂
  have hfF₂ : f + 1 + k ≤ F₂ := hI₂'.1
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q := fun q hq =>
    hframe₂ q fun i => gB_ne _ i q hq
  have y₂v : y₂.regs nn = k ∧ y₂.regs pT = PT ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 ∧ y₂.regs one = 1 ∧ y₂.regs zero = 0 ∧ y₂.regs two = 2 ∧
      y₂.regs three = 3 ∧ y₂.regs tag = 0 ∧ y₂.regs flag = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [k₂ _ (by simp)] <;> subst hy₁ <;>
      wram_simp [hnn, hPT, hbeta, hhalf]
  obtain ⟨y₂nn, y₂pT, y₂beta, y₂half, y₂one, y₂zero, y₂two, y₂three, y₂tag, y₂flag⟩ := y₂v
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a ha]; subst hy₁; rfl
  have fk : Fits w (k + 1) := hfit.of_le (by omega)
  wram_exec [hres₂', hF₂, y₂nn, y₂pT, y₂one, y₂beta, y₂half]
  -- the elements
  refine WP.name fun y₃ hy₃ => ?_
  have e₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hℓ : (actIterCap (fun (g h : Equiv.Perm (Fin k)) => g * h) KL90.eqRel T (k + 1) (k + 1)
      [((1 : Equiv.Perm (Fin k)), [])]).length ≤ lenB k T.length := by
    refine (length_actIterCap_le (fun (g h : Equiv.Perm (Fin k)) => g * h) (fun _ _ => rfl)
      KL90.eqRel T 1 (k + 1) (k + 1)).trans (max_le ?_ ?_) <;> unfold lenB <;> omega
  obtain ⟨y₄, hy₄, hL₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -, -, -, hframe₄⟩ :=
    ActOrbitFW.exec_rename elemActCode permEqCode (gB (le_KB_o C)) (gB_injective _) hw y₃
      (N := k) (f := F₂) (S := T) (c := ()) (x₀ := (1 : Equiv.Perm (Fin k))) (fuel := k + 1)
      (cap := k + 1) (ℓ := lenB k T.length)
      (by show y₃.regs o6 = F₂; subst hy₃; wram_simp [hF₂])
      (by show y₃.regs o3 = k; subst hy₃; wram_simp [y₂nn])
      (by show y₃.regs o4 = radix w; subst hy₃; wram_simp [y₂beta])
      (by show y₃.regs o5 = w / 2; subst hy₃; wram_simp [y₂half])
      (by show y₃.regs o7 = k + 1; subst hy₃; wram_simp [y₂nn, y₂one])
      (by show y₃.regs o8 = k + 1; subst hy₃; wram_simp [y₂nn, y₂one])
      (by
        show PermListAt w y₃.mem (y₃.regs o0) T F₂
        rw [show y₃.regs o0 = PT by subst hy₃; wram_simp [y₂pT], e₃]
        exact (hT.mono_mem fun a ha => m₂ a ha).mono (by omega))
      (by
        show PermAt w y₃.mem (y₃.regs o1) _ F₂
        rw [show y₃.regs o1 = f by subst hy₃; wram_simp [hres₂'], e₃]
        exact hI₂')
      trivial hℓ (hfit.of_le (by rw [hOA]; omega))
  rw [hOT] at hy₄
  rw [hOA] at hhi₄
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨QP, hQP⟩ : ∃ v, y₄.regs o9 = v := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ v, y₄.regs o6 = v := ⟨_, rfl⟩
  set L := actIterCap (fun (g h : Equiv.Perm (Fin k)) => g * h) KL90.eqRel T (k + 1) (k + 1)
    [((1 : Equiv.Perm (Fin k)), [])] with hLdef
  have hL₄' : ActListAt permRep w y₄.mem QP T L F₀ := by rw [← hQP, ← hF₀]; exact hL₄
  have hlo₄' : F₂ ≤ F₀ := by rw [← hF₀]; exact hlo₄
  have hhi₄' : F₀ ≤ F₂ + OA := by rw [← hF₀]; exact hhi₄
  have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q := fun q hq =>
    hframe₄ q fun i => gB_ne _ i q hq
  have hlenQ : y₄.mem QP = L.length := hL₄'.2.1
  have y₄k1 : y₄.regs k1 = k + 1 := by rw [k₄ k1 (by simp)]; subst hy₃; wram_simp [y₂nn, y₂one]
  have hLd := step3Elems_eq T
  have hLA : ((L.map Prod.fst).take (k + 1)).length = min (k + 1) L.length := by
    rw [List.length_take, List.length_map]
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), e₃, m₂ a ha]
  have hT₄ : PermListAt w y₄.mem PT T F₀ := (hT.mono_mem fun a ha => m₄ a ha).mono (by omega)
  have y₄k : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ p1 → q ≠ frontier → q ≠ k1 →
      y₄.regs q = y₂.regs q := fun q hq e1 e2 e3 => by
    rw [k₄ q hq]
    have := fun (r : ℕ) (hr : r ≤ KB C) (i : Fin r) => gB_ne hr i q hq
    subst hy₃; wram_simp
  have f₀ : Fits w F₀ := hfit.of_le (by omega)
  wram_exec [hQP, hF₀, hlenQ, y₄k1]
  all_goals
    refine WP.name fun y₅ hy₅ => ?_
    have e₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    have hQ₅ : Q3 w k PT QP ((L.map Prod.fst).take (k + 1)).length F₀ y₅.mem y₅ :=
      ⟨by subst hy₅; wram_simp; rw [y₄k pT (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂pT],
        by subst hy₅; wram_simp; rw [y₄k nn (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂nn],
        by subst hy₅; wram_simp; rw [y₄k beta (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂beta],
        by subst hy₅; wram_simp; rw [y₄k half (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂half],
        by subst hy₅; wram_simp; rw [y₄k two (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂two],
        by subst hy₅; wram_simp; rw [y₄k three (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂three],
        by subst hy₅; wram_simp [hQP],
        by subst hy₅; wram_simp [hQP, hlenQ, y₄k1]; omega,
        fun _ _ => rfl⟩
    obtain ⟨z, hz, hout, hloz, hhiz, hQz⟩ := tail_exec C hw hLd y₅ hQ₅
      (by rw [e₅]; exact hT₄) (by rw [e₅]; exact hL₄')
      (by subst hy₅; wram_simp; rw [y₄k zero (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂zero])
      (by subst hy₅; wram_simp; rw [y₄k one (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂one])
      (by subst hy₅; wram_simp; rw [y₄k tag (by simp) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₂tag])
      (by subst hy₅; wram_simp [hF₀])
      (hfit.of_le (by rw [hCT]; omega))
    rw [hCT] at hz hhiz
    refine WP.of_execWithin hz ?_
    obtain ⟨q1, q2, q3, q4, -, -, -, -, q9⟩ := hQz
    refine ⟨by omega, hout, by omega, by omega, fun a ha => ?_, fun q hq => ?_⟩
    · rw [q9 a (by omega), e₅, m₄ a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [q1, hPT]
      · rw [q2, hnn]
      · rw [q3, hbeta]
      · rw [q4, hhalf]

/-- **Step 3 as a code.** -/
def stepCode : Step3CodeW O where
  r := 32 + KB C
  code := code C
  pT := pT
  nn := nn
  beta := beta
  half := half
  frontier := frontier
  flag := flag
  res := res
  roles_nodup := by simp [Fin.ext_iff]
  time := time C
  time_mono := time_mono C
  exec {_} x {_ _} {_} hw hbeta hhalf hf hnn hT hfit := exec C x hw hbeta hhalf hf hnn hT hfit

theorem stepCode_code : (stepCode C).code = code C := rfl

end Main

end PnsStep3W

end ShortestVectorLIP.WordRAM.KL90W
