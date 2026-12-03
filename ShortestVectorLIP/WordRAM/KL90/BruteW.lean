import ShortestVectorLIP.WordRAM.KL90.OrbitPtsW
import ShortestVectorLIP.WordRAM.KL90.NormalClosureW
import ShortestVectorLIP.WordRAM.KL90.SolNormCost
import ShortestVectorLIP.Algorithm.KL90.Lemma93

/-!
# [KL90] stage W3 on the word RAM: the brute-force branch of Lemma 9.3′

`bruteNormal O S` (`Algorithm/KL90/Lemma93.lean`, Luk93: "`G` is listable") lists the elements of
`G = ⟨S⟩` (`elementsList S n²`, an orbit enumeration of `1` under left multiplication) and returns
the normal closure of the first element whose normal closure is proper and nontrivial. Lemma 9.3′
calls it only when `|G| ≤ n²`; then the enumeration has at most `n²` entries. `BruteW C` computes
it exactly: the identity (`PermOne`), the elements (`OrbitPtsW` with `elemActCode`,
`permEqCode`, fuel and cap `n²`), then a scan with `NormalClosureW`, `TrivBW`, `SubBW`. No result of
the paper is proved here.

## Main results

* `bruteNormal_eq`, `length_actOrbit_elements_le` (Level F);
* `BruteW.program C` (`32 + KB C` registers: `pS 0, nn 1, beta 2, half 3, frontier 4, flag 5,
  res 6`), `BruteW.exec`: for `order O S ≤ n²`, `flag = 0` if `bruteNormal O S = none` and
  `flag = 1` with `N` at `res` if `bruteNormal O S = some N`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle) {n : ℕ}

/-- The test of the scan of `bruteNormal`. -/
def bruteP (S : List (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) : Bool :=
  !KL90.trivB (KL90.normalClosureGens O S [g]) && !KL90.subB O S (KL90.normalClosureGens O S [g])

/-- `bruteNormal` as a scan of the elements. -/
theorem bruteNormal_eq (S : List (Equiv.Perm (Fin n))) :
    KL90.bruteNormal O S = ((KL90.elementsList S (n * n)).find? (bruteP O S)).map
      fun g => KL90.normalClosureGens O S [g] := by
  unfold KL90.bruteNormal
  rw [List.find?_map]
  rfl

/-- One more entry of a scan. -/
theorem find?_take_succ_or {α : Type*} (p : α → Bool) (l : List α) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).find? p = ((l.take k).find? p).or (if p l[k] then some l[k] else none) := by
  rw [List.take_succ_eq_append_getElem hk, List.find?_append, List.find?_singleton]

/-- For `|⟨S⟩| ≤ n²`, the enumeration of the elements has at most `n²` entries. -/
theorem length_actOrbit_elements_le (S : List (Equiv.Perm (Fin n)))
    (h : PermGroup.order O S ≤ n * n) :
    (KL90.actOrbit KL90.eqRel S [(1 : Equiv.Perm (Fin n))] (n * n)).length ≤ n * n := by
  classical
  have hc : Nat.card (Subgroup.closure {x | x ∈ S}) ≤ n * n := by
    rw [← PermGroup.order_eq_card]; exact h
  obtain ⟨hnd, hmem⟩ := KL90.mem_elementsList_iff S hc
  have hl : (KL90.elementsList S (n * n)).length ≤ Nat.card (Subgroup.closure {x | x ∈ S}) := by
    let q : {g // g ∈ KL90.elementsList S (n * n)} → Subgroup.closure {x | x ∈ S} :=
      fun g => ⟨g.1, (hmem g.1).1 g.2⟩
    have hq : Function.Injective q := fun a b e => by
      apply Subtype.ext
      have h := congrArg Subtype.val e
      exact h
    have hnd' := (List.nodup_attach.2 hnd).map hq
    have := hnd'.length_le_card
    rw [List.length_map, List.length_attach, ← Nat.card_eq_fintype_card] at this
    exact this
  unfold KL90.elementsList KL90.orbitPts at hl
  rw [List.length_map] at hl
  omega

end LevelF

namespace BruteW

variable {O : MembershipOracle}

/-! ### Registers -/

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) : ℕ :=
  max (32 + OrbitPtsW.KB elemActCode permEqCode) (max (32 + NormalClosureW.bk C) (C.r + 16))

theorem hO (C : MembershipCode O) : 32 + OrbitPtsW.KB elemActCode permEqCode ≤ KB C :=
  le_max_left _ _
theorem hN (C : MembershipCode O) : 32 + NormalClosureW.bk C ≤ KB C :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem hU (C : MembershipCode O) : C.r + 16 ≤ KB C := (le_max_right _ _).trans (le_max_right _ _)
theorem h16 (C : MembershipCode O) : 16 ≤ KB C := le_trans (by omega) (hN C)
theorem h12 (C : MembershipCode O) : 12 ≤ KB C := le_trans (by omega) (h16 C)

/-- The shared bank: register `j` of a routine is register `32 + j`. -/
def bnk (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) (j : Fin k) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem bnk_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) : (bnk C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bnk] at this; exact Fin.ext (by omega)

theorem bnk_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) (j : Fin k) (i : Fin (32 + KB C))
    (hi : i.val < 32) : bnk C hk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bnk] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: `1` iff an element was found. -/
abbrev flag : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the normal closure found. -/
abbrev res : Fin (32 + M) := ⟨6, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨8, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + M) := ⟨9, by omega⟩
/-- The elements. -/
abbrev pE : Fin (32 + M) := ⟨10, by omega⟩
/-- The number of elements. -/
abbrev ne : Fin (32 + M) := ⟨11, by omega⟩
/-- Loop index. -/
abbrev ii : Fin (32 + M) := ⟨12, by omega⟩
/-- The current element. -/
abbrev g : Fin (32 + M) := ⟨13, by omega⟩
/-- The singleton list `[g]`. -/
abbrev cg : Fin (32 + M) := ⟨14, by omega⟩
/-- The normal closure of `g`. -/
abbrev pN : Fin (32 + M) := ⟨15, by omega⟩
/-- The triviality flag. -/
abbrev tf : Fin (32 + M) := ⟨16, by omega⟩
/-- The inclusion flag. -/
abbrev sf : Fin (32 + M) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨18, by omega⟩
/-- The address of the first pointer of the elements. -/
abbrev pE1 : Fin (32 + M) := ⟨19, by omega⟩
/-- The fuel `n²`. -/
abbrev fcv : Fin (32 + M) := ⟨20, by omega⟩
/-- The identity. -/
abbrev p1 : Fin (32 + M) := ⟨21, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `0`. -/
abbrev b0 : Fin (32 + KB C) := ⟨32, by have := h16 C; omega⟩
/-- Bank register `1`. -/
abbrev b1 : Fin (32 + KB C) := ⟨33, by have := h16 C; omega⟩
/-- Bank register `2`. -/
abbrev b2 : Fin (32 + KB C) := ⟨34, by have := h16 C; omega⟩
/-- Bank register `3`. -/
abbrev b3 : Fin (32 + KB C) := ⟨35, by have := h16 C; omega⟩
/-- Bank register `4`. -/
abbrev b4 : Fin (32 + KB C) := ⟨36, by have := h16 C; omega⟩
/-- Bank register `5`. -/
abbrev b5 : Fin (32 + KB C) := ⟨37, by have := h16 C; omega⟩
/-- Bank register `6`. -/
abbrev b6 : Fin (32 + KB C) := ⟨38, by have := h16 C; omega⟩
/-- Bank register `7`. -/
abbrev b7 : Fin (32 + KB C) := ⟨39, by have := h16 C; omega⟩
/-- Bank register `8`. -/
abbrev b8 : Fin (32 + KB C) := ⟨40, by have := h16 C; omega⟩
/-- Bank register `SubBW.pS`. -/
abbrev uS : Fin (32 + KB C) := bnk C (hU C) SubBW.pS
/-- Bank register `SubBW.pT`. -/
abbrev uT : Fin (32 + KB C) := bnk C (hU C) SubBW.pT
/-- Bank register `SubBW.beta`. -/
abbrev uBeta : Fin (32 + KB C) := bnk C (hU C) SubBW.beta
/-- Bank register `SubBW.half`. -/
abbrev uHalf : Fin (32 + KB C) := bnk C (hU C) SubBW.half
/-- Bank register `SubBW.frontier`. -/
abbrev uFr : Fin (32 + KB C) := bnk C (hU C) SubBW.frontier
/-- Bank register `SubBW.flag`. -/
abbrev uFlag : Fin (32 + KB C) := bnk C (hU C) SubBW.flag

end BRegs

/-! ### The program -/

variable (C : MembershipCode O)

/-- One element: its normal closure and the two tests, unless a closure was found. -/
def body : Code .standard (32 + KB C) := ram[
  if flag = zero then [
    t ← pE1 + ii; g ← *t;
    cg ← frontier; *cg ← one; t ← cg + one; *t ← g; frontier ← cg + two;
    b0 ← pS; b1 ← cg; b2 ← nn; b3 ← beta; b4 ← half; b5 ← frontier;
    ⟪(NormalClosureW.program C).rename (bnk C (hN C))⟫; pN ← b6; frontier ← b5;
    b0 ← pN; b1 ← nn; ⟪TrivBW.program.rename (bnk C (h16 C))⟫; tf ← b2;
    if tf = zero then [
      uS ← pS; uT ← pN; uBeta ← beta; uHalf ← half; uFr ← frontier;
      ⟪(SubBW.program C).rename (bnk C (hU C))⟫; sf ← uFlag;
      if sf = zero then [ flag ← one; res ← pN ] else [ t ← t ] ] else [ t ← t ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- All elements. -/
def loop : Code .standard (32 + KB C) := .loop (.lt ii ne) (body C)

/-- **The brute-force branch** (`bruteNormal O S`). -/
def program : Code .standard (32 + KB C) := ram[
  zero ← #0; one ← #1; two ← #2; flag ← #0; res ← #0;
  b2 ← frontier; b4 ← nn; ⟪PermOne.program.rename (bnk C (h12 C))⟫; p1 ← b3; frontier ← b2;
  fcv ← nn * nn;
  b0 ← pS; b1 ← p1; b2 ← pS; b3 ← nn; b4 ← beta; b5 ← half; b6 ← frontier; b8 ← fcv;
  ⟪(OrbitPtsW.program elemActCode permEqCode).rename (bnk C (hO C))⟫; pE ← b7; frontier ← b6;
  ne ← *pE; pE1 ← pE + one; ii ← #0; ⟪loop C⟫ ]

/-- The instruction bound of one element, for degree `n` and `s` generators. -/
def bodyTime (n s : ℕ) : ℕ :=
  NormalClosureW.time C n s 1 + TrivBW.time n (n * n) + SubBW.time C n s (n * n) + 60

/-- The cells of one element (and the scratch of the tests). -/
def bodyAlloc (n s : ℕ) : ℕ := 2 + NormalClosureW.alloc C n s 1

/-- **The instruction bound** for degree `n` and `s` generators. -/
def time (n s : ℕ) : ℕ :=
  PermOne.time n + OrbitPtsW.time elemActCode permEqCode n s 0 0 (n * n) +
    (n * n) * (bodyTime C n s + 2) + 40

/-- The cells allocated (and the scratch of the tests). -/
def alloc (n s : ℕ) : ℕ :=
  PermOne.alloc n + OrbitPtsW.alloc elemActCode permEqCode n 0 0 (n * n) +
    (n * n) * bodyAlloc C n s + (n * n) * n + citedPolyBound C.c (n + n * n)

/-- The loop invariant after `i` elements. -/
abbrev Inv (w : ℕ) (x : Data (32 + KB C)) {n : ℕ} (S E : List (Equiv.Perm (Fin n))) (F₀ B : ℕ)
    (i : ℕ)
    (y : Data (32 + KB C)) : Prop :=
  y.regs pS = x.regs pS ∧ y.regs nn = x.regs nn ∧ y.regs beta = x.regs beta ∧
    y.regs half = x.regs half ∧ y.regs zero = x.regs zero ∧ y.regs one = x.regs one ∧
    y.regs two = x.regs two ∧ y.regs pE = x.regs pE ∧ y.regs ne = x.regs ne ∧
    y.regs pE1 = x.regs pE1 ∧ (∀ a < F₀, y.mem a = x.mem a) ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + i * B ∧
    match (E.take i).find? (bruteP O S) with
    | none => y.regs flag = 0
    | some h => y.regs flag = 1 ∧
        PermListAt w y.mem (y.regs res) (KL90.normalClosureGens O S [h]) (y.regs frontier)

set_option maxHeartbeats 32000000 in
/-- **One element.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n F₀ : ℕ}
    {S E : List (Equiv.Perm (Fin n))} (hnn : x.regs nn = n) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hpE1 : x.regs pE1 = x.regs pE + 1)
    (hS : PermListAt w x.mem (x.regs pS) S F₀) (hE : PermListAt w x.mem (x.regs pE) E F₀)
    (hEl : E.length ≤ n * n)
    (hfit : Fits w (F₀ + (n * n) * bodyAlloc C n S.length + (n * n) * n +
      citedPolyBound C.c (n + n * n))) (y : Data (32 + KB C))
    (hy : Inv C w x S E F₀ (bodyAlloc C n S.length) (y.regs ii) y) (hlt : y.regs ii < E.length) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C n S.length) ∧
      Inv C w x S E F₀ (bodyAlloc C n S.length) (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨ypS, ynn, ybeta, yhalf, yzero, yone, ytwo, ypE, yne, ypE1, ymem, yflo, yfhi, yfl⟩ := hy
  set B := bodyAlloc C n S.length with hB
  have hiE : i < n * n := by omega
  have hiB : i * B + B ≤ (n * n) * B := by
    have := Nat.mul_le_mul_right B (show i + 1 ≤ n * n by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  have hnext := find?_take_succ_or (bruteP O S) E hlt
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at yflo yfhi
  have hBpos : n * n ≤ (n * n) * B :=
    Nat.le_mul_of_pos_right _ (by rw [hB]; unfold bodyAlloc; omega)
  have f1 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold body bodyTime
  rcases hfv : (E.take i).find? (bruteP O S) with _ | h
  · -- not found yet: the element `E[i]`
    rw [hfv] at yfl hnext
    simp only at yfl
    have hEf := hE.1
    have hEk : PermAt w y.mem (x.mem (x.regs pE + 1 + i)) E[i] F₀ := (hE.2.2 i hlt).mono_mem ymem
    have hyk : y.mem (x.regs pE + 1 + i) = x.mem (x.regs pE + 1 + i) := ymem _ (by omega)
    have fa : Fits w (x.regs pE + 1 + i) := hfit.of_le (by omega)
    have fF2 : Fits w (F + 2) := hfit.of_le (by unfold bodyAlloc at hB; omega)
    have fF1 : Fits w (F + 1) := hfit.of_le (by unfold bodyAlloc at hB; omega)
    wram_exec [yfl, yzero, hzero, ypE1, hpE1, hi, hyk, hF, yone, hone, ytwo, htwo]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : ∀ a, a < F → y₁.mem a = y.mem a := fun a ha => by
      subst hy₁; wram_simp
    have m₁ : ∀ a < F₀, y₁.mem a = x.mem a := fun a ha => by rw [em₁ a (by omega), ymem a ha]
    obtain ⟨GE, hGE⟩ : ∃ v, x.mem (x.regs pE + 1 + i) = v := ⟨_, rfl⟩
    rw [hGE] at hEk
    have hY : PermListAt w y₁.mem (y₁.regs b1) [E[i]] (F + 2) := by
      have e : y₁.regs b1 = F := by subst hy₁; wram_simp
      rw [e]
      have hc1 : y₁.mem F = 1 := by subst hy₁; wram_simp
      refine ⟨by simp, by rw [hc1]; simp, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      have e2 : y₁.mem (F + 1 + 0) = GE := by subst hy₁; wram_simp [hGE]
      rw [e2]
      exact ((hEk.mono_mem fun a ha => by rw [em₁ a (by omega)]).mono (by omega))
    have hX : PermListAt w y₁.mem (y₁.regs b0) S (F + 2) := by
      have e : y₁.regs b0 = x.regs pS := by subst hy₁; wram_simp [ypS]
      rw [e]; exact (hS.mono_mem m₁).mono (by omega)
    obtain ⟨y₂, hy₂, hN₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, hframe₂⟩ :=
      NormalClosureW.exec_rename C (bnk C (hN C)) (bnk_injective C (hN C)) hw y₁ (n := n)
        (f := F + 2) (X := S) (Y := [E[i]])
        (by show y₁.regs b5 = F + 2; subst hy₁; wram_simp)
        (by show y₁.regs b2 = n; subst hy₁; wram_simp [ynn, hnn])
        (by show y₁.regs b3 = radix w; subst hy₁; wram_simp [ybeta, hbeta])
        (by show y₁.regs b4 = w / 2; subst hy₁; wram_simp [yhalf, hhalf])
        hX hY (hfit.of_le (by unfold bodyAlloc at hB; rw [List.length_singleton]; omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
      fun q hq => hframe₂ q fun j => bnk_ne C (hN C) j q hq
    obtain ⟨PN, hPN⟩ : ∃ v, y₂.regs b6 = v := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
    set N := KL90.normalClosureGens O S [E[i]] with hNdef
    have hN₂' : PermListAt w y₂.mem PN N F₁ := by rw [← hPN, ← hF₁]; exact hN₂
    have hF₁lo : F + 2 ≤ F₁ := by rw [← hF₁]; exact hlo₂
    have hF₁hi' : F₁ ≤ F + 2 + NormalClosureW.alloc C n S.length 1 := by
      rw [← hF₁]; have := hhi₂; rwa [List.length_singleton] at this
    have hF₁hi : F₁ ≤ F + B := by
      have h2 : B = 2 + NormalClosureW.alloc C n S.length 1 := by rw [hB]; rfl
      omega
    have hNT : NormalClosureW.time C n S.length [E[i]].length =
        NormalClosureW.time C n S.length 1 :=
      by rw [List.length_singleton]
    have hNl : N.length ≤ n * n := KL90.length_normalClosureGens_le O S [E[i]]
    have m₂ : ∀ a < F₀, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a (by omega), m₁ a ha]
    have y₂nn : y₂.regs nn = n := by
      rw [k₂ nn (by simp)]; subst hy₁; wram_simp [ynn, hnn]
    have hTr := SolW.trivB_time_mono n hNl
    have hSb := SubBW.time_mono C (le_refl n) (le_refl S.length) hNl
    wram_exec [hPN, hF₁, y₂nn]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    obtain ⟨y₄, hy₄, htf₄, hmem₄, -, -, hframe₄⟩ :=
      TrivBW.exec_rename (bnk C (h16 C)) (bnk_injective C (h16 C)) y₃ (N := n) (f := F₁) (L := N)
        (by show PermListAt w y₃.mem (y₃.regs b0) N F₁
            have e : y₃.regs b0 = PN := by subst hy₃; wram_simp
            rw [e, em₃]; exact hN₂')
        (by show y₃.regs b1 = n; subst hy₃; wram_simp)
        (hfit.of_le (by have := Nat.mul_le_mul_right n hNl; omega))
    refine WP.of_execWithin hy₄ ?_
    have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q :=
      fun q hq => hframe₄ q fun j => bnk_ne C (h16 C) j q hq
    have htf₄' : y₄.regs b2 = (if KL90.trivB N = true then 1 else 0) := htf₄
    have back : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ t → q ≠ g → q ≠ cg → q ≠ frontier →
        q ≠ pN → y₄.regs q = y.regs q := by
      intro q hq e1 e2 e3 e4 e5
      have a0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
      have a1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
      have a2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
      have a3 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
      have a4 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
      have a5 : q ≠ b5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
      rw [k₄ q hq]; subst hy₃; wram_simp
      rw [k₂ q hq]; subst hy₁; wram_simp
    have hm4 : ∀ a < F₀, y₄.mem a = x.mem a := fun a ha => by rw [hmem₄, em₃, m₂ a ha]
    have y₄zero : y₄.regs zero = 0 := by
      rw [back zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yzero, hzero]
    have y₄one : y₄.regs one = 1 := by
      rw [back one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yone, hone]
    have y₄ii : y₄.regs ii = i := by
      rw [back ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi]
    have y₄fr : y₄.regs frontier = F₁ := by rw [k₄ frontier (by simp)]; subst hy₃; wram_simp
    have y₄pN : y₄.regs pN = PN := by rw [k₄ pN (by simp)]; subst hy₃; wram_simp
    have hkeep : ∀ (z : Data (32 + KB C)), (∀ q : Fin (32 + KB C), q.val < 12 → q ≠ frontier →
        q ≠ flag → q ≠ res → z.regs q = y₄.regs q) →
        z.regs pS = x.regs pS ∧ z.regs nn = x.regs nn ∧ z.regs beta = x.regs beta ∧
        z.regs half = x.regs half ∧ z.regs zero = x.regs zero ∧ z.regs one = x.regs one ∧
        z.regs two = x.regs two ∧ z.regs pE = x.regs pE ∧ z.regs ne = x.regs ne := by
      intro z hz
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rwa [hz _ (by simp) (by simp) (by simp) (by simp),
          back _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    have hbP : bruteP O S E[i] = (!KL90.trivB N && !KL90.subB O S N) := rfl
    by_cases htr : KL90.trivB N = true
    · have htf : y₄.regs b2 = 1 := by rw [htf₄', ite_eq_left_iff.2 (fun h => absurd htr h)]
      have hp : bruteP O S E[i] = false := by rw [hbP, htr]; rfl
      wram_exec [htf, y₄zero, y₄ii, y₄one]
      refine ⟨?_, by wram_simp⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hkeep (((y₄.set tf 1).set t (y₄.regs t)).set ii
        (i + 1)) (fun q hq e1 e2 e3 => by
          have n1 : q ≠ tf := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
          have n2 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
          have n3 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
          wram_simp)
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_, fun a ha => by wram_simp; exact hm4 a ha,
        by wram_simp [y₄fr]; omega, by wram_simp [y₄fr]; rw [Nat.add_mul, one_mul]; omega, ?_⟩
      · wram_simp
        rw [back pE1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact ypE1
      · rw [hnext, hp]
        simp only [Bool.false_eq_true, ite_false, Option.none_or]
        wram_simp
        rw [back flag (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact yfl
    · have htf : y₄.regs b2 = 0 := by rw [htf₄', ite_eq_right_iff.2 (fun h => absurd h htr)]
      have b1' : uS (C := C) ≠ uT := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have b2' : uS (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have b3' : uS (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have b4' : uS (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have b5' : uT (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have b6' : uT (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have b7' : uT (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have b8' : uBeta (C := C) ≠ uHalf := fun e => by
        have := congrArg Fin.val e; simp [bnk] at this
      have b9' : uBeta (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have b10' : uHalf (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
      have y₄pS : y₄.regs pS = x.regs pS := by
        rw [back pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ypS]
      have y₄b : y₄.regs beta = radix w := by
        rw [back beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ybeta, hbeta]
      have y₄h : y₄.regs half = w / 2 := by
        rw [back half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yhalf, hhalf]
      have hc₁ := membership_citedPolyBound_le C.c (show n + N.length ≤ n + n * n by omega)
      wram_exec [htf, y₄zero, y₄pS, y₄pN, y₄b, y₄h, y₄fr]
      refine WP.name fun y₅ hy₅ => ?_
      have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
      obtain ⟨y₆, hy₆, hsf₆, hmem₆, -, -, -, -, -, hframe₆⟩ :=
        SubBW.exec_rename C (bnk C (hU C)) (bnk_injective C (hU C)) hw y₅ (S := S) (T := N)
          (f := F₁)
          (by show y₅.regs uFr = F₁; subst hy₅; wram_simp)
          (by show y₅.regs uBeta = radix w; subst hy₅; wram_simp)
          (by show y₅.regs uHalf = w / 2; subst hy₅; wram_simp)
          (by show PermListAt w y₅.mem (y₅.regs uS) S F₁
              rw [em₅]; subst hy₅; wram_simp
              exact (hS.mono_mem hm4).mono (by omega))
          (by show PermListAt w y₅.mem (y₅.regs uT) N F₁
              rw [em₅]; subst hy₅; wram_simp
              rw [hmem₄, em₃]; exact hN₂')
          (hfit.of_le (by omega))
      refine WP.of_execWithin hy₆ ?_
      have k₆ : ∀ q : Fin (32 + KB C), q.val < 32 → y₆.regs q = y₅.regs q :=
        fun q hq => hframe₆ q fun j => bnk_ne C (hU C) j q hq
      have s₅ : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ tf → y₅.regs q = y₄.regs q := by
        intro q hq hq'
        have e1 : ∀ j, bnk C (hU C) j ≠ q := fun j => bnk_ne C (hU C) j q hq
        subst hy₅; wram_simp
      have hsf₆' : y₆.regs uFlag = (if KL90.subB O S N = true then 1 else 0) := hsf₆
      have y₆zero : y₆.regs zero = 0 := by
        rw [k₆ zero (by simp), s₅ zero (by simp) (by simp), y₄zero]
      have y₆one : y₆.regs one = 1 := by rw [k₆ one (by simp), s₅ one (by simp) (by simp), y₄one]
      have y₆ii : y₆.regs ii = i := by rw [k₆ ii (by simp), s₅ ii (by simp) (by simp), y₄ii]
      have y₆pN : y₆.regs pN = PN := by rw [k₆ pN (by simp), s₅ pN (by simp) (by simp), y₄pN]
      have y₆fr : y₆.regs frontier = F₁ := by
        rw [k₆ frontier (by simp), s₅ frontier (by simp) (by simp), y₄fr]
      have hm6 : ∀ a < F₀, y₆.mem a = x.mem a := fun a ha => by
        rw [hmem₆ a (by omega), em₅, hm4 a ha]
      have k64 : ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ tf → y₆.regs q = y₄.regs q :=
        fun q hq hq' => by
          rw [k₆ q hq, s₅ q hq hq']
      by_cases hsub : KL90.subB O S N = true
      · have hsf : y₆.regs uFlag = 1 := by rw [hsf₆', ite_eq_left_iff.2 (fun h => absurd hsub h)]
        have hp : bruteP O S E[i] = false := by rw [hbP, hsub]; simp
        wram_exec [hsf, y₆zero, y₆ii, y₆one]
        refine ⟨?_, by wram_simp⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hkeep (((y₆.set sf 1).set t (y₆.regs t)).set
          ii (i + 1)) (fun q hq e1 e2 e3 => by
            have n1 : q ≠ sf := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
            have n2 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
            have n3 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
            wram_simp; exact k64 q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 16; omega)))
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_, fun a ha => by wram_simp; exact hm6 a ha,
          by wram_simp [y₆fr]; omega, by wram_simp [y₆fr]; rw [Nat.add_mul, one_mul]; omega, ?_⟩
        · wram_simp
          rw [k64 pE1 (by simp) (by simp),
            back pE1 (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]; exact ypE1
        · rw [hnext, hp]
          simp only [Bool.false_eq_true, ite_false, Option.none_or]
          wram_simp
          rw [k64 flag (by simp) (by simp),
            back flag (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]; exact yfl
      · have hsf : y₆.regs uFlag = 0 := by rw [hsf₆', ite_eq_right_iff.2 (fun h => absurd h hsub)]
        have hp : bruteP O S E[i] = true := by
          rw [hbP]; simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
          exact ⟨by simpa using htr, by simpa using hsub⟩
        wram_exec [hsf, y₆zero, y₆ii, y₆one, y₆pN]
        refine ⟨?_, by wram_simp⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hkeep ((((y₆.set sf 0).set flag 1).set res
          PN).set ii (i + 1)) (fun q hq e1 e2 e3 => by
            have n1 : q ≠ sf := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
            have n3 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
            wram_simp; exact k64 q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 16; omega)))
        refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_, fun a ha => by wram_simp; exact hm6 a ha,
          by wram_simp [y₆fr]; omega, by wram_simp [y₆fr]; rw [Nat.add_mul, one_mul]; omega, ?_⟩
        · wram_simp
          rw [k64 pE1 (by simp) (by simp),
            back pE1 (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]; exact ypE1
        · rw [hnext, hp]
          simp only [ite_true, Option.none_or]
          refine ⟨by wram_simp, ?_⟩
          wram_simp
          rw [y₆fr]
          exact hN₂'.mono_mem fun a ha => by rw [hmem₆ a ha, em₅, hmem₄, em₃]
  · -- found: skip
    rw [hfv] at yfl hnext
    obtain ⟨hfl1, hres⟩ := yfl
    wram_exec [hfl1, yzero, hzero, hi, yone, hone]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [ypS], by wram_simp [ynn], by wram_simp [ybeta], by wram_simp [yhalf],
      by wram_simp [yzero], by wram_simp [yone], by wram_simp [ytwo], by wram_simp [ypE],
      by wram_simp [yne], by wram_simp [ypE1], fun a ha => by wram_simp; exact ymem a ha,
      by wram_simp [hF]; exact yflo, by wram_simp [hF]; rw [Nat.add_mul, one_mul]; omega, ?_⟩
    rw [hnext]
    simp only [Option.some_or]
    refine ⟨by wram_simp [hfl1], ?_⟩
    wram_simp
    exact hres

set_option maxHeartbeats 32000000 in
/-- **The brute-force branch on the word RAM.** With `S` (`PermListAt`, degree `n` in `nn`) at `pS`
below the frontier `f`, `order O S ≤ n²`, `radix w` and `w / 2` in `beta`, `half`, and
`f + alloc C n |S|` fitting a word, the program sets `flag` to `0` if `bruteNormal O S = none`, and
to `1` with `N` (`PermListAt`) at `res` if `bruteNormal O S = some N`, within `time C n |S|`
instructions. Memory below `f` and the registers `0–3` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hord : PermGroup.order O S ≤ n * n)
    (hfit : Fits w (f + alloc C n S.length)) :
    ∃ y, ExecWithin w (program C) x y (time C n S.length) ∧
      (match KL90.bruteNormal O S with
        | none => y.regs flag = 0
        | some N => y.regs flag = 1 ∧ PermListAt w y.mem (y.regs res) N (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C n S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + KB C), q.val < 4 → y.regs q = x.regs q := by
  have hact : ∀ (g h : Equiv.Perm (Fin n)), g * h = g • h := fun _ _ => rfl
  have hcap := length_actOrbit_elements_le O S hord
  have hlenI := length_actIterCap_eq (fun g h : Equiv.Perm (Fin n) => g * h) hact KL90.eqRel S 1
    hcap
  have hℓ : (actIterCap (fun g h : Equiv.Perm (Fin n) => g * h) KL90.eqRel S (n * n) (n * n)
      [(1, [])]).length ≤ n * n := by rw [hlenI]; exact hcap
  have hEeq := map_fst_actIterCap_eq (fun g h : Equiv.Perm (Fin n) => g * h) hact KL90.eqRel S 1
    hcap
  have hal : alloc C n S.length = PermOne.alloc n +
      OrbitPtsW.alloc elemActCode permEqCode n 0 0 (n * n) + (n * n) * bodyAlloc C n S.length +
      (n * n) * n + citedPolyBound C.c (n + n * n) := rfl
  have hPOA : PermOne.alloc n = n + 1 := rfl
  have eO : OrbitPtsW.time elemActCode permEqCode n S.length (unitCtxRep.size (N := n) ())
      (permRep.size (N := n) 1) (n * n) =
      OrbitPtsW.time elemActCode permEqCode n S.length 0 0 (n * n) := rfl
  have eOA : OrbitPtsW.alloc elemActCode permEqCode n (unitCtxRep.size (N := n) ())
      (permRep.size (N := n) 1) (n * n) =
      OrbitPtsW.alloc elemActCode permEqCode n 0 0 (n * n) := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w 2 := by
    unfold Fits
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have f0 : Fits w 0 := hfit.of_le (by omega)
  have fnn : Fits w (n * n) := hfit.of_le (by
    have : n * n ≤ OrbitPtsW.alloc elemActCode permEqCode n 0 0 (n * n) := by
      unfold OrbitPtsW.alloc PtsOfW.alloc; omega
    omega)
  unfold program
  wram_exec [hf, hnn]
  -- the identity
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hres₂, hone₂, hfr₂, hmem₂, -, hframe₂⟩ :=
    PermOne.exec_rename (w := w) (bnk C (h12 C)) (bnk_injective C (h12 C)) y₁ (N := n) (f := f)
      (by show y₁.regs b2 = f; subst hy₁; wram_simp)
      (by show y₁.regs b4 = n; subst hy₁; wram_simp)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun j => bnk_ne C (h12 C) j q hq
  have hres₂' : y₂.regs b3 = f := hres₂
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs b2 = v := ⟨_, rfl⟩
  have hone₂' : PermAt w y₂.mem f (1 : Equiv.Perm (Fin n)) F₁ := by rw [← hF₁]; exact hone₂
  have hF₁hi : F₁ ≤ f + PermOne.alloc n := by rw [← hF₁]; exact hfr₂
  have hF₁lo : f + 1 + n ≤ F₁ := hone₂'.1
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂v : y₂.regs pS = x.regs pS ∧ y₂.regs nn = n ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [k₂ _ (by simp)] <;> subst hy₁ <;> wram_simp [hnn, hbeta, hhalf]
  obtain ⟨y₂S, y₂n, y₂b, y₂h⟩ := y₂v
  wram_exec [hres₂', hF₁, y₂S, y₂n, y₂b, y₂h]
  -- the elements
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, hE₄, hlo₄, hhi₄, hmem₄, -, hframe₄⟩ :=
    OrbitPtsW.exec_rename elemActCode permEqCode hw (bnk C (hO C)) (bnk_injective C (hO C)) y₃
      (N := n) (f := F₁) (F := n * n) (S := S) (c := ()) (x₀ := (1 : Equiv.Perm (Fin n)))
      (by show y₃.regs b6 = F₁; subst hy₃; wram_simp)
      (by show y₃.regs b3 = n; subst hy₃; wram_simp)
      (by show y₃.regs b4 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs b5 = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs b8 = n * n; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs b0) S F₁
          have e : y₃.regs b0 = x.regs pS := by subst hy₃; wram_simp
          rw [e, em₃]; exact (hS.mono_mem m₂).mono (by omega))
      (by show PermAt w y₃.mem (y₃.regs b1) (1 : Equiv.Perm (Fin n)) F₁
          have e : y₃.regs b1 = f := by subst hy₃; wram_simp
          rw [e, em₃]; exact hone₂')
      trivial hℓ (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun j => bnk_ne C (hO C) j q hq
  obtain ⟨PE, hPE⟩ : ∃ v, y₄.regs b7 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs b6 = v := ⟨_, rfl⟩
  set E := KL90.elementsList S (n * n) with hEdef
  have hE₄' : PermListAt w y₄.mem PE E F₂ := by
    rw [hEdef, KL90.elementsList, ← hEeq, ← hPE, ← hF₂]; exact hE₄
  have hPElo : F₁ ≤ PE := by rw [← hPE]; exact hlo₄
  have hF₂hi : F₂ ≤ F₁ + OrbitPtsW.alloc elemActCode permEqCode n 0 0 (n * n) := by
    rw [← hF₂]; exact hhi₄
  have hEl : E.length ≤ n * n := by
    rw [hEdef, KL90.elementsList, KL90.orbitPts, List.length_map]; exact hcap
  have hEf := hE₄'.1
  have hElen : y₄.mem PE = E.length := hE₄'.2.1
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), em₃, m₂ a ha]
  have fPE : Fits w (PE + 1) := hfit.of_le (by omega)
  have y₄v : y₄.regs pS = x.regs pS ∧ y₄.regs nn = n ∧ y₄.regs beta = radix w ∧
      y₄.regs half = w / 2 ∧ y₄.regs zero = 0 ∧ y₄.regs one = 1 ∧ y₄.regs two = 2 ∧
      y₄.regs flag = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [k₄ _ (by simp)] <;> subst hy₃ <;>
      wram_simp [y₂S, y₂n, y₂b, y₂h] <;> rw [k₂ _ (by simp)] <;> subst hy₁ <;> wram_simp
  obtain ⟨y₄S, y₄n, y₄b, y₄h, y₄z, y₄o, y₄t, y₄f⟩ := y₄v
  wram_exec [hPE, hF₂, hElen, y₄o]
  -- the scan
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hS₅ : PermListAt w y₅.mem (y₅.regs pS) S F₂ := by
    have e : y₅.regs pS = x.regs pS := by subst hy₅; wram_simp [y₄S]
    rw [e, em₅]; exact (hS.mono_mem m₄).mono (by omega)
  have hE₅ : PermListAt w y₅.mem (y₅.regs pE) E F₂ := by
    have e : y₅.regs pE = PE := by subst hy₅; wram_simp
    rw [e, em₅]; exact hE₄'
  have hfit₅ : Fits w (F₂ + (n * n) * bodyAlloc C n S.length + (n * n) * n +
      citedPolyBound C.c (n + n * n)) := hfit.of_le (by omega)
  have hii₅ : y₅.regs ii = 0 := by subst hy₅; wram_simp
  have hfr₅ : y₅.regs frontier = F₂ := by
    subst hy₅; wram_simp
  have hI₀ : Inv C w y₅ S E F₂ (bodyAlloc C n S.length) 0 y₅ := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
    · omega
    · omega
    · simp only [List.take_zero, List.find?_nil]
      subst hy₅; wram_simp [y₄f]
  obtain ⟨y₆, hy₆, hI₆, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := ne)
    (body := body C) (N := E.length) (T := bodyTime C n S.length)
    (Inv C w y₅ S E F₂ (bodyAlloc C n S.length))
    (fun z hz => by rw [hz.2.2.2.2.2.2.2.2.1]; subst hy₅; wram_simp)
    (fun z hz hlt => body_step C hw y₅ (by subst hy₅; wram_simp [y₄n])
      (by subst hy₅; wram_simp [y₄b]) (by subst hy₅; wram_simp [y₄h])
      (by subst hy₅; wram_simp [y₄z]) (by subst hy₅; wram_simp [y₄o])
      (by subst hy₅; wram_simp [y₄t]) (by subst hy₅; wram_simp) hS₅ hE₅ hEl hfit₅ z hz hlt)
    (by rw [hii₅]; omega) (by rw [hii₅]; exact hI₀)
  rw [hii₅, Nat.sub_zero] at hy₆
  refine WP.of_execWithin hy₆ ?_
  obtain ⟨z1, z2, z3, z4, -, -, -, -, -, -, zmem, zlo, zhi, zfl⟩ := hI₆
  rw [List.take_length] at zfl
  have hmul : E.length * bodyAlloc C n S.length ≤ (n * n) * bodyAlloc C n S.length :=
    Nat.mul_le_mul_right _ hEl
  have hmulT : E.length * (bodyTime C n S.length + 2) ≤ (n * n) * (bodyTime C n S.length + 2) :=
    Nat.mul_le_mul_right _ hEl
  have hPOT : PermOne.time n = 5 * n + 8 := rfl
  refine ⟨by unfold time; omega, ?_, by omega, by omega, fun a ha => by
    rw [zmem a (by omega), em₅, m₄ a ha], fun q hq => ?_⟩
  · rw [bruteNormal_eq]
    rcases hfd : E.find? (bruteP O S) with _ | h
    · rw [hfd] at zfl; exact zfl
    · rw [hfd] at zfl; exact zfl
  · have hq' : q = pS ∨ q = nn ∨ q = beta ∨ q = half := by
      rcases q with ⟨q, hq2⟩
      simp only [Fin.ext_iff] at *
      omega
    rcases hq' with rfl | rfl | rfl | rfl
    · rw [z1]; subst hy₅; wram_simp [y₄S]
    · rw [z2]; subst hy₅; wram_simp [y₄n, hnn]
    · rw [z3]; subst hy₅; wram_simp [y₄b, hbeta]
    · rw [z4]; subst hy₅; wram_simp [y₄h, hhalf]

end BruteW

end ShortestVectorLIP.WordRAM.KL90W
