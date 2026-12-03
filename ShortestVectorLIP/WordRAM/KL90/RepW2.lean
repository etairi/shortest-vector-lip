import ShortestVectorLIP.WordRAM.KL90.RepW1
import ShortestVectorLIP.WordRAM.KL90.ActionW2

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): coset enumerations and the climb

Word-RAM (Level W) refinements of the coset enumerations `cosetPts O S H K` of
`Algorithm/KL90/Action.lean` (Luk93, (3.4)), with the cap of `WordRAM/KL90/ActionW.lean`, and of
the climb `climb O gG H ys` of `Algorithm/KL90/RepCoset.lean` (the maximal subgroup `maxSub`). The
membership oracle is a `MembershipCode O`. No result of the paper is proved here.

## Level F

* `cosetPtsCap O S H K`: the points of the capped enumeration `actOrbitCap (cosetRel O H) S [1] K K`;
  `cosetPtsCap_eq` (it is `cosetPts O S H K` when `KL90.actOrbit` has at most `K` entries, as on
  every coset enumeration of `simpleQuotRun` under the guard), `length_cosetPtsCap_le` (at most
  `max 1 (K (|S| + 1))` points on every input), `map_fst_actIterCap_coset` (the points of the
  search of `ActOrbitFW`).
* `climb_take_succ`: one more step of the climb.

## Programs

* `CosetPtsW C` (`16 + bk C` registers; `PermOne`, `ActOrbitFW permRep elemActCode (cosetEqCode C)`
  and `PtsOfW` in the bank `16, …`): **`cosetPtsCap O S H K`** (`PermListAt`), from `S`, `H` and
  `K` (fuel and cap) in registers.
* `ClimbW C` (`16 + bk C` registers; `PermListAppendW` and `SubBW` in the bank `16, …`): one pass
  over the list `ys`: the list `y :: M` (a one-entry list, then `PermListAppendW`), the inclusion
  test `subB O gG (y :: M)` (`SubBW`), and `M` or `y :: M`: **`climb O gG H ys`**.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

/-! ### Level F -/

section CosetCapF

variable (O : MembershipOracle) {N : ℕ}

/-- **The capped coset enumeration**: the points of `actOrbitCap (cosetRel O H) S [1] K K`. -/
def cosetPtsCap (S H : List (Equiv.Perm (Fin N))) (K : ℕ) : List (Equiv.Perm (Fin N)) :=
  (actOrbitCap (cosetRel O H) S [1] K K).map Prod.fst

/-- The capped enumeration is the coset enumeration when the latter has at most `K` entries. -/
theorem cosetPtsCap_eq {S H : List (Equiv.Perm (Fin N))} {K : ℕ}
    (h : (KL90.actOrbit (cosetRel O H) S [1] K).length ≤ K) :
    cosetPtsCap O S H K = cosetPts O S H K := by
  rw [cosetPtsCap, actOrbitCap_eq_of_le h]
  rfl

/-- The capped enumeration has at most `max 1 (K (|S| + 1))` points. -/
theorem length_cosetPtsCap_le (S H : List (Equiv.Perm (Fin N))) (K : ℕ) :
    (cosetPtsCap O S H K).length ≤ max 1 (K * (S.length + 1)) := by
  rw [cosetPtsCap, List.length_map]
  exact length_actOrbitCap_le _ S [1] K K

/-- The points of the search of `ActOrbitFW` (left multiplication, coset test). -/
theorem map_fst_actIterCap_coset (S H : List (Equiv.Perm (Fin N))) (K : ℕ) :
    (actIterCap (fun g h => g * h) (cosetRel O H) S K K [((1 : Equiv.Perm (Fin N)), [])]).map
      Prod.fst = cosetPtsCap O S H K := by
  rw [cosetPtsCap, actOrbitCap_eq_map (fun g h => g * h) (fun g x => (smul_eq_mul g x).symm)
    (cosetRel O H) S 1 K K, List.map_map]
  rfl

/-- The length of the search of `ActOrbitFW`. -/
theorem length_actIterCap_coset_le (S H : List (Equiv.Perm (Fin N))) (K : ℕ) :
    (actIterCap (fun g h => g * h) (cosetRel O H) S K K [((1 : Equiv.Perm (Fin N)), [])]).length ≤
      max 1 (K * (S.length + 1)) :=
  length_actIterCap_le (fun g h => g * h) (fun g x => (smul_eq_mul g x).symm) (cosetRel O H) S 1 K K

/-- One more step of the climb. -/
theorem climb_take_succ (gG H ys : List (Equiv.Perm (Fin N))) {k : ℕ} (hk : k < ys.length) :
    climb O gG H (ys.take (k + 1)) = climbStep O gG (climb O gG H (ys.take k)) ys[k] := by
  rw [climb, climb, List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- The climb adds at most one generator per step. -/
theorem length_climb_le (gG H ys : List (Equiv.Perm (Fin N))) :
    (climb O gG H ys).length ≤ H.length + ys.length := by
  induction ys generalizing H with
  | nil => simp [climb]
  | cons y ys ih =>
    rw [climb, List.foldl_cons]
    refine (ih _).trans ?_
    unfold climbStep
    split_ifs
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

end CosetCapF

/-! ### `CosetPtsW`: the capped coset enumeration -/

namespace CosetPtsW

variable {O : MembershipOracle}

/-- The bank size of the orbit enumeration. -/
abbrev ob (C : MembershipCode O) : ℕ := 52 + ActOrbitW.bk elemActCode (cosetEqCode C) + 3

/-- The size of the shared bank. -/
abbrev bk (C : MembershipCode O) : ℕ := ob C

/-- The bank of `ActOrbitFW`: register `j` is register `16 + j`. -/
def obank (C : MembershipCode O) (j : Fin (ob C)) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

/-- The bank of `PermOne` and `PtsOfW`: register `j` is register `16 + j`. -/
def ubank (C : MembershipCode O) (j : Fin 12) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk ob; omega⟩

theorem obank_injective (C : MembershipCode O) : (obank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [obank] at this; exact Fin.ext (by omega)

theorem ubank_injective (C : MembershipCode O) : (ubank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ubank] at this; exact Fin.ext (by omega)

theorem obank_ne (C : MembershipCode O) (j : Fin (ob C)) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    obank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [obank] at this; omega

theorem ubank_ne (C : MembershipCode O) (j : Fin 12) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    ubank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ubank] at this; omega

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `S` (`PermListAt`; preserved). -/
abbrev pS : Fin (16 + bk C) := ⟨0, by omega⟩
/-- Input: the generators `H` of the subgroup (`PermListAt`; preserved). -/
abbrev pH : Fin (16 + bk C) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (16 + bk C) := ⟨2, by omega⟩
/-- Input: the fuel and cap `K` (preserved). -/
abbrev kf : Fin (16 + bk C) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + bk C) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + bk C) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + bk C) := ⟨6, by omega⟩
/-- Output: the address of the points. -/
abbrev res : Fin (16 + bk C) := ⟨7, by omega⟩
/-- The address of the identity. -/
abbrev p1 : Fin (16 + bk C) := ⟨8, by omega⟩
/-- The address of the orbit list. -/
abbrev t : Fin (16 + bk C) := ⟨9, by omega⟩

/-- Bank register `PtsOfW.pL`. -/
abbrev lL : Fin (16 + bk C) := ⟨16, by unfold bk ob; omega⟩
/-- Bank register `PtsOfW.frontier`. -/
abbrev lFr : Fin (16 + bk C) := ⟨17, by unfold bk ob; omega⟩
/-- Bank register `PtsOfW.res`, `PermOne.frontier`. -/
abbrev lRes : Fin (16 + bk C) := ⟨18, by unfold bk ob; omega⟩
/-- Bank register `PermOne.res`. -/
abbrev qRes : Fin (16 + bk C) := ⟨19, by unfold bk ob; omega⟩
/-- Bank register `PermOne.n`. -/
abbrev qN : Fin (16 + bk C) := ⟨20, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.pS`. -/
abbrev oS : Fin (16 + bk C) := ⟨36, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.px0`. -/
abbrev oX : Fin (16 + bk C) := ⟨37, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.pc`. -/
abbrev oC : Fin (16 + bk C) := ⟨38, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.nn`. -/
abbrev oN : Fin (16 + bk C) := ⟨39, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.beta`. -/
abbrev oBeta : Fin (16 + bk C) := ⟨40, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.half`. -/
abbrev oHalf : Fin (16 + bk C) := ⟨41, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.frontier`. -/
abbrev oFr : Fin (16 + bk C) := ⟨42, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.res`. -/
abbrev oRes : Fin (16 + bk C) := ⟨43, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.fl`. -/
abbrev oFl : Fin (16 + bk C) :=
  ⟨16 + (52 + ActOrbitW.bk elemActCode (cosetEqCode C)), by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.cp`. -/
abbrev oCp : Fin (16 + bk C) :=
  ⟨16 + (52 + ActOrbitW.bk elemActCode (cosetEqCode C) + 2), by unfold bk ob; omega⟩

end Regs

/-- `PermOne` in its bank. -/
def oneCode (C : MembershipCode O) : Code .standard (16 + bk C) := PermOne.program.rename (ubank C)

/-- `ActOrbitFW` in its bank. -/
def orbCode (C : MembershipCode O) : Code .standard (16 + bk C) :=
  (ActOrbitFW.program elemActCode (cosetEqCode C)).rename (obank C)

/-- `PtsOfW` in its bank. -/
def ptsCode (C : MembershipCode O) : Code .standard (16 + bk C) := PtsOfW.program.rename (ubank C)

/-- **The capped coset enumeration** (`cosetPtsCap O S H K`): the identity (`PermOne`), the
enumeration (`ActOrbitFW` with fuel and cap `K`) and its points (`PtsOfW`). -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  lRes ← frontier; qN ← nn; ⟪oneCode C⟫; p1 ← qRes; frontier ← lRes;
  oS ← pS; oX ← p1; oC ← pH; oN ← nn; oBeta ← beta; oHalf ← half; oFr ← frontier; oFl ← kf;
  oCp ← kf; ⟪orbCode C⟫; t ← oRes; frontier ← oFr;
  lL ← t; lFr ← frontier; ⟪ptsCode C⟫; res ← lRes; frontier ← lFr ]

/-- The bound on the number of points: `max 1 (K (s + 1))` for `s` generators. -/
def lenB (s K : ℕ) : ℕ := max 1 (K * (s + 1))

/-- The instruction bound for degree `N`, `s = |S|`, `h = |H|` and `K`. -/
def time (C : MembershipCode O) (N s h K : ℕ) : ℕ :=
  PermOne.time N + ActOrbitFW.time elemActCode (cosetEqCode C) N s h 0 (lenB s K) +
    PtsOfW.time (lenB s K) + 30

/-- The cells used. -/
def alloc (C : MembershipCode O) (N s h K : ℕ) : ℕ :=
  PermOne.alloc N + ActOrbitFW.alloc elemActCode (cosetEqCode C) N h 0 (lenB s K) +
    PtsOfW.alloc (lenB s K)

set_option maxHeartbeats 4000000 in
/-- **The capped coset enumeration on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, generators `S`, `H` (degree `N`, `PermListAt`) at `pS`, `pH` below the frontier `f`, `N` in
`nn`, `K` in `kf`, and `f + alloc C N |S| |H| K` fitting a word, the program leaves in `res` the
address of `cosetPtsCap O S H K` (`PermListAt`), within `time C N |S| |H| K` instructions. The
frontier ends in `[f, f + alloc C N |S| |H| K]`; memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {N f K : ℕ}
    {S H : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hnn : x.regs nn = N)
    (hkf : x.regs kf = K) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hH : PermListAt w x.mem (x.regs pH) H f)
    (hfit : Fits w (f + alloc C N S.length H.length K)) :
    ∃ y, ExecWithin w (program C) x y (time C N S.length H.length K) ∧
      PermListAt w y.mem (y.regs res) (cosetPtsCap O S H K) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N S.length H.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pH = x.regs pH ∧
      y.regs nn = N ∧ y.regs kf = K ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set ℓ := lenB S.length K with hℓ
  have hal : alloc C N S.length H.length K = PermOne.alloc N +
      ActOrbitFW.alloc elemActCode (cosetEqCode C) N H.length 0 ℓ + PtsOfW.alloc ℓ := rfl
  have hlen := length_actIterCap_coset_le O S H K
  unfold program
  wram_exec [hf, hnn]
  -- the identity
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermOne.exec (y₁.comap (ubank C)) (N := N) (f := f)
      (by show y₁.regs lRes = f; subst hy₁; wram_simp)
      (by show y₁.regs qN = N; subst hy₁; wram_simp)
      (hfit.of_le (by omega)))
    renamed (ubank_injective C) with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => ubank_ne C k q hq
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs lRes = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs qRes = f := hres₂
  have hP₂' : PermAt w y₂.mem f (1 : Equiv.Perm (Fin N)) F₁ := by rw [← hF₁]; exact hP₂
  have hF₁hi : F₁ ≤ f + PermOne.alloc N := by rw [← hF₁]; exact hfr₂
  have hF₁lo : f < F₁ := by have := hP₂'.1; omega
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have back₂ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 8 → y₂.regs q = x.regs q := by
    intro q hq _
    rw [k₂ q hq]
    have e0 : q ≠ lRes := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e1 : q ≠ qN := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    subst hy₁; wram_simp
  have y₂S := back₂ pS (by simp) (by simp)
  have y₂H := back₂ pH (by simp) (by simp)
  have y₂nn : y₂.regs nn = N := by rw [back₂ nn (by simp) (by simp), hnn]
  have y₂kf : y₂.regs kf = K := by rw [back₂ kf (by simp) (by simp), hkf]
  have y₂beta : y₂.regs beta = radix w := by rw [back₂ beta (by simp) (by simp), hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [back₂ half (by simp) (by simp), hhalf]
  wram_exec [hres₂', hF₁, y₂S, y₂H, y₂nn, y₂kf, y₂beta, y₂half]
  -- the orbit enumeration
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (ActOrbitFW.exec elemActCode (cosetEqCode C) hw (y₃.comap (obank C)) (N := N) (f := F₁)
      (S := S) (c := H) (x₀ := (1 : Equiv.Perm (Fin N))) (fuel := K) (cap := K) (ℓ := ℓ)
      (by show y₃.regs oFr = F₁; subst hy₃; wram_simp)
      (by show y₃.regs oN = N; subst hy₃; wram_simp)
      (by show y₃.regs oBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs oHalf = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs oFl = K; subst hy₃; wram_simp)
      (by show y₃.regs oCp = K; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs oS) S F₁; subst hy₃; wram_simp
          exact (hS.mono_mem m₂).mono (by omega))
      (by show PermAt w y₃.mem (y₃.regs oX) 1 F₁; subst hy₃; wram_simp; exact hP₂')
      (by show PermListAt w y₃.mem (y₃.regs oC) H F₁; subst hy₃; wram_simp
          exact (hH.mono_mem m₂).mono (by omega))
      hlen
      (hfit.of_le (by show F₁ + ActOrbitFW.alloc elemActCode (cosetEqCode C) N H.length 0 ℓ ≤ _
                      omega)))
    renamed (obank_injective C) with y₄ ⟨⟨hL₄, hlo₄, hfr₄, hmem₄, -, -, -, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (16 + bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => obank_ne C k q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs oFr = v := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ v, y₄.regs oRes = v := ⟨_, rfl⟩
  set L := actIterCap (fun g h => g * h) (cosetRel O H) S K K [((1 : Equiv.Perm (Fin N)), [])]
    with hLdef
  have hL₄' : ActListAt permRep w y₄.mem Lp S L F₂ := by rw [← hLp, ← hF₂]; exact hL₄
  have hF₂lo : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₄
  have hF₂hi : F₂ ≤ F₁ + ActOrbitFW.alloc elemActCode (cosetEqCode C) N H.length 0 ℓ := by
    rw [← hF₂]; exact hfr₄
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), em₃, m₂ a ha]
  have back₄ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 8 → q.val ≠ 6 →
      y₄.regs q = x.regs q := by
    intro q hq h8 h6
    rw [k₄ q hq]
    have e0 : q ≠ p1 := Fin.ne_of_val_ne h8
    have e1 : q ≠ frontier := Fin.ne_of_val_ne h6
    have e2 : q ≠ oS := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have e3 : q ≠ oX := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have e4 : q ≠ oC := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have e5 : q ≠ oN := Fin.ne_of_val_ne (by show q.val ≠ 39; omega)
    have e6 : q ≠ oBeta := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
    have e7 : q ≠ oHalf := Fin.ne_of_val_ne (by show q.val ≠ 41; omega)
    have e8 : q ≠ oFr := Fin.ne_of_val_ne (by show q.val ≠ 42; omega)
    have e9 : q ≠ oFl := Fin.ne_of_val_ne (by
      show q.val ≠ 16 + (52 + ActOrbitW.bk elemActCode (cosetEqCode C)); omega)
    have e10 : q ≠ oCp := Fin.ne_of_val_ne (by
      show q.val ≠ 16 + (52 + ActOrbitW.bk elemActCode (cosetEqCode C) + 2); omega)
    subst hy₃; wram_simp
    exact back₂ q hq h8
  have hLlen : L.length ≤ ℓ := hlen
  wram_exec [hLp, hF₂]
  -- the points
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (PtsOfW.exec (R := permRep) (y₅.comap (ubank C)) (f := F₂) (S := S) (L := L)
      (by show y₅.regs lFr = F₂; subst hy₅; wram_simp)
      (by show ActListAt permRep w y₅.mem (y₅.regs lL) S L F₂; subst hy₅; wram_simp; exact hL₄')
      (hfit.of_le (by
        have : PtsOfW.alloc L.length ≤ PtsOfW.alloc ℓ := by unfold PtsOfW.alloc; omega
        show F₂ + PtsOfW.alloc L.length ≤ _
        omega)))
    renamed (ubank_injective C) with y₆ ⟨⟨hres₆, hpts₆, hfr₆, hmem₆, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin (16 + bk C), q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => ubank_ne C k q hq
  have hres₆' : y₆.regs lRes = F₂ := hres₆
  have hfr₆' : y₆.regs lFr = F₂ + PtsOfW.alloc L.length := hfr₆
  have hpts₆' : PermListAt w y₆.mem F₂ (cosetPtsCap O S H K) (F₂ + PtsOfW.alloc L.length) := by
    rw [← map_fst_actIterCap_coset, ← hfr₆']; exact hpts₆
  have back₆ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 8 → q.val ≠ 6 → q.val ≠ 9 →
      y₆.regs q = x.regs q := by
    intro q hq h8 h6 h9
    rw [k₆ q hq]
    have e0 : q ≠ t := Fin.ne_of_val_ne h9
    have e1 : q ≠ frontier := Fin.ne_of_val_ne h6
    have e2 : q ≠ lL := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e3 : q ≠ lFr := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    subst hy₅; wram_simp
    exact back₄ q hq h8 h6
  have hPT : PtsOfW.time L.length ≤ PtsOfW.time ℓ := by unfold PtsOfW.time; omega
  have hPA : PtsOfW.alloc L.length ≤ PtsOfW.alloc ℓ := by unfold PtsOfW.alloc; omega
  have e1 : ActOrbitFW.time elemActCode (cosetEqCode C) N S.length (permListRep.size H)
      (permRep.size (1 : Equiv.Perm (Fin N))) ℓ =
      ActOrbitFW.time elemActCode (cosetEqCode C) N S.length H.length 0 (lenB S.length K) := rfl
  have e2 : PtsOfW.time ℓ = PtsOfW.time (lenB S.length K) := rfl
  wram_exec [hres₆', hfr₆']
  refine ⟨by unfold time; omega, by wram_simp; exact hpts₆', by wram_simp; omega,
    by wram_simp; rw [hal]; omega,
    fun a ha => by wram_simp; rw [hmem₆ a (by omega), em₅, m₄ a ha],
    by wram_simp [back₆ pS (by simp) (by simp) (by simp) (by simp)],
    by wram_simp [back₆ pH (by simp) (by simp) (by simp) (by simp)],
    by wram_simp [back₆ nn (by simp) (by simp) (by simp) (by simp), hnn],
    by wram_simp [back₆ kf (by simp) (by simp) (by simp) (by simp), hkf],
    by wram_simp [back₆ beta (by simp) (by simp) (by simp) (by simp), hbeta],
    by wram_simp [back₆ half (by simp) (by simp) (by simp) (by simp), hhalf]⟩

/-- **The capped coset enumeration on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f K : ℕ}
    {S H : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = N)
    (hkf : x.regs (gr kf) = K) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hS : PermListAt w x.mem (x.regs (gr pS)) S f)
    (hH : PermListAt w x.mem (x.regs (gr pH)) H f)
    (hfit : Fits w (f + alloc C N S.length H.length K)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N S.length H.length K) ∧
      PermListAt w y.mem (y.regs (gr res)) (cosetPtsCap O S H K) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C N S.length H.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧
      y.regs (gr pH) = x.regs (gr pH) ∧ y.regs (gr nn) = N ∧ y.regs (gr kf) = K ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hnn hkf hbeta hhalf hS hH hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end CosetPtsW

/-! ### `ClimbW`: the climb to a maximal subgroup -/

namespace ClimbW

variable {O : MembershipOracle}

/-- The size of the shared bank (`SubBW`; `PermListAppendW` fits in it). -/
abbrev bk (C : MembershipCode O) : ℕ := C.r + 16

/-- The bank of `SubBW`: register `j` is register `16 + j`. -/
def sbank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

/-- The bank of `PermListAppendW`: register `j` is register `16 + j`. -/
def abank (C : MembershipCode O) (j : Fin 12) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

theorem sbank_injective (C : MembershipCode O) : (sbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sbank] at this; exact Fin.ext (by omega)

theorem abank_injective (C : MembershipCode O) : (abank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abank] at this; exact Fin.ext (by omega)

theorem sbank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (16 + bk C))
    (hi : i.val < 16) : sbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sbank] at this; omega

theorem abank_ne (C : MembershipCode O) (j : Fin 12) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    abank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [abank] at this; omega

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `gG` (`PermListAt`; preserved). -/
abbrev pG : Fin (16 + bk C) := ⟨0, by omega⟩
/-- Input: the starting generators `H` (`PermListAt`; preserved). -/
abbrev pH : Fin (16 + bk C) := ⟨1, by omega⟩
/-- Input: the list `ys` (`PermListAt`; preserved). -/
abbrev pY : Fin (16 + bk C) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + bk C) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + bk C) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + bk C) := ⟨5, by omega⟩
/-- Output: the address of `climb O gG H ys`. -/
abbrev res : Fin (16 + bk C) := ⟨6, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (16 + bk C) := ⟨7, by omega⟩
/-- The length of `ys`. -/
abbrev len : Fin (16 + bk C) := ⟨8, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + bk C) := ⟨9, by omega⟩
/-- The address of the one-entry list. -/
abbrev u : Fin (16 + bk C) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + bk C) := ⟨11, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + bk C) := ⟨12, by omega⟩
/-- The address of the current generators. -/
abbrev pM : Fin (16 + bk C) := ⟨13, by omega⟩
/-- The address of the candidate `y :: M`. -/
abbrev v : Fin (16 + bk C) := ⟨14, by omega⟩

/-- Bank register `PermListAppendW.pa`. -/
abbrev a0 : Fin (16 + bk C) := ⟨16, by unfold bk; omega⟩
/-- Bank register `PermListAppendW.pb`. -/
abbrev a1 : Fin (16 + bk C) := ⟨17, by unfold bk; omega⟩
/-- Bank register `PermListAppendW.frontier`. -/
abbrev a2 : Fin (16 + bk C) := ⟨18, by unfold bk; omega⟩
/-- Bank register `PermListAppendW.res`. -/
abbrev a3 : Fin (16 + bk C) := ⟨19, by unfold bk; omega⟩
/-- Bank register `SubBW.pS`. -/
abbrev sS : Fin (16 + bk C) := ⟨16 + C.r, by unfold bk; omega⟩
/-- Bank register `SubBW.pT`. -/
abbrev sT : Fin (16 + bk C) := ⟨16 + (C.r + 1), by unfold bk; omega⟩
/-- Bank register `SubBW.beta`. -/
abbrev sBeta : Fin (16 + bk C) := ⟨16 + (C.r + 2), by unfold bk; omega⟩
/-- Bank register `SubBW.half`. -/
abbrev sHalf : Fin (16 + bk C) := ⟨16 + (C.r + 3), by unfold bk; omega⟩
/-- Bank register `SubBW.frontier`. -/
abbrev sFr : Fin (16 + bk C) := ⟨16 + (C.r + 4), by unfold bk; omega⟩
/-- Bank register `SubBW.flag`. -/
abbrev sFlag : Fin (16 + bk C) := ⟨16 + (C.r + 5), by unfold bk; omega⟩

end Regs

/-- `PermListAppendW` in its bank. -/
def appendCode (C : MembershipCode O) : Code .standard (16 + bk C) :=
  PermListAppendW.program.rename (abank C)

/-- `SubBW` in its bank. -/
def subCode (C : MembershipCode O) : Code .standard (16 + bk C) := (SubBW.program C).rename (sbank C)

/-- One step: the list `y :: M` (the one-entry list `[y]` at the frontier, then
`PermListAppendW`), the test `subB O gG (y :: M)` (`SubBW`), and `M := y :: M` if it fails. -/
def body (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  t ← pY + one; t ← t + kk; t ← *t; u ← frontier; *u ← one; v ← u + one; *v ← t;
  frontier ← v + one;
  a0 ← u; a1 ← pM; a2 ← frontier; ⟪appendCode C⟫; v ← a3; frontier ← a2;
  sS ← pG; sT ← v; sBeta ← beta; sHalf ← half; sFr ← frontier; ⟪subCode C⟫; t ← sFlag;
  if t = zero then [ pM ← v ] else [ t ← t ]; kk ← kk + one ]

/-- All steps. -/
def loop (C : MembershipCode O) : Code .standard (16 + bk C) := .loop (.lt kk len) (body C)

/-- **The climb** (`climb O gG H ys`). -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  one ← #1; zero ← #0; len ← *pY; pM ← pH; kk ← #0; ⟪loop C⟫; res ← pM ]

/-- The cells of one step, for `h = |H|` and `l = |ys|`. -/
def iterAlloc (h l : ℕ) : ℕ := 4 + h + l

/-- The instruction bound of one step, for degree `N`, `a = |gG|`, `h = |H|`, `l = |ys|`. -/
def iterTime (C : MembershipCode O) (N a h l : ℕ) : ℕ :=
  PermListAppendW.time 1 (h + l) + SubBW.time C N a (h + l) + 40

/-- **The instruction bound.** -/
def time (C : MembershipCode O) (N a h l : ℕ) : ℕ := l * (iterTime C N a h l + 2) + 10

/-- **The cells used** (with the scratch of one oracle call). -/
def alloc (C : MembershipCode O) (N h l : ℕ) : ℕ :=
  l * iterAlloc h l + citedPolyBound C.c (N + (h + l))

/-- The invariant of the climb after `k` steps (`x₀` the state after the initialization). -/
structure Inv (C : MembershipCode O) (w : ℕ) (x₀ : Data (16 + bk C)) {N : ℕ}
    (gG H ys : List (Equiv.Perm (Fin N))) (F₀ A : ℕ) (M₀ : ℕ → ℕ) (k : ℕ)
    (y : Data (16 + bk C)) : Prop where
  keep : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 5 → q.val ≠ 7 → q.val ≠ 9 → q.val ≠ 10 →
    q.val ≠ 13 → q.val ≠ 14 → y.regs q = x₀.regs q
  fr_lo : F₀ ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ F₀ + k * A
  mem_lt : ∀ a < F₀, y.mem a = M₀ a
  gens : PermListAt w y.mem (y.regs pM) (climb O gG H (ys.take k)) (y.regs frontier)

set_option maxHeartbeats 8000000 in
/-- **One step of the climb.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x₀ : Data (16 + bk C)}
    {N F₀ : ℕ} {M₀ : ℕ → ℕ} {gG H ys : List (Equiv.Perm (Fin N))}
    (h1 : x₀.regs one = 1) (h0 : x₀.regs zero = 0) (hbeta : x₀.regs beta = radix w)
    (hhalf : x₀.regs half = w / 2) (hG : PermListAt w M₀ (x₀.regs pG) gG F₀)
    (hY : PermListAt w M₀ (x₀.regs pY) ys F₀)
    (hfit : Fits w (F₀ + ys.length * iterAlloc H.length ys.length +
      citedPolyBound C.c (N + (H.length + ys.length))))
    (y : Data (16 + bk C))
    (hy : Inv C w x₀ gG H ys F₀ (iterAlloc H.length ys.length) M₀ (y.regs kk) y)
    (hlt : y.regs kk < ys.length) :
    ∃ z, ExecWithin w (body C) y z (iterTime C N gG.length H.length ys.length) ∧
      Inv C w x₀ gG H ys F₀ (iterAlloc H.length ys.length) M₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, hflo, hfhi, hmem, hM⟩ := hy
  set A := iterAlloc H.length ys.length with hA
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ v, y.regs pM = v := ⟨_, rfl⟩
  rw [hF] at hflo hfhi
  rw [hF, hPm] at hM
  set M := climb O gG H (ys.take k) with hMdef
  have hMlen : M.length ≤ H.length + k := by
    have : M.length ≤ H.length + (ys.take k).length := length_climb_le O gG H (ys.take k)
    rw [List.length_take] at this
    omega
  have hkA' : (k + 1) * A = k * A + A := Nat.succ_mul k A
  have hkA : (k + 1) * A ≤ ys.length * A := Nat.mul_le_mul_right A hlt
  have yone : y.regs one = 1 := by rw [hkeep one (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp), h1]
  have yzero : y.regs zero = 0 := by rw [hkeep zero (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp), h0]
  have yY : y.regs pY = x₀.regs pY := hkeep pY (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have yG : y.regs pG = x₀.regs pG := hkeep pG (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have yb : y.regs beta = radix w := by rw [hkeep beta (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp), hbeta]
  have yh : y.regs half = w / 2 := by rw [hkeep half (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp), hhalf]
  have hYf := hY.1
  have hGy : PermListAt w y.mem (x₀.regs pG) gG F := (hG.mono_mem hmem).mono hflo
  have hYk : y.mem (x₀.regs pY + 1 + k) = M₀ (x₀.regs pY + 1 + k) := hmem _ (by omega)
  have hPy : PermAt w y.mem (M₀ (x₀.regs pY + 1 + k)) ys[k] F :=
    ((hY.2.2 k hlt).mono_mem hmem).mono hflo
  have fY : Fits w (x₀.regs pY + 1 + k) := hfit.of_le (by omega)
  have fF : Fits w (F + 1 + 1) := hfit.of_le (by unfold iterAlloc at hA; omega)
  have fk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [yY, yone, hk, hYk, hF]
  -- the one-entry list `[y]`, then `y :: M`
  refine WP.name fun y₁ hy₁ => ?_
  have hsingle : PermListAt w y₁.mem F [ys[k]] (F + 1 + 1) := by
    refine ⟨by simp, ?_, fun j hj => ?_⟩
    · subst hy₁; wram_simp; rfl
    · simp only [List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      have e : y₁.mem (F + 1 + 0) = M₀ (x₀.regs pY + 1 + k) := by subst hy₁; wram_simp
      rw [e]
      exact (hPy.mono_mem fun a ha => by subst hy₁; wram_simp).mono (by omega)
  have hM₁ : PermListAt w y₁.mem Pm M (F + 1 + 1) :=
    (hM.mono_mem fun a ha => by subst hy₁; wram_simp).mono (by omega)
  have em₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by subst hy₁; wram_simp
  have y₁a0 : y₁.regs a0 = F := by subst hy₁; wram_simp
  have y₁a1 : y₁.regs a1 = Pm := by subst hy₁; wram_simp [hPm]
  have y₁a2 : y₁.regs a2 = F + 1 + 1 := by subst hy₁; wram_simp
  have hl1 : [ys[k]].length = 1 := rfl
  wram_call (PermListAppendW.exec (y₁.comap (abank C)) (N := N) (f := F + 1 + 1) (l₁ := [ys[k]])
      (l₂ := M)
      (by show y₁.regs a2 = F + 1 + 1; exact y₁a2)
      (by show PermListAt w y₁.mem (y₁.regs a0) _ _; rw [y₁a0]; exact hsingle)
      (by show PermListAt w y₁.mem (y₁.regs a1) M _; rw [y₁a1]; exact hM₁)
      (hfit.of_le (by unfold iterAlloc at hA; omega)))
    renamed (abank_injective C) with y₂ ⟨⟨hres₂, hL₂, hfr₂, hmem₂, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => abank_ne C k q hq
  have hres₂' : y₂.regs a3 = F + 1 + 1 := hres₂
  have hfr₂' : y₂.regs a2 = F + 1 + 1 + 1 + [ys[k]].length + M.length := hfr₂
  rw [hl1] at hfr₂'
  have hL₂' : PermListAt w y₂.mem (F + 1 + 1) (ys[k] :: M) (F + 1 + 1 + 1 + 1 + M.length) := by
    rw [← List.singleton_append, ← hfr₂', hl1.symm]; exact hL₂
  have own₂ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 9 → q.val ≠ 10 → q.val ≠ 14 →
      q.val ≠ 5 → y₂.regs q = y.regs q := by
    intro q hq h9 h10 h14 h5
    rw [k₂ q hq]
    have e0 : q ≠ a0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e1 : q ≠ a1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e2 : q ≠ a2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e3 : q ≠ t := Fin.ne_of_val_ne h9
    have e4 : q ≠ u := Fin.ne_of_val_ne h10
    have e5 : q ≠ v := Fin.ne_of_val_ne h14
    have e6 : q ≠ frontier := Fin.ne_of_val_ne h5
    subst hy₁; wram_simp
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₁ a ha]
  have y₂G : y₂.regs pG = x₀.regs pG := by
    rw [own₂ pG (by simp) (by simp) (by simp) (by simp) (by simp), yG]
  have y₂b : y₂.regs beta = radix w := by
    rw [own₂ beta (by simp) (by simp) (by simp) (by simp) (by simp), yb]
  have y₂h : y₂.regs half = w / 2 := by
    rw [own₂ half (by simp) (by simp) (by simp) (by simp) (by simp), yh]
  wram_exec [hres₂', hfr₂', y₂G, y₂b, y₂h]
  -- the inclusion test
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hB := citedPolyBound_le_of_le C.c
    (show N + (ys[k] :: M).length ≤ N + (H.length + ys.length) by rw [List.length_cons]; omega)
  wram_call (SubBW.exec C hw (y₃.comap (sbank C)) (N := N) (f := F + 1 + 1 + 1 + 1 + M.length)
      (S := gG) (T := ys[k] :: M)
      (by show y₃.regs sFr = _; subst hy₃; wram_simp)
      (by show y₃.regs sBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs sHalf = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs sS) gG _; subst hy₃; wram_simp
          exact (hGy.mono_mem m₂).mono (by omega))
      (by show PermListAt w y₃.mem (y₃.regs sT) _ _; subst hy₃; wram_simp; exact hL₂')
      (hfit.of_le (by unfold iterAlloc at hA; omega)))
    renamed (sbank_injective C) with y₄ ⟨⟨hfl₄, hmem₄, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (16 + bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => sbank_ne C k q hq
  have hfl₄' : y₄.regs sFlag = if subB O gG (ys[k] :: M) = true then 1 else 0 := hfl₄
  have own₄ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 9 → q.val ≠ 10 → q.val ≠ 14 →
      q.val ≠ 5 → y₄.regs q = y.regs q := by
    intro q hq h9 h10 h14 h5
    rw [k₄ q hq]
    have e0 : q ≠ sS := Fin.ne_of_val_ne (by show q.val ≠ 16 + C.r; omega)
    have e1 : q ≠ sT := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 1); omega)
    have e2 : q ≠ sBeta := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 2); omega)
    have e3 : q ≠ sHalf := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 3); omega)
    have e4 : q ≠ sFr := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 4); omega)
    have e5 : q ≠ v := Fin.ne_of_val_ne h14
    have e6 : q ≠ frontier := Fin.ne_of_val_ne h5
    subst hy₃; wram_simp
    exact own₂ q hq h9 h10 h14 h5
  have y₄v : y₄.regs v = F + 1 + 1 := by rw [k₄ v (by simp)]; subst hy₃; wram_simp
  have y₄fr : y₄.regs frontier = F + 1 + 1 + 1 + 1 + M.length := by
    rw [k₄ frontier (by simp)]; subst hy₃; wram_simp
  have y₄zero : y₄.regs zero = 0 := by
    rw [own₄ zero (by simp) (by simp) (by simp) (by simp) (by simp), yzero]
  have y₄one : y₄.regs one = 1 := by
    rw [own₄ one (by simp) (by simp) (by simp) (by simp) (by simp), yone]
  have y₄kk : y₄.regs kk = k := by
    rw [own₄ kk (by simp) (by simp) (by simp) (by simp) (by simp), hk]
  have y₄pM : y₄.regs pM = Pm := by
    rw [own₄ pM (by simp) (by simp) (by simp) (by simp) (by simp), hPm]
  have m₄ : ∀ a < F + 1 + 1 + 1 + 1 + M.length, y₄.mem a = y₂.mem a := fun a ha => by
    rw [hmem₄ a ha, em₃]
  have m₄F : ∀ a < F, y₄.mem a = y.mem a := fun a ha => by rw [m₄ a (by omega), m₂ a ha]
  have hstep := climb_take_succ O gG H ys hlt
  have hAT : PermListAppendW.time [ys[k]].length M.length ≤
      PermListAppendW.time 1 (H.length + ys.length) := by
    rw [hl1]; unfold PermListAppendW.time; omega
  have hST := SubBW.time_mono C (le_refl N) (le_refl gG.length)
    (show (ys[k] :: M).length ≤ H.length + ys.length by rw [List.length_cons]; omega)
  have hFend : F + 1 + 1 + 1 + 1 + M.length ≤ F₀ + (k + 1) * A := by
    unfold iterAlloc at hA; omega
  have hkeep₄ : ∀ q : Fin (16 + bk C), q.val < 16 → q.val ≠ 5 → q.val ≠ 7 → q.val ≠ 9 →
      q.val ≠ 10 → q.val ≠ 13 → q.val ≠ 14 → y₄.regs q = x₀.regs q := fun q hq h5 h7 h9 h10 h13 h14 =>
    (own₄ q hq h9 h10 h14 h5).trans (hkeep q hq h5 h7 h9 h10 h13 h14)
  cases hsub : subB O gG (ys[k] :: M) with
  | false =>
    rw [hsub] at hfl₄'
    simp only [Bool.false_eq_true, ↓reduceIte] at hfl₄'
    wram_exec [hfl₄', y₄zero, y₄one, y₄kk, y₄v]
    refine ⟨by unfold iterTime; omega, ⟨fun q hq h5 h7 h9 h10 h13 h14 => ?_, by wram_simp [y₄fr]; omega,
      by wram_simp [y₄fr]; exact hFend, fun a ha => by wram_simp; rw [m₄F a (by omega)]; exact hmem a ha,
      ?_⟩, by wram_simp⟩
    · have n1 : q ≠ pM := Fin.ne_of_val_ne h13
      have n2 : q ≠ kk := Fin.ne_of_val_ne h7
      wram_simp
      exact hkeep₄ q hq h5 h7 h9 h10 h13 h14
    · wram_simp [y₄fr]
      rw [hstep, ← hMdef, climbStep, hsub]
      exact hL₂'.mono_mem m₄
  | true =>
    rw [hsub] at hfl₄'
    simp only [↓reduceIte] at hfl₄'
    wram_exec [hfl₄', y₄zero, y₄one, y₄kk]
    refine ⟨by unfold iterTime; omega, ⟨fun q hq h5 h7 h9 h10 h13 h14 => ?_, by wram_simp [y₄fr]; omega,
      by wram_simp [y₄fr]; exact hFend, fun a ha => by wram_simp; rw [m₄F a (by omega)]; exact hmem a ha,
      ?_⟩, by wram_simp⟩
    · have n1 : q ≠ t := Fin.ne_of_val_ne h9
      have n2 : q ≠ kk := Fin.ne_of_val_ne h7
      wram_simp
      exact hkeep₄ q hq h5 h7 h9 h10 h13 h14
    · wram_simp [y₄fr, y₄pM]
      rw [hstep, ← hMdef, climbStep, hsub]
      exact (hM.mono_mem m₄F).mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The climb on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, lists
`gG`, `H`, `ys` (degree `N`, `PermListAt`) at `pG`, `pH`, `pY` below the frontier `f`, and
`f + alloc C N |H| |ys|` fitting a word, the program leaves in `res` the address of
`climb O gG H ys` (`PermListAt`; possibly `H` itself), within `time C N |gG| |H| |ys|`
instructions. The frontier ends in `[f, f + alloc C N |H| |ys|]`; memory below `f` and the inputs
are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {N f : ℕ}
    {gG H ys : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hH : PermListAt w x.mem (x.regs pH) H f)
    (hY : PermListAt w x.mem (x.regs pY) ys f) (hfit : Fits w (f + alloc C N H.length ys.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N gG.length H.length ys.length) ∧
      PermListAt w y.mem (y.regs res) (climb O gG H ys) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N H.length ys.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pG = x.regs pG ∧ y.regs pH = x.regs pH ∧
      y.regs pY = x.regs pY ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hYlen := hY.2.1
  have f0 : Fits w 1 := fits_one (by omega)
  have flen : Fits w ys.length := hfit.of_le (by have := hY.1; omega)
  unfold program
  wram_exec [hYlen]
  refine WP.name fun y₀ hy₀ => ?_
  have hk₀ : y₀.regs kk = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv C w y₀ gG H ys f (iterAlloc H.length ys.length) x.mem (y₀.regs kk) y₀ := by
    rw [hk₀]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, by subst hy₀; wram_simp [hf]; omega,
      by subst hy₀; wram_simp [hf]; omega,
      fun a _ => by subst hy₀; rfl, ?_⟩
    rw [List.take_zero]
    subst hy₀
    wram_simp [hf]
    exact hH
  have y₀len : y₀.regs len = ys.length := by subst hy₀; wram_simp
  obtain ⟨y₁, hz₁, hI₁, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := len) (body := body C) (w := w)
      (Inv C w y₀ gG H ys f (iterAlloc H.length ys.length) x.mem)
      (fun y hy => (hy.keep len (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)).trans y₀len)
      (body_step C hw (by subst hy₀; wram_simp) (by subst hy₀; wram_simp)
        (by subst hy₀; wram_simp [hbeta]) (by subst hy₀; wram_simp [hhalf])
        (by subst hy₀; wram_simp; exact hG) (by subst hy₀; wram_simp; exact hY)
        (hfit.of_le (by unfold alloc; omega)))
      (by omega) hI₀
  rw [hk₀, Nat.sub_zero] at hz₁
  refine WP.of_execWithin hz₁ ?_
  have hg := hI₁.gens
  rw [List.take_length] at hg
  have back : ∀ q : Fin (16 + bk C), q.val < 6 → q.val ≠ 5 → y₁.regs q = x.regs q := by
    intro q hq h5
    rw [hI₁.keep q (by omega) h5 (by omega) (by omega) (by omega) (by omega) (by omega)]
    have e0 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have e1 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    have e2 : q ≠ len := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have e3 : q ≠ pM := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
    have e4 : q ≠ kk := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    subst hy₀; wram_simp
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hg, by wram_simp; exact hI₁.fr_lo,
    by wram_simp; have := hI₁.fr_hi; unfold alloc; omega,
    fun a ha => by wram_simp; rw [hI₁.mem_lt a ha],
    by wram_simp [back pG (by simp) (by simp)], by wram_simp [back pH (by simp) (by simp)],
    by wram_simp [back pY (by simp) (by simp)], by wram_simp [back beta (by simp) (by simp), hbeta],
    by wram_simp [back half (by simp) (by simp), hhalf]⟩

/-- **The climb on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f : ℕ}
    {gG H ys : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hG : PermListAt w x.mem (x.regs (gr pG)) gG f) (hH : PermListAt w x.mem (x.regs (gr pH)) H f)
    (hY : PermListAt w x.mem (x.regs (gr pY)) ys f)
    (hfit : Fits w (f + alloc C N H.length ys.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N gG.length H.length ys.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (climb O gG H ys) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C N H.length ys.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pG) = x.regs (gr pG) ∧
      y.regs (gr pH) = x.regs (gr pH) ∧ y.regs (gr pY) = x.regs (gr pY) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hbeta hhalf hG hH hY hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end ClimbW

end ShortestVectorLIP.WordRAM.KL90W
