import ShortestVectorLIP.WordRAM.KL90.RepW4

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the elements of a small group

`ElementsW`: the capped enumeration `(actOrbitCap eqRel S [1] K K).map Prod.fst` of the elements of
`⟨S⟩` (left multiplication, equality test `permEqCode`), which is `elementsList S K` when
`|⟨S⟩| ≤ K` (`elementsCap_eq`). The brute-force branch of the search of
`Algorithm/KL90/RepSearch.lean` uses it with `K = 80 p³`. No result of the paper is proved here.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90 PairStabW

/-- **The capped enumeration of the elements** of `⟨S⟩`: the points of
`actOrbitCap eqRel S [1] K K`. -/
def elemsCap {N : ℕ} (S : List (Equiv.Perm (Fin N))) (K : ℕ) : List (Equiv.Perm (Fin N)) :=
  (actOrbitCap (eqRel (X := Equiv.Perm (Fin N))) S [1] K K).map Prod.fst

/-- It is `elementsList S K` when `|⟨S⟩| ≤ K`. -/
theorem elemsCap_eq (O : MembershipOracle) {N : ℕ} (S : List (Equiv.Perm (Fin N))) {K : ℕ}
    (h : PermGroup.order O S ≤ K) : elemsCap S K = elementsList S K :=
  elementsCap_eq O S h

/-- It has at most `max 1 (K (|S| + 1))` entries. -/
theorem length_elemsCap_le {N : ℕ} (S : List (Equiv.Perm (Fin N))) (K : ℕ) :
    (elemsCap S K).length ≤ max 1 (K * (S.length + 1)) := by
  rw [elemsCap, List.length_map]
  exact length_actOrbitCap_le _ S [1] K K

namespace ElementsW

/-- The bank size of the orbit enumeration. -/
abbrev ob : ℕ := 52 + ActOrbitW.bk elemActCode permEqCode + 3

/-- The size of the shared bank. -/
abbrev bk : ℕ := ob

/-- The bank of `ActOrbitFW`: register `j` is register `16 + j`. -/
def obank (j : Fin ob) : Fin (16 + bk) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

/-- The bank of `PermOne` and `PtsOfW`: register `j` is register `16 + j`. -/
def ubank (j : Fin 12) : Fin (16 + bk) :=
  ⟨16 + j.val, by have := j.2; unfold bk ob; omega⟩

theorem obank_injective : obank.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [obank] at this; exact Fin.ext (by omega)

theorem ubank_injective : ubank.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ubank] at this; exact Fin.ext (by omega)

theorem obank_ne (j : Fin ob) (i : Fin (16 + bk)) (hi : i.val < 16) :
    obank j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [obank] at this; omega

theorem ubank_ne (j : Fin 12) (i : Fin (16 + bk)) (hi : i.val < 16) :
    ubank j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ubank] at this; omega

section Regs

/-- Input: the generators `S` (`PermListAt`; preserved). -/
abbrev pS : Fin (16 + bk) := ⟨0, by omega⟩
/-- Unused (the context of the equality test is empty). -/
abbrev pH : Fin (16 + bk) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (16 + bk) := ⟨2, by omega⟩
/-- Input: the fuel and cap `K` (preserved). -/
abbrev kf : Fin (16 + bk) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + bk) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + bk) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + bk) := ⟨6, by omega⟩
/-- Output: the address of the points. -/
abbrev res : Fin (16 + bk) := ⟨7, by omega⟩
/-- The address of the identity. -/
abbrev p1 : Fin (16 + bk) := ⟨8, by omega⟩
/-- The address of the orbit list. -/
abbrev t : Fin (16 + bk) := ⟨9, by omega⟩

/-- Bank register `PtsOfW.pL`. -/
abbrev lL : Fin (16 + bk) := ⟨16, by unfold bk ob; omega⟩
/-- Bank register `PtsOfW.frontier`. -/
abbrev lFr : Fin (16 + bk) := ⟨17, by unfold bk ob; omega⟩
/-- Bank register `PtsOfW.res`, `PermOne.frontier`. -/
abbrev lRes : Fin (16 + bk) := ⟨18, by unfold bk ob; omega⟩
/-- Bank register `PermOne.res`. -/
abbrev qRes : Fin (16 + bk) := ⟨19, by unfold bk ob; omega⟩
/-- Bank register `PermOne.n`. -/
abbrev qN : Fin (16 + bk) := ⟨20, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.pS`. -/
abbrev oS : Fin (16 + bk) := ⟨36, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.px0`. -/
abbrev oX : Fin (16 + bk) := ⟨37, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.pc`. -/
abbrev oC : Fin (16 + bk) := ⟨38, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.nn`. -/
abbrev oN : Fin (16 + bk) := ⟨39, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.beta`. -/
abbrev oBeta : Fin (16 + bk) := ⟨40, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.half`. -/
abbrev oHalf : Fin (16 + bk) := ⟨41, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.frontier`. -/
abbrev oFr : Fin (16 + bk) := ⟨42, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.res`. -/
abbrev oRes : Fin (16 + bk) := ⟨43, by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.fl`. -/
abbrev oFl : Fin (16 + bk) :=
  ⟨16 + (52 + ActOrbitW.bk elemActCode permEqCode), by unfold bk ob; omega⟩
/-- Bank register `ActOrbitFW.cp`. -/
abbrev oCp : Fin (16 + bk) :=
  ⟨16 + (52 + ActOrbitW.bk elemActCode permEqCode + 2), by unfold bk ob; omega⟩

end Regs

/-- `PermOne` in its bank. -/
def oneCode : Code .standard (16 + bk) := PermOne.program.rename ubank

/-- `ActOrbitFW` in its bank. -/
def orbCode : Code .standard (16 + bk) :=
  (ActOrbitFW.program elemActCode permEqCode).rename obank

/-- `PtsOfW` in its bank. -/
def ptsCode : Code .standard (16 + bk) := PtsOfW.program.rename ubank

/-- **The capped enumeration of the elements** (`elemsCap S K`): the identity (`PermOne`), the
enumeration (`ActOrbitFW` with fuel and cap `K`) and its points (`PtsOfW`). -/
def program : Code .standard (16 + bk) := ram[
  lRes ← frontier; qN ← nn; ⟪oneCode⟫; p1 ← qRes; frontier ← lRes;
  oS ← pS; oX ← p1; oC ← pS; oN ← nn; oBeta ← beta; oHalf ← half; oFr ← frontier; oFl ← kf;
  oCp ← kf; ⟪orbCode⟫; t ← oRes; frontier ← oFr;
  lL ← t; lFr ← frontier; ⟪ptsCode⟫; res ← lRes; frontier ← lFr ]

/-- The bound on the number of points: `max 1 (K (s + 1))` for `s` generators. -/
def lenB (s K : ℕ) : ℕ := max 1 (K * (s + 1))

/-- The instruction bound for degree `N`, `s = |S|` and `K`. -/
def time (N s K : ℕ) : ℕ :=
  PermOne.time N + ActOrbitFW.time elemActCode permEqCode N s 0 0 (lenB s K) +
    PtsOfW.time (lenB s K) + 30

/-- The cells used. -/
def alloc (N s K : ℕ) : ℕ :=
  PermOne.alloc N + ActOrbitFW.alloc elemActCode permEqCode N 0 0 (lenB s K) +
    PtsOfW.alloc (lenB s K)

set_option maxHeartbeats 4000000 in
/-- **The capped enumeration of the elements on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, generators `S` (degree `N`, `PermListAt`) at `pS` below the frontier `f`, `N` in `nn`, `K`
in `kf`, and `f + alloc N |S| K` fitting a word, the program leaves in `res` the address of
`elemsCap S K` (`PermListAt`), within `time N |S| K` instructions.
The frontier ends in `[f, f + alloc N |S| K]`; memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk)) {N f K : ℕ}
    {S : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hnn : x.regs nn = N)
    (hkf : x.regs kf = K) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + alloc N S.length K)) :
    ∃ y, ExecWithin w program x y (time N S.length K) ∧
      PermListAt w y.mem (y.regs res) (elemsCap S K) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N S.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧
      y.regs nn = N ∧ y.regs kf = K ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set ℓ := lenB S.length K with hℓ
  have hal : alloc N S.length K = PermOne.alloc N +
      ActOrbitFW.alloc elemActCode permEqCode N 0 0 ℓ + PtsOfW.alloc ℓ := rfl
  have hlen := length_actIterCap_le (fun g h => g * h) (fun g x => (smul_eq_mul g x).symm)
    eqRel S (1 : Equiv.Perm (Fin N)) K K
  unfold program
  wram_exec [hf, hnn]
  -- the identity
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermOne.exec (y₁.comap ubank) (N := N) (f := f)
      (by show y₁.regs lRes = f; subst hy₁; wram_simp)
      (by show y₁.regs qN = N; subst hy₁; wram_simp)
      (hfit.of_le (by omega)))
    renamed (ubank_injective) with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (16 + bk), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => ubank_ne k q hq
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs lRes = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs qRes = f := hres₂
  have hP₂' : PermAt w y₂.mem f (1 : Equiv.Perm (Fin N)) F₁ := by rw [← hF₁]; exact hP₂
  have hF₁hi : F₁ ≤ f + PermOne.alloc N := by rw [← hF₁]; exact hfr₂
  have hF₁lo : f < F₁ := by have := hP₂'.1; omega
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have back₂ : ∀ q : Fin (16 + bk), q.val < 16 → q.val ≠ 8 → y₂.regs q = x.regs q := by
    intro q hq _
    rw [k₂ q hq]
    have e0 : q ≠ lRes := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e1 : q ≠ qN := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    subst hy₁; wram_simp
  have y₂S := back₂ pS (by simp) (by simp)
  have y₂nn : y₂.regs nn = N := by rw [back₂ nn (by simp) (by simp), hnn]
  have y₂kf : y₂.regs kf = K := by rw [back₂ kf (by simp) (by simp), hkf]
  have y₂beta : y₂.regs beta = radix w := by rw [back₂ beta (by simp) (by simp), hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [back₂ half (by simp) (by simp), hhalf]
  wram_exec [hres₂', hF₁, y₂S, y₂nn, y₂kf, y₂beta, y₂half]
  -- the orbit enumeration
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (ActOrbitFW.exec elemActCode permEqCode hw (y₃.comap obank) (N := N) (f := F₁)
      (S := S) (c := ()) (x₀ := (1 : Equiv.Perm (Fin N))) (fuel := K) (cap := K) (ℓ := ℓ)
      (by show y₃.regs oFr = F₁; subst hy₃; wram_simp)
      (by show y₃.regs oN = N; subst hy₃; wram_simp)
      (by show y₃.regs oBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs oHalf = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs oFl = K; subst hy₃; wram_simp)
      (by show y₃.regs oCp = K; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs oS) S F₁; subst hy₃; wram_simp
          exact (hS.mono_mem m₂).mono (by omega))
      (by show PermAt w y₃.mem (y₃.regs oX) 1 F₁; subst hy₃; wram_simp; exact hP₂')
      trivial
      hlen
      (hfit.of_le (by show F₁ + ActOrbitFW.alloc elemActCode permEqCode N 0 0 ℓ ≤ _
                      omega)))
    renamed (obank_injective) with y₄ ⟨⟨hL₄, hlo₄, hfr₄, hmem₄, -, -, -, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (16 + bk), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => obank_ne k q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs oFr = v := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ v, y₄.regs oRes = v := ⟨_, rfl⟩
  set L := actIterCap (fun g h => g * h) eqRel S K K [((1 : Equiv.Perm (Fin N)), [])]
    with hLdef
  have hL₄' : ActListAt permRep w y₄.mem Lp S L F₂ := by rw [← hLp, ← hF₂]; exact hL₄
  have hF₂lo : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₄
  have hF₂hi : F₂ ≤ F₁ + ActOrbitFW.alloc elemActCode permEqCode N 0 0 ℓ := by
    rw [← hF₂]; exact hfr₄
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), em₃, m₂ a ha]
  have back₄ : ∀ q : Fin (16 + bk), q.val < 16 → q.val ≠ 8 → q.val ≠ 6 →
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
      show q.val ≠ 16 + (52 + ActOrbitW.bk elemActCode permEqCode); omega)
    have e10 : q ≠ oCp := Fin.ne_of_val_ne (by
      show q.val ≠ 16 + (52 + ActOrbitW.bk elemActCode permEqCode + 2); omega)
    subst hy₃; wram_simp
    exact back₂ q hq h8
  have hLlen : L.length ≤ ℓ := hlen
  wram_exec [hLp, hF₂]
  -- the points
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (PtsOfW.exec (R := permRep) (y₅.comap ubank) (f := F₂) (S := S) (L := L)
      (by show y₅.regs lFr = F₂; subst hy₅; wram_simp)
      (by show ActListAt permRep w y₅.mem (y₅.regs lL) S L F₂; subst hy₅; wram_simp; exact hL₄')
      (hfit.of_le (by
        have : PtsOfW.alloc L.length ≤ PtsOfW.alloc ℓ := by unfold PtsOfW.alloc; omega
        show F₂ + PtsOfW.alloc L.length ≤ _
        omega)))
    renamed (ubank_injective) with y₆ ⟨⟨hres₆, hpts₆, hfr₆, hmem₆, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin (16 + bk), q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => ubank_ne k q hq
  have hres₆' : y₆.regs lRes = F₂ := hres₆
  have hfr₆' : y₆.regs lFr = F₂ + PtsOfW.alloc L.length := hfr₆
  have hpts₆' : PermListAt w y₆.mem F₂ (elemsCap S K) (F₂ + PtsOfW.alloc L.length) := by
    rw [elemsCap, actOrbitCap_eq_map (fun g h => g * h) (fun g x => (smul_eq_mul g x).symm)
      eqRel S 1 K K, List.map_map, ← hfr₆']
    exact hpts₆
  have back₆ : ∀ q : Fin (16 + bk), q.val < 16 → q.val ≠ 8 → q.val ≠ 6 → q.val ≠ 9 →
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
  have e1 : ActOrbitFW.time elemActCode permEqCode N S.length (unitCtxRep.size (N := N) ())
      (permRep.size (1 : Equiv.Perm (Fin N))) ℓ =
      ActOrbitFW.time elemActCode permEqCode N S.length 0 0 (lenB S.length K) := rfl
  have e2 : PtsOfW.time ℓ = PtsOfW.time (lenB S.length K) := rfl
  wram_exec [hres₆', hfr₆']
  refine ⟨by unfold time; omega, by wram_simp; exact hpts₆', by wram_simp; omega,
    by wram_simp; rw [hal]; omega,
    fun a ha => by wram_simp; rw [hmem₆ a (by omega), em₅, m₄ a ha],
    by wram_simp [back₆ pS (by simp) (by simp) (by simp) (by simp)],
    by wram_simp [back₆ nn (by simp) (by simp) (by simp) (by simp), hnn],
    by wram_simp [back₆ kf (by simp) (by simp) (by simp) (by simp), hkf],
    by wram_simp [back₆ beta (by simp) (by simp) (by simp) (by simp), hbeta],
    by wram_simp [back₆ half (by simp) (by simp) (by simp) (by simp), hhalf]⟩

/-- **The capped enumeration of the elements on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin (16 + bk) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f K : ℕ}
    {S : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = N)
    (hkf : x.regs (gr kf) = K) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hS : PermListAt w x.mem (x.regs (gr pS)) S f)
    (hfit : Fits w (f + alloc N S.length K)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time N S.length K) ∧
      PermListAt w y.mem (y.regs (gr res)) (elemsCap S K) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc N S.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧
      y.regs (gr nn) = N ∧ y.regs (gr kf) = K ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hnn hkf hbeta hhalf hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end ElementsW

end ShortestVectorLIP.WordRAM.KL90W
