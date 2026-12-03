import ShortestVectorLIP.WordRAM.KL90.ActionW2

/-!
# [KL90] stage W3 on the word RAM: the points of an orbit enumeration

The orbit enumerations of Lemma 9.3′ and Lemma 9.2 (`orbitPts eqRel S [x] n`, the pair orbits
`orbitPts (pairRel O T) T [(b₁, b₂)] (m m)`, and `elementsList S (n n)`) are short: at most the fuel
entries. `OrbitPtsW` runs kl-w1c's capped enumeration `ActOrbitFW` with the cap equal to the fuel
(one register `fc`), then `PtsOfW`, and leaves the list of points (`PtsAt`); when the enumeration
has at most `fc` entries this is `KL90.orbitPts (rel c) S [x₀] fc` (`map_fst_actIterCap_eq`). No
result of the paper is proved here.

## Main definitions and results

* `map_fst_actIterCap_eq` (Level F);
* `OrbitPtsW.program Ca Ce` (`32 + (52 + bk + 3)` registers: `pS 0, px0 1, pc 2, nn 3, beta 4,
  half 5, frontier 6, res 7, fc 8`, one shared bank at `32`), `OrbitPtsW.exec`,
  `OrbitPtsW.exec_rename`; bound `time Ca Ce N |S| cs s fc`, cells `alloc Ca Ce N cs s fc`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Level F -/

/-- **The points of the capped search are the orbit points** when the enumeration has at most
`cap` entries. -/
theorem map_fst_actIterCap_eq {N : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin N)) X]
    (act : Equiv.Perm (Fin N) → X → X) (hact : ∀ g x, act g x = g • x) (r : X → X → Bool)
    (S : List (Equiv.Perm (Fin N))) (x₀ : X) {fuel cap : ℕ}
    (hcap : (KL90.actOrbit r S [x₀] fuel).length ≤ cap) :
    (actIterCap act r S cap fuel [(x₀, [])]).map Prod.fst = KL90.orbitPts r S [x₀] fuel := by
  unfold KL90.orbitPts
  rw [← actOrbitCap_eq_of_le hcap, actOrbitCap_eq_map act hact, List.map_map]
  rfl

/-- The length of the capped search is that of the orbit enumeration, under the cap. -/
theorem length_actIterCap_eq {N : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin N)) X]
    (act : Equiv.Perm (Fin N) → X → X) (hact : ∀ g x, act g x = g • x) (r : X → X → Bool)
    (S : List (Equiv.Perm (Fin N))) (x₀ : X) {fuel cap : ℕ}
    (hcap : (KL90.actOrbit r S [x₀] fuel).length ≤ cap) :
    (actIterCap act r S cap fuel [(x₀, [])]).length = (KL90.actOrbit r S [x₀] fuel).length := by
  rw [← length_actOrbitCap_eq act hact, actOrbitCap_eq_of_le hcap]

namespace OrbitPtsW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}

/-! ### Registers -/

/-- The size of the bank (that of `ActOrbitFW`). -/
abbrev KB (Ca : ActCode R act) (Ce : EqvCode R RC rel) : ℕ := 52 + ActOrbitW.bk Ca Ce + 3

/-- The bank of `ActOrbitFW`: register `j` is register `32 + j`. -/
def ob (Ca : ActCode R act) (Ce : EqvCode R RC rel) (j : Fin (KB Ca Ce)) : Fin (32 + KB Ca Ce) :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank of `PtsOfW`: register `j` is register `32 + j`. -/
def pb (Ca : ActCode R act) (Ce : EqvCode R RC rel) (j : Fin 12) : Fin (32 + KB Ca Ce) :=
  ⟨32 + j.val, by have := j.2; unfold KB; omega⟩

theorem ob_injective (Ca : ActCode R act) (Ce : EqvCode R RC rel) : (ob Ca Ce).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ob] at this; exact Fin.ext (by omega)
theorem pb_injective (Ca : ActCode R act) (Ce : EqvCode R RC rel) : (pb Ca Ce).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pb] at this; exact Fin.ext (by omega)
theorem ob_ne (Ca : ActCode R act) (Ce : EqvCode R RC rel) (j : Fin (KB Ca Ce))
    (i : Fin (32 + KB Ca Ce)) (hi : i.val < 32) : ob Ca Ce j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ob] at this; omega
theorem pb_ne (Ca : ActCode R act) (Ce : EqvCode R RC rel) (j : Fin 12) (i : Fin (32 + KB Ca Ce))
    (hi : i.val < 32) : pb Ca Ce j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [pb] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the start point (kept). -/
abbrev px0 : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the context of the test (kept). -/
abbrev pc : Fin (32 + M) := ⟨2, by omega⟩
/-- Input: the degree (kept). -/
abbrev nn : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨6, by omega⟩
/-- Output: the list of points (`PtsAt`). -/
abbrev res : Fin (32 + M) := ⟨7, by omega⟩
/-- Input: the fuel, also the cap (kept). -/
abbrev fc : Fin (32 + M) := ⟨8, by omega⟩
/-- The orbit list. -/
abbrev pL : Fin (32 + M) := ⟨9, by omega⟩

end Regs

section BRegs

variable {Ca : ActCode R act} {Ce : EqvCode R RC rel}

/-- Bank register `ActOrbitFW.pS`. -/
abbrev aS : Fin (32 + KB Ca Ce) := ⟨52, by unfold KB; omega⟩
/-- Bank register `ActOrbitFW.px0`. -/
abbrev aX : Fin (32 + KB Ca Ce) := ⟨53, by unfold KB; omega⟩
/-- Bank register `ActOrbitFW.pc`. -/
abbrev aC : Fin (32 + KB Ca Ce) := ⟨54, by unfold KB; omega⟩
/-- Bank register `ActOrbitFW.nn`. -/
abbrev aN : Fin (32 + KB Ca Ce) := ⟨55, by unfold KB; omega⟩
/-- Bank register `ActOrbitFW.beta`. -/
abbrev aB : Fin (32 + KB Ca Ce) := ⟨56, by unfold KB; omega⟩
/-- Bank register `ActOrbitFW.half`. -/
abbrev aH : Fin (32 + KB Ca Ce) := ⟨57, by unfold KB; omega⟩
/-- Bank register `ActOrbitFW.frontier`. -/
abbrev aF : Fin (32 + KB Ca Ce) := ⟨58, by unfold KB; omega⟩
/-- Bank register `ActOrbitFW.res`. -/
abbrev aR : Fin (32 + KB Ca Ce) := ⟨59, by unfold KB; omega⟩
/-- Bank register `ActOrbitFW.fl`. -/
abbrev aFl : Fin (32 + KB Ca Ce) := ob Ca Ce ActOrbitFW.fl
/-- Bank register `ActOrbitFW.cp`. -/
abbrev aCp : Fin (32 + KB Ca Ce) := ob Ca Ce ActOrbitFW.cp
/-- Bank register `PtsOfW.pL`. -/
abbrev q0 : Fin (32 + KB Ca Ce) := ⟨32, by unfold KB; omega⟩
/-- Bank register `PtsOfW.frontier`. -/
abbrev q1 : Fin (32 + KB Ca Ce) := ⟨33, by unfold KB; omega⟩
/-- Bank register `PtsOfW.res`. -/
abbrev q2 : Fin (32 + KB Ca Ce) := ⟨34, by unfold KB; omega⟩

end BRegs

/-! ### The program -/

variable (Ca : ActCode R act) (Ce : EqvCode R RC rel)

/-- **The points of an orbit enumeration with fuel and cap `fc`.** -/
def program : Code .standard (32 + KB Ca Ce) := ram[
  aS ← pS; aX ← px0; aC ← pc; aN ← nn; aB ← beta; aH ← half; aF ← frontier; aFl ← fc; aCp ← fc;
  ⟪(ActOrbitFW.program Ca Ce).rename (ob Ca Ce)⟫; pL ← aR; frontier ← aF;
  q0 ← pL; q1 ← frontier; ⟪PtsOfW.program.rename (pb Ca Ce)⟫; res ← q2; frontier ← q1 ]

/-- The instruction bound, for degree `N`, `ns` generators, a context of size `cs`, points of
size `s` and the fuel `fc`. -/
def time (N ns cs s fc : ℕ) : ℕ := ActOrbitFW.time Ca Ce N ns cs s fc + PtsOfW.time fc + 30

/-- The cells allocated. -/
def alloc (N cs s fc : ℕ) : ℕ := ActOrbitFW.alloc Ca Ce N cs s fc + PtsOfW.alloc fc

set_option maxHeartbeats 8000000 in
/-- **The points of an orbit enumeration on the word RAM.** With `S` (`PermListAt`, degree `N` in
`nn`), the start point `x₀` and the context `c` at `pS`, `px0`, `pc` below the frontier `f`, the
fuel and cap `F` in `fc`, the capped search of at most `F` entries, `radix w` and `w / 2` in `beta`,
`half`, and `f + alloc` fitting a word, the program writes the points of
`actIterCap act (rel c) S F F [(x₀, [])]` (`PtsAt`) at the address in `res`, within `time`
instructions. Memory below `f` and the registers `0–5`, `fc` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB Ca Ce)) {N f F : ℕ}
    {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N} (hf : x.regs frontier = f)
    (hn : x.regs nn = N) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hF : x.regs fc = F) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hℓ : (actIterCap act (rel c) S F F [(x₀, [])]).length ≤ F)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) (R.size x₀) F)) :
    ∃ y, ExecWithin w (program Ca Ce) x y (time Ca Ce N S.length (RC.size c) (R.size x₀) F) ∧
      PtsAt R w y.mem (y.regs res) ((actIterCap act (rel c) S F F [(x₀, [])]).map Prod.fst)
        (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc Ca Ce N (RC.size c) (R.size x₀) F ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB Ca Ce), (q.val < 6 ∨ q = fc) → y.regs q = x.regs q := by
  have hOb := ob_injective Ca Ce
  have d1 : aFl (Ca := Ca) (Ce := Ce) ≠ aCp := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have dS : ∀ q : Fin (32 + KB Ca Ce), q.val < 52 + 32 → aFl (Ca := Ca) (Ce := Ce) ≠ q :=
    fun q hq e => by have := congrArg Fin.val e; simp [ob] at this; omega
  have dC : ∀ q : Fin (32 + KB Ca Ce), q.val < 52 + 32 → aCp (Ca := Ca) (Ce := Ce) ≠ q :=
    fun q hq e => by have := congrArg Fin.val e; simp [ob] at this; omega
  have e1 := dS aS (by simp); have e2 := dS aX (by simp); have e3 := dS aC (by simp)
  have e4 := dS aN (by simp); have e5 := dS aB (by simp); have e6 := dS aH (by simp)
  have e7 := dS aF (by simp)
  have e1' := dC aS (by simp); have e2' := dC aX (by simp); have e3' := dC aC (by simp)
  have e4' := dC aN (by simp); have e5' := dC aB (by simp); have e6' := dC aH (by simp)
  have e7' := dC aF (by simp)
  have hal : alloc Ca Ce N (RC.size c) (R.size x₀) F =
      ActOrbitFW.alloc Ca Ce N (RC.size c) (R.size x₀) F + PtsOfW.alloc F := rfl
  unfold program
  wram_exec [hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have s₁ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₁.regs q = x.regs q := by
    intro q hq
    have h1 : ∀ j, ob Ca Ce j ≠ q := fun j => ob_ne Ca Ce j q hq
    have n1 : q ≠ aS := Fin.ne_of_val_ne (by show q.val ≠ 52; omega)
    have n2 : q ≠ aX := Fin.ne_of_val_ne (by show q.val ≠ 53; omega)
    have n3 : q ≠ aC := Fin.ne_of_val_ne (by show q.val ≠ 54; omega)
    have n4 : q ≠ aN := Fin.ne_of_val_ne (by show q.val ≠ 55; omega)
    have n5 : q ≠ aB := Fin.ne_of_val_ne (by show q.val ≠ 56; omega)
    have n6 : q ≠ aH := Fin.ne_of_val_ne (by show q.val ≠ 57; omega)
    have n7 : q ≠ aF := Fin.ne_of_val_ne (by show q.val ≠ 58; omega)
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hL₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -, -, hframe₂⟩ :=
    ActOrbitFW.exec_rename Ca Ce (ob Ca Ce) hOb hw y₁ (N := N) (f := f) (S := S) (c := c) (x₀ := x₀)
      (fuel := F) (cap := F) (ℓ := F)
      (by show y₁.regs aF = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs aN = N; subst hy₁; wram_simp [hn])
      (by show y₁.regs aB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs aH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs aFl = F; subst hy₁; wram_simp)
      (by show y₁.regs aCp = F; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs aS) S f
          have e : y₁.regs aS = x.regs pS := by subst hy₁; wram_simp
          rw [em₁, e]; exact hS)
      (by show R.At w y₁.mem (y₁.regs aX) x₀ f
          have e : y₁.regs aX = x.regs px0 := by subst hy₁; wram_simp
          rw [em₁, e]; exact hx₀)
      (by show RC.At w y₁.mem (y₁.regs aC) c f
          have e : y₁.regs aC = x.regs pc := by subst hy₁; wram_simp
          rw [em₁, e]; exact hc)
      hℓ (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun j => ob_ne Ca Ce j q hq
  obtain ⟨PL, hPL⟩ : ∃ v, y₂.regs (ob Ca Ce ActOrbitFW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs (ob Ca Ce ActOrbitFW.frontier) = v := ⟨_, rfl⟩
  have hL₂' : ActListAt R w y₂.mem PL S (actIterCap act (rel c) S F F [(x₀, [])]) F₁ := by
    rw [← hPL, ← hF₁]; exact hL₂
  have hF₁lo : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hF₁hi : F₁ ≤ f + ActOrbitFW.alloc Ca Ce N (RC.size c) (R.size x₀) F := by
    rw [← hF₁]; exact hhi₂
  have hPL' : y₂.regs aR = PL := hPL
  have hF₁' : y₂.regs aF = F₁ := hF₁
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  wram_exec [hPL', hF₁']
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hlen := hℓ
  obtain ⟨y₄, hy₄, hres₄, hP₄, hfr₄, hmem₄, -, hframe₄⟩ :=
    PtsOfW.exec_rename (R := R) (pb Ca Ce) (pb_injective Ca Ce) y₃ (N := N) (f := F₁) (S := S)
      (L := actIterCap act (rel c) S F F [(x₀, [])])
      (by show y₃.regs q1 = F₁; subst hy₃; wram_simp)
      (by show ActListAt R w y₃.mem (y₃.regs q0) S _ F₁
          have e : y₃.regs q0 = PL := by subst hy₃; wram_simp
          rw [em₃, e]; exact hL₂')
      (hfit.of_le (by unfold PtsOfW.alloc at *; omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + KB Ca Ce), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun j => pb_ne Ca Ce j q hq
  have hres₄' : y₄.regs q2 = F₁ := hres₄
  have hfr₄' : y₄.regs q1 = F₁ + PtsOfW.alloc (actIterCap act (rel c) S F F [(x₀, [])]).length :=
    hfr₄
  have hPA : PtsOfW.alloc (actIterCap act (rel c) S F F [(x₀, [])]).length ≤ PtsOfW.alloc F := by
    unfold PtsOfW.alloc; omega
  have hPT : PtsOfW.time (actIterCap act (rel c) S F F [(x₀, [])]).length ≤ PtsOfW.time F := by
    unfold PtsOfW.time; omega
  have hP₄' : PtsAt R w y₄.mem F₁ ((actIterCap act (rel c) S F F [(x₀, [])]).map Prod.fst)
      (F₁ + PtsOfW.alloc (actIterCap act (rel c) S F F [(x₀, [])]).length) := by
    rw [← hfr₄']; exact hP₄
  wram_exec [hres₄', hfr₄']
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun q hq => ?_⟩
  · wram_simp; exact hP₄'
  · wram_simp; rw [hmem₄ a (by omega), em₃, m₂ a ha]
  · have hq' : q.val < 6 ∨ q.val = 8 := by
      rcases hq with h | rfl
      · exact Or.inl h
      · exact Or.inr rfl
    have n1 : q ≠ res := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have n2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have n3 : q ≠ pL := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have n4 : q ≠ q0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have n5 : q ≠ q1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    wram_simp
    rw [k₄ q (by omega)]
    subst hy₃; wram_simp
    rw [k₂ q (by omega), s₁ q (by omega)]

/-- **`OrbitPtsW` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin (32 + KB Ca Ce) → Fin r) (hg : g.Injective)
    (x : Data r) {N f F : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hF : x.regs (g fc) = F)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hx₀ : R.At w x.mem (x.regs (g px0)) x₀ f)
    (hc : RC.At w x.mem (x.regs (g pc)) c f)
    (hℓ : (actIterCap act (rel c) S F F [(x₀, [])]).length ≤ F)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) (R.size x₀) F)) :
    ∃ y, ExecWithin w ((program Ca Ce).rename g) x y
        (time Ca Ce N S.length (RC.size c) (R.size x₀) F) ∧
      PtsAt R w y.mem (y.regs (g res)) ((actIterCap act (rel c) S F F [(x₀, [])]).map Prod.fst)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ y.regs (g frontier) ≤ f + alloc Ca Ce N (RC.size c) (R.size x₀) F ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin (32 + KB Ca Ce), (q.val < 6 ∨ q = fc) → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec Ca Ce hw (x.comap g) hf hn hbeta hhalf hF hS hx₀ hc hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end OrbitPtsW

end ShortestVectorLIP.WordRAM.KL90W
