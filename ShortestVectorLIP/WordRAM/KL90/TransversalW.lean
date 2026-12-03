import ShortestVectorLIP.WordRAM.KL90.PartitionW2
import ShortestVectorLIP.WordRAM.KL90.PermFnW
import ShortestVectorLIP.Algorithm.KL90.Centralizer

/-!
# [KL90] stages W2–W3 on the word RAM: the transversal elements of an orbit partition

Word-RAM (Level W) refinement of the transversal elements `htr H ω` of `Algorithm/KL90/Centralizer.lean`
(an element of `⟨H⟩` mapping the representative `hrep H ω` of the orbit of `ω` to `ω`), used by the
conjugation action `χ` of Luk93, Prop. 7.3, and by the action of Luk93, Lemma 9.5, on the orbits of an
abelian normal subgroup. No result of the paper is proved here.

`htr H ω = SLP.eval H (transProg (orbitTransversal H (hrep H ω)) ω)`: the value of the program listed
with `ω` in the orbit list of `hrep H ω` (or `1` when `ω` is not listed). The orbit list of
`OrbitTransversalW` carries these values (`OrbitListAt`), so no program is evaluated here.

## The program `HtrW` (`20 + 47` registers: `pH 0, pl 1, nn 2, frontier 3, res 4, …`; the bank
`20, …` is shared by `OrbitTransversalW` and `PermOne`)

From `H` (`PermListAt`, degree `n`) and the labels `hrep H` (`FunAt`) it writes the list
`(List.finRange n).map (htr H)` (`PermListAt`) at `res = f`, entry by entry (`BuildW`): for the
point `ω`, the orbit list of `hrep H ω` at the frontier, a search of its first entry with the point
`ω` (`SInv`), and the address of that entry's value, or a fresh identity if there is none.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-- The transversal elements by index (`1` beyond the degree). -/
def htrF {n : ℕ} (H : List (Equiv.Perm (Fin n))) (k : ℕ) : Equiv.Perm (Fin n) :=
  if h : k < n then htr H ⟨k, h⟩ else 1

namespace HtrW

/-- The bank: register `j` is register `20 + j`. -/
def ob (j : Fin 47) : Fin 67 := ⟨20 + j.val, by omega⟩
/-- The bank of `PermOne` (the same cells). -/
def pb (j : Fin 12) : Fin 67 := ⟨20 + j.val, by omega⟩

/-- The bank of `BlockW` (the same cells). -/
def cb (j : Fin 16) : Fin 67 := ⟨20 + j.val, by omega⟩

theorem cb_injective : cb.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [cb] at this; exact Fin.ext (by omega)
theorem cb_ne (j : Fin 16) (i : Fin 67) (hi : i.val < 20) : cb j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [cb] at this; omega
theorem ob_injective : ob.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ob] at this; exact Fin.ext (by omega)
theorem pb_injective : pb.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pb] at this; exact Fin.ext (by omega)
theorem ob_ne (j : Fin 47) (i : Fin 67) (hi : i.val < 20) : ob j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ob] at this; omega
theorem pb_ne (j : Fin 12) (i : Fin 67) (hi : i.val < 20) : pb j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [pb] at this; omega

/-- Input: the generators `H` (kept). -/
abbrev pH : Fin 67 := 0
/-- Input: the labels `hrep H` (kept). -/
abbrev pl : Fin 67 := 1
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin 67 := 2
/-- The frontier. -/
abbrev frontier : Fin 67 := 3
/-- Output: the address of the list, the initial frontier. -/
abbrev res : Fin 67 := 4
/-- The point `ω` (the builder's index). -/
abbrev kk : Fin 67 := 5
/-- Scratch (the builder's). -/
abbrev t : Fin 67 := 6
/-- Address scratch. -/
abbrev u : Fin 67 := 7
/-- `1` once the point is found. -/
abbrev found : Fin 67 := 8
/-- The address of the value found. -/
abbrev pp : Fin 67 := 9
/-- Constant one. -/
abbrev one : Fin 67 := 10
/-- Constant zero. -/
abbrev zero : Fin 67 := 11
/-- Constant three. -/
abbrev three : Fin 67 := 12
/-- The length of the orbit list. -/
abbrev len : Fin 67 := 13
/-- The address of the orbit list. -/
abbrev pL : Fin 67 := 14
/-- The search index. -/
abbrev jj : Fin 67 := 15
/-- The address of the new entry. -/
abbrev out : Fin 67 := 16
/-- Constant two. -/
abbrev two : Fin 67 := 17
/-- The number `n` of entries. -/
abbrev lenT : Fin 67 := 18
/-- The representative `hrep H ω`. -/
abbrev bt : Fin 67 := 19
/-- Bank register `OrbitTransversalW.pg`. -/
abbrev opg : Fin 67 := 40
/-- Bank register `OrbitTransversalW.nn`. -/
abbrev onn : Fin 67 := 41
/-- Bank register `OrbitTransversalW.bp`. -/
abbrev obp : Fin 67 := 42
/-- Bank register `OrbitTransversalW.frontier`. -/
abbrev ofr : Fin 67 := 43
/-- Bank register `OrbitTransversalW.res`. -/
abbrev ores : Fin 67 := 44
/-- Bank register `PermOne.frontier`. -/
abbrev qfr : Fin 67 := 22
/-- Bank register `PermOne.res`. -/
abbrev qres : Fin 67 := 23
/-- Bank register `PermOne.n`. -/
abbrev qn : Fin 67 := 24
/-- Bank register `BlockW.pa`. -/
abbrev cpa : Fin 67 := 20
/-- Bank register `BlockW.sub`. -/
abbrev csub : Fin 67 := 33
/-- Bank register `BlockW.lim`. -/
abbrev clim : Fin 67 := 34

/-- One search step: is the point of the entry `jj` the point `kk`? Keep the first. -/
def sbody : Code .standard 67 := ram[
  u ← jj * three; u ← pL + u; u ← u + one; t ← *u;
  if t = kk then [ if found = zero then [ found ← one; u ← u + two; pp ← *u ] else [ t ← t ] ]
  else [ t ← t ]; jj ← jj + one ]

/-- The search over the orbit list. -/
def sloop : Code .standard 67 := .loop (.lt jj len) sbody

/-- **One entry**: `htr H ω` for `ω = kk`. -/
def step : Code .standard 67 := ram[
  bt ← pl + one; bt ← bt + kk; bt ← *bt;
  opg ← pH; onn ← nn; obp ← bt; ofr ← frontier;
  ⟪OrbitTransversalW.program.rename ob⟫; pL ← ores; frontier ← ofr;
  len ← *pL; jj ← #0; found ← #0; ⟪sloop⟫;
  if found = zero then [ qfr ← frontier; qn ← nn; ⟪PermOne.program.rename pb⟫; out ← qres;
    frontier ← qfr ]
  else [ cpa ← pp; csub ← zero; clim ← nn; qfr ← frontier; ⟪BlockW.restr.rename cb⟫;
    out ← qres; frontier ← qfr ] ]

/-- **The transversal elements** `(List.finRange n).map (htr H)`. -/
def program : Code .standard 67 := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; res ← frontier; lenT ← nn; *res ← lenT;
  t ← res + one; frontier ← t + lenT; kk ← #0; ⟪BuildW.loop step res kk t one out lenT⟫ ]

/-- The instruction bound of one entry for degree `n` and `h = |H|`. -/
def stepTime (n h : ℕ) : ℕ :=
  OrbitTransversalW.time n h + n * 16 + PermOne.time n + BlockW.restrTime n + 40

/-- The cells of one entry. -/
def stepAlloc (n : ℕ) : ℕ := OrbitTransversalW.alloc n + PermOne.alloc n + (n + 1)

/-- The instruction bound. -/
def time (n h : ℕ) : ℕ := n * (stepTime n h + 6) + 2 + 12

/-- The cells allocated. -/
def alloc (n : ℕ) : ℕ := 1 + n + n * stepAlloc n

/-- The search invariant after `j` entries of the orbit list at `Q` (memory `M`, point `ω`). -/
def SInv (M : ℕ → ℕ) (Q ω K : ℕ) (j : ℕ) (y : Data 67) : Prop :=
  y.regs pL = Q ∧ y.regs kk = ω ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧
    y.regs three = 3 ∧ y.regs len = K ∧ y.mem = M ∧
    ((y.regs found = 0 ∧ ∀ i < j, M (Q + 1 + 3 * i) ≠ ω) ∨
      (y.regs found = 1 ∧ ∃ i < j, M (Q + 1 + 3 * i) = ω ∧ (∀ i' < i, M (Q + 1 + 3 * i') ≠ ω) ∧
        y.regs pp = M (Q + 3 + 3 * i)))

theorem sbody_step {w : ℕ} {M : ℕ → ℕ} {Q ω K : ℕ} (hfit : Fits w (Q + 3 + 3 * K))
    (y : Data 67) (hy : SInv M Q ω K (y.regs jj) y) (hlt : y.regs jj < K) :
    ∃ z, ExecWithin w sbody y z 12 ∧ SInv M Q ω K (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hI⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hI hlt ⊢
  have f1 : Fits w (3 * j) := hfit.of_le (by omega)
  have f1' : Fits w (j * 3) := hfit.of_le (by omega)
  have f2 : Fits w (Q + j * 3) := hfit.of_le (by omega)
  have f3 : Fits w (Q + j * 3 + 1) := hfit.of_le (by omega)
  have f4 : Fits w (Q + j * 3 + 1 + 2) := hfit.of_le (by omega)
  have f5 : Fits w (j + 1) := hfit.of_le (by omega)
  have ea : Q + j * 3 + 1 = Q + 1 + 3 * j := by ring
  have eb : Q + j * 3 + 1 + 2 = Q + 3 + 3 * j := by ring
  have hsucc : ∀ P : ℕ → Prop, (∀ i < j + 1, P i) ↔ (∀ i < j, P i) ∧ P j :=
    fun P => Nat.forall_lt_succ_right
  by_cases hp : M (Q + 1 + 3 * j) = ω
  · rcases hI with ⟨hf0, hall⟩ | ⟨hf1, i, hi, hpi, hfirst, hpp⟩
    · -- first occurrence
      have hc : M (Q + j * 3 + 1) = ω := by rw [ea]; exact hp
      unfold sbody
      wram_exec [h0, h1, h2, h3, h4, h5, hm, hj, hf0, hc]
      refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
        by wram_simp [h4], by wram_simp [h5], by wram_simp [h6], by wram_simp [hm], ?_⟩,
        by wram_simp⟩
      right
      refine ⟨by wram_simp, j, by omega, hp, hall, ?_⟩
      wram_simp [hm]
      rw [eb]
    · -- already found
      have hc : M (Q + j * 3 + 1) = ω := by rw [ea]; exact hp
      unfold sbody
      wram_exec [h0, h1, h2, h3, h4, h5, hm, hj, hf1, hc]
      refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
        by wram_simp [h4], by wram_simp [h5], by wram_simp [h6], by wram_simp [hm], ?_⟩,
        by wram_simp⟩
      right
      exact ⟨by wram_simp [hf1], i, by omega, hpi, hfirst, by wram_simp [hpp]⟩
  · have hc : ¬M (Q + j * 3 + 1) = ω := by rw [ea]; exact hp
    unfold sbody
    wram_exec [h0, h1, h2, h3, h4, h5, hm, hj]
    refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [h4], by wram_simp [h5], by wram_simp [h6], by wram_simp [hm], ?_⟩,
      by wram_simp⟩
    rcases hI with ⟨hf0, hall⟩ | ⟨hf1, i, hi, hpi, hfirst, hpp⟩
    · left
      exact ⟨by wram_simp [hf0], (hsucc _).2 ⟨hall, hp⟩⟩
    · right
      exact ⟨by wram_simp [hf1], i, by omega, hpi, hfirst, by wram_simp [hpp]⟩

/-- The registers kept by the entries (besides the index `kk`). -/
def Keep (q : Fin 67) : Prop :=
  q = pH ∨ q = pl ∨ q = nn ∨ q = res ∨ q = one ∨ q = zero ∨ q = two ∨ q = three ∨ q = lenT

theorem keep_facts {q : Fin 67} (hq : Keep q ∨ q = kk) :
    q.val < 20 ∧ q ≠ frontier ∧ q ≠ t ∧ q ≠ u ∧ q ≠ found ∧ q ≠ pp ∧ q ≠ len ∧ q ≠ pL ∧
      q ≠ jj ∧ q ≠ out ∧ q ≠ bt ∧ sloop.Preserves q := by
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> decide

/-- **The transversal element by search**: the value listed with `ω` in the orbit list `L`, or `1`. -/
theorem transElt_of_find_some {n : ℕ} (H : List (Equiv.Perm (Fin n))) (L : List (Fin n × SLP))
    (ω : Fin n) {i : ℕ} (hi : i < L.length) (hp : L[i].1 = ω) (hfirst : ∀ i' (h : i' < i),
      (L[i']'(by omega)).1 ≠ ω) :
    PermGroup.transElt H L ω = SLP.eval H L[i].2 := by
  unfold PermGroup.transElt PermGroup.transProg
  have hf : L.find? (fun x => decide (x.1 = ω)) = some L[i] := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hp], i, hi, rfl, fun j hj => ?_⟩
    simp [hfirst j hj]
  rw [hf]
  rfl

/-- **No listed point**: the transversal element is `1`. -/
theorem transElt_of_find_none {n : ℕ} (H : List (Equiv.Perm (Fin n))) (L : List (Fin n × SLP))
    (ω : Fin n) (hno : ∀ i (h : i < L.length), L[i].1 ≠ ω) :
    PermGroup.transElt H L ω = 1 := by
  unfold PermGroup.transElt PermGroup.transProg
  have hf : L.find? (fun x => decide (x.1 = ω)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp [hno i hi]
  rw [hf]
  rfl

set_option maxHeartbeats 4000000 in
/-- **One entry** of `HtrW`. -/
theorem step_exec {w : ℕ} (y : Data 67) {n F₀ j : ℕ} {H : List (Equiv.Perm (Fin n))}
    (hj : j < n) (hkk : y.regs kk = j) (hfr : y.regs frontier = F₀) (hnn : y.regs nn = n)
    (h1 : y.regs one = 1) (h0 : y.regs zero = 0) (h2 : y.regs two = 2) (h3 : y.regs three = 3)
    (hH : PermListAt w y.mem (y.regs pH) H F₀) (hl : FunAt y.mem (y.regs pl) (orbitLabels H) F₀)
    (hfit : Fits w (F₀ + stepAlloc n)) :
    ∃ z, ExecWithin w step y z (stepTime n H.length) ∧
      (∀ q, Keep q ∨ q = kk → z.regs q = y.regs q) ∧
      F₀ ≤ z.regs out ∧ PermAt w z.mem (z.regs out) (htrF H j) (z.regs frontier) ∧
      F₀ ≤ z.regs frontier ∧ z.regs frontier ≤ F₀ + stepAlloc n ∧
      (∀ a < F₀, z.mem a = y.mem a) := by
  obtain ⟨hlF, hln, hlv⟩ := hl
  have hb : y.mem (y.regs pl + 1 + j) = (orbitLabels H ⟨j, hj⟩ : ℕ) := hlv ⟨j, hj⟩
  have hOA : 5 * n + 3 ≤ OrbitTransversalW.alloc n := by unfold OrbitTransversalW.alloc; omega
  have hSA : stepAlloc n = OrbitTransversalW.alloc n + PermOne.alloc n + (n + 1) := rfl
  have hPA : PermOne.alloc n = n + 1 := rfl
  have fpl : Fits w (y.regs pl + 1) := hfit.of_le (by omega)
  have fpl2 : Fits w (y.regs pl + 1 + j) := hfit.of_le (by omega)
  have htrj : htrF H j = PermGroup.transElt H
      (PermGroup.orbitTransversal H (orbitLabels H ⟨j, hj⟩)) ⟨j, hj⟩ := by
    unfold htrF; rw [dite_eq_left hj]; rfl
  unfold step
  wram_exec [h1, hkk, hb]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (OrbitTransversalW.exec (w := w) (y₁.comap ob) (N := n) (S := H)
      (β := orbitLabels H ⟨j, hj⟩) (f := F₀)
      (by show y₁.regs ofr = F₀; subst hy₁; wram_simp [hfr])
      (by show y₁.regs onn = n; subst hy₁; wram_simp [hnn])
      (by show y₁.regs obp = _; subst hy₁; wram_simp [h1, hkk, hb])
      (by show PermListAt w y₁.mem (y₁.regs opg) H F₀; subst hy₁; wram_simp; exact hH)
      (hfit.of_le (by omega)))
    renamed ob_injective with y₂ ⟨⟨hres₂, hL₂, -, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  set L := PermGroup.orbitTransversal H (orbitLabels H ⟨j, hj⟩) with hLdef
  have hLn : L.length ≤ n := PermGroup.length_orbitTransversal_le H _
  have k₂ : ∀ q : Fin 67, q.val < 20 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => ob_ne k q hq
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs ofr = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs ores = F₀ := hres₂
  have hL₂' : OrbitListAt w y₂.mem F₀ H L F₁ := by rw [← hF₁]; exact hL₂
  have hlo₂' : F₀ + 1 + 4 * n ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ F₀ + OrbitTransversalW.alloc n := by rw [← hF₁]; exact hhi₂
  have hK : y₂.mem F₀ = L.length := hL₂'.2.1
  wram_exec [hres₂', hF₁, hK]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have r₃ : ∀ q : Fin 67, q.val < 20 → q ≠ pL → q ≠ frontier → q ≠ len → q ≠ jj → q ≠ found →
      y₃.regs q = y₁.regs q := by
    intro q hq e1 e2 e3 e4 e5; rw [← k₂ q hq]; subst hy₃; wram_simp
  have r₁ : ∀ q : Fin 67, q.val < 20 → q ≠ bt → y₁.regs q = y.regs q := by
    intro q hq e
    have e1 : q ≠ opg := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
    have e2 : q ≠ onn := Fin.ne_of_val_ne (by show q.val ≠ 41; omega)
    have e3 : q ≠ obp := Fin.ne_of_val_ne (by show q.val ≠ 42; omega)
    have e4 : q ≠ ofr := Fin.ne_of_val_ne (by show q.val ≠ 43; omega)
    subst hy₁; wram_simp
  have hS₃ : SInv y₂.mem F₀ j L.length (y₃.regs jj) y₃ := by
    have hjj : y₃.regs jj = 0 := by subst hy₃; wram_simp
    rw [hjj]
    refine ⟨by subst hy₃; wram_simp, ?_, ?_, ?_, ?_, ?_, by subst hy₃; wram_simp, em₃, ?_⟩
    · rw [r₃ kk (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ kk (by simp) (by decide), hkk]
    · rw [r₃ one (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ one (by simp) (by decide), h1]
    · rw [r₃ zero (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ zero (by simp) (by decide), h0]
    · rw [r₃ two (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ two (by simp) (by decide), h2]
    · rw [r₃ three (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ three (by simp) (by decide), h3]
    · left
      exact ⟨by subst hy₃; wram_simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hjj₃ : y₃.regs jj = 0 := by subst hy₃; wram_simp
  obtain ⟨y₄, hz₄, hI₄, -⟩ :=
    ExecWithin.loop_count (index := jj) (limit := len) (body := sbody) (w := w)
      (SInv y₂.mem F₀ j L.length) (fun y hy => hy.2.2.2.2.2.2.1)
      (sbody_step (hfit.of_le (by omega))) (by omega) hS₃
  rw [hjj₃, Nat.sub_zero] at hz₄
  refine WP.of_execWithin hz₄ ?_
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, gm, gI⟩ := hI₄
  have fr₃ : y₃.regs frontier = F₁ := by subst hy₃; wram_simp [hF₁]
  have fr₄ : y₄.regs frontier = F₁ := (hz₄.regs_eq (by decide)).trans fr₃
  have nn₄ : y₄.regs nn = n := (hz₄.regs_eq (by decide)).trans
    ((r₃ nn (by simp) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((r₁ nn (by simp) (by decide)).trans hnn))
  have kp₄ : ∀ q, Keep q ∨ q = kk → y₄.regs q = y.regs q := by
    intro q hq
    obtain ⟨a1, a2, -, -, a5, -, a7, a8, a9, -, a11, a12⟩ := keep_facts hq
    exact (hz₄.regs_eq a12).trans ((r₃ q a1 a8 a2 a7 a9 a5).trans (r₁ q a1 a11))
  have m₄ : ∀ a < F₀, y₄.mem a = y.mem a := fun a ha => by
    rw [gm, hmem₂ a ha, em₁]
  have hLpt : ∀ i (h : i < L.length), y₂.mem (F₀ + 1 + 3 * i) = (L[i].1 : ℕ) :=
    fun i h => (hL₂'.2.2 i h).1
  rcases gI with ⟨hf0, hall⟩ | ⟨hf1, i, hi, hpi, hfirst, hpp⟩
  · -- no entry with the point: a fresh identity
    have hno : ∀ i (h : i < L.length), L[i].1 ≠ ⟨j, hj⟩ := fun i h e => by
      have := hall i h; rw [hLpt i h, e] at this; exact this rfl
    have hval : htrF H j = 1 := by rw [htrj]; exact transElt_of_find_none H L _ hno
    wram_exec [hf0, g3]
    refine WP.name fun y₅ hy₅ => ?_
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    wram_call (PermOne.exec (w := w) (y₅.comap pb) (N := n) (f := F₁)
        (by show y₅.regs qfr = F₁; subst hy₅; wram_simp [fr₄])
        (by show y₅.regs qn = n; subst hy₅; wram_simp [nn₄])
        (hfit.of_le (by omega)))
      renamed pb_injective with y₆ ⟨⟨hres₆, hP₆, hhi₆, hmem₆, -⟩, hout₆⟩
    have k₆ : ∀ q : Fin 67, q.val < 20 → y₆.regs q = y₅.regs q :=
      fun q hq => hout₆ q fun k => pb_ne k q hq
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₆.regs qfr = v := ⟨_, rfl⟩
    have hres₆' : y₆.regs qres = F₁ := hres₆
    have hP₆' : PermAt w y₆.mem F₁ (1 : Equiv.Perm (Fin n)) F₂ := by rw [← hF₂]; exact hP₆
    have hhi₆' : F₂ ≤ F₁ + PermOne.alloc n := by rw [← hF₂]; exact hhi₆
    have hlo₆ : F₁ + 1 + n ≤ F₂ := hP₆'.1
    wram_exec [hres₆', hF₂]
    refine ⟨by unfold stepTime; omega, ?_, by wram_simp; omega, ?_, by wram_simp; omega,
      by wram_simp; omega, fun a ha => ?_⟩
    · intro q hq
      obtain ⟨a1, a2, -, -, -, -, -, -, -, a10, -, -⟩ := keep_facts hq
      wram_simp
      rw [k₆ q a1]
      have e1 : q ≠ qfr := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
      have e2 : q ≠ qn := Fin.ne_of_val_ne (by show q.val ≠ 24; omega)
      subst hy₅; wram_simp
      exact kp₄ q hq
    · wram_simp
      rw [hval]
      exact hP₆'
    · wram_simp
      rw [hmem₆ a (by omega), em₅, m₄ a ha]
  · -- the first entry with the point: a fresh copy of its value
    have hpi' : L[i].1 = ⟨j, hj⟩ := Fin.ext (by rw [← hLpt i hi]; exact hpi)
    have hfirst' : ∀ i' (h : i' < i), (L[i']'(by omega)).1 ≠ ⟨j, hj⟩ := fun i' h e => by
      have := hfirst i' h; rw [hLpt i' (by omega), e] at this; exact this rfl
    have hval : htrF H j = SLP.eval H L[i].2 := by
      rw [htrj]; exact transElt_of_find_some H L _ hi hpi' hfirst'
    have hPi : PermAt w y₂.mem (y₂.mem (F₀ + 3 + 3 * i)) (SLP.eval H L[i].2) F₁ :=
      (hL₂'.2.2 i hi).2.2
    have hpp₄ : y₄.regs pp = y₂.mem (F₀ + 3 + 3 * i) := hpp
    wram_exec [hf1, g3, hpp₄, nn₄, fr₄]
    refine WP.name fun y₅ hy₅ => ?_
    have em₅ : y₅.mem = y₂.mem := by subst hy₅; exact gm
    wram_call (BlockW.restr_exec (w := w) (y₅.comap cb) (N := n) (K := n) (o := 0)
        (σ := SLP.eval H L[i].2) (τ := SLP.eval H L[i].2) (f := F₁)
        (by show y₅.regs qfr = F₁; subst hy₅; wram_simp [fr₄])
        (by show y₅.regs csub = 0; subst hy₅; wram_simp [g3])
        (by show y₅.regs clim = n; subst hy₅; wram_simp [nn₄])
        (by show PermAt w y₅.mem (y₅.regs cpa) _ F₁; rw [em₅]; subst hy₅; wram_simp [hpp₄]
            exact hPi)
        (by omega)
        (fun k => by
          show y₅.mem (y₅.regs cpa + 1 + 0 + k) = 0 + _
          rw [em₅]
          have e : y₅.regs cpa = y₂.mem (F₀ + 3 + 3 * i) := by subst hy₅; wram_simp [hpp₄]
          rw [e, Nat.add_zero, Nat.zero_add]
          exact hPi.2.2 k)
        (hfit.of_le (by omega)))
      renamed cb_injective with y₆ ⟨⟨hres₆, hP₆, hfr₆, hmem₆, -, -, -⟩, hout₆⟩
    have k₆ : ∀ q : Fin 67, q.val < 20 → y₆.regs q = y₅.regs q :=
      fun q hq => hout₆ q fun k => cb_ne k q hq
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₆.regs qfr = v := ⟨_, rfl⟩
    have hres₆' : y₆.regs qres = F₁ := hres₆
    have hP₆' : PermAt w y₆.mem F₁ (SLP.eval H L[i].2) F₂ := by rw [← hF₂]; exact hP₆
    have hfr₆' : F₂ = F₁ + (n + 1) := by rw [← hF₂]; exact hfr₆
    wram_exec [hres₆', hF₂]
    refine ⟨by unfold stepTime; omega, ?_, by wram_simp; omega, ?_, by wram_simp; omega,
      by wram_simp; omega, fun a ha => ?_⟩
    · intro q hq
      obtain ⟨a1, a2, -, -, -, -, -, -, -, a10, -, -⟩ := keep_facts hq
      wram_simp
      rw [k₆ q a1]
      have e1 : q ≠ qfr := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
      have e2 : q ≠ cpa := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
      have e3 : q ≠ csub := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
      have e4 : q ≠ clim := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
      subst hy₅; wram_simp
      exact kp₄ q hq
    · wram_simp
      rw [hval]
      exact hP₆'
    · wram_simp
      rw [hmem₆ a (by omega), em₅, hmem₂ a ha, em₁]

set_option maxHeartbeats 4000000 in
/-- **The transversal elements.** With `H` (`PermListAt`, degree `n` in `nn`) at `pH` and the
labels `orbitLabels H` (`FunAt`) at `pl`, below the frontier `f`, and `f + alloc n` fitting a word,
the program writes `(List.finRange n).map (htr H)` (`PermListAt`) at `res = f`, within
`time n |H|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 67) {n f : ℕ} {H : List (Equiv.Perm (Fin n))}
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hH : PermListAt w x.mem (x.regs pH) H f)
    (hl : FunAt x.mem (x.regs pl) (orbitLabels H) f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n H.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f ((List.finRange n).map (htr H)) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pH = x.regs pH ∧ y.regs pl = x.regs pl ∧ y.regs nn = n := by
  have hal : alloc n = 1 + n + n * stepAlloc n := rfl
  have f0 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have fn : Fits w n := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hnn]
  refine WP.name fun x₁ hx₁ => ?_
  have hres₁ : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have hone₁ : x₁.regs one = 1 := by subst hx₁; wram_simp
  have hlen₁ : x₁.regs lenT = n := by subst hx₁; wram_simp [hnn]
  have hkk₁ : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have hfr₁ : x₁.regs frontier = f + 1 + n := by subst hx₁; wram_simp [hf, hnn]
  have hhdr₁ : x₁.mem f = n := by subst hx₁; wram_simp [hf, hnn]
  have hm₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp [hf]
  have hpH₁ : x₁.regs pH = x.regs pH := by subst hx₁; wram_simp
  have hpl₁ : x₁.regs pl = x.regs pl := by subst hx₁; wram_simp
  have hnn₁ : x₁.regs nn = n := by subst hx₁; wram_simp [hnn]
  have hz₁ : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have h2₁ : x₁.regs two = 2 := by subst hx₁; wram_simp
  have h3₁ : x₁.regs three = 3 := by subst hx₁; wram_simp
  obtain ⟨z, hz, hI⟩ := BuildW.loop_exec (step := step) (res := res) (kk := kk) (t := t)
    (one := one) (out := out) (len := lenT) (frontier := frontier) (keep := Keep) x₁
    (N := n) (F := htrF H) (w := w) (f := f) (L := n) (A := stepAlloc n)
    (T := stepTime n H.length)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    (fun q hq => (keep_facts (Or.inl hq)).2.2.1)
    (fun q hq e => by subst e; rcases hq with h | h | h | h | h | h | h | h | h <;> cases h)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hres₁ hone₁ hlen₁ hkk₁ hfr₁ hhdr₁ (hfit.of_le (by omega))
    (fun j y hy hj => by
      have kq : ∀ q, Keep q → y.regs q = x₁.regs q := hy.keep_eq
      have hF₀ := hy.fr_lo
      have hF₀' := hy.fr_hi
      have hjA : (j + 1) * stepAlloc n ≤ n * stepAlloc n := Nat.mul_le_mul_right _ hj
      have hexp : (j + 1) * stepAlloc n = j * stepAlloc n + stepAlloc n := by ring
      obtain ⟨z, hz, hkz, hlo, hP, hflo, hfhi, hmz⟩ :=
        step_exec (w := w) y (n := n) (F₀ := y.regs frontier) (j := j) (H := H) hj hy.kk_eq rfl
          ((kq nn (Or.inr (Or.inr (Or.inl rfl)))).trans hnn₁)
          ((kq one (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hone₁)
          ((kq zero (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hz₁)
          ((kq two (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans h2₁)
          ((kq three (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
            |>.trans h3₁)
          (by rw [kq pH (Or.inl rfl), hpH₁]
              exact ((hH.mono_mem fun a ha => (hy.mem_lt a ha).trans (hm₁ a ha))).mono
                (by omega))
          (by rw [kq pl (Or.inr (Or.inl rfl)), hpl₁]
              exact ((hl.mono_mem fun a ha => (hy.mem_lt a ha).trans (hm₁ a ha))).mono
                (by omega))
          (hfit.of_le (by omega))
      exact ⟨z, hz, fun q hq => hkz q (Or.inl hq), (hkz kk (Or.inr rfl)).trans hy.kk_eq, hlo, hP,
        hfhi, hmz⟩)
  refine WP.of_execWithin hz ?_
  have hpl : PermListAt w z.mem f ((List.finRange n).map (htr H)) (z.regs frontier) :=
    hI.permListAt (by simp) (fun k hk => by
      simp only [List.getElem_map, List.getElem_finRange, htrF]
      rw [dite_eq_left (by simpa using hk)]
      rfl)
  refine ⟨by omega, ?_, hpl, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · rw [hI.keep_eq res (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hres₁]
  · have := hI.fr_hi; omega
  · rw [hI.mem_lt a ha, hm₁ a ha]
  · rw [hI.keep_eq pH (Or.inl rfl), hpH₁]
  · rw [hI.keep_eq pl (Or.inr (Or.inl rfl)), hpl₁]
  · rw [hI.keep_eq nn (Or.inr (Or.inr (Or.inl rfl))), hnn₁]

/-- **The transversal elements on renamed registers.** -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (gr : Fin 67 → Fin r) (hgr : gr.Injective) (x : Data r)
    {n f : ℕ}
    {H : List (Equiv.Perm (Fin n))} (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n)
    (hH : PermListAt w x.mem (x.regs (gr pH)) H f)
    (hl : FunAt x.mem (x.regs (gr pl)) (orbitLabels H) f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n H.length) ∧ y.regs (gr res) = f ∧
      PermListAt w y.mem f ((List.finRange n).map (htr H)) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (gr pH) = x.regs (gr pH) ∧ y.regs (gr pl) = x.regs (gr pl) ∧ y.regs (gr nn) = n ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hnn hH hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- `stepTime` is monotone. -/
theorem stepTime_mono {n h h' : ℕ} (hh : h ≤ h') : stepTime n h ≤ stepTime n h' := by
  unfold stepTime
  have : OrbitTransversalW.time n h ≤ OrbitTransversalW.time n h' := by
    unfold OrbitTransversalW.time
    have := Nat.mul_le_mul_right (49 * n + 111) (Nat.mul_le_mul_left n hh)
    omega
  omega

/-- `time` is monotone in the number of generators. -/
theorem time_mono {n h h' : ℕ} (hh : h ≤ h') : time n h ≤ time n h' := by
  unfold time
  have := Nat.mul_le_mul_left n (Nat.add_le_add_right (stepTime_mono (n := n) hh) 6)
  omega

end HtrW

end ShortestVectorLIP.WordRAM.KL90W
