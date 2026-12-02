import ShortestVectorLIP.WordRAM.SW19.ToolHalf

/-!
# [SW19] on the word RAM: the canonical orbit `minOrbit` (M9, W1)

`Algorithm.SW19.minOrbit D A` (`Algorithm/SW19/Toolkit.lean`): for `D = (ρ, S)`, the orbit under
`Δ = ⟨S⟩` of `ρ⁻¹(m)`, where `m` is the smallest label of `ρ(A)` (the head of
`vertexList ρ(A)`), and `∅` for empty `A`. This file refines it on the word RAM. It proves no
numbered statement of [SW19] or of the paper.

* `OrbFillW` (61 registers; `PermInv` and `OrbitTransversalW` of `WordRAM/Groups/Orbit.lean` share
  the bank `14 + j`): from `D`, a label `m < N` and a zeroed flag array (`VSetAt` of `∅`) at `pout`,
  sets the flags of `orbitFinset S (ρ⁻¹ m)`: `ρ⁻¹` (`PermInv`), the orbit list
  (`OrbitTransversalW`), then a flag per orbit point. It writes below its initial frontier, but only
  the `N` flags of the given array (stated in `exec`).
* `MinOrbitW` (82 registers; `FinsetActW` and `OrbFillW` share the bank `21 + j`): the image
  `ρ(A)` (`FinsetActW`), the first label `m` of `ρ(A)` (a scan), the zeroed output array, then
  `OrbFillW` if `m` exists. `head?_vertexList_of_first`, `head?_vertexList_of_none` identify the
  scan's result with `(vertexList ρ(A)).head?`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

/-! ### Level F: the first label -/

namespace LiftRepF

variable {N : ℕ}

/-- The first vertex of `S` is the head of `vertexList S`. -/
theorem head?_vertexList_of_first {S : Finset (Fin N)} {m : ℕ} (hm : m < N)
    (hmS : (⟨m, hm⟩ : Fin N) ∈ S) (hbelow : ∀ j (hj : j < m), (⟨j, by omega⟩ : Fin N) ∉ S) :
    (vertexList S).head? = some ⟨m, hm⟩ := by
  have hsplit : List.finRange N =
      (List.finRange N).take m ++ (⟨m, hm⟩ : Fin N) :: (List.finRange N).drop (m + 1) := by
    conv_lhs => rw [← List.take_append_drop m (List.finRange N)]
    rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact hm),
      List.getElem_finRange]
    rfl
  have hnil : ((List.finRange N).take m).filter (fun v => decide (v ∈ S)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    have hvm : (v : ℕ) < m := by
      obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 hv
      rw [List.getElem_finRange] at e
      have e' := congrArg Fin.val e
      simp only [Fin.val_cast] at e'
      omega
    have := hbelow v hvm
    simpa using this
  rw [vertexList, hsplit, List.filter_append, hnil, List.nil_append,
    List.filter_cons_of_pos (by simpa using hmS)]
  rfl

/-- `vertexList S` is empty when no vertex lies in `S`. -/
theorem head?_vertexList_of_none {S : Finset (Fin N)} (hnone : ∀ v : Fin N, v ∉ S) :
    (vertexList S).head? = none := by
  have : vertexList S = [] := by
    rw [vertexList, List.filter_eq_nil_iff]
    intro v _
    simpa using hnone v
  rw [this]
  rfl

end LiftRepF

/-! ### `OrbFillW` -/

namespace OrbFillW

/-- Input: the address of `D` (`LCosetAt`; preserved). -/
abbrev pD : Fin 61 := 0
/-- Input: the label `m` (preserved). -/
abbrev mm : Fin 61 := 1
/-- Input: the address of the flag array (preserved). -/
abbrev pout : Fin 61 := 2
/-- The frontier. -/
abbrev frontier : Fin 61 := 3
/-- Constant one. -/
abbrev one : Fin 61 := 4
/-- Scratch. -/
abbrev t : Fin 61 := 5
/-- `ρ⁻¹ m`. -/
abbrev b : Fin 61 := 6
/-- The address of the orbit list. -/
abbrev q : Fin 61 := 7
/-- The entry index. -/
abbrev k : Fin 61 := 8
/-- The length of the orbit list. -/
abbrev len : Fin 61 := 9
/-- Address scratch. -/
abbrev ad : Fin 61 := 10
/-- The point of the current entry. -/
abbrev pt : Fin 61 := 11
/-- The address of `ρ⁻¹`. -/
abbrev di : Fin 61 := 12
/-- The degree `N`. -/
abbrev nreg : Fin 61 := 13

/-- The shared bank of `PermInv` and `OrbitTransversalW`: register `j` is register `14 + j`. -/
def obank {k : ℕ} (hk : k ≤ 47) (j : Fin k) : Fin 61 := ⟨14 + j.val, by have := j.2; omega⟩

/-- `PermInv` in the shared bank. -/
abbrev ibank : Fin 12 → Fin 61 := obank (by norm_num)
/-- `OrbitTransversalW` in the shared bank. -/
abbrev tbank : Fin 47 → Fin 61 := obank le_rfl

/-- Bank register `PermInv.pa`. -/
abbrev iPa : Fin 61 := ibank PermInv.pa
/-- Bank register `PermInv.frontier`. -/
abbrev iFr : Fin 61 := ibank PermInv.frontier
/-- Bank register `PermInv.res`. -/
abbrev iRes : Fin 61 := ibank PermInv.res
/-- Bank register `OrbitTransversalW.pg`. -/
abbrev oPg : Fin 61 := tbank OrbitTransversalW.pg
/-- Bank register `OrbitTransversalW.nn`. -/
abbrev oNn : Fin 61 := tbank OrbitTransversalW.nn
/-- Bank register `OrbitTransversalW.bp`. -/
abbrev oBp : Fin 61 := tbank OrbitTransversalW.bp
/-- Bank register `OrbitTransversalW.frontier`. -/
abbrev oFr : Fin 61 := tbank OrbitTransversalW.frontier
/-- Bank register `OrbitTransversalW.res`. -/
abbrev oRes : Fin 61 := tbank OrbitTransversalW.res

/-- `PermInv` in its bank. -/
def invCode : Code .standard 61 := PermInv.program.rename ibank
/-- `OrbitTransversalW` in its bank. -/
def orbCode : Code .standard 61 := OrbitTransversalW.program.rename tbank

theorem obank_injective {k : ℕ} (hk : k ≤ 47) : (obank hk).Injective := by
  intro a c e
  have := congrArg Fin.val e
  simp only [obank] at this
  exact Fin.ext (by omega)

theorem obank_ne {k : ℕ} (hk : k ≤ 47) (j : Fin k) (r : Fin 61) (hr : r.val < 14) :
    obank hk j ≠ r := by
  intro e
  have := congrArg Fin.val e
  simp only [obank] at this
  omega

/-- The entry `k`: the flag of its point. -/
def body : Code .standard 61 := ram[
  ad ← q + one; t ← k + k; t ← t + k; ad ← ad + t; pt ← *ad; ad ← pout + one; ad ← ad + pt;
  *ad ← one; k ← k + one ]

/-- All entries. -/
def loop : Code .standard 61 := .loop (.lt k len) body

/-- **The flags of the orbit of `ρ⁻¹ m`**: `ρ⁻¹`, the orbit list, the flags. -/
def program : Code .standard 61 := ram[
  one ← #1; nreg ← *pout; t ← pD + one; t ← *t;
  iPa ← t; iFr ← frontier; ⟪invCode⟫; di ← iRes; frontier ← iFr;
  t ← di + one; t ← t + mm; b ← *t; t ← one + one; t ← pD + t; t ← *t;
  oPg ← t; oNn ← nreg; oBp ← b; oFr ← frontier; ⟪orbCode⟫; q ← oRes; frontier ← oFr;
  len ← *q; k ← #0; ⟪loop⟫ ]

/-- The instruction bound for degree `N` and `s` generators. -/
def time (N s : ℕ) : ℕ := PermInv.time N + OrbitTransversalW.time N s + N * 11 + 40

/-- The cells allocated for degree `N`. -/
def alloc (N : ℕ) : ℕ := PermInv.alloc N + OrbitTransversalW.alloc N

/-- The invariant of the flag loop after `k₀` entries, from the memory `m₀` at its start. -/
def Inv (Q P : ℕ) {N : ℕ} (L : List (Fin N × SLP)) (m₀ : ℕ → ℕ) (k₀ : ℕ) (y : Data 61) : Prop :=
  y.regs q = Q ∧ y.regs pout = P ∧ y.regs one = 1 ∧ y.regs len = L.length ∧
    (∀ u : Fin N, y.mem (P + 1 + u) = if u ∈ (L.take k₀).map Prod.fst then 1 else 0) ∧
    ∀ a, ¬(P + 1 ≤ a ∧ a < P + 1 + N) → y.mem a = m₀ a

theorem step {w Q P N F : ℕ} {S : List (Equiv.Perm (Fin N))} {L : List (Fin N × SLP)}
    {m₀ : ℕ → ℕ} (hL : OrbitListAt w m₀ Q S L F) (hPQ : P + 1 + N ≤ Q) (hfit : Fits w F)
    (y : Data 61) (hy : Inv Q P L m₀ (y.regs k) y) (hlt : y.regs k < L.length) :
    ∃ z, ExecWithin w body y z 9 ∧ Inv Q P L m₀ (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨k₀, hk⟩ : ∃ k₀, y.regs k = k₀ := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yq, ypout, yone, ylen, hflags, hrest⟩ := hy
  obtain ⟨hLq, -, hLc⟩ := hL
  obtain ⟨hpt, -, -⟩ := hLc k₀ hlt
  have hpt' : y.mem (Q + 1 + (k₀ + k₀ + k₀)) = (L[k₀].1 : ℕ) := by
    rw [hrest _ (by omega), show Q + 1 + (k₀ + k₀ + k₀) = Q + 1 + 3 * k₀ by omega, hpt]
  have hptN := L[k₀].1.2
  have f1 : Fits w (Q + 1) := hfit.of_le (by omega)
  have f2 : Fits w (k₀ + k₀) := hfit.of_le (by omega)
  have f3 : Fits w (k₀ + k₀ + k₀) := hfit.of_le (by omega)
  have f4 : Fits w (Q + 1 + (k₀ + k₀ + k₀)) := hfit.of_le (by omega)
  have f5 : Fits w (P + 1) := hfit.of_le (by omega)
  have f6 : Fits w (P + 1 + (L[k₀].1 : ℕ)) := hfit.of_le (by omega)
  have f7 : Fits w (k₀ + 1) := hfit.of_le (by omega)
  have htake : (L.take (k₀ + 1)).map Prod.fst = (L.take k₀).map Prod.fst ++ [L[k₀].1] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append,
      List.map_singleton]
  unfold body
  wram_exec [yq, yone, hk, hpt', ypout]
  refine ⟨⟨by wram_simp [yq], by wram_simp [ypout], by wram_simp [yone], by wram_simp [ylen],
    fun u => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · rw [htake]
    by_cases hu : u = L[k₀].1
    · subst hu
      wram_simp
      rw [ite_eq_left (List.mem_append_right _ (List.mem_singleton_self _))]
    · have hne : P + 1 + (u : ℕ) ≠ P + 1 + (L[k₀].1 : ℕ) := by
        intro e; exact hu (Fin.ext (by omega))
      wram_simp [hne]
      rw [hflags u]
      by_cases hm : u ∈ (L.take k₀).map Prod.fst
      · rw [ite_eq_left hm, ite_eq_left (List.mem_append_left _ hm)]
      · rw [ite_eq_right hm, ite_eq_right (fun h' => by
          rcases List.mem_append.1 h' with h₁ | h₂
          · exact hm h₁
          · exact hu (List.mem_singleton.1 h₂))]
  · have hne : a ≠ P + 1 + (L[k₀].1 : ℕ) := by omega
    wram_simp [hne]
    exact hrest a ha

set_option maxHeartbeats 1000000 in
/-- **The flags of a canonical orbit on the word RAM.** With a labeling coset `D = (ρ, S)` at `pD`
(`LCosetAt`, degree `N`) below the frontier `f`, a label `m < N` in `mm`, a flag array at `P`
(`pout`) with `P + 1 + N ≤ f`, its length cell `N` and all flags `0`, and `f + alloc N` fitting a
word, the program sets the flags of `orbitFinset S (ρ⁻¹ m)` (and only those `N` cells below `f`
change), within `time N |S|` instructions. -/
theorem exec {w : ℕ} (x : Data 61) {N f mv P : ℕ} {D : LCoset N} (hm : mv < N)
    (hf : x.regs frontier = f) (hD : LCosetAt w x.mem (x.regs pD) D f) (hmm : x.regs mm = mv)
    (hP : x.regs pout = P) (hout : P + 1 + N ≤ f) (hPN : x.mem P = N)
    (hzero : ∀ u : Fin N, x.mem (P + 1 + u) = 0) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N D.2.length) ∧
      (∀ u : Fin N, y.mem (P + 1 + u) =
        if u ∈ orbitFinset D.2 (D.1⁻¹ ⟨mv, hm⟩) then 1 else 0) ∧
      (∀ a < f, ¬(P + 1 ≤ a ∧ a < P + 1 + N) → y.mem a = x.mem a) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧ y.regs pD = x.regs pD ∧
      y.regs pout = P := by
  obtain ⟨Pd, hPd⟩ : ∃ p, x.regs pD = p := ⟨_, rfl⟩
  rw [hPd] at hD
  obtain ⟨hDf, -, hDρ, hDS⟩ := hD
  have hal : alloc N = PermInv.alloc N + OrbitTransversalW.alloc N := rfl
  have hIA : PermInv.alloc N = N + 1 := rfl
  have hOA := OrbitTransversalW.alloc_eq N
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have fPd : Fits w (Pd + 1) := hfit.of_le (by omega)
  have fPd2 : Fits w (Pd + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hPN, hPd, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (PermInv.exec (z₁.comap ibank) (σ := D.1) (f := f)
      (by show z₁.regs iFr = f; subst hz₁; wram_simp)
      (by show PermAt w z₁.mem (z₁.regs iPa) D.1 f; rw [em₁]; subst hz₁; wram_simp; exact hDρ)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (obank_injective _) with u₁ ⟨⟨hres₁, hinv₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin 61, r.val < 14 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => obank_ne _ j r hr
  have hinv₁r : PermAt w u₁.mem f D.1⁻¹ (u₁.regs iFr) := hinv₁
  have hfr₁r : u₁.regs iFr ≤ f + PermInv.alloc N := hfr₁
  have hres₁r : u₁.regs iRes = f := hres₁
  have hF₁ : u₁.regs iFr = f + (N + 1) := by have := hinv₁r.1; rw [hIA] at hfr₁r; omega
  have hinv₁' : PermAt w u₁.mem f D.1⁻¹ (f + (N + 1)) := by rw [← hF₁]; exact hinv₁r
  have u₁low : ∀ a < f, u₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have u₁mm : u₁.regs mm = mv := by rw [k₁ mm (by decide)]; subst hz₁; wram_simp [hmm]
  have u₁pD : u₁.regs pD = Pd := by rw [k₁ pD (by decide)]; subst hz₁; wram_simp [hPd]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hz₁; wram_simp
  have u₁n : u₁.regs nreg = N := by rw [k₁ nreg (by decide)]; subst hz₁; wram_simp [hPN]
  have u₁pout : u₁.regs pout = P := by rw [k₁ pout (by decide)]; subst hz₁; wram_simp [hP]
  have hbv : u₁.mem (f + 1 + mv) = ((D.1⁻¹ ⟨mv, hm⟩ : Fin N) : ℕ) := hinv₁'.2.2 ⟨mv, hm⟩
  have rS : u₁.mem (Pd + 2) = x.mem (Pd + 2) := u₁low _ (by omega)
  have f3 : Fits w (f + 1 + mv) := hfit.of_le (by omega)
  have f4 : Fits w (f + 1) := hfit.of_le (by omega)
  wram_exec [hres₁r, hF₁, u₁mm, hbv, u₁one, u₁pD, rS, u₁n]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (OrbitTransversalW.exec (z₂.comap tbank) (N := N) (S := D.2) (β := D.1⁻¹ ⟨mv, hm⟩)
      (f := f + (N + 1))
      (by show z₂.regs oFr = f + (N + 1); subst hz₂; wram_simp)
      (by show z₂.regs oNn = N; subst hz₂; wram_simp)
      (by show z₂.regs oBp = _; subst hz₂; wram_simp)
      (by show PermListAt w z₂.mem (z₂.regs oPg) D.2 (f + (N + 1)); rw [em₂]; subst hz₂;
          wram_simp; exact (hDS.mono_mem u₁low).mono (by omega))
      (hfit.of_le (by rw [hal]; omega)))
    renamed (obank_injective _) with u₂ ⟨⟨hres₂, horb₂, -, hlo₂, hhi₂, hmem₂, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin 61, r.val < 14 → u₂.regs r = z₂.regs r :=
    fun r hr => hframe₂ r fun j => obank_ne _ j r hr
  set L := PermGroup.orbitTransversal D.2 (D.1⁻¹ ⟨mv, hm⟩) with hLdef
  obtain ⟨F₂, hF₂⟩ : ∃ F, u₂.regs oFr = F := ⟨_, rfl⟩
  rw [hF₂] at horb₂ hlo₂ hhi₂
  have hLlen : u₂.mem (f + (N + 1)) = L.length := horb₂.2.1
  have u₂one : u₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hz₂; wram_simp [u₁one]
  have u₂pout : u₂.regs pout = P := by rw [k₂ pout (by decide)]; subst hz₂; wram_simp [u₁pout]
  have u₂pD : u₂.regs pD = Pd := by rw [k₂ pD (by decide)]; subst hz₂; wram_simp [u₁pD]
  have u₂low : ∀ a < f, u₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, u₁low a ha]
  wram_exec [hres₂, hF₂, hLlen]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃k : y₃.regs k = 0 := by subst hy₃; wram_simp
  have em₃ : y₃.mem = u₂.mem := by subst hy₃; rfl
  have hI₃ : Inv (f + (N + 1)) P L y₃.mem (y₃.regs k) y₃ := by
    rw [hy₃k]
    refine ⟨by subst hy₃; wram_simp, by subst hy₃; wram_simp [u₂pout],
      by subst hy₃; wram_simp [u₂one], by subst hy₃; wram_simp, fun u => ?_, fun a _ => rfl⟩
    rw [List.take_zero, List.map_nil, ite_eq_right (fun h' => List.not_mem_nil h'), em₃,
      u₂low _ (by omega), hzero u]
  have hL₃ : OrbitListAt w y₃.mem (f + (N + 1)) D.2 L F₂ := by rw [em₃]; exact horb₂
  obtain ⟨y₄, hy₄, ⟨-, y₄pout, -, -, hflags, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := len) (body := body) (N := L.length) (T := 9)
      (Inv (f + (N + 1)) P L y₃.mem) (fun z hz => hz.2.2.2.1)
      (step hL₃ (by omega) (hfit.of_le (by rw [hal]; omega))) (by omega) hI₃
  rw [hy₃k, Nat.sub_zero] at hy₄
  have y₄pD : y₄.regs pD = Pd := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [u₂pD]
  have y₄fr : y₄.regs frontier = F₂ := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp
  have hLN : L.length ≤ N := PermGroup.length_orbitTransversal_le _ _
  have hLt : L.length * (9 + 2) ≤ N * 11 := Nat.mul_le_mul_right 11 hLN
  refine WP.of_execWithin hy₄ ?_
  refine ⟨by unfold time; omega, fun u => ?_, fun a ha hout' => ?_, by rw [y₄fr]; omega,
    by rw [y₄fr, hal]; omega, by rw [y₄pD, hPd], y₄pout⟩
  · rw [hflags u, List.take_length, orbitFinset]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (List.mem_toFinset.2 h₁) h₂
    · exact absurd (List.mem_toFinset.1 h₂) h₁
    · rfl
  · rw [hrest a hout', em₃, u₂low a ha]

/-- `OrbFillW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 61 → Fin r') (hg : g.Injective) (x : Data r')
    {N f mv P : ℕ} {D : LCoset N} (hm : mv < N) (hf : x.regs (g frontier) = f)
    (hD : LCosetAt w x.mem (x.regs (g pD)) D f) (hmm : x.regs (g mm) = mv)
    (hP : x.regs (g pout) = P) (hout : P + 1 + N ≤ f) (hPN : x.mem P = N)
    (hzero : ∀ u : Fin N, x.mem (P + 1 + u) = 0) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N D.2.length) ∧
      (∀ u : Fin N, y.mem (P + 1 + u) =
        if u ∈ orbitFinset D.2 (D.1⁻¹ ⟨mv, hm⟩) then 1 else 0) ∧
      (∀ a < f, ¬(P + 1 ≤ a ∧ a < P + 1 + N) → y.mem a = x.mem a) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc N ∧
      y.regs (g pD) = x.regs (g pD) ∧ y.regs (g pout) = P ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hm hf hD hmm hP hout hPN hzero hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end OrbFillW

/-! ### `MinOrbitW` -/

namespace MinOrbitW

open LiftRepF

/-- Input: the address of `D` (`LCosetAt`; preserved). -/
abbrev pD : Fin 82 := 0
/-- Input: the address of `A` (`VSetAt`; preserved). -/
abbrev pA : Fin 82 := 1
/-- The frontier. -/
abbrev frontier : Fin 82 := 2
/-- Output: the address of `minOrbit D A` (`VSetAt`). -/
abbrev res : Fin 82 := 3
/-- The degree `N`. -/
abbrev n : Fin 82 := 4
/-- Constant one. -/
abbrev one : Fin 82 := 5
/-- Constant zero. -/
abbrev zero : Fin 82 := 6
/-- The label index. -/
abbrev i : Fin 82 := 7
/-- `1` once a label of `ρ(A)` is found. -/
abbrev found : Fin 82 := 8
/-- The first label of `ρ(A)`. -/
abbrev mm : Fin 82 := 9
/-- The address of the flags of `ρ(A)`. -/
abbrev sb : Fin 82 := 10
/-- A flag. -/
abbrev tt : Fin 82 := 11
/-- Address scratch. -/
abbrev ad : Fin 82 := 12
/-- The address of `ρ(A)`. -/
abbrev ap : Fin 82 := 13
/-- Scratch. -/
abbrev t : Fin 82 := 14
/-- `res + 1`. -/
abbrev dst : Fin 82 := 15

/-- The shared bank of `FinsetActW` and `OrbFillW`: register `j` is register `21 + j`. -/
def abank {k : ℕ} (hk : k ≤ 61) (j : Fin k) : Fin 82 := ⟨21 + j.val, by have := j.2; omega⟩

/-- `FinsetActW` in the shared bank. -/
abbrev fbank : Fin 12 → Fin 82 := abank (by norm_num)
/-- `OrbFillW` in the shared bank. -/
abbrev gbank : Fin 61 → Fin 82 := abank le_rfl

/-- Bank register `FinsetActW.pg`. -/
abbrev fPg : Fin 82 := fbank HalvingToolsW.FinsetActW.pg
/-- Bank register `FinsetActW.ps`. -/
abbrev fPs : Fin 82 := fbank HalvingToolsW.FinsetActW.ps
/-- Bank register `FinsetActW.frontier`. -/
abbrev fFr : Fin 82 := fbank HalvingToolsW.FinsetActW.frontier
/-- Bank register `FinsetActW.res`. -/
abbrev fRes : Fin 82 := fbank HalvingToolsW.FinsetActW.res
/-- Bank register `OrbFillW.pD`. -/
abbrev gPd : Fin 82 := gbank OrbFillW.pD
/-- Bank register `OrbFillW.mm`. -/
abbrev gMm : Fin 82 := gbank OrbFillW.mm
/-- Bank register `OrbFillW.pout`. -/
abbrev gPout : Fin 82 := gbank OrbFillW.pout
/-- Bank register `OrbFillW.frontier`. -/
abbrev gFr : Fin 82 := gbank OrbFillW.frontier

/-- `FinsetActW` in its bank. -/
def actCode : Code .standard 82 := HalvingToolsW.FinsetActW.program.rename fbank
/-- `OrbFillW` in its bank. -/
def fillCode : Code .standard 82 := OrbFillW.program.rename gbank

theorem abank_injective {k : ℕ} (hk : k ≤ 61) : (abank hk).Injective := by
  intro a c e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne {k : ℕ} (hk : k ≤ 61) (j : Fin k) (r : Fin 82) (hr : r.val < 21) :
    abank hk j ≠ r := by
  intro e
  have := congrArg Fin.val e
  simp only [abank] at this
  omega

/-- The label `i`: record it if it is the first label of `ρ(A)`. -/
def findBody : Code .standard 82 := ram[
  if found = zero then [ tt ← sb + i; tt ← *tt;
    if tt = one then [ found ← one; mm ← i ] else [ tt ← tt ] ] else [ tt ← tt ];
  i ← i + one ]

/-- All labels. -/
def findLoop : Code .standard 82 := .loop (.lt i n) findBody

/-- Zero the flag of `i`. -/
def zeroBody : Code .standard 82 := ram[ ad ← dst + i; *ad ← zero; i ← i + one ]

/-- All flags. -/
def zeroLoop : Code .standard 82 := .loop (.lt i n) zeroBody

/-- **`minOrbit D A`**: the image `ρ(A)`, its first label, the zeroed output, then the flags of the
orbit of `ρ⁻¹(m)` if there is a first label `m`. -/
def program : Code .standard 82 := ram[
  one ← #1; zero ← #0; n ← *pA; t ← pD + one; t ← *t;
  fPg ← t; fPs ← pA; fFr ← frontier; ⟪actCode⟫; ap ← fRes; frontier ← fFr;
  sb ← ap + one; found ← #0; mm ← #0; i ← #0; ⟪findLoop⟫;
  res ← frontier; *res ← n; dst ← res + one; i ← #0; ⟪zeroLoop⟫; t ← dst + n; frontier ← t;
  if found = one then [ gPd ← pD; gMm ← mm; gPout ← res; gFr ← frontier; ⟪fillCode⟫;
    frontier ← gFr ] else [ t ← t ] ]

/-- The instruction bound for degree `N` and `s` generators. -/
def time (N s : ℕ) : ℕ :=
  HalvingToolsW.FinsetActW.time N + 20 * N + OrbFillW.time N s + 40

/-- The cells allocated for degree `N`. -/
def alloc (N : ℕ) : ℕ := 2 * N + 2 + OrbFillW.alloc N

/-- The invariant of the search after `k` labels (`S = ρ(A)`, flags at `Q + 1`). -/
def FInv (Q N : ℕ) (S : Finset (Fin N)) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 82) : Prop :=
  y.regs sb = Q + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.mem = m₀ ∧
    ((y.regs found = 0 ∧ ∀ j (hj : j < k) (hN : j < N), (⟨j, hN⟩ : Fin N) ∉ S) ∨
      (y.regs found = 1 ∧ ∃ mv, ∃ hmN : mv < N, y.regs mm = mv ∧ mv < k ∧
        (⟨mv, hmN⟩ : Fin N) ∈ S ∧ ∀ j (hj : j < mv), (⟨j, by omega⟩ : Fin N) ∉ S))

theorem find_step {w Q N F : ℕ} {S : Finset (Fin N)} {m₀ : ℕ → ℕ}
    (hS : VSetAt w m₀ Q S F) (hfit : Fits w F) (y : Data 82) (hy : FInv Q N S m₀ (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w findBody y z 9 ∧ FInv Q N S m₀ (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨k₀, hk⟩ : ∃ k₀, y.regs i = k₀ := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ysb, yn, yone, yzero, ym, hst⟩ := hy
  have hSf := hS.1
  have hflag : y.mem (Q + 1 + k₀) = if (⟨k₀, hlt⟩ : Fin N) ∈ S then 1 else 0 := by
    rw [ym]; exact hS.2.2 ⟨k₀, hlt⟩
  have f1 : Fits w (Q + 1 + k₀) := hfit.of_le (by omega)
  have f2 : Fits w (k₀ + 1) := hfit.of_le (by omega)
  unfold findBody
  rcases hst with ⟨hf0, hnone⟩ | ⟨hf1, mv, hmN, hmv, hmk, hmS, hbelow⟩
  · by_cases hkS : (⟨k₀, hlt⟩ : Fin N) ∈ S
    · rw [ite_eq_left hkS] at hflag
      wram_exec [hf0, yzero, ysb, hk, hflag, yone]
      refine ⟨⟨by wram_simp [ysb], by wram_simp [yn], by wram_simp [yone], by wram_simp [yzero],
        ym, Or.inr ⟨by wram_simp [yone], k₀, hlt, by wram_simp, by omega, hkS,
        fun j hj => hnone j hj (by omega)⟩⟩, by wram_simp⟩
    · rw [ite_eq_right hkS] at hflag
      wram_exec [hf0, yzero, ysb, hk, hflag, yone]
      refine ⟨⟨by wram_simp [ysb], by wram_simp [yn], by wram_simp [yone], by wram_simp [yzero],
        ym, Or.inl ⟨by wram_simp [hf0], fun j hj hN => ?_⟩⟩, by wram_simp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hnone j hj hN
      · exact hkS
  · wram_exec [hf1, yzero, hk, yone]
    exact ⟨⟨by wram_simp [ysb], by wram_simp [yn], by wram_simp [yone], by wram_simp [yzero],
      ym, Or.inr ⟨by wram_simp [hf1], mv, hmN, by wram_simp [hmv], by omega, hmS, hbelow⟩⟩,
      by wram_simp⟩

/-- The invariant of the zeroing after `k` flags. -/
def ZInv (F N : ℕ) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 82) : Prop :=
  y.regs dst = F + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    (∀ u < k, y.mem (F + 1 + u) = 0) ∧ ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + k) → y.mem a = m₀ a

theorem zero_step {w F N : ℕ} {m₀ : ℕ → ℕ} (hfit : Fits w (F + 1 + N))
    (y : Data 82) (hy : ZInv F N m₀ (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w zeroBody y z 3 ∧ ZInv F N m₀ (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨k₀, hk⟩ : ∃ k₀, y.regs i = k₀ := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ydst, yn, yone, yzero, hdone, hrest⟩ := hy
  have f1 : Fits w (F + 1 + k₀) := hfit.of_le (by omega)
  have f2 : Fits w (k₀ + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => 0) hdone hrest
    (z := Function.update y.mem (F + 1 + k₀) 0) rfl
  unfold zeroBody
  wram_exec [ydst, hk, yzero, yone]
  refine ⟨⟨by wram_simp [ydst], by wram_simp [yn], by wram_simp [yone], by wram_simp [yzero],
    fun u hu => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; exact hc' u hu
  · wram_simp; exact hrest a (by omega)

set_option maxHeartbeats 2000000 in
/-- **The canonical orbit on the word RAM** (refines `minOrbit`). With a labeling coset `D` at
`pD` (`LCosetAt`) and a set of vertices `A` at `pA` (`VSetAt`), of degree `N`, below the frontier
`f`, and `f + alloc N` fitting a word, the program writes `minOrbit D A` (`VSetAt`) at the address
in `res` (at least `f`), within `time N |D.2|` instructions. The frontier ends in
`[f, f + alloc N]`; memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 82) {N f : ℕ} {D : LCoset N} {A : Finset (Fin N)}
    (hf : x.regs frontier = f) (hD : LCosetAt w x.mem (x.regs pD) D f)
    (hA : VSetAt w x.mem (x.regs pA) A f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N D.2.length) ∧ f ≤ y.regs res ∧
      VSetAt w y.mem (y.regs res) (minOrbit D A) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pD = x.regs pD ∧ y.regs pA = x.regs pA := by
  obtain ⟨Pd, hPd⟩ : ∃ p, x.regs pD = p := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ p, x.regs pA = p := ⟨_, rfl⟩
  rw [hPd] at hD
  rw [hPa] at hA
  have hD₀ := hD
  obtain ⟨hDf, -, hDρ, -⟩ := hD
  have hal : alloc N = 2 * N + 2 + OrbFillW.alloc N := rfl
  have hFA : HalvingToolsW.FinsetActW.alloc N = N + 1 := rfl
  have hAf := hA.1
  have hAN := hA.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fPd : Fits w (Pd + 1) := hfit.of_le (by omega)
  -- the image `ρ(A)`
  unfold program
  wram_exec [hPa, hAN, hPd, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (HalvingToolsW.FinsetActW.exec (z₁.comap fbank) (σ := D.1) (s := A) (f := f)
      (by show z₁.regs fFr = f; subst hz₁; wram_simp)
      (by show PermAt w z₁.mem (z₁.regs fPg) D.1 f; rw [em₁]; subst hz₁; wram_simp; exact hDρ)
      (by show HalvingToolsW.FinsetAt z₁.mem (z₁.regs fPs) A f; rw [em₁]; subst hz₁; wram_simp;
          exact hA)
      (hfit.of_le (by rw [hal, hFA]; omega)))
    renamed (abank_injective _) with u₁ ⟨⟨hres₁, himg₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin 82, r.val < 21 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun j => abank_ne _ j r hr
  rw [← map_toEmbedding_eq_image, hfr₁, hFA] at himg₁
  have hS₁ : VSetAt w u₁.mem f (A.map D.1.toEmbedding) (f + (N + 1)) := himg₁
  have u₁low : ∀ a < f, u₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have fF : Fits w (f + 1) := hfit.of_le (by omega)
  have u₁n : u₁.regs n = N := by rw [k₁ n (by decide)]; subst hz₁; wram_simp
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hz₁; wram_simp
  have u₁zero : u₁.regs zero = 0 := by rw [k₁ zero (by decide)]; subst hz₁; wram_simp
  wram_exec [hres₁, hfr₁, hFA, u₁one]
  refine WP.name fun y₂ hy₂ => ?_
  have hy₂i : y₂.regs i = 0 := by subst hy₂; wram_simp
  have em₂ : y₂.mem = u₁.mem := by subst hy₂; rfl
  have hF₂ : FInv f N (A.map D.1.toEmbedding) u₁.mem (y₂.regs i) y₂ := by
    rw [hy₂i]
    subst hy₂
    exact ⟨by wram_simp, by wram_simp [u₁n], by wram_simp [u₁one], by wram_simp [u₁zero], rfl,
      Or.inl ⟨by wram_simp, fun j hj => absurd hj (by omega)⟩⟩
  have hS₂ : VSetAt w u₁.mem f (A.map D.1.toEmbedding) (f + (N + 1)) := hS₁
  obtain ⟨y₃, hy₃, ⟨-, y₃n, y₃one, y₃zero, y₃m, hst⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := findBody) (N := N) (T := 9)
      (FInv f N (A.map D.1.toEmbedding) u₁.mem) (fun z hz => hz.2.1)
      (find_step hS₂ (hfit.of_le (by omega))) (by omega) hF₂
  rw [hy₂i, Nat.sub_zero] at hy₃
  have y₃fr : y₃.regs frontier = f + (N + 1) := by
    rw [hy₃.regs_eq (by decide)]; subst hy₂; wram_simp
  have y₃pD : y₃.regs pD = Pd := by
    rw [hy₃.regs_eq (by decide)]; subst hy₂; wram_simp
    rw [k₁ pD (by decide)]; subst hz₁; wram_simp [hPd]
  have y₃pA : y₃.regs pA = Pa := by
    rw [hy₃.regs_eq (by decide)]; subst hy₂; wram_simp
    rw [k₁ pA (by decide)]; subst hz₁; wram_simp [hPa]
  -- the zeroed output
  set F := f + (N + 1) with hFdef
  have fF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have fFN : Fits w (F + 1 + N) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₃ ?_
  wram_exec [y₃fr, y₃n, y₃one]
  refine WP.name fun y₄ hy₄ => ?_
  have hy₄i : y₄.regs i = 0 := by subst hy₄; wram_simp
  have hZ₄ : ZInv F N y₄.mem (y₄.regs i) y₄ := by
    rw [hy₄i]
    subst hy₄
    exact ⟨by wram_simp, by wram_simp [y₃n], by wram_simp [y₃one], by wram_simp [y₃zero],
      fun u hu => absurd hu (Nat.not_lt_zero _), fun a _ => rfl⟩
  obtain ⟨y₅, hy₅, ⟨y₅dst, y₅n, -, -, hzeros, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := zeroBody) (N := N) (T := 3)
      (ZInv F N y₄.mem) (fun z hz => hz.2.1) (zero_step fFN) (by omega) hZ₄
  rw [hy₄i, Nat.sub_zero] at hy₅
  have hm₄ : ∀ a, a ≠ F → y₄.mem a = u₁.mem a := by
    intro a ha; subst hy₄; rw [← y₃m]; wram_simp [ha]
  have hm₄F : y₄.mem F = N := by subst hy₄; wram_simp [y₃n]
  have y₅res : y₅.regs res = F := by
    rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp
  have y₅pD : y₅.regs pD = Pd := by
    rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp [y₃pD]
  have y₅pA : y₅.regs pA = Pa := by
    rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp [y₃pA]
  have y₅one : y₅.regs one = 1 := by
    rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp [y₃one]
  have y₅found : y₅.regs found = y₃.regs found := by
    rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp
  have y₅mm : y₅.regs mm = y₃.regs mm := by
    rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp
  have y₅low : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [hrest a (by omega), hm₄ a (by omega), u₁low a ha]
  have y₅D : LCosetAt w y₅.mem Pd D (F + 1 + N) := (hD₀.mono_mem y₅low).mono (by omega)
  have y₅F : y₅.mem F = N := by rw [hrest F (by omega), hm₄F]
  have hA' : ∀ v : Fin N, v ∈ A.map D.1.toEmbedding ↔ v ∈ A.map D.1.toEmbedding := fun _ => Iff.rfl
  refine WP.of_execWithin hy₅ ?_
  rcases hst with ⟨hf0, hnone⟩ | ⟨hf1, mv, hmN, hmv, -, hmS, hbelow⟩
  · -- `ρ(A)` is empty: the output stays zero
    have hnone' : ∀ v : Fin N, v ∉ A.map D.1.toEmbedding := fun v => hnone v v.2 v.2
    have hmin : minOrbit D A = ∅ := by
      rw [minOrbit, head?_vertexList_of_none hnone']
    rw [← y₅found] at hf0
    wram_exec [y₅dst, y₅n, hf0, y₅one]
    refine ⟨by unfold time; omega, by wram_simp [y₅res]; omega, ?_, by wram_simp; omega,
      by wram_simp; rw [hal]; omega, fun a ha => by wram_simp; exact y₅low a ha,
      by wram_simp [y₅pD]; exact hPd.symm, by wram_simp [y₅pA]; exact hPa.symm⟩
    wram_simp
    rw [y₅res, hmin]
    refine ⟨by omega, y₅F, fun u => ?_⟩
    rw [hzeros u u.2, ite_eq_right (Finset.notMem_empty u)]
  · -- the first label `m`: the flags of the orbit of `ρ⁻¹ m`
    have hhead : (vertexList (A.map D.1.toEmbedding)).head? = some ⟨mv, hmN⟩ :=
      head?_vertexList_of_first hmN hmS hbelow
    have hmin : minOrbit D A = orbitFinset D.2 (D.1⁻¹ ⟨mv, hmN⟩) := by
      rw [minOrbit, hhead]
    rw [← y₅found] at hf1
    rw [hmv] at y₅mm
    wram_exec [y₅dst, y₅n, hf1, y₅one, y₅pD, y₅mm, y₅res]
    refine WP.name fun z₆ hz₆ => ?_
    have em₆ : z₆.mem = y₅.mem := by subst hz₆; rfl
    have hOA : OrbFillW.alloc N ≤ alloc N - (2 * N + 2) := by rw [hal]; omega
    wram_call (OrbFillW.exec (z₆.comap gbank) (N := N) (f := F + 1 + N) (mv := mv)
        (P := F) (D := D) hmN
        (by show z₆.regs gFr = F + 1 + N; subst hz₆; wram_simp)
        (by show LCosetAt w z₆.mem (z₆.regs gPd) D (F + 1 + N); rw [em₆]; subst hz₆; wram_simp;
            exact y₅D)
        (by show z₆.regs gMm = mv; subst hz₆; wram_simp)
        (by show z₆.regs gPout = F; subst hz₆; wram_simp)
        le_rfl (by show z₆.mem F = N; rw [em₆]; exact y₅F)
        (fun u => by show z₆.mem (F + 1 + u) = 0; rw [em₆]; exact hzeros u u.2)
        (hfit.of_le (by rw [hal]; omega)))
      renamed (abank_injective _) with u₆ ⟨⟨hflags₆, hmem₆, hflo₆, hfhi₆, -, -⟩, hframe₆⟩
    have k₆ : ∀ r : Fin 82, r.val < 21 → u₆.regs r = z₆.regs r :=
      fun r hr => hframe₆ r fun j => abank_ne _ j r hr
    have u₆res : u₆.regs res = F := by rw [k₆ res (by decide)]; subst hz₆; wram_simp [y₅res]
    have u₆pD : u₆.regs pD = Pd := by rw [k₆ pD (by decide)]; subst hz₆; wram_simp [y₅pD]
    have u₆pA : u₆.regs pA = Pa := by rw [k₆ pA (by decide)]; subst hz₆; wram_simp [y₅pA]
    have hflo₆' : F + 1 + N ≤ u₆.regs gFr := hflo₆
    have hfhi₆' : u₆.regs gFr ≤ F + 1 + N + OrbFillW.alloc N := hfhi₆
    wram_exec
    refine ⟨by unfold time; omega, by wram_simp [u₆res]; omega, ?_, by wram_simp; omega,
      by wram_simp; rw [hal]; omega, fun a ha => ?_, by wram_simp [u₆pD]; exact hPd.symm,
      by wram_simp [u₆pA]; exact hPa.symm⟩
    · wram_simp
      rw [u₆res, hmin]
      refine ⟨by omega, by rw [hmem₆ F (by omega) (by omega), em₆, y₅F], fun u => ?_⟩
      exact hflags₆ u
    · wram_simp
      rw [hmem₆ a (by omega) (by omega), em₆, y₅low a ha]

/-- `MinOrbitW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 82 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {D : LCoset N} {A : Finset (Fin N)} (hf : x.regs (g frontier) = f)
    (hD : LCosetAt w x.mem (x.regs (g pD)) D f) (hA : VSetAt w x.mem (x.regs (g pA)) A f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N D.2.length) ∧ f ≤ y.regs (g res) ∧
      VSetAt w y.mem (y.regs (g res)) (minOrbit D A) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pD) = x.regs (g pD) ∧
      y.regs (g pA) = x.regs (g pA) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hD hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

theorem time_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : time N s ≤ time N' s' := by
  unfold time OrbFillW.time HalvingToolsW.FinsetActW.time PermInv.time OrbitTransversalW.time
  gcongr

theorem alloc_mono {N N' : ℕ} (hN : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc OrbFillW.alloc PermInv.alloc
  rw [OrbitTransversalW.alloc_eq, OrbitTransversalW.alloc_eq]
  gcongr

end MinOrbitW

end ShortestVectorLIP.WordRAM.SW19W
