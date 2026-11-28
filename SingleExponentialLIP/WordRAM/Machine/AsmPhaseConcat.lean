import SingleExponentialLIP.WordRAM.Machine.AsmPhase3

/-!
# Lemma 18 on the word RAM: the contract of the concatenation

Continuation of `AsmPhase3.lean` (the phases of the assembly of Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the
paper is proved here.

**`ConcatW.exec`**: the program `ConcatW.program cO` (`1 ≤ cO ≤ 2`) writes the concatenation
`ls.flatten` of a list of pieces (`ArrAt (arrRep (vecRep k) 2) 1`) as `ArrAt (vecRep k) cO`, the
second header cell holding the value of `dimv` for `cO = 2`, within
`ConcatW.time |ls| |ls.flatten|` instructions, in the shape `CitedRun` (`pa`, `dimv` preserved): the
loop over the pieces (`ConcatW.outer_exec`), the header, and the array from the chain
(`DichotomyW.ChainToArray`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

namespace ConcatW

set_option maxHeartbeats 4000000 in
/-- **The concatenation on the word RAM.** For `w ≥ 2`, `1 ≤ cO ≤ 2` and a list of pieces `ls` at
`pa` (`ArrAt (arrRep (vecRep k) 2) 1`) below the frontier `f`, with
`f + time |ls| |ls.flatten|` fitting a word, the program leaves at `res` the concatenation
`ls.flatten` (`ArrAt (vecRep k) cO`, sharing the vectors of the pieces), with the value of `dimv`
in the cell `res + 1` if `cO = 2`, within `time |ls| |ls.flatten|` instructions; in the shape
`CitedRun` (`pa`, `dimv` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) {k : ℕ} (x : Data 30) (cO : ℕ) (hcO : 1 ≤ cO) (hcO2 : cO ≤ 2)
    {ls : List (List (Vec k))} {f : ℕ} (hf : x.regs frontier = f)
    (hl : ArrAt (arrRep (vecRep k) 2) 1 w x.mem (x.regs pa) ls f)
    (hfit : Fits w (f + time ls.length ls.flatten.length)) :
    CitedRun w (program cO) x frontier [pa, dimv] f (time ls.length ls.flatten.length) fun y =>
      ArrAt (vecRep k) cO w y.mem (y.regs res) ls.flatten (y.regs frontier) ∧
        (cO = 2 → y.mem (y.regs res + 1) = x.regs dimv) := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  have hl' := hl
  rw [hPA] at hl'
  obtain ⟨hl0, hl1, hl2, -⟩ := hl'
  have htm : time ls.length ls.flatten.length =
      ls.length * (13 * ls.flatten.length + 10) + 10 * ls.flatten.length + 30 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := h1.of_le (by omega)
  have hcOf : Fits w cO := (fits_self w).of_le (by omega)
  unfold CitedRun program
  wram_exec [hPA, hl2]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : OInv w x cO ls f (x₀.regs ii) x₀ := by
    rw [hx₀i]
    unfold OInv
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun _ => 0, ?_, fun e he => ?_⟩
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp; rfl
    · wram_simp [hf]; rfl
    · wram_simp
    · wram_simp; trivial
    · exact absurd he (by simp)
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := ls.length) (body := outer) (OInv w x cO ls f) (fun y hy => hy.2.2.2.2.2.1)
    (outer_exec x hl (hfit.of_le (by omega))) (by omega) hI₀
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pa, g_dimv, g_oo, g_one, g_two, g_len, g_cnt, g_fr, g_mem₂, v, hcv, hent⟩ := hPy
  rw [List.take_length] at g_cnt g_fr hent
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hcv g_fr
  rw [g_cnt] at hcv
  have f₃ : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (F₂ + cO) := hfit.of_le (by omega)
  wram_exec [hF₂, g_one, g_oo, g_dimv]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : ∀ a < F₂, x₃.mem a = y₂.mem a := fun a ha => by subst hx₃; wram_simp
  have c₀ : x₃.mem F₂ = ls.flatten.length := by subst hx₃; wram_simp [g_cnt]
  have c₁ : x₃.mem (F₂ + 1) = x.regs dimv := by subst hx₃; wram_simp [g_dimv]
  have r₃ : ∀ q : Fin 30, 10 ≤ q.val → q ≠ res → q ≠ t → q ≠ frontier →
      x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ aHd := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aCnt := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have x₃res : x₃.regs res = F₂ := by subst hx₃; wram_simp [hF₂]
  have b₁ : x₃.regs (bZ DichotomyW.ChainToArray.hd) = y₂.regs hd := by subst hx₃; wram_simp
  have b₂ : x₃.regs (bZ DichotomyW.ChainToArray.cnt) = ls.flatten.length := by
    subst hx₃; wram_simp [g_cnt]
  have b₃ : x₃.regs (bZ DichotomyW.ChainToArray.frontier) = F₂ + cO := by
    subst hx₃; wram_simp [hF₂, g_oo]
  have hct : DichotomyW.ChainToArray.time ls.flatten.length = ls.flatten.length * 10 + 8 := rfl
  wram_call (DichotomyW.ChainToArray.exec (x₃.comap bZ) (v := v) (h := y₂.regs hd)
    (N := ls.flatten.length) (f := F₂ + cO) b₁ b₂ b₃
    ((hcv.mono_mem fun a ha => em₃ a ha).mono (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨-, hfr₃, hval₃, hmem₃⟩, hout₃⟩
  have hfr₃' : y₃.regs aFrontier = F₂ + cO + ls.flatten.length := hfr₃
  have k₃ : ∀ q : Fin 30, 10 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ hq)
  have hm₃ : ∀ a < F₂ + cO, y₃.mem a = x₃.mem a := hmem₃
  have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), em₃ a (by omega), g_mem₂ a ha]
  have y₃res : y₃.regs res = F₂ := by rw [k₃ res (by decide), x₃res]
  have hArr : ArrAt (vecRep k) cO w y₃.mem F₂ ls.flatten (F₂ + cO + ls.flatten.length) := by
    refine ⟨by omega, le_refl _, by rw [hm₃ F₂ (by omega), c₀], fun j hj => ?_⟩
    rw [hval₃ j hj]
    exact (vecRep k).mono ((vecRep k).mono_mem (hent j hj) hmx) (by omega)
  wram_exec [hfr₃']
  -- (a product fact stated earlier would be normalized away by the symbolic execution)
  have hB : ls.length * (13 * ls.flatten.length + 8 + 2) =
      ls.length * (13 * ls.flatten.length + 10) := by ring
  refine ⟨by omega, ⟨?_, fun h2 => ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
  · wram_simp; rw [y₃res]; exact hArr
  · wram_simp; rw [y₃res, hm₃ (F₂ + 1) (by omega), c₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · wram_simp
      rw [k₃ pa (by decide), r₃ pa (by decide) (by decide) (by decide) (by decide), g_pa]
    · wram_simp
      rw [k₃ dimv (by decide), r₃ dimv (by decide) (by decide) (by decide) (by decide), g_dimv]

end ConcatW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
