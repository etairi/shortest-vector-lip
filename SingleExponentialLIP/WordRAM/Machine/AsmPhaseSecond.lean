import SingleExponentialLIP.WordRAM.Machine.AsmPhase

/-!
# Lemma 18 on the word RAM: the table of a second call

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.

The rows of the first calls are kept as a chain, most recent first (`AsmCoW.TblAt`); the second
call `asmCoSecondReq G fr T' tbl.reverse` reads them as the pair table `.src tbl.reverse`.

* `chainAt_of_asmTblAt`, `pairEntryAt_asmTblPtr`: a chain of rows is a `DichotomyW.ChainAt` of the
  row pointers, oldest first (as `Step4CoW.chainAt_of_tblAt` for Step 4).
* **`TblArrW`** (`TblArrW.exec`): the pair table `tbl.reverse` (`Step4CoW.PairTabAt`, an
  `ArrAt (pairEntryRep …) 1`) from the chain and its length: the header `[|tbl|]` and
  `DichotomyW.ChainToArray`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ} {w : ℕ} {m : ℕ → ℕ} {f : ℕ}

/-- **A chain of rows is a chain** (`DichotomyW.ChainAt`) of its row pointers. -/
theorem chainAt_of_asmTblAt :
    ∀ {p : ℕ} {tbl : AsmCoTable n n'}, AsmCoW.TblAt w m p tbl f →
      DichotomyW.ChainAt m tbl.length p (Step4CoW.tblPtr m p tbl) f
  | _, [], _ => trivial
  | p, e :: es, h => by
    obtain ⟨hp, -, hes⟩ := h
    refine ⟨hp, by rw [Step4CoW.tblPtr, ite_eq_left rfl], ?_⟩
    refine Step4CoW.chainAt_congr (chainAt_of_asmTblAt hes) fun e' he' => ?_
    rw [Step4CoW.tblPtr, ite_eq_right (Nat.ne_of_lt he')]

/-- **The row pointers of a chain of rows** point to the rows of the reversed table. -/
theorem pairEntryAt_asmTblPtr :
    ∀ {p : ℕ} {tbl : AsmCoTable n n'}, AsmCoW.TblAt w m p tbl f →
      ∀ (e : ℕ) (he : e < tbl.reverse.length),
        Step4CoW.PairEntryAt w m (Step4CoW.tblPtr m p tbl e) tbl.reverse[e] f
  | _, [], _, e, he => absurd he (by simp)
  | p, x :: es, h, e, he => by
    obtain ⟨hp, hx, hes⟩ := h
    rw [List.length_reverse, List.length_cons] at he
    by_cases hee : e = es.length
    · subst hee
      have hr : (x :: es).reverse[es.length]'(by simp) = x := by
        rw [List.getElem_reverse]
        simp
      rw [hr, Step4CoW.tblPtr, ite_eq_left rfl]
      exact hx
    · have hlt : e < es.length := by omega
      have hr : (x :: es).reverse[e]'(by simp; omega) = es.reverse[e]'(by simp; omega) := by
        simp only [List.reverse_cons]
        rw [List.getElem_append_left (by simp; omega)]
      rw [hr, Step4CoW.tblPtr, ite_eq_right hee]
      exact pairEntryAt_asmTblPtr hes e (by simp; omega)

namespace TblArrW

/-- Input: the chain of rows (preserved). -/
abbrev ptb : Fin 20 := 10
/-- Input: the number of rows (preserved). -/
abbrev pn : Fin 20 := 11
/-- The first free address. -/
abbrev frontier : Fin 20 := 12
/-- Output: the pair table. -/
abbrev res : Fin 20 := 13
/-- Constant one. -/
abbrev one : Fin 20 := 14
/-- Scratch. -/
abbrev t : Fin 20 := 15
/-- Bank register `ChainToArray.hd`. -/
abbrev aHd : Fin 20 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev aCnt : Fin 20 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev aFrontier : Fin 20 := 2

/-- The bank of `ChainToArray`. -/
abbrev bZ : Fin 10 → Fin 20 := natBank (by norm_num)

/-- **The pair table**: the header `[|tbl|]`, then the row pointers oldest first. -/
def program : Code .standard 20 := ram[
  one ← #1; res ← frontier; *res ← pn; t ← res + one; frontier ← t;
  aHd ← ptb; aCnt ← pn; aFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename bZ⟫;
  frontier ← aFrontier ]

/-- The instruction bound (also a bound on the cells). -/
def time (N : ℕ) : ℕ := 10 * N + 30

set_option maxHeartbeats 2000000 in
/-- **The pair table of the rows on the word RAM.** For a chain of rows `tbl` at `ptb`
(`AsmCoW.TblAt`, most recent first) below the frontier `f` and `|tbl|` in `pn`, with
`f + time |tbl|` fitting a word, the program writes the pair table `tbl.reverse`
(`ArrAt (pairEntryRep n n' n n) 1`, i.e. `Step4CoW.PairTabAt`) at `res = f`, within
`time |tbl|` instructions; in the shape `CitedRun` (`ptb`, `pn` preserved). -/
theorem exec (hw : 2 ≤ w) (x : Data 20) {tbl : AsmCoTable n n'} {f : ℕ}
    (hf : x.regs frontier = f) (htb : AsmCoW.TblAt w x.mem (x.regs ptb) tbl f)
    (hn : x.regs pn = tbl.length) (hfit : Fits w (f + time tbl.length)) :
    CitedRun w program x frontier [ptb, pn] f (time tbl.length) fun y =>
      ArrAt (pairEntryRep n n' n n) 1 w y.mem (y.regs res) tbl.reverse (y.regs frontier) ∧
        y.regs res = f := by
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  rw [hPT] at htb
  have hch := chainAt_of_asmTblAt htb
  have hent := pairEntryAt_asmTblPtr htb
  have htm : time tbl.length = 10 * tbl.length + 30 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hf, hn, hPT]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have c₀ : x₁.mem f = tbl.length := by subst hx₁; wram_simp
  have b₁ : x₁.regs (bZ DichotomyW.ChainToArray.hd) = PT := by subst hx₁; wram_simp
  have b₂ : x₁.regs (bZ DichotomyW.ChainToArray.cnt) = tbl.length := by subst hx₁; wram_simp
  have b₃ : x₁.regs (bZ DichotomyW.ChainToArray.frontier) = f + 1 := by subst hx₁; wram_simp
  have r₁ : ∀ q : Fin 20, 10 ≤ q.val → q ≠ res → q ≠ t → q ≠ frontier → q ≠ one →
      x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    have n₁ : q ≠ aHd := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aCnt := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁res : x₁.regs res = f := by subst hx₁; wram_simp
  have hct : DichotomyW.ChainToArray.time tbl.length = tbl.length * 10 + 8 := rfl
  wram_call (DichotomyW.ChainToArray.exec (x₁.comap bZ) (v := Step4CoW.tblPtr x.mem PT tbl)
    (h := PT) (N := tbl.length) (f := f + 1) b₁ b₂ b₃
    ((hch.mono_mem fun a ha => em₁ a ha).mono (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨-, hfr₁, hval₁, hmem₁⟩, hout₁⟩
  have hfr₁' : y₁.regs aFrontier = f + 1 + tbl.length := hfr₁
  have k₁ : ∀ q : Fin 20, 10 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ a < f + 1, y₁.mem a = x₁.mem a := hmem₁
  have hmx : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a (by omega), em₁ a ha]
  have hArr : ArrAt (pairEntryRep n n' n n) 1 w y₁.mem f tbl.reverse (f + 1 + tbl.length) := by
    refine ⟨by omega, by rw [List.length_reverse], by rw [hm₁ f (by omega), c₀,
      List.length_reverse], fun j hj => ?_⟩
    have hj' : j < tbl.length := by rw [List.length_reverse] at hj; exact hj
    rw [hval₁ j hj']
    exact (Step4CoW.PairEntryAt.mono_mem (hent j hj) hmx).mono (by omega)
  wram_exec [hfr₁']
  refine ⟨⟨?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
  · wram_simp; rw [k₁ res (by decide), x₁res]; exact hArr
  · wram_simp; rw [k₁ res (by decide), x₁res]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · wram_simp
      rw [k₁ ptb (by decide), r₁ ptb (by decide) (by decide) (by decide) (by decide) (by decide)]
    · wram_simp
      rw [k₁ pn (by decide), r₁ pn (by decide) (by decide) (by decide) (by decide) (by decide)]

end TblArrW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
