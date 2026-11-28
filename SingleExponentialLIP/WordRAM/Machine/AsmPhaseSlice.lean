import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet

/-!
# Lemma 18 on the word RAM: translation of vectors as an element routine

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.
The points of the pieces of a second call are concatenations of translated slices
(`asmSlicePts π₁ π₂ Y P a = (asmSlice π₁ π₂ Y a).flatMap fun c => P (a + c)`).

* **`AddElem`** (`addCode k`): the element routine of `fun a c => some (a + c)` (`VecAddW`), for
  `MapW`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW


/-! ### The translation as an element routine -/

namespace AddElem

/-- Input: the vector `a` (preserved). -/
abbrev pe : Fin 140 := 124
/-- Input: the vector `c` (preserved). -/
abbrev pin : Fin 140 := 125
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 140 := 126
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 140 := 127
/-- The first free address. -/
abbrev frontier : Fin 140 := 128
/-- Output: the vector `a + c`. -/
abbrev res : Fin 140 := 129
/-- Output: always `1`. -/
abbrev ok : Fin 140 := 130

/-- Bank register `VecAddW.pa`. -/
abbrev vPa : Fin 140 := 106
/-- Bank register `VecAddW.pz`. -/
abbrev vPz : Fin 140 := 107
/-- Bank register `VecAddW.beta`. -/
abbrev vBeta : Fin 140 := 108
/-- Bank register `VecAddW.half`. -/
abbrev vHalf : Fin 140 := 109
/-- Bank register `VecAddW.frontier`. -/
abbrev vFrontier : Fin 140 := 110
/-- Bank register `VecAddW.res`. -/
abbrev vRes : Fin 140 := 111

/-- The bank of `VecAddW`. -/
abbrev bV : Fin 124 → Fin 140 := natBank (by norm_num)

/-- **The element routine**: `a + c` (`VecAddW`). -/
def program : Code .standard 140 := ram[
  vPa ← pe; vPz ← pin; vBeta ← beta; vHalf ← half; vFrontier ← frontier;
  ⟪VecAddW.program.rename bV⟫;
  res ← vRes; frontier ← vFrontier; ok ← #1 ]

/-- The code data. -/
def data : ElemData := ⟨140, program, pe, pin, beta, half, frontier, res, ok⟩

/-- The instruction bound (also a bound on the cells). -/
def time {k : ℕ} (a c : Vec k) : ℕ := VecAddW.time a c + 10

set_option maxHeartbeats 2000000 in
/-- **The element routine of the translation.** For `w ≥ 2`, vectors `a` at `pe` and `c` at
`pin` (`VecAt`) below the frontier `f`, with `f + time a c` fitting a word, the program sets `ok`
to `1` and leaves `a + c` at `res` (`VecAt`), within `time a c` instructions; in the shape
`CitedRun` (`pe`, `pin`, `beta`, `half` preserved). -/
theorem exec {w : ℕ} (x : Data 140) {k : ℕ} {a c : Vec k} {f : ℕ} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (ha : VecAt w x.mem (x.regs pe) a f) (hc : VecAt w x.mem (x.regs pin) c f)
    (hfit : Fits w (f + time a c)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time a c) fun y =>
      y.regs ok = (if (some (a + c)).isSome then 1 else 0) ∧
        ∀ b, some (a + c) = some b → VecAt w y.mem (y.regs res) b (y.regs frontier) := by
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at ha
  rw [hPI] at hc
  have htm : time a c = VecAddW.time a c + 10 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  unfold CitedRun program
  wram_exec [hPE, hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have b₁ : x₁.regs (bV VecAddW.pa) = PE := by subst hx₁; wram_simp
  have b₂ : x₁.regs (bV VecAddW.pz) = PI := by subst hx₁; wram_simp
  have b₃ : x₁.regs (bV VecAddW.beta) = radix w := by subst hx₁; wram_simp
  have b₄ : x₁.regs (bV VecAddW.half) = w / 2 := by subst hx₁; wram_simp
  have b₅ : x₁.regs (bV VecAddW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 140, 124 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ vPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ vPz := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ vBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ vHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ vFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hA : VecAt w (x₁.comap bV).mem ((x₁.comap bV).regs VecAddW.pa) a f := by
    show VecAt w x₁.mem (x₁.regs (bV VecAddW.pa)) a f
    rw [b₁, em₁]; exact ha
  have hC : VecAt w (x₁.comap bV).mem ((x₁.comap bV).regs VecAddW.pz) c f := by
    show VecAt w x₁.mem (x₁.regs (bV VecAddW.pz)) c f
    rw [b₂, em₁]; exact hc
  wram_call ((VecAddW.exec hw (x₁.comap bV) (a := a) (z := c) (f := f) b₃ b₄ b₅ hA hC
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hR₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs vFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₁, hRR⟩ : ∃ p, y₁.regs vRes = p := ⟨_, rfl⟩
  have hR₁' : VecAt w y₁.mem R₁ (a + c) F₁ := by rw [← hRR, ← hF₁]; exact hR₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + VecAddW.time a c := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 140, 124 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  wram_exec [hRR, hF₁]
  refine ⟨⟨by wram_simp; simp, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun b hb => by wram_simp; exact hm₁ b hb, fun q hq => ?_⟩
  · have hb' : a + c = b := Option.some.inj hb
    subst hb'
    wram_simp
    exact hR₁'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals (wram_simp; rw [k₁ _ (by decide), g₁ _ (by decide)])

end AddElem

/-- **The translation as an element routine** (contract `ElemCode`), for every dimension. -/
def addCode (k : ℕ) :
    ElemCode AddElem.data (vecRep k) (vecRep k) (vecRep k) (fun a c => some (a + c)) where
  roles_nodup := by decide
  time := fun _ a c => AddElem.time a c
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    AddElem.exec x hw hbeta hhalf hf he ha hfit

end AsmPhaseW

end SingleExponentialLIP.WordRAM
