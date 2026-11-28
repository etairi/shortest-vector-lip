import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFrame

/-!
# Lemma 18 on the word RAM: the restriction of label maps

Continuation of `AsmPhaseFrame.lean` (the frame of a split node of the assembly of Lemma 18 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no
numbered statement of the paper is proved here.

**`restrictCode`**: the element routine of `restrictF (basis, B) h = relGL B (fun j => actF basis h
(B j))` (the generators of Lemma 16's subgroup restricted to `M ∩ E₁`, `M ∩ E₂`,
`AsmTab.restrictGens`): the images `B.map (actF basis h)` (`ActListW` on `List.ofFn B`), then the
relative matrix (`RelGLW`), at the actual bit lengths.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

namespace RestrictElem

/-- Input: the record `[→basis, →B]` (preserved). -/
abbrev pe : Fin 190 := 171
/-- Input: the matrix `h` (preserved). -/
abbrev pin : Fin 190 := 172
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 190 := 173
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 190 := 174
/-- The first free address. -/
abbrev frontier : Fin 190 := 175
/-- Output: the restricted matrix. -/
abbrev res : Fin 190 := 176
/-- Output: `1` if the restriction is defined. -/
abbrev ok : Fin 190 := 177
/-- Constant one. -/
abbrev one : Fin 190 := 178
/-- Constant zero. -/
abbrev zero : Fin 190 := 179
/-- The basis. -/
abbrev pbas : Fin 190 := 180
/-- The family `B`. -/
abbrev pB : Fin 190 := 181
/-- The images of `B`. -/
abbrev img : Fin 190 := 182
/-- Scratch. -/
abbrev t : Fin 190 := 183

/-- Bank register `ActListW.pb`. -/
abbrev aPb : Fin 190 := 142
/-- Bank register `ActListW.pg`. -/
abbrev aPg : Fin 190 := 143
/-- Bank register `ActListW.pl`. -/
abbrev aPl : Fin 190 := 144
/-- Bank register `ActListW.beta`. -/
abbrev aBeta : Fin 190 := 145
/-- Bank register `ActListW.half`. -/
abbrev aHalf : Fin 190 := 146
/-- Bank register `ActListW.frontier`. -/
abbrev aFrontier : Fin 190 := 147
/-- Bank register `ActListW.res`. -/
abbrev aRes : Fin 190 := 148
/-- Bank register `RelGLW.pB`. -/
abbrev rPB : Fin 190 := 152
/-- Bank register `RelGLW.pY`. -/
abbrev rPY : Fin 190 := 153
/-- Bank register `RelGLW.beta`. -/
abbrev rBeta : Fin 190 := 154
/-- Bank register `RelGLW.half`. -/
abbrev rHalf : Fin 190 := 155
/-- Bank register `RelGLW.frontier`. -/
abbrev rFrontier : Fin 190 := 156
/-- Bank register `RelGLW.flag`. -/
abbrev rFlag : Fin 190 := 157
/-- Bank register `RelGLW.res`. -/
abbrev rRes : Fin 190 := 158

/-- The bank of `ActListW`. -/
abbrev bA : Fin 160 → Fin 190 := natBank (by norm_num)
/-- The bank of `RelGLW`. -/
abbrev bR : Fin 171 → Fin 190 := natBank (by norm_num)

/-- **The restriction**: the images of `B` under `h` (`ActListW`), then the relative matrix of `B`
and the images (`RelGLW`). -/
def program : Code .standard 190 := ram[
  one ← #1; zero ← #0; pbas ← *pe; t ← pe + one; pB ← *t;
  aPb ← pbas; aPg ← pin; aPl ← pB; aBeta ← beta; aHalf ← half; aFrontier ← frontier;
  ⟪ActListW.program.rename bA⟫;
  img ← aRes; frontier ← aFrontier;
  rPB ← pB; rPY ← img; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RelGLW.program.rename bR⟫;
  frontier ← rFrontier; t ← rFlag;
  if t = one then [ res ← rRes; ok ← one ] else [ ok ← zero ] ]

/-- The code data. -/
def data : ElemData := ⟨190, program, pe, pin, beta, half, frontier, res, ok⟩

variable {n : ℕ}

/-- The bit bound of `RelGLW`. -/
def bits {w k : ℕ} (e : (Fin w → Vec n) × (Fin k → Vec n)) (h : GL (Fin w) ℤ) : ℕ :=
  max (famBits e.2) (famBits (actF e.1 h ∘ e.2))

/-- The instruction bound (also a bound on the cells). -/
def time {w k : ℕ} (e : (Fin w → Vec n) × (Fin k → Vec n)) (h : GL (Fin w) ℤ) : ℕ :=
  ActListW.time e.1 h (List.ofFn e.2) + RelGLW.time n k (bits e h) +
    RelGLW.alloc n k (bits e h) + 40

set_option maxHeartbeats 4000000 in
/-- **The restriction on the word RAM.** -/
theorem exec {w' k : ℕ} {w : ℕ} (x : Data 190) {e : (Fin w' → Vec n) × (Fin k → Vec n)}
    {h : GL (Fin w') ℤ} {f : ℕ} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (he : (pairRep (famRep w' n) (famRep k n)).At w x.mem (x.regs pe) e f)
    (hh : IntMatTableAt w x.mem (x.regs pin) h.1 f) (hfit : Fits w (f + time e h)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time e h) fun y =>
      y.regs ok = (if (restrictF e h).isSome then 1 else 0) ∧
        ∀ b, restrictF e h = some b → IntMatTableAt w y.mem (y.regs res) b.1 (y.regs frontier) := by
  obtain ⟨basis, B⟩ := e
  have htm : time (basis, B) h = ActListW.time basis h (List.ofFn B) +
      RelGLW.time n k (bits (basis, B) h) + RelGLW.alloc n k (bits (basis, B) h) + 40 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := h1.of_le (by omega)
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at he
  rw [hPI] at hh
  obtain ⟨hPE1, hbas, hB⟩ := he
  obtain ⟨Pb, hPb⟩ : ∃ p, x.mem PE = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.mem (PE + 1) = p := ⟨_, rfl⟩
  rw [hPb] at hbas
  rw [hPB] at hB
  have fp1 : Fits w (PE + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPE, hPb, hPB, hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bA ActListW.pb) = Pb := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bA ActListW.pg) = PI := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bA ActListW.pl) = PB := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bA ActListW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bA ActListW.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bA ActListW.frontier) = f := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁pB : x₁.regs pB = PB := by subst hx₁; wram_simp
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g₁ : ∀ q : Fin 190, 171 ≤ q.val → q ≠ one → q ≠ zero → q ≠ pbas → q ≠ t → q ≠ pB →
      x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅
    have n₁ : q ≠ aPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ aBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ aHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ aFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hL : VecListAt w x₁.mem PB (List.ofFn B).get f := by
    rw [em₁]; exact SpanBasisW.vecListAt_ofFn hB
  wram_call ((ActListW.exec hw (x₁.comap bA) (basis := basis) (g := h) (L := List.ofFn B)
    (f := f) a₄ a₅ a₆
    (by show VecListAt w x₁.mem (x₁.regs (bA ActListW.pb)) _ _; rw [a₁, em₁]; exact hbas)
    (by show IntMatTableAt w x₁.mem (x₁.regs (bA ActListW.pg)) _ _; rw [a₂, em₁]; exact hh)
    (by show VecListAt w x₁.mem (x₁.regs (bA ActListW.pl)) _ _; rw [a₃]; exact hL)
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hV₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs aFrontier = F := ⟨_, rfl⟩
  obtain ⟨IM, hIM⟩ : ∃ p, y₁.regs aRes = p := ⟨_, rfl⟩
  have hY : VecListAt w y₁.mem IM (actF basis h ∘ B) F₁ := by
    have h₀ : VecListAt w y₁.mem IM ((List.ofFn B).map (actF basis h)).get F₁ := by
      rw [← hIM, ← hF₁]; exact hV₁
    rw [List.map_ofFn] at h₀
    exact vecListAt_of_ofFn h₀
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + ActListW.time basis h (List.ofFn B) := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 190, 171 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pB : y₁.regs pB = PB := by rw [k₁ pB (by decide), x₁pB]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), x₁half]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide), x₁zero]
  wram_exec [y₁pB, hIM, y₁beta, y₁half, hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bR RelGLW.pB) = PB := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bR RelGLW.pY) = IM := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bR RelGLW.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bR RelGLW.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bR RelGLW.frontier) = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 190, 171 ≤ q.val → q ≠ img → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ rPB := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rPY := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hB₂ : VecListAt w x₂.mem PB B F₁ := by
    rw [em₂]; exact Proj.vecListAt_mono (hB.mono_mem hm₁) hlo₁'
  have hY₂ : VecListAt w x₂.mem IM (actF basis h ∘ B) F₁ := by rw [em₂]; exact hY
  wram_call (RelGLW.exec_rename bR (natBank_injective _) hw x₂ (B := B) (Y := actF basis h ∘ B)
    (f := F₁) (b := bits (basis, B) h) b₃ b₄ b₅ (by rw [b₁]; exact hB₂) (by rw [b₂]; exact hY₂)
    (fun k' l => num_den_le_of_ratBits_le
      ((ratBits_le_famBits B k' l).trans (le_max_left _ _)))
    (fun j l => num_den_le_of_ratBits_le
      ((ratBits_le_famBits (actF basis h ∘ B) j l).trans (le_max_right _ _)))
    (hfit.of_le (by omega)))
    with y₂ ⟨hfl₂, hres₂, hlo₂, hhi₂, hmem₂, -, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs rFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs rRes = p := ⟨_, rfl⟩
  have hfl₂' : y₂.regs rFlag = if (restrictF (basis, B) h).isSome then 1 else 0 := hfl₂
  have hres₂' : ∀ g, restrictF (basis, B) h = some g → IntMatTableAt w y₂.mem R₂ g.1 F₂ :=
    fun g hg => by rw [← hR₂, ← hF₂]; exact hres₂ g hg
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + RelGLW.alloc n k (bits (basis, B) h) := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 190, 171 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₂ : ∀ a < F₁, y₂.mem a = x₂.mem a := hmem₂
  have hmx : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hm₂ a (by omega), em₂, hm₁ a ha]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide), g₂ one (by decide) (by decide) (by decide), y₁one]
  have y₂zero : y₂.regs zero = 0 := by
    rw [k₂ zero (by decide), g₂ zero (by decide) (by decide) (by decide), y₁zero]
  have kq : ∀ q : Fin 190, 171 ≤ q.val → q ≠ one → q ≠ zero → q ≠ pbas → q ≠ t → q ≠ pB →
      q ≠ img → q ≠ frontier → y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [k₂ q hq, g₂ q hq h₆ h₇, k₁ q hq, g₁ q hq h₁ h₂ h₃ h₄ h₅]
  have hkeep : ∀ q ∈ [pe, pin, beta, half], y₂.regs q = x.regs q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hq' : 171 ≤ q.val ∧ q ≠ one ∧ q ≠ zero ∧ q ≠ pbas ∧ q ≠ t ∧ q ≠ pB ∧ q ≠ img ∧
        q ≠ frontier := by
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := hq'
    exact kq q c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  rcases hr : restrictF (basis, B) h with _ | g
  · have hfl : y₂.regs rFlag ≠ 1 := by rw [hfl₂', hr]; simp
    have hok : (if (none : Option (GL (Fin k) ℤ)).isSome then 1 else 0) = 0 := rfl
    wram_exec [hF₂, hfl, y₂one, y₂zero]
    refine ⟨⟨by wram_simp [hok], fun b hb => absurd hb (by simp)⟩, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
    have hq' := hkeep q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals (wram_simp; exact hq')
  · have hfl : y₂.regs rFlag = 1 := by rw [hfl₂', hr]; simp
    have hok : (if (some g : Option (GL (Fin k) ℤ)).isSome then 1 else 0) = 1 := rfl
    have hG := hres₂' g hr
    wram_exec [hF₂, hfl, y₂one, hR₂]
    refine ⟨⟨by wram_simp [hok], fun b hb => ?_⟩, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
    · cases hb
      wram_simp
      exact hG
    · have hq' := hkeep q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals (wram_simp; exact hq')

end RestrictElem

/-- **The restriction** `h ↦ relGL B (fun j => actF basis h (B j))` as an element routine
(contract `ElemCode`; environment `[→basis, →B]`). -/
def restrictCode (n w k : ℕ) :
    ElemCode RestrictElem.data (pairRep (famRep w n) (famRep k n)) (glRep w) (glRep k)
      (fun e h => restrictF e h) where
  roles_nodup := by decide
  time := fun _ e h => RestrictElem.time e h
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    RestrictElem.exec x hw hbeta hhalf hf he ha hfit

end AsmPhaseW

end SingleExponentialLIP.WordRAM
