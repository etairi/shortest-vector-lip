import SingleExponentialLIP.WordRAM.Machine.AsmPhase2
import SingleExponentialLIP.WordRAM.Machine.AsmPhase5
import SingleExponentialLIP.WordRAM.Lattice.Sections
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval5

/-!
# Lemma 18 on the word RAM: the element routines of the frame of a split node

The frame of a split node of the first-order assembly (`asmCoFrameOf`, Lemma 18 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2, with Lemma 16's
split) applies three routines elementwise (`MapW`); no numbered statement of the paper is proved
here.

* `famRep k n`: families `Fin k → Vec n` (`VecListAt`); `vecListAt_of_ofFn` (the converse of
  `SpanBasisW.vecListAt_ofFn`).
* Heights `vecHt`, `listHt`, `matHt` (largest `ht` of the entries, a bit length), for the height
  parameters of `SectionBasisW` and `ProjBasisW`.
* **`linCombCode`**: `s ↦ ∑ i, s i • B i` (`LinComb`), for `AsmTab.splitW₁`.
* **`glInvCode`**: `t ↦ t⁻¹` (`GLInvW`), for the inverses of Lemma 16's transversal.
* **`restrictCode`**: `h ↦ relGL B (fun j => actF basis h (B j))` (`ActListW`, then `RelGLW`), for
  `AsmTab.restrictGens`.

The size parameters of the called routines are the actual bit lengths of the data.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

/-! ### Families of vectors and heights -/

section LevelF

variable {n : ℕ}

/-- Families of vectors `Fin k → Vec n` (`VecListAt`). -/
def famRep (k n : ℕ) : MemRep (Fin k → Vec n) :=
  ⟨fun w m p V f => VecListAt w m p V f, fun h hm => h.mono_mem hm,
    fun h hf => Proj.vecListAt_mono h hf⟩

/-- **A list given by a function** is the family of its values (the converse of
`SpanBasisW.vecListAt_ofFn`). -/
theorem vecListAt_of_ofFn {w : ℕ} {m : ℕ → ℕ} {p r k F : ℕ} {V : Fin r → Fin k → ℚ}
    (h : VecListAt w m p (List.ofFn V).get F) : VecListAt w m p V F := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [List.length_ofFn] at h₁ h₂
  refine ⟨h₁, h₂, h₃, fun j => ?_⟩
  have := h₄ (Fin.cast (List.length_ofFn).symm j)
  rw [List.get_ofFn] at this
  simpa using this

/-- The largest height of an entry of a vector. -/
def vecHt {k : ℕ} (v : Vec k) : ℕ := Finset.univ.sup fun i => ht (v i)

/-- The largest height of an entry of a vector of the list. -/
def listHt {k : ℕ} (L : List (Vec k)) : ℕ := (L.map vecHt).foldr max 0

/-- The largest height of an entry of a square matrix. -/
def matHt {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) : ℕ := Finset.univ.sup fun i => vecHt (G i)

/-- An entry has at most `vecHt` height. -/
theorem ht_le_vecHt {k : ℕ} (v : Vec k) (i : Fin k) : ht (v i) ≤ vecHt v :=
  Finset.le_sup (f := fun i => ht (v i)) (Finset.mem_univ i)

/-- An entry of a vector of the list has at most `listHt` height. -/
theorem ht_le_listHt {k : ℕ} {L : List (Vec k)} {u : Vec k} (hu : u ∈ L) (i : Fin k) :
    ht (u i) ≤ listHt L :=
  (ht_le_vecHt u i).trans (le_foldr_max vecHt hu)

/-- An entry of the matrix has at most `matHt` height. -/
theorem ht_le_matHt {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) (i j : Fin k) : ht (G i j) ≤ matHt G :=
  (ht_le_vecHt (G i) j).trans (Finset.le_sup (f := fun i => vecHt (G i)) (Finset.mem_univ i))

/-- The integer entries of a matrix are bounded by `2 ^ intMatBits`. -/
theorem natAbs_le_two_pow_intMatBits {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    (A i j).natAbs ≤ 2 ^ intMatBits A := by
  have h := (num_le_two_pow_ratBits ((A i j : ℤ) : ℚ)).trans
    (Nat.pow_le_pow_right (by norm_num) (ratBits_le_intMatBits A i j))
  rwa [Rat.num_intCast] at h

/-- The relative matrix of the restriction of a label map to a family `B`. -/
def restrictF {w k : ℕ} (e : (Fin w → Vec n) × (Fin k → Vec n)) (h : GL (Fin w) ℤ) :
    Option (GL (Fin k) ℤ) :=
  relGL e.2 fun j => actF e.1 h (e.2 j)

/-- **The restricted generators are a `filterMap` of `restrictF`**. -/
theorem restrictGens_eq_filterMap {n' : ℕ} (T : AsmTab n n') (B : List (Vec n))
    (gs : List (GL (Fin T.w) ℤ)) : T.restrictGens B gs = gs.filterMap (restrictF (T.basis, B.get)) :=
  rfl

end LevelF

/-! ### `s ↦ ∑ i, s i • B i` -/

namespace LinCombElem

/-- Input: the family `B` (preserved). -/
abbrev pe : Fin 120 := 106
/-- Input: the coefficients `s` (preserved). -/
abbrev pin : Fin 120 := 107
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 120 := 108
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 120 := 109
/-- The first free address. -/
abbrev frontier : Fin 120 := 110
/-- Output: the combination. -/
abbrev res : Fin 120 := 111
/-- Output: `1`. -/
abbrev ok : Fin 120 := 112
/-- Constant one. -/
abbrev one : Fin 120 := 113

/-- Bank register `LinComb.pv`. -/
abbrev lPv : Fin 120 := 90
/-- Bank register `LinComb.pc`. -/
abbrev lPc : Fin 120 := 91
/-- Bank register `LinComb.beta`. -/
abbrev lBeta : Fin 120 := 92
/-- Bank register `LinComb.half`. -/
abbrev lHalf : Fin 120 := 93
/-- Bank register `LinComb.frontier`. -/
abbrev lFrontier : Fin 120 := 94
/-- Bank register `LinComb.res`. -/
abbrev lRes : Fin 120 := 95

/-- The bank of `LinComb`. -/
abbrev bL : Fin 106 → Fin 120 := natBank (by norm_num)

/-- **The combination** `∑ i, s i • B i` (`LinComb`). -/
def program : Code .standard 120 := ram[
  one ← #1; lPv ← pe; lPc ← pin; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename bL⟫;
  res ← lRes; frontier ← lFrontier; ok ← one ]

/-- The code data. -/
def data : ElemData := ⟨120, program, pe, pin, beta, half, frontier, res, ok⟩

/-- The bit bound of `LinComb`. -/
def bits {n w : ℕ} (B : Fin w → Vec n) (s : Vec w) : ℕ := max (famBits B) (vecBits s)

/-- The instruction bound (also a bound on the cells). -/
def time {n w : ℕ} (B : Fin w → Vec n) (s : Vec w) : ℕ :=
  LinComb.time n w (bits B s) (bits B s) + LinComb.alloc n w (bits B s) (bits B s) + 20

set_option maxHeartbeats 2000000 in
/-- **The combination on the word RAM.** -/
theorem exec {n w' : ℕ} {w : ℕ} (x : Data 120) {B : Fin w' → Vec n} {s : Vec w'} {f : ℕ}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hB : VecListAt w x.mem (x.regs pe) B f)
    (hs : VecAt w x.mem (x.regs pin) s f) (hfit : Fits w (f + time B s)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time B s) fun y =>
      y.regs ok = (if (some (∑ i, s i • B i) : Option (Vec n)).isSome then 1 else 0) ∧
        ∀ b, (some (∑ i, s i • B i) : Option (Vec n)) = some b →
          VecAt w y.mem (y.regs res) b (y.regs frontier) := by
  have htm : time B s = LinComb.time n w' (bits B s) (bits B s) +
      LinComb.alloc n w' (bits B s) (bits B s) + 20 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at hB
  rw [hPI] at hs
  unfold CitedRun program
  wram_exec [hPE, hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bL LinComb.pv) = PE := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bL LinComb.pc) = PI := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bL LinComb.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bL LinComb.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bL LinComb.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 120, 106 ≤ q.val → q ≠ one → x₁.regs q = x.regs q := by
    intro q hq hne
    have n₁ : q ≠ lPv := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ lPc := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ lBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ lHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ lFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  wram_call (LinComb.exec_rename bL (natBank_injective _) hw x₁ (V := B) (c := s) (f := f)
    (β := bits B s) (ℓ := bits B s) a₃ a₄ a₅ (by rw [a₁, em₁]; exact hB)
    (by rw [a₂, em₁]; exact hs)
    (fun j i => (ratBits_le_famBits B j i).trans (le_max_left _ _))
    (fun j i => (DichotomyW.ratDigits_le_ratBits hw _).trans
      ((ratBits_le_famBits B j i).trans (le_max_left _ _)))
    (fun j => (ratBits_le_vecBits s j).trans (le_max_right _ _))
    (fun j => (DichotomyW.ratDigits_le_ratBits hw _).trans
      ((ratBits_le_vecBits s j).trans (le_max_right _ _)))
    (hfit.of_le (by omega)))
    with y₁ ⟨hres₁, hV₁, -, hhi₁, hmem₁, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs lFrontier = F := ⟨_, rfl⟩
  have hres₁' : y₁.regs lRes = f := hres₁
  have hV₁' : VecAt w y₁.mem f (∑ j, s j • B j) F₁ := by rw [← hF₁]; exact hV₁
  have hhi₁' : F₁ ≤ f + LinComb.alloc n w' (bits B s) (bits B s) := by rw [← hF₁]; exact hhi₁
  have hlo₁ : f < F₁ := by have := hV₁'.1; omega
  have k₁ : ∀ q : Fin 120, 106 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have kk : ∀ q : Fin 120, 106 ≤ q.val → q ≠ one → y₁.regs q = x.regs q := fun q hq hne => by
    rw [k₁ q hq, g₁ q hq hne]
  have hok : (if (some (∑ i, s i • B i) : Option (Vec n)).isSome then 1 else 0) = 1 := rfl
  wram_exec [hres₁', hF₁, y₁one]
  refine ⟨⟨by wram_simp [hok], fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq => ?_⟩
  · cases hb
    wram_simp
    exact hV₁'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals (wram_simp; exact kk _ (by decide) (by decide))

end LinCombElem

/-- **The combination** `s ↦ ∑ i, s i • B i` as an element routine (contract `ElemCode`). -/
def linCombCode (n w : ℕ) :
    ElemCode LinCombElem.data (famRep w n) (vecRep w) (vecRep n)
      (fun B s => some (∑ i, s i • B i)) where
  roles_nodup := by decide
  time := fun _ B s => LinCombElem.time B s
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    LinCombElem.exec x hw hbeta hhalf hf he ha hfit

/-! ### `t ↦ t⁻¹` -/

namespace GLInvElem

open RadicalRemovalW

/-- Input: the environment (unused, preserved). -/
abbrev pe : Fin 175 := 164
/-- Input: the matrix `t` (preserved). -/
abbrev pin : Fin 175 := 165
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 175 := 166
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 175 := 167
/-- The first free address. -/
abbrev frontier : Fin 175 := 168
/-- Output: the inverse. -/
abbrev res : Fin 175 := 169
/-- Output: `1`. -/
abbrev ok : Fin 175 := 170
/-- Constant one. -/
abbrev one : Fin 175 := 171
/-- Scratch. -/
abbrev t : Fin 175 := 172

/-- Bank register `GLInvW.pg`. -/
abbrev gPg : Fin 175 := 152
/-- Bank register `GLInvW.beta`. -/
abbrev gBeta : Fin 175 := 153
/-- Bank register `GLInvW.half`. -/
abbrev gHalf : Fin 175 := 154
/-- Bank register `GLInvW.frontier`. -/
abbrev gFr : Fin 175 := 155
/-- Bank register `GLInvW.res`. -/
abbrev gRes : Fin 175 := 156

/-- The bank of `GLInvW`. -/
abbrev bG : Fin 164 → Fin 175 := natBank (by norm_num)

/-- **The inverse** (`GLInvW`, then the second pointer of the pair). -/
def program : Code .standard 175 := ram[
  one ← #1; gPg ← pin; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪GLInvW.program.rename bG⟫;
  t ← gRes; t ← t + one; res ← *t; frontier ← gFr; ok ← one ]

/-- The code data. -/
def data : ElemData := ⟨175, program, pe, pin, beta, half, frontier, res, ok⟩

/-- The instruction bound (also a bound on the cells). -/
def time {d : ℕ} (g : GL (Fin d) ℤ) : ℕ :=
  GLInvW.time d (intMatBits g.1) + GLInvW.alloc d (intMatBits g.1) + 20

set_option maxHeartbeats 2000000 in
/-- **The inverse on the word RAM.** -/
theorem exec {d : ℕ} {w : ℕ} (x : Data 175) {g : GL (Fin d) ℤ} {f : ℕ}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hg : IntMatTableAt w x.mem (x.regs pin) g.1 f)
    (hfit : Fits w (f + time g)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time g) fun y =>
      y.regs ok = (if (some g⁻¹ : Option (GL (Fin d) ℤ)).isSome then 1 else 0) ∧
        ∀ b, (some g⁻¹ : Option (GL (Fin d) ℤ)) = some b →
          IntMatTableAt w y.mem (y.regs res) b.1 (y.regs frontier) := by
  have htm : time g = GLInvW.time d (intMatBits g.1) + GLInvW.alloc d (intMatBits g.1) + 20 :=
    rfl
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPI] at hg
  unfold CitedRun program
  wram_exec [hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bG GLInvW.pg) = PI := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bG GLInvW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bG GLInvW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bG GLInvW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 175, 164 ≤ q.val → q ≠ one → x₁.regs q = x.regs q := by
    intro q hq hne
    have n₁ : q ≠ gPg := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ gBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ gHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ gFr := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  wram_call (GLInvW.exec_rename bG (natBank_injective _) hw x₁ (g := g) (f := f)
    (b := intMatBits g.1) a₃ a₄ a₅ (by rw [a₁, em₁]; exact hg)
    (fun i j => natAbs_le_two_pow_intMatBits g.1 i j) (hfit.of_le (by omega)))
    with y₁ ⟨hP₁, hlo₁, hfe₁, hhi₁, hmem₁, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs gFr = F := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ p, y₁.regs gRes = p := ⟨_, rfl⟩
  have hP₁' : TupleTransporterW.GLPairAt w y₁.mem R₁ g F₁ := by rw [← hR₁, ← hF₁]; exact hP₁
  have hfe₁' : F₁ = R₁ + 2 := by rw [← hF₁, ← hR₁]; exact hfe₁
  have hlo₁' : f ≤ R₁ := by rw [← hR₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + GLInvW.alloc d (intMatBits g.1) := by rw [← hF₁]; exact hhi₁
  obtain ⟨-, -, hinv⟩ := hP₁'
  have k₁ : ∀ q : Fin 175, 164 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have fR : Fits w (R₁ + 1) := hfit.of_le (by omega)
  have hok : (if (some g⁻¹ : Option (GL (Fin d) ℤ)).isSome then 1 else 0) = 1 := rfl
  wram_exec [hR₁, y₁one, hF₁]
  refine ⟨⟨by wram_simp [hok], fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun q hq => ?_⟩
  · cases hb
    wram_simp
    exact hinv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals (wram_simp; rw [k₁ _ (by decide), g₁ _ (by decide) (by decide)])

end GLInvElem

/-- **The inverse** `t ↦ t⁻¹` as an element routine (contract `ElemCode`; no environment). -/
def glInvCode (d : ℕ) :
    ElemCode GLInvElem.data unitRep (glRep d) (glRep d) (fun _ t => some t⁻¹) where
  roles_nodup := by decide
  time := fun _ _ t => GLInvElem.time t
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf _ ha hfit =>
    GLInvElem.exec x hw hbeta hhalf hf ha hfit

end AsmPhaseW

end SingleExponentialLIP.WordRAM
