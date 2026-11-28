import SingleExponentialLIP.WordRAM.Machine.AsmPhase7
import SingleExponentialLIP.WordRAM.Machine.AsmPhase5

/-!
# Lemma 18 on the word RAM: inclusion of lists of vectors

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.
The leaf tests `(Y.map g).toFinset = Z.toFinset` (`asmTabLeafCand`), i.e. two inclusions.

* `keyFilter_self_eq_nil_iff`: `keyFilter B B a = []` iff `a ∉ B`.
* **`NotMemElem`** (`notMemCode`): the element routine of `fun B a => if a ∈ B then none else
  some a` (`KeySliceW` of `B` by itself), for `MapW`; the inclusion `A ⊆ B` holds iff the map
  over `A` is empty (`filterMap_notMem_eq_nil_iff`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-! ### Level F -/

section LevelF

/-- The entries of `B` equal to `a`, as a key filter of `B` by itself. -/
theorem keyFilter_self_eq_nil_iff {k : ℕ} (B : List (Vec k)) (a : Vec k) :
    Step4CoW.keyFilter B B a = [] ↔ a ∉ B := by
  have h := Step4CoW.keyFilter_map B id a
  rw [List.map_id] at h
  rw [h, List.filter_eq_nil_iff]
  constructor
  · intro hB ha
    exact hB a ha (by simp)
  · intro ha b hb hba
    apply ha
    have hba' : b = a := by simpa using hba
    rw [← hba']
    exact hb

/-- The entries of `A` outside `B`. -/
def notMemF {k : ℕ} (B : List (Vec k)) (a : Vec k) : Option (Vec k) :=
  if a ∈ B then none else some a

/-- **The inclusion test**: no entry of `A` lies outside `B` iff `A ⊆ B`. -/
theorem filterMap_notMem_eq_nil_iff {k : ℕ} (A B : List (Vec k)) :
    A.filterMap (notMemF B) = [] ↔ ∀ a ∈ A, a ∈ B := by
  rw [List.filterMap_eq_nil_iff]
  refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
  · by_contra hb
    have := h a ha
    simp [notMemF, hb] at this
  · simp [notMemF, h a ha]

/-- **Equal sets of entries** iff two inclusions. -/
theorem toFinset_eq_iff {k : ℕ} (A B : List (Vec k)) :
    A.toFinset = B.toFinset ↔ (∀ a ∈ A, a ∈ B) ∧ ∀ b ∈ B, b ∈ A := by
  rw [Finset.ext_iff]
  simp only [List.mem_toFinset]
  exact ⟨fun h => ⟨fun a ha => (h a).1 ha, fun b hb => (h b).2 hb⟩,
    fun h a => ⟨fun ha => h.1 a ha, fun hb => h.2 a hb⟩⟩

end LevelF

/-! ### The element routine -/

namespace NotMemElem

/-- Input: the list `B` (preserved). -/
abbrev pe : Fin 170 := 150
/-- Input: the vector `a` (preserved). -/
abbrev pin : Fin 170 := 151
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 170 := 152
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 170 := 153
/-- The first free address. -/
abbrev frontier : Fin 170 := 154
/-- Output: `a` if `a ∉ B`. -/
abbrev res : Fin 170 := 155
/-- Output: `1` if `a ∉ B`. -/
abbrev ok : Fin 170 := 156
/-- Constant one. -/
abbrev one : Fin 170 := 157
/-- Constant zero. -/
abbrev zero : Fin 170 := 158
/-- Scratch. -/
abbrev t : Fin 170 := 159

/-- Bank register `KeySliceW.px`. -/
abbrev kPx : Fin 170 := 134
/-- Bank register `KeySliceW.pk`. -/
abbrev kPk : Fin 170 := 135
/-- Bank register `KeySliceW.pv`. -/
abbrev kPv : Fin 170 := 136
/-- Bank register `KeySliceW.beta`. -/
abbrev kBeta : Fin 170 := 137
/-- Bank register `KeySliceW.half`. -/
abbrev kHalf : Fin 170 := 138
/-- Bank register `KeySliceW.frontier`. -/
abbrev kFrontier : Fin 170 := 139
/-- Bank register `KeySliceW.res`. -/
abbrev kRes : Fin 170 := 140

/-- The bank of `KeySliceW`. -/
abbrev bK : Fin 150 → Fin 170 := natBank (by norm_num)

/-- **The element routine**: the entries of `B` equal to `a` (`KeySliceW`); `a` if there is none. -/
def program : Code .standard 170 := ram[
  one ← #1; zero ← #0;
  kPx ← pe; kPk ← pe; kPv ← pin; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪KeySliceW.program.rename bK⟫;
  t ← kRes; t ← *t; frontier ← kFrontier;
  if t = zero then [ ok ← one; res ← pin ] else [ ok ← zero ] ]

/-- The code data. -/
def data : ElemData := ⟨170, program, pe, pin, beta, half, frontier, res, ok⟩

/-- The instruction bound (also a bound on the cells). -/
def time (w : ℕ) {k : ℕ} (B : List (Vec k)) (a : Vec k) : ℕ := KeySliceW.time w B B a + 20

set_option maxHeartbeats 4000000 in
/-- **The element routine of `notMemF`.** -/
theorem exec {k : ℕ} {w : ℕ} (x : Data 170) {B : List (Vec k)} {a : Vec k} {f : ℕ}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hB : VecListAt w x.mem (x.regs pe) B.get f)
    (ha : VecAt w x.mem (x.regs pin) a f) (hfit : Fits w (f + time w B a)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time w B a) fun y =>
      y.regs ok = (if (notMemF B a).isSome then 1 else 0) ∧
        ∀ b, notMemF B a = some b → VecAt w y.mem (y.regs res) b (y.regs frontier) := by
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at hB
  rw [hPI] at ha
  have htm : time w B a = KeySliceW.time w B B a + 20 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := h1.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPE, hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bK KeySliceW.px) = PE := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bK KeySliceW.pk) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bK KeySliceW.pv) = PI := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bK KeySliceW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bK KeySliceW.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bK KeySliceW.frontier) = f := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁pin : x₁.regs pin = PI := by subst hx₁; wram_simp [hPI]
  have x₁pe : x₁.regs pe = PE := by subst hx₁; wram_simp [hPE]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hX : VecListAt w (x₁.comap bK).mem ((x₁.comap bK).regs KeySliceW.px) B.get f := by
    show VecListAt w x₁.mem (x₁.regs (bK KeySliceW.px)) _ f; rw [a₁, em₁]; exact hB
  have hK : VecListAt w (x₁.comap bK).mem ((x₁.comap bK).regs KeySliceW.pk) B.get f := by
    show VecListAt w x₁.mem (x₁.regs (bK KeySliceW.pk)) _ f; rw [a₂, em₁]; exact hB
  have hv : VecAt w (x₁.comap bK).mem ((x₁.comap bK).regs KeySliceW.pv) a f := by
    show VecAt w x₁.mem (x₁.regs (bK KeySliceW.pv)) a f; rw [a₃, em₁]; exact ha
  wram_call ((KeySliceW.exec hw (x₁.comap bK) (X := B) (K := B) (v := a) (f := f) rfl a₄ a₅ a₆
    hX hK hv (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hS₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs kFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ p, y₁.regs kRes = p := ⟨_, rfl⟩
  have hS₁' : VecListAt w y₁.mem R₁ (Step4CoW.keyFilter B B a).get F₁ := by
    rw [← hR₁, ← hF₁]; exact hS₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + KeySliceW.time w B B a := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 170, 150 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  have hlen : y₁.mem R₁ = (Step4CoW.keyFilter B B a).length := hS₁'.2.1
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide), x₁zero]
  have y₁pin : y₁.regs pin = PI := by rw [k₁ pin (by decide), x₁pin]
  have kq : ∀ q : Fin 170, 150 ≤ q.val → q ≠ t → q ≠ frontier → q ≠ one → q ≠ zero →
      q ≠ ok → q ≠ res → y₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : q ≠ kPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ kPk := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ kPv := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ kBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ kHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ kFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [k₁ q hq]; subst hx₁; wram_simp
  by_cases hmem : a ∈ B
  · have hne : (Step4CoW.keyFilter B B a).length ≠ 0 := fun h0 =>
      (keyFilter_self_eq_nil_iff B a).1 (List.length_eq_zero_iff.1 h0) hmem
    have hlen' : y₁.mem R₁ ≠ 0 := by rw [hlen]; exact hne
    wram_exec [hR₁, hlen', hF₁, y₁zero]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun b hb => by wram_simp; exact hm₁ b hb, fun q hq => ?_⟩
    · wram_simp; simp [notMemF, hmem]
    · simp [notMemF, hmem] at hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; exact kq pe (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · wram_simp; exact kq pin (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · wram_simp; exact kq beta (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · wram_simp; exact kq half (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
  · have h0 : (Step4CoW.keyFilter B B a).length = 0 :=
      List.length_eq_zero_iff.2 ((keyFilter_self_eq_nil_iff B a).2 hmem)
    have hlen' : y₁.mem R₁ = 0 := by rw [hlen, h0]
    wram_exec [hR₁, hlen', hF₁, y₁zero, y₁one, y₁pin]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun b hb => by wram_simp; exact hm₁ b hb, fun q hq => ?_⟩
    · wram_simp; simp [notMemF, hmem]
    · have hb' : b = a := by simp [notMemF, hmem] at hb; exact hb.symm
      subst hb'
      wram_simp
      exact RatVec.vecAt_mono (ha.mono_mem hm₁) hlo₁'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; exact kq pe (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · wram_simp; exact kq pin (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · wram_simp; exact kq beta (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
      · wram_simp; exact kq half (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)

end NotMemElem

/-- **The element routine of `notMemF`** (contract `ElemCode`), for every dimension. -/
def notMemCode (k : ℕ) :
    ElemCode NotMemElem.data (vecListRep k) (vecRep k) (vecRep k) (fun B a => notMemF B a) where
  roles_nodup := by decide
  time := fun w B a => NotMemElem.time w B a
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    NotMemElem.exec x hw hbeta hhalf hf he ha hfit

/-! ### The label map of a leaf candidate and the test of its labels -/

namespace LeafEqW

/-- Input: the instance `T` (preserved). -/
abbrev pT : Fin 230 := 204
/-- Input: the matrix of the label map `g` (preserved). -/
abbrev pg : Fin 230 := 205
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 230 := 206
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 230 := 207
/-- The first free address. -/
abbrev frontier : Fin 230 := 208
/-- Output: the mapped source labels `Y.map g`. -/
abbrev ay : Fin 230 := 209
/-- Output: `1` iff `(Y.map g).toFinset = Z.toFinset`. -/
abbrev eq : Fin 230 := 210
/-- Scratch. -/
abbrev t : Fin 230 := 211
/-- Scratch. -/
abbrev s : Fin 230 := 212
/-- Constant one. -/
abbrev one : Fin 230 := 213
/-- Constant zero. -/
abbrev zero : Fin 230 := 214
/-- The source labels. -/
abbrev pY : Fin 230 := 215
/-- The target labels. -/
abbrev pZ : Fin 230 := 216
/-- The label basis. -/
abbrev pbas : Fin 230 := 217
/-- The first count. -/
abbrev c1 : Fin 230 := 218

/-- Bank register `ActListW.pb`. -/
abbrev aPb : Fin 230 := 142
/-- Bank register `ActListW.pg`. -/
abbrev aPg : Fin 230 := 143
/-- Bank register `ActListW.pl`. -/
abbrev aPl : Fin 230 := 144
/-- Bank register `ActListW.beta`. -/
abbrev aBeta : Fin 230 := 145
/-- Bank register `ActListW.half`. -/
abbrev aHalf : Fin 230 := 146
/-- Bank register `ActListW.frontier`. -/
abbrev aFrontier : Fin 230 := 147
/-- Bank register `ActListW.res`. -/
abbrev aRes : Fin 230 := 148
/-- Bank register `MapW.pa`. -/
abbrev mPa : Fin 230 := 180
/-- Bank register `MapW.pe`. -/
abbrev mPe : Fin 230 := 181
/-- Bank register `MapW.beta`. -/
abbrev mBeta : Fin 230 := 182
/-- Bank register `MapW.half`. -/
abbrev mHalf : Fin 230 := 183
/-- Bank register `MapW.frontier`. -/
abbrev mFrontier : Fin 230 := 184
/-- Bank register `MapW.res`. -/
abbrev mRes : Fin 230 := 185
/-- Bank register `MapW.dimv`. -/
abbrev mDimv : Fin 230 := 186

/-- The bank of `ActListW`. -/
abbrev bA : Fin 160 → Fin 230 := natBank (by norm_num)
/-- The bank of `MapW` with `notMemCode`. -/
abbrev bM : Fin (NotMemElem.data.r + 34) → Fin 230 := natBank (by decide)

/-- **The label map and the test**: `Y.map g` (`ActListW`), the entries of `Y.map g` outside `Z`
and of `Z` outside `Y.map g` (`MapW` with `notMemCode`), and the flag of no such entry. -/
def program : Code .standard 230 := ram[
  one ← #1; zero ← #0;
  t ← pT + one; pbas ← *t; t ← #3; t ← pT + t; pY ← *t; t ← #4; t ← pT + t; pZ ← *t;
  aPb ← pbas; aPg ← pg; aPl ← pY; aBeta ← beta; aHalf ← half; aFrontier ← frontier;
  ⟪ActListW.program.rename bA⟫;
  ay ← aRes; frontier ← aFrontier;
  mPa ← ay; mPe ← pZ; mBeta ← beta; mHalf ← half; mFrontier ← frontier; mDimv ← zero;
  ⟪(MapW.program NotMemElem.data 2 1).rename bM⟫;
  t ← mRes; c1 ← *t; frontier ← mFrontier;
  mPa ← pZ; mPe ← ay; mBeta ← beta; mHalf ← half; mFrontier ← frontier; mDimv ← zero;
  ⟪(MapW.program NotMemElem.data 2 1).rename bM⟫;
  t ← mRes; s ← *t; frontier ← mFrontier;
  t ← c1 + s;
  if t = zero then [ eq ← one ] else [ eq ← zero ] ]

variable {n n' : ℕ}

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (T : AsmTab n n') (g : GL (Fin T.w) ℤ) : ℕ :=
  ActListW.time T.basis g T.Y + MapW.time (notMemCode n) w T.Z (T.Y.map (actF T.basis g)) +
    MapW.time (notMemCode n) w (T.Y.map (actF T.basis g)) T.Z + 80

set_option maxHeartbeats 8000000 in
/-- **The label map and the test on the word RAM.** For `w ≥ 2`, an instance `T` at `pT`
(`AsmTabAt`) and the matrix of `g ∈ GL_w(ℤ)` at `pg`, below the frontier `f`, with
`f + time w T g` fitting a word, the program leaves at `ay` the list `T.Y.map (actF T.basis g)`
(`VecListAt`) and in `eq` the flag of `(T.Y.map (T.act g)).toFinset = T.Z.toFinset`, within
`time w T g` instructions; in the shape `CitedRun` (`pT`, `pg`, `beta`, `half` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 230) {T : AsmTab n n'} {g : GL (Fin T.w) ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pT) T f)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f) (hfit : Fits w (f + time w T g)) :
    CitedRun w program x frontier [pT, pg, beta, half] f (time w T g) fun y =>
      VecListAt w y.mem (y.regs ay) (T.Y.map (actF T.basis g)).get (y.regs frontier) ∧
        y.regs eq = if (T.Y.map (T.act g)).toFinset = T.Z.toFinset then 1 else 0 := by
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  rw [hPT] at hT
  rw [hPG] at hg
  obtain ⟨hT9, -, hTb, -, hTY, hTZ, -, -, -, -, -⟩ := hT
  obtain ⟨PB, hPB⟩ : ∃ p, x.mem (PT + 1) = p := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, x.mem (PT + 3) = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.mem (PT + 4) = p := ⟨_, rfl⟩
  rw [hPB] at hTb
  rw [hPY] at hTY
  rw [hPZ] at hTZ
  have htm : time w T g = ActListW.time T.basis g T.Y +
      MapW.time (notMemCode n) w T.Z (T.Y.map (actF T.basis g)) +
      MapW.time (notMemCode n) w (T.Y.map (actF T.basis g)) T.Z + 80 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := h1.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have h3 : Fits w 3 := h4.of_le (by omega)
  have fp1 : Fits w (PT + 1) := hfit.of_le (by omega)
  have fp3 : Fits w (PT + 3) := hfit.of_le (by omega)
  have fp4 : Fits w (PT + 4) := hfit.of_le (by omega)
  -- the label map
  unfold CitedRun program
  wram_exec [hPT, hPB, hPY, hPZ, hPG, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bA ActListW.pb) = PB := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bA ActListW.pg) = PG := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bA ActListW.pl) = PY := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bA ActListW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bA ActListW.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bA ActListW.frontier) = f := by subst hx₁; wram_simp
  have x₁pZ : x₁.regs pZ = PZ := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁pT : x₁.regs pT = PT := by subst hx₁; wram_simp [hPT]
  have x₁pg : x₁.regs pg = PG := by subst hx₁; wram_simp [hPG]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hbA : VecListAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pb) T.basis f := by
    show VecListAt w x₁.mem (x₁.regs (bA ActListW.pb)) T.basis f; rw [a₁, em₁]; exact hTb
  have hgA : IntMatTableAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pg) g.1 f := by
    show IntMatTableAt w x₁.mem (x₁.regs (bA ActListW.pg)) g.1 f; rw [a₂, em₁]; exact hg
  have hLA : VecListAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pl) T.Y.get f := by
    show VecListAt w x₁.mem (x₁.regs (bA ActListW.pl)) T.Y.get f; rw [a₃, em₁]; exact hTY
  wram_call ((ActListW.exec hw (x₁.comap bA) (basis := T.basis) (g := g) (L := T.Y) (f := f)
    a₄ a₅ a₆ hbA hgA hLA (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hV₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs aFrontier = F := ⟨_, rfl⟩
  obtain ⟨AY, hAY⟩ : ∃ p, y₁.regs aRes = p := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem AY (T.Y.map (actF T.basis g)).get F₁ := by
    rw [← hAY, ← hF₁]; exact hV₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + ActListW.time T.basis g T.Y := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 230, 160 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  have y₁pZ : y₁.regs pZ = PZ := by rw [k₁ pZ (by decide), x₁pZ]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide), x₁zero]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), x₁half]
  -- the entries of `Y.map g` outside `Z`
  wram_exec [hAY, hF₁, y₁pZ, y₁zero, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs mPa = AY := by subst hx₂; wram_simp
  have b₂ : x₂.regs mPe = PZ := by subst hx₂; wram_simp
  have b₃ : x₂.regs mBeta = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs mHalf = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs mFrontier = F₁ := by subst hx₂; wram_simp
  have x₂ay : x₂.regs ay = AY := by subst hx₂; wram_simp
  have x₂pZ : x₂.regs pZ = PZ := by subst hx₂; wram_simp [y₁pZ]
  have x₂zero : x₂.regs zero = 0 := by subst hx₂; wram_simp [y₁zero]
  have x₂one : x₂.regs one = 1 := by subst hx₂; wram_simp [y₁one]
  have x₂beta : x₂.regs beta = radix w := by subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs half = w / 2 := by subst hx₂; wram_simp [y₁half]
  have x₂pT : x₂.regs pT = PT := by subst hx₂; wram_simp [k₁ pT (by decide), x₁pT]
  have x₂pg : x₂.regs pg = PG := by subst hx₂; wram_simp [k₁ pg (by decide), x₁pg]
  have hZ₂ : VecListAt w x₂.mem PZ T.Z.get F₁ := by
    rw [em₂]; exact Proj.vecListAt_mono (hTZ.mono_mem hm₁) hlo₁'
  have hA₂ : VecListAt w x₂.mem AY (T.Y.map (actF T.basis g)).get F₁ := by rw [em₂]; exact hV₁'
  wram_call ((MapW.exec (notMemCode n) 2 1 le_rfl le_rfl (by omega) hw (x₂.comap bM)
    (e := T.Z) (l := T.Y.map (actF T.basis g)) (f := F₁) (by exact b₃) (by exact b₄)
    (by exact b₅) (by show VecListAt w x₂.mem (x₂.regs mPe) _ F₁; rw [b₂]; exact hZ₂)
    (by show ArrAt _ 2 w x₂.mem (x₂.regs mPa) _ F₁; rw [b₁]; exact arrAt_of_vecListAt hA₂)
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₂ ⟨⟨hC₂, -⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs mRes = p := ⟨_, rfl⟩
  have hC₂' : ArrAt (vecRep n) 1 w y₂.mem R₂
      ((T.Y.map (actF T.basis g)).filterMap (notMemF T.Z)) F₂ := by
    rw [← hR₂, ← hF₂]; exact hC₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + MapW.time (notMemCode n) w T.Z (T.Y.map (actF T.basis g)) := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 230, 204 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by decide) hq))
  have hm₂ : ∀ b < F₁, y₂.mem b = y₁.mem b := fun b hb => by rw [hmem₂ b hb, em₂]
  have hcnt₁ : y₂.mem R₂ = ((T.Y.map (actF T.basis g)).filterMap (notMemF T.Z)).length :=
    hC₂'.2.2.1
  have y₂ay : y₂.regs ay = AY := by rw [k₂ ay (by decide), x₂ay]
  have y₂pZ : y₂.regs pZ = PZ := by rw [k₂ pZ (by decide), x₂pZ]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide), x₂zero]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide), x₂beta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by decide), x₂half]
  -- the entries of `Z` outside `Y.map g`
  wram_exec [hR₂, hcnt₁, hF₂, y₂pZ, y₂ay, y₂zero, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs mPa = PZ := by subst hx₃; wram_simp
  have c₂ : x₃.regs mPe = AY := by subst hx₃; wram_simp
  have c₃ : x₃.regs mBeta = radix w := by subst hx₃; wram_simp
  have c₄ : x₃.regs mHalf = w / 2 := by subst hx₃; wram_simp
  have c₅ : x₃.regs mFrontier = F₂ := by subst hx₃; wram_simp
  have x₃c1 : x₃.regs c1 = ((T.Y.map (actF T.basis g)).filterMap (notMemF T.Z)).length := by
    subst hx₃; wram_simp
  have x₃ay : x₃.regs ay = AY := by subst hx₃; wram_simp [y₂ay]
  have x₃zero : x₃.regs zero = 0 := by subst hx₃; wram_simp [y₂zero]
  have x₃one : x₃.regs one = 1 := by subst hx₃; wram_simp [k₂ one (by decide), x₂one]
  have x₃pT : x₃.regs pT = PT := by subst hx₃; wram_simp [k₂ pT (by decide), x₂pT]
  have x₃pg : x₃.regs pg = PG := by subst hx₃; wram_simp [k₂ pg (by decide), x₂pg]
  have x₃beta : x₃.regs beta = radix w := by subst hx₃; wram_simp [y₂beta]
  have x₃half : x₃.regs half = w / 2 := by subst hx₃; wram_simp [y₂half]
  have hZ₃ : VecListAt w x₃.mem PZ T.Z.get F₂ := by
    rw [em₃]; exact Proj.vecListAt_mono (hZ₂.mono_mem fun b hb => by rw [hm₂ b hb, em₂]) hlo₂'
  have hA₃ : VecListAt w x₃.mem AY (T.Y.map (actF T.basis g)).get F₂ := by
    rw [em₃]; exact Proj.vecListAt_mono (hA₂.mono_mem fun b hb => by rw [hm₂ b hb, em₂]) hlo₂'
  wram_call ((MapW.exec (notMemCode n) 2 1 le_rfl le_rfl (by omega) hw (x₃.comap bM)
    (e := T.Y.map (actF T.basis g)) (l := T.Z) (f := F₂) (by exact c₃) (by exact c₄)
    (by exact c₅) (by show VecListAt w x₃.mem (x₃.regs mPe) _ F₂; rw [c₂]; exact hA₃)
    (by show ArrAt _ 2 w x₃.mem (x₃.regs mPa) _ F₂; rw [c₁]; exact arrAt_of_vecListAt hZ₃)
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₃ ⟨⟨hC₃, -⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs mFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₃, hR₃⟩ : ∃ p, y₃.regs mRes = p := ⟨_, rfl⟩
  have hC₃' : ArrAt (vecRep n) 1 w y₃.mem R₃
      (T.Z.filterMap (notMemF (T.Y.map (actF T.basis g)))) F₃ := by
    rw [← hR₃, ← hF₃]; exact hC₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + MapW.time (notMemCode n) w (T.Y.map (actF T.basis g)) T.Z := by
    rw [← hF₃]; exact hhi₃
  have k₃ : ∀ q : Fin 230, 204 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (le_trans (by decide) hq))
  have hm₃ : ∀ b < F₂, y₃.mem b = y₂.mem b := fun b hb => by rw [hmem₃ b hb, em₃]
  have hmx : ∀ b < f, y₃.mem b = x.mem b := fun b hb => by
    rw [hm₃ b (by omega), hm₂ b (by omega), hm₁ b hb]
  have hcnt₂ : y₃.mem R₃ = (T.Z.filterMap (notMemF (T.Y.map (actF T.basis g)))).length :=
    hC₃'.2.2.1
  have y₃c1 : y₃.regs c1 = ((T.Y.map (actF T.basis g)).filterMap (notMemF T.Z)).length := by
    rw [k₃ c1 (by decide), x₃c1]
  have y₃ay : y₃.regs ay = AY := by rw [k₃ ay (by decide), x₃ay]
  have y₃zero : y₃.regs zero = 0 := by rw [k₃ zero (by decide), x₃zero]
  have y₃one : y₃.regs one = 1 := by rw [k₃ one (by decide), x₃one]
  have y₃pT : y₃.regs pT = PT := by rw [k₃ pT (by decide), x₃pT]
  have y₃pg : y₃.regs pg = PG := by rw [k₃ pg (by decide), x₃pg]
  have y₃beta : y₃.regs beta = radix w := by rw [k₃ beta (by decide), x₃beta]
  have y₃half : y₃.regs half = w / 2 := by rw [k₃ half (by decide), x₃half]
  have hiff : ((T.Y.map (actF T.basis g)).filterMap (notMemF T.Z)).length +
      (T.Z.filterMap (notMemF (T.Y.map (actF T.basis g)))).length = 0 ↔
      (T.Y.map (T.act g)).toFinset = T.Z.toFinset := by
    rw [act_eq_actF, toFinset_eq_iff, ← filterMap_notMem_eq_nil_iff,
      ← filterMap_notMem_eq_nil_iff, ← List.length_eq_zero_iff, ← List.length_eq_zero_iff]
    omega
  have fsum : Fits w (((T.Y.map (actF T.basis g)).filterMap (notMemF T.Z)).length +
      (T.Z.filterMap (notMemF (T.Y.map (actF T.basis g)))).length) := by
    have e₁ := (List.length_filterMap_le (notMemF T.Z) (T.Y.map (actF T.basis g)))
    have e₂ := (List.length_filterMap_le (notMemF (T.Y.map (actF T.basis g))) T.Z)
    have e₃ : (T.Y.map (actF T.basis g)).length ≤
        MapW.time (notMemCode n) w T.Z (T.Y.map (actF T.basis g)) := by
      unfold MapW.time
      have := Nat.le_mul_of_pos_right (T.Y.map (actF T.basis g)).length
        (show 0 < MapW.sumTime (notMemCode n) w T.Z (T.Y.map (actF T.basis g)) + 50 by omega)
      omega
    have e₄ : T.Z.length ≤ MapW.time (notMemCode n) w (T.Y.map (actF T.basis g)) T.Z := by
      unfold MapW.time
      have := Nat.le_mul_of_pos_right T.Z.length
        (show 0 < MapW.sumTime (notMemCode n) w (T.Y.map (actF T.basis g)) T.Z + 50 by omega)
      omega
    exact hfit.of_le (by omega)
  by_cases hE : (T.Y.map (T.act g)).toFinset = T.Z.toFinset
  · have h0' : ((T.Y.map (actF T.basis g)).filterMap (notMemF T.Z)).length +
        (T.Z.filterMap (notMemF (T.Y.map (actF T.basis g)))).length = 0 := hiff.2 hE
    wram_exec [hR₃, hcnt₂, hF₃, y₃c1, h0', y₃zero, y₃one]
    refine ⟨⟨?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun b hb => by wram_simp; exact hmx b hb, fun q hq => ?_⟩
    · wram_simp
      rw [y₃ay]
      exact Proj.vecListAt_mono (hV₁'.mono_mem fun b hb => by
        rw [hm₃ b (by omega), hm₂ b hb]) (by omega)
    · wram_simp; rw [ite_eq_left hE]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; rw [y₃pT, hPT]
      · wram_simp; rw [y₃pg, hPG]
      · wram_simp; rw [y₃beta, hbeta]
      · wram_simp; rw [y₃half, hhalf]
  · have h0' : ((T.Y.map (actF T.basis g)).filterMap (notMemF T.Z)).length +
        (T.Z.filterMap (notMemF (T.Y.map (actF T.basis g)))).length ≠ 0 :=
      fun h => hE (hiff.1 h)
    wram_exec [hR₃, hcnt₂, hF₃, y₃c1, h0', y₃zero, y₃one]
    refine ⟨⟨?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun b hb => by wram_simp; exact hmx b hb, fun q hq => ?_⟩
    · wram_simp
      rw [y₃ay]
      exact Proj.vecListAt_mono (hV₁'.mono_mem fun b hb => by
        rw [hm₃ b (by omega), hm₂ b hb]) (by omega)
    · wram_simp; rw [ite_eq_right hE]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp; rw [y₃pT, hPT]
      · wram_simp; rw [y₃pg, hPG]
      · wram_simp; rw [y₃beta, hbeta]
      · wram_simp; rw [y₃half, hhalf]

end LeafEqW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
