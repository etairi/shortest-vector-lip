import SingleExponentialLIP.WordRAM.Machine.AsmPhase2
import SingleExponentialLIP.WordRAM.Machine.AsmPhase4
import SingleExponentialLIP.WordRAM.Machine.AsmPhase6

/-!
# Lemma 18 on the word RAM: key filters by a key vector

Continuation of `AsmPhase6.lean` (the phases of the assembly of Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the
paper is proved here. The slices of the first calls are `asmSlice π₁ π₂ Y a = (Y.filter (π₁ · = a)).map π₂
= keyFilter (Y.map π₂) (Y.map π₁) a` for a label `a` of the list of new labels (not an index of
the keys), so the key is given by a pointer.

* `eqSndF v p`: `p.1` if `p.2 = v`; `keyFilter_eq_filterMap`: `keyFilter X K v` is the
  `filterMap` of `eqSndF v` over `X.zip K`.
* **`EqSndElem`** (`eqSndCode`): the element routine of `eqSndF` (`VecEqW`), for `MapW`.
* **`KeySliceW`** (`KeySliceW.exec`): `keyFilter X K v` (`VecListAt`) from `X`, `K` (`VecListAt`)
  and `v` (`VecAt`): `ZipW` then `MapW` with `eqSndCode`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-! ### Level F -/

section LevelF

/-- The first entry of a pair whose second entry is `v`. -/
def eqSndF {α β : Type*} [DecidableEq β] (v : β) (p : α × β) : Option α :=
  if p.2 = v then some p.1 else none

/-- **A key filter is a `filterMap`** over the pairs of points and keys. -/
theorem keyFilter_eq_filterMap {α β : Type*} [DecidableEq β] (X : List α) (K : List β) (v : β) :
    Step4CoW.keyFilter X K v = (X.zip K).filterMap (eqSndF v) := by
  unfold Step4CoW.keyFilter
  induction X.zip K with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filter_cons, List.filterMap_cons]
    by_cases hp : p.2 = v
    · rw [ite_eq_left (by simpa using hp), List.map_cons, ih]
      simp [eqSndF, hp]
    · rw [ite_eq_right (by simpa using hp), ih]
      simp [eqSndF, hp]

end LevelF

/-! ### The element routine -/

namespace EqSndElem

/-- Input: the key `v` (preserved). -/
abbrev pe : Fin 100 := 87
/-- Input: the pair `[→x, →k]` (preserved). -/
abbrev pin : Fin 100 := 88
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 100 := 89
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 100 := 90
/-- The first free address. -/
abbrev frontier : Fin 100 := 91
/-- Output: the point `x` if `k = v`. -/
abbrev res : Fin 100 := 92
/-- Output: `1` if `k = v`. -/
abbrev ok : Fin 100 := 93
/-- Constant one. -/
abbrev one : Fin 100 := 94
/-- Constant zero. -/
abbrev zero : Fin 100 := 95
/-- Scratch. -/
abbrev t : Fin 100 := 96

/-- Bank register `VecEqW.pa`. -/
abbrev qPa : Fin 100 := 77
/-- Bank register `VecEqW.pb`. -/
abbrev qPb : Fin 100 := 78
/-- Bank register `VecEqW.beta`. -/
abbrev qBeta : Fin 100 := 79
/-- Bank register `VecEqW.frontier`. -/
abbrev qFrontier : Fin 100 := 80
/-- Bank register `VecEqW.flag`. -/
abbrev qFlag : Fin 100 := 81

/-- The bank of `VecEqW`. -/
abbrev bQ : Fin 87 → Fin 100 := natBank (by norm_num)

/-- **The element routine**: compare the key of the pair with `v` (`VecEqW`); on equality, the
point of the pair. -/
def program : Code .standard 100 := ram[
  one ← #1; zero ← #0; t ← pin + one; t ← *t;
  qPa ← t; qPb ← pe; qBeta ← beta; qFrontier ← frontier;
  ⟪ShellW.VecEqW.program.rename bQ⟫;
  t ← qFlag;
  if t = one then [ ok ← one; res ← *pin ] else [ ok ← zero ] ]

/-- The code data. -/
def data : ElemData := ⟨100, program, pe, pin, beta, half, frontier, res, ok⟩

/-- The digit bound of the comparison. -/
def digits (w : ℕ) {k k' : ℕ} (v : Vec k) (p : Vec k' × Vec k) : ℕ :=
  max (vecDigits w p.2) (vecDigits w v)

/-- The instruction bound (also a bound on the cells). -/
def time (w : ℕ) {k k' : ℕ} (v : Vec k) (p : Vec k' × Vec k) : ℕ :=
  ShellW.VecEqW.time k (digits w v p) + ShellW.VecEqW.alloc (digits w v p) + 20

set_option maxHeartbeats 2000000 in
/-- **The element routine of `eqSndF`.** -/
theorem exec {k k' : ℕ} {w : ℕ} (x : Data 100) {v : Vec k} {p : Vec k' × Vec k} {f : ℕ}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (_hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hv : VecAt w x.mem (x.regs pe) v f)
    (hp : (pairRep (vecRep k') (vecRep k)).At w x.mem (x.regs pin) p f)
    (hfit : Fits w (f + time w v p)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time w v p) fun y =>
      y.regs ok = (if (eqSndF v p).isSome then 1 else 0) ∧
        ∀ b, eqSndF v p = some b → VecAt w y.mem (y.regs res) b (y.regs frontier) := by
  obtain ⟨PI, hPI⟩ : ∃ q, x.regs pin = q := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ q, x.regs pe = q := ⟨_, rfl⟩
  rw [hPI] at hp
  rw [hPE] at hv
  obtain ⟨hp0, hp1, hp2⟩ := hp
  have htm : time w v p = ShellW.VecEqW.time k (digits w v p) +
      ShellW.VecEqW.alloc (digits w v p) + 20 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := h1.of_le (by omega)
  have fp1 : Fits w (PI + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPI, hPE, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bQ ShellW.VecEqW.pa) = x.mem (PI + 1) := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bQ ShellW.VecEqW.pb) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bQ ShellW.VecEqW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bQ ShellW.VecEqW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 100, 87 ≤ q.val → q ≠ t → q ≠ one → q ≠ zero → x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ qPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ qPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ qBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ qFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  wram_call (ShellW.VecEqW.exec_rename bQ (natBank_injective _) hw x₁ (u := p.2) (v := v)
    (f := f) (ℓ := digits w v p) a₃ a₄ (by rw [a₁, em₁]; exact hp2) (by rw [a₂, em₁]; exact hv)
    (fun i => (ratDigits_le_vecDigits w p.2 i).trans (le_max_left _ _))
    (fun i => (ratDigits_le_vecDigits w v i).trans (le_max_right _ _)) (hfit.of_le (by omega)))
    with y₁ ⟨hfl₁, hfr₁, hmem₁, -, -, -, hout₁⟩
  have k₁ : ∀ q : Fin 100, 87 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hfl : y₁.regs qFlag = if p.2 = v then 1 else 0 := hfl₁
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide), x₁zero]
  have y₁pin : y₁.regs pin = PI := by
    rw [k₁ pin (by decide), g₁ pin (by decide) (by decide) (by decide) (by decide), hPI]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hyP : y₁.mem PI = x.mem PI := hm₁ PI (by omega)
  have y₁fr : y₁.regs frontier = f := by
    rw [k₁ frontier (by decide), g₁ frontier (by decide) (by decide) (by decide) (by decide), hf]
  have kk : ∀ q : Fin 100, 87 ≤ q.val → q ≠ t → q ≠ one → q ≠ zero → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ h₃ => by rw [k₁ q hq, g₁ q hq h₁ h₂ h₃]
  by_cases hk : p.2 = v
  · have hfl' : y₁.regs qFlag = 1 := by rw [hfl, ite_eq_left hk]
    wram_exec [hfl', y₁one, y₁pin, hyP]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; rw [y₁fr], by wram_simp; rw [y₁fr]; omega,
      fun a ha => by wram_simp; exact hm₁ a ha, fun q hq => ?_⟩
    · wram_simp; simp [eqSndF, hk]
    · have hb' : b = p.1 := by simp [eqSndF, hk] at hb; exact hb.symm
      subst hb'
      wram_simp
      rw [y₁fr]
      exact (vecRep k').mono_mem hp1 fun a ha => hm₁ a ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals (wram_simp; exact kk _ (by decide) (by decide) (by decide) (by decide))
  · have hfl' : y₁.regs qFlag ≠ 1 := by rw [hfl, ite_eq_right hk]; omega
    wram_exec [hfl', y₁one, y₁zero]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; rw [y₁fr], by wram_simp; rw [y₁fr]; omega,
      fun a ha => by wram_simp; exact hm₁ a ha, fun q hq => ?_⟩
    · wram_simp; simp [eqSndF, hk]
    · simp [eqSndF, hk] at hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      all_goals (wram_simp; exact kk _ (by decide) (by decide) (by decide) (by decide))

end EqSndElem

/-- **The element routine of `eqSndF`** (contract `ElemCode`), for every dimension. -/
def eqSndCode (k k' : ℕ) :
    ElemCode EqSndElem.data (vecRep k) (pairRep (vecRep k') (vecRep k)) (vecRep k')
      (fun v p => eqSndF v p) where
  roles_nodup := by decide
  time := fun w v p => EqSndElem.time w v p
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    EqSndElem.exec x hw hbeta hhalf hf he ha hfit

/-! ### Key filters by a key vector -/

namespace KeySliceW

/-- Input: the points `X` (preserved). -/
abbrev px : Fin 150 := 134
/-- Input: the keys `K` (preserved). -/
abbrev pk : Fin 150 := 135
/-- Input: the key vector `v` (preserved). -/
abbrev pv : Fin 150 := 136
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 150 := 137
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 150 := 138
/-- The first free address. -/
abbrev frontier : Fin 150 := 139
/-- Output: the address of the slice. -/
abbrev res : Fin 150 := 140
/-- The pairs of points and keys. -/
abbrev pz : Fin 150 := 141
/-- Scratch. -/
abbrev t : Fin 150 := 142
/-- The dimension of the points. -/
abbrev dv : Fin 150 := 143

/-- Bank register `ZipW.pa`. -/
abbrev zPa : Fin 150 := 0
/-- Bank register `ZipW.pb`. -/
abbrev zPb : Fin 150 := 1
/-- Bank register `ZipW.frontier`. -/
abbrev zFrontier : Fin 150 := 2
/-- Bank register `ZipW.res`. -/
abbrev zRes : Fin 150 := 3
/-- Bank register `MapW.pa`. -/
abbrev mPa : Fin 150 := 110
/-- Bank register `MapW.pe`. -/
abbrev mPe : Fin 150 := 111
/-- Bank register `MapW.beta`. -/
abbrev mBeta : Fin 150 := 112
/-- Bank register `MapW.half`. -/
abbrev mHalf : Fin 150 := 113
/-- Bank register `MapW.frontier`. -/
abbrev mFrontier : Fin 150 := 114
/-- Bank register `MapW.res`. -/
abbrev mRes : Fin 150 := 115
/-- Bank register `MapW.dimv`. -/
abbrev mDimv : Fin 150 := 116

/-- The bank of `ZipW`. -/
abbrev bZ : Fin 16 → Fin 150 := natBank (by norm_num)
/-- The bank of `MapW` with `eqSndCode`. -/
abbrev bM : Fin (EqSndElem.data.r + 34) → Fin 150 := natBank (by decide)

/-- **The key filter**: the pairs of points and keys (`ZipW`), then the points whose key is `v`
(`MapW` with `eqSndCode`), with the dimension of the points in the header. -/
def program : Code .standard 150 := ram[
  zPa ← px; zPb ← pk; zFrontier ← frontier;
  ⟪(ZipW.program 2 2).rename bZ⟫;
  pz ← zRes; frontier ← zFrontier;
  t ← #1; t ← px + t; dv ← *t;
  mPa ← pz; mPe ← pv; mBeta ← beta; mHalf ← half; mFrontier ← frontier; mDimv ← dv;
  ⟪(MapW.program EqSndElem.data 1 2).rename bM⟫;
  res ← mRes; frontier ← mFrontier ]

/-- The instruction bound (also a bound on the cells). -/
def time (w : ℕ) {k k' : ℕ} (X : List (Vec k')) (K : List (Vec k)) (v : Vec k) : ℕ :=
  ZipW.time X.length + MapW.time (eqSndCode k k') w v (X.zip K) + 20

set_option maxHeartbeats 4000000 in
/-- **The key filter on the word RAM.** For `w ≥ 2`, points `X` at `px` and keys `K` at `pk`
(`VecListAt`, equal lengths) and a key vector `v` at `pv` (`VecAt`), below the frontier `f`,
with `f + time w X K v` fitting a word, the program leaves at `res` the list
`Step4CoW.keyFilter X K v` (`VecListAt`), within `time w X K v` instructions; in the shape
`CitedRun` (`px`, `pk`, `pv`, `beta`, `half` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 150) {k k' : ℕ} {X : List (Vec k')}
    {K : List (Vec k)} {v : Vec k} {f : ℕ} (hlen : X.length = K.length)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hX : VecListAt w x.mem (x.regs px) X.get f) (hK : VecListAt w x.mem (x.regs pk) K.get f)
    (hv : VecAt w x.mem (x.regs pv) v f) (hfit : Fits w (f + time w X K v)) :
    CitedRun w program x frontier [px, pk, pv, beta, half] f (time w X K v) fun y =>
      VecListAt w y.mem (y.regs res) (Step4CoW.keyFilter X K v).get (y.regs frontier) := by
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  obtain ⟨PK, hPK⟩ : ∃ p, x.regs pk = p := ⟨_, rfl⟩
  obtain ⟨PV, hPV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hPX] at hX
  rw [hPK] at hK
  rw [hPV] at hv
  have hXd : x.mem (PX + 1) = k' := hX.2.2.1
  have htm : time w X K v = ZipW.time X.length + MapW.time (eqSndCode k k') w v (X.zip K) + 20 :=
    rfl
  have fp1 : Fits w (PX + 1) := hfit.of_le (by have := hX.1; omega)
  have h1 : Fits w 1 := fits_one (by omega)
  unfold CitedRun program
  wram_exec [hPX, hPK, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bZ ZipW.pa) = PX := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bZ ZipW.pb) = PK := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bZ ZipW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 150, 134 ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ : q ≠ zPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ zPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ zFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hXz : ArrAt (vecRep k') 2 w (x₁.comap bZ).mem ((x₁.comap bZ).regs ZipW.pa) X f := by
    show ArrAt (vecRep k') 2 w x₁.mem (x₁.regs (bZ ZipW.pa)) X f
    rw [a₁, em₁]; exact arrAt_of_vecListAt hX
  have hKz : ArrAt (vecRep k) 2 w (x₁.comap bZ).mem ((x₁.comap bZ).regs ZipW.pb) K f := by
    show ArrAt (vecRep k) 2 w x₁.mem (x₁.regs (bZ ZipW.pb)) K f
    rw [a₂, em₁]; exact arrAt_of_vecListAt hK
  wram_call ((ZipW.exec (RA := vecRep k') (RB := vecRep k) hw (x₁.comap bZ) 2 2 le_rfl le_rfl
    (la := X) (lb := K) (f := f) hlen a₃
    hXz hKz
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨⟨hZ₁, hres₁⟩, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs zFrontier = F := ⟨_, rfl⟩
  have hres₁' : y₁.regs zRes = f := hres₁
  have hZ₁' : ArrAt (pairRep (vecRep k') (vecRep k)) 1 w y₁.mem f (X.zip K) F₁ := by
    rw [← hres₁', ← hF₁]; exact hZ₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + ZipW.time X.length := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 150, 134 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁px : y₁.regs px = PX := by rw [k₁ px (by decide), g₁ px (by decide), hPX]
  have y₁pv : y₁.regs pv = PV := by rw [k₁ pv (by decide), g₁ pv (by decide), hPV]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), g₁ beta (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), g₁ half (by decide), hhalf]
  have hyd : y₁.mem (PX + 1) = k' := by rw [hm₁ _ (by have := hX.1; omega), hXd]
  wram_exec [hres₁', hF₁, y₁px, hyd, y₁pv, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs mPa = f := by subst hx₂; wram_simp
  have b₂ : x₂.regs mPe = PV := by subst hx₂; wram_simp
  have b₃ : x₂.regs mBeta = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs mHalf = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs mFrontier = F₁ := by subst hx₂; wram_simp
  have b₆ : x₂.regs mDimv = k' := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 150, 134 ≤ q.val → q ≠ pz → q ≠ frontier → q ≠ t → q ≠ dv →
      x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    have n₁ : q ≠ mPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPe := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ mDimv := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hv₂ : VecAt w x₂.mem PV v F₁ := by
    rw [em₂]; exact RatVec.vecAt_mono (hv.mono_mem hm₁) hlo₁'
  have hZ₂ : ArrAt (pairRep (vecRep k') (vecRep k)) 1 w x₂.mem f (X.zip K) F₁ := by
    rw [em₂]; exact hZ₁'
  wram_call ((MapW.exec (eqSndCode k k') 1 2 (by omega) (by omega) le_rfl hw (x₂.comap bM)
    (e := v) (l := X.zip K) (f := F₁) (by exact b₃) (by exact b₄) (by exact b₅)
    (by show VecAt w x₂.mem (x₂.regs mPe) v F₁; rw [b₂]; exact hv₂)
    (by show ArrAt _ 1 w x₂.mem (x₂.regs mPa) (X.zip K) F₁; rw [b₁]; exact hZ₂)
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₂ ⟨⟨hA₂, hd₂⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs mRes = p := ⟨_, rfl⟩
  have hA₂' : ArrAt (vecRep k') 2 w y₂.mem R₂ ((X.zip K).filterMap (eqSndF v)) F₂ := by
    rw [← hR₂, ← hF₂]; exact hA₂
  have hd₂' : y₂.mem (R₂ + 1) = k' := by
    have h₁ : y₂.mem (y₂.regs mRes + 1) = x₂.regs mDimv := hd₂ trivial
    rw [← hR₂, h₁, b₆]
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + MapW.time (eqSndCode k k') w v (X.zip K) := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 150, 134 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by decide) hq))
  have hm₂ : ∀ a < F₁, y₂.mem a = x₂.mem a := hmem₂
  have hmx : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hm₂ a (by omega), em₂, hm₁ a ha]
  have hV : VecListAt w y₂.mem R₂ (Step4CoW.keyFilter X K v).get F₂ := by
    rw [keyFilter_eq_filterMap]
    exact vecListAt_iff.2 ⟨hA₂', hd₂'⟩
  have kq : ∀ q : Fin 150, 134 ≤ q.val → q ≠ pz → q ≠ frontier → q ≠ t → q ≠ dv →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [k₂ q hq, g₂ q hq h₁ h₂ h₃ h₄, k₁ q hq, g₁ q hq]
  wram_exec [hR₂, hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hmx a ha,
    fun q hq => ?_⟩
  · wram_simp; exact hV
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals (wram_simp; exact kq _ (by decide) (by decide) (by decide) (by decide) (by decide))

end KeySliceW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
