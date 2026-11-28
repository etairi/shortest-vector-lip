import SingleExponentialLIP.WordRAM.Machine.AsmPhase4
import SingleExponentialLIP.WordRAM.Groups.PointFilter2

/-!
# Lemma 18 on the word RAM: label maps, linear maps and translations of vectors

Continuation of `AsmPhase4.lean` (the phases of the assembly of Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the
paper is proved here. The first-order instances `AsmTab` read their pieces at mapped labels
(`asmKeys`): translations `z ↦ a + z` and label maps `z ↦ g z`, and the target tables through
linear maps `z ↦ (linApplyF s r z).getD 0`. This file computes these maps.

* `actF basis g`: the label map `z ↦ g z` of `g ∈ GL_d(ℤ)` in the basis `basis`
  (`CosetF.applyF` of `⟨d, basis, basis, []⟩`; `AsmTab.act` and `AsmKey.eval` are instances,
  `act_eq_actF`, `eval_act_eq_actF`).
* **`ActListW`** (`ActListW.exec`): `L.map (actF basis g)`: the images of the basis under `g`
  (`ImageW`), then the linear map sending them back to the basis (`Step4CoW.BwdW`).
* **`LinApplyW`** (`LinApplyW.exec`): `(linApplyF s r z).getD 0` for one vector (`BwdW` on a
  singleton).
* **`VecAddW`** (`VecAddW.exec`): `a + z` (`LinComb` with the coefficients `1, 1`).

The size parameters of the called routines are the actual bit lengths of the data (`famBits`,
`listBits`, `intMatBits`), so the times are stated in bit lengths.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

/-! ### Sizes and the label maps -/

section LevelF

variable {n n' : ℕ}

/-- The largest bit length of an entry of a vector of the list. -/
def listBits {k : ℕ} (L : List (Vec k)) : ℕ := (L.map vecBits).foldr max 0

/-- An entry of a vector of the list has at most `listBits` bits. -/
theorem ratBits_le_listBits {k : ℕ} {L : List (Vec k)} {u : Vec k} (hu : u ∈ L) (i : Fin k) :
    ratBits (u i) ≤ listBits L :=
  (ratBits_le_vecBits u i).trans (le_foldr_max vecBits hu)

/-- **The label map** of `g ∈ GL_d(ℤ)` in the basis `basis`: `CosetF.applyF` of the coset
`⟨d, basis, basis, []⟩` (`0` outside the span of the basis). -/
def actF {d : ℕ} (basis : Fin d → Vec n) (g : GL (Fin d) ℤ) (z : Vec n) : Vec n :=
  (⟨d, basis, basis, []⟩ : CosetF n n).applyF g z

/-- The label maps of a first-order instance are `actF` (the generators play no role). -/
theorem act_eq_actF (T : AsmTab n n') (g : GL (Fin T.w) ℤ) : T.act g = actF T.basis g :=
  rfl

/-- The label map of a pending map is `actF`. -/
theorem eval_act_eq_actF {d : ℕ} (basis : Fin d → Vec n) (g : GL (Fin d) ℤ) :
    (AsmKey.act d basis g).eval = actF basis g :=
  rfl

/-- The label map is the relabeling `step4BwdF` of the coset `⟨d, image, basis, []⟩`. -/
theorem actF_eq_step4BwdF {d : ℕ} (basis : Fin d → Vec n) (g : GL (Fin d) ℤ) :
    actF basis g = step4BwdF (⟨d, (⟨d, basis, basis, []⟩ : CosetF n n).image g, basis, []⟩ :
      CosetF n n) :=
  rfl

/-- The linear map `s i ↦ r i` is the relabeling `step4BwdF` of the coset `⟨d, r, s, []⟩`. -/
theorem linApplyF_getD_eq_step4BwdF {d : ℕ} (s : Fin d → Vec n) (r : Fin d → Vec n')
    (z : Vec n) : (linApplyF s r z).getD 0 = step4BwdF (⟨d, r, s, []⟩ : CosetF n' n) z :=
  rfl

end LevelF

/-! ### Label maps on a list -/

namespace ActListW

open Step4CoW

/-- Input: the basis (preserved). -/
abbrev pb : Fin 160 := 142
/-- Input: the matrix of `g` (preserved). -/
abbrev pg : Fin 160 := 143
/-- Input: the list (preserved). -/
abbrev pl : Fin 160 := 144
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 160 := 145
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 160 := 146
/-- The first free address. -/
abbrev frontier : Fin 160 := 147
/-- Output: the address of the mapped list. -/
abbrev res : Fin 160 := 148
/-- Constant zero. -/
abbrev zero : Fin 160 := 149
/-- Constant one. -/
abbrev one : Fin 160 := 150
/-- Constant two. -/
abbrev two : Fin 160 := 151
/-- Constant three. -/
abbrev three : Fin 160 := 152
/-- Scratch. -/
abbrev t : Fin 160 := 153
/-- The empty list of generators. -/
abbrev gl : Fin 160 := 154
/-- The coset `⟨d, basis, basis, []⟩`. -/
abbrev c0 : Fin 160 := 155
/-- The coset `⟨d, image, basis, []⟩`. -/
abbrev c1 : Fin 160 := 156
/-- The images of the basis. -/
abbrev img : Fin 160 := 157
/-- The rank `d`. -/
abbrev dd : Fin 160 := 158

/-- Bank register `ImageW.pc`. -/
abbrev iPc : Fin 160 := 119
/-- Bank register `ImageW.pg`. -/
abbrev iPg : Fin 160 := 120
/-- Bank register `ImageW.beta`. -/
abbrev iBeta : Fin 160 := 121
/-- Bank register `ImageW.half`. -/
abbrev iHalf : Fin 160 := 122
/-- Bank register `ImageW.frontier`. -/
abbrev iFrontier : Fin 160 := 123
/-- Bank register `ImageW.res`. -/
abbrev iRes : Fin 160 := 124
/-- Bank register `BwdW.pc`. -/
abbrev wPc : Fin 160 := 124
/-- Bank register `BwdW.pl`. -/
abbrev wPl : Fin 160 := 125
/-- Bank register `BwdW.beta`. -/
abbrev wBeta : Fin 160 := 126
/-- Bank register `BwdW.half`. -/
abbrev wHalf : Fin 160 := 127
/-- Bank register `BwdW.frontier`. -/
abbrev wFrontier : Fin 160 := 128
/-- Bank register `BwdW.res`. -/
abbrev wRes : Fin 160 := 129

/-- The bank of `ImageW`. -/
abbrev bI : Fin 127 → Fin 160 := natBank (by norm_num)
/-- The bank of `BwdW`. -/
abbrev bW : Fin 142 → Fin 160 := natBank (by norm_num)

/-- **The label map on a list**: the records of the empty generator list `[0]` and of the coset
`⟨d, basis, basis, []⟩`, the images of the basis under `g` (`ImageW`), the record of the coset
`⟨d, image, basis, []⟩`, and the relabeling of the list by it (`BwdW`). -/
def program : Code .standard 160 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; dd ← *pb;
  gl ← frontier; *gl ← zero;
  c0 ← gl + one; *c0 ← dd; t ← c0 + one; *t ← pb; t ← c0 + two; *t ← pb; t ← c0 + three;
  *t ← gl; frontier ← t + one;
  iPc ← c0; iPg ← pg; iBeta ← beta; iHalf ← half; iFrontier ← frontier;
  ⟪ImageW.program.rename bI⟫;
  img ← iRes; frontier ← iFrontier;
  c1 ← frontier; *c1 ← dd; t ← c1 + one; *t ← img; t ← c1 + two; *t ← pb; t ← c1 + three;
  *t ← gl; frontier ← t + one;
  wPc ← c1; wPl ← pl; wBeta ← beta; wHalf ← half; wFrontier ← frontier;
  ⟪BwdW.program.rename bW⟫;
  res ← wRes; frontier ← wFrontier ]

variable {n : ℕ}

/-- The coset `⟨d, basis, basis, []⟩` of the label maps. -/
abbrev cos0 {d : ℕ} (basis : Fin d → Vec n) : CosetF n n := ⟨d, basis, basis, []⟩

/-- The coset `⟨d, image, basis, []⟩` whose relabeling is the label map of `g`. -/
abbrev cos1 {d : ℕ} (basis : Fin d → Vec n) (g : GL (Fin d) ℤ) : CosetF n n :=
  ⟨d, (cos0 basis).image g, basis, []⟩

/-- The bit bound of `ImageW`: the basis and the matrix. -/
def imgB {d : ℕ} (basis : Fin d → Vec n) (g : GL (Fin d) ℤ) : ℕ :=
  max (famBits basis) (intMatBits g.1)

/-- The bit bound of the inputs of `BwdW`: the basis and the list. -/
def bwdB {d : ℕ} (basis : Fin d → Vec n) (L : List (Vec n)) : ℕ := max (famBits basis) (listBits L)

/-- The bit bound of the coefficients of `BwdW`: the images and the solutions. -/
def bwdβ {d : ℕ} (basis : Fin d → Vec n) (g : GL (Fin d) ℤ) (L : List (Vec n)) : ℕ :=
  max (famBits ((⟨d, basis, basis, []⟩ : CosetF n n).image g)) (2 * relK n d (bwdB basis L))

/-- **The instruction bound** (also a bound on the cells). -/
def time {d : ℕ} (basis : Fin d → Vec n) (g : GL (Fin d) ℤ) (L : List (Vec n)) : ℕ :=
  ImageW.time d n (imgB basis g) + ImageW.alloc d n (imgB basis g) +
    BwdW.time n n d (bwdB basis L) (bwdβ basis g L) L.length +
    BwdW.alloc n n d (bwdB basis L) (bwdβ basis g L) L.length + 60

set_option maxHeartbeats 4000000 in
/-- **The label map on a list on the word RAM.** For `w ≥ 2`, a basis `basis : Fin d → Vec n` at
`pb` (`VecListAt`), the matrix of `g ∈ GL_d(ℤ)` at `pg` (`IntMatTableAt`) and a list `L` at `pl`
(`VecListAt`), below the frontier `f`, with `f + time basis g L` fitting a word, the program
leaves at `res` the list `L.map (actF basis g)` (`VecListAt`), within `time basis g L`
instructions; in the shape `CitedRun` (`pb`, `pg`, `pl`, `beta`, `half` preserved). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {d : ℕ} {basis : Fin d → Vec n}
    {g : GL (Fin d) ℤ} {L : List (Vec n)} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hb : VecListAt w x.mem (x.regs pb) basis f) (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hL : VecListAt w x.mem (x.regs pl) L.get f) (hfit : Fits w (f + time basis g L)) :
    CitedRun w program x frontier [pb, pg, pl, beta, half] f (time basis g L) fun y =>
      VecListAt w y.mem (y.regs res) (L.map (actF basis g)).get (y.regs frontier) := by
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPB] at hb
  rw [hPG] at hg
  rw [hPL] at hL
  have hbd : x.mem PB = d := hb.2.1
  have htm : time basis g L = ImageW.time d n (imgB basis g) + ImageW.alloc d n (imgB basis g) +
      BwdW.time n n d (bwdB basis L) (bwdβ basis g L) L.length +
      BwdW.alloc n n d (bwdB basis L) (bwdβ basis g L) L.length + 60 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hb0 : Fits w 0 := h1.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + 2) := hfit.of_le (by omega)
  have f4 : Fits w (f + 1 + 3) := hfit.of_le (by omega)
  have f5 : Fits w (f + 1 + 3 + 1) := hfit.of_le (by omega)
  -- the coset `⟨d, basis, basis, []⟩`
  unfold CitedRun program
  wram_exec [hPB, hbd, hf, hPG]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have hC0 : CosetAt w x₁.mem (f + 1) (cos0 basis) (f + 5) := by
    refine ⟨le_refl _, by subst hx₁; wram_simp, ?_, ?_,
      ⟨by subst hx₁; wram_simp; simp, by subst hx₁; wram_simp; rfl,
        fun k hk => absurd hk (by simp)⟩⟩
    · have e : x₁.mem (f + 1 + 1) = PB := by subst hx₁; wram_simp
      rw [e]
      exact Proj.vecListAt_mono (hb.mono_mem em₁) (by omega)
    · have e : x₁.mem (f + 1 + 2) = PB := by subst hx₁; wram_simp
      rw [e]
      exact Proj.vecListAt_mono (hb.mono_mem em₁) (by omega)
  have hg₁ : IntMatTableAt w x₁.mem PG g.1 (f + 5) := (hg.mono_mem em₁).mono (by omega)
  have a₁ : x₁.regs (bI ImageW.pc) = f + 1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bI ImageW.pg) = PG := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bI ImageW.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₄ : x₁.regs (bI ImageW.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₅ : x₁.regs (bI ImageW.frontier) = f + 5 := by subst hx₁; wram_simp
  have x₁dd : x₁.regs dd = d := by subst hx₁; wram_simp
  have x₁gl : x₁.regs gl = f := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  have x₁pb : x₁.regs pb = PB := by subst hx₁; wram_simp [hPB]
  have x₁pg : x₁.regs pg = PG := by subst hx₁; wram_simp [hPG]
  have x₁pl : x₁.regs pl = PL := by subst hx₁; wram_simp [hPL]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hfI : Fits w (f + 5 + ImageW.alloc d n (imgB basis g)) := hfit.of_le (by omega)
  wram_call (ImageW.exec_rename bI (natBank_injective _) hw x₁ (C := cos0 basis)
    (g := g) (f := f + 5) (β := imgB basis g) a₃ a₄ a₅ (by rw [a₁]; exact hC0)
    (by rw [a₂]; exact hg₁)
    (fun k j => (ratBits_le_famBits basis k j).trans (le_max_left _ _))
    (fun k i => (ratBits_le_intMatBits g.1 k i).trans (le_max_right _ _)) hfI)
    with y₁ ⟨hlo₁, hI₁, hhi₁, hmem₁, -, -, -, -, hout₁⟩
  obtain ⟨IM, hIM⟩ : ∃ p, y₁.regs iRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs iFrontier = F := ⟨_, rfl⟩
  have hI₁' : VecListAt w y₁.mem IM ((cos0 basis).image g) F₁ := by
    rw [← hIM, ← hF₁]; exact hI₁
  have hhi₁' : F₁ ≤ f + 5 + ImageW.alloc d n (imgB basis g) := by rw [← hF₁]; exact hhi₁
  have hIM₁ : f + 5 ≤ IM := by rw [← hIM]; exact hlo₁
  have hIF₁ : f + 5 ≤ F₁ := by have := hI₁'.1; omega
  have k₁ : ∀ q : Fin 160, 142 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₁ : ∀ a < f + 5, y₁.mem a = x₁.mem a := hmem₁
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by decide), x₁dd]
  have y₁gl : y₁.regs gl = f := by rw [k₁ gl (by decide), x₁gl]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have y₁three : y₁.regs three = 3 := by rw [k₁ three (by decide), x₁three]
  have y₁pb : y₁.regs pb = PB := by rw [k₁ pb (by decide), x₁pb]
  have y₁pg : y₁.regs pg = PG := by rw [k₁ pg (by decide), x₁pg]
  have y₁pl : y₁.regs pl = PL := by rw [k₁ pl (by decide), x₁pl]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), x₁half]
  have f6 : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have f7 : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have f8 : Fits w (F₁ + 3) := hfit.of_le (by omega)
  have f9 : Fits w (F₁ + 3 + 1) := hfit.of_le (by omega)
  -- the coset `⟨d, image, basis, []⟩`
  wram_exec [hIM, hF₁, y₁dd, y₁gl, y₁one, y₁two, y₁three, y₁pb, y₁pl, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : ∀ a < F₁, x₂.mem a = y₁.mem a := fun a ha => by subst hx₂; wram_simp
  have hmx₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by
    rw [em₂ a (by omega), hm₁ a (by omega), em₁ a ha]
  have hC1W : CosetAt w x₂.mem F₁ (cos1 basis g) (F₁ + 4) := by
    refine ⟨le_refl _, by subst hx₂; wram_simp, ?_, ?_,
      ⟨by subst hx₂; wram_simp; simp; omega,
      by subst hx₂; wram_simp; rw [hm₁ f (by omega)]; subst hx₁; wram_simp; rfl,
      fun k hk => absurd hk (by simp)⟩⟩
    · have e : x₂.mem (F₁ + 1) = IM := by subst hx₂; wram_simp
      rw [e]
      exact Proj.vecListAt_mono (hI₁'.mono_mem em₂) (by omega)
    · have e : x₂.mem (F₁ + 2) = PB := by subst hx₂; wram_simp
      rw [e]
      exact Proj.vecListAt_mono (hb.mono_mem hmx₂) (by omega)
  have hL₂ : VecListAt w x₂.mem PL L.get (F₁ + 4) :=
    Proj.vecListAt_mono (hL.mono_mem hmx₂) (by omega)
  have b₁ : x₂.regs (bW BwdW.pc) = F₁ := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bW BwdW.pl) = PL := by subst hx₂; wram_simp [y₁pl]
  have b₃ : x₂.regs (bW BwdW.beta) = radix w := by subst hx₂; wram_simp [y₁beta]
  have b₄ : x₂.regs (bW BwdW.half) = w / 2 := by subst hx₂; wram_simp [y₁half]
  have b₅ : x₂.regs (bW BwdW.frontier) = F₁ + 4 := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 160, 142 ≤ q.val → q ≠ img → q ≠ frontier → q ≠ c1 → q ≠ t →
      x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    have n₁ : q ≠ wPc := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ wPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ wBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ wHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ wFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hsrcb : ∀ k l, ratBits ((cos1 basis g).src k l) ≤ bwdβ basis g L := fun k l =>
    (ratBits_le_famBits _ k l).trans (le_max_left _ _)
  have hfW : Fits w (F₁ + 4 + BwdW.alloc n n d (bwdB basis L) (bwdβ basis g L) L.length) :=
    hfit.of_le (by omega)
  wram_call (BwdW.exec hw (x₂.comap bW) (C := cos1 basis g) (L := L) (f := F₁ + 4)
    (b := bwdB basis L) (β := bwdβ basis g L) b₃ b₄ b₅
    (by show CosetAt w x₂.mem (x₂.regs (bW BwdW.pc)) _ _; rw [b₁]; exact hC1W)
    (by show VecListAt w x₂.mem (x₂.regs (bW BwdW.pl)) _ _; rw [b₂]; exact hL₂)
    (fun k l => PointFilterW.Heights.num_den_le_of_ratBits_le
      ((ratBits_le_famBits basis k l).trans (le_max_left _ _)))
    (fun y hy l => PointFilterW.Heights.num_den_le_of_ratBits_le
      ((ratBits_le_listBits hy l).trans (le_max_right _ _)))
    hsrcb (fun k l => (DichotomyW.ratDigits_le_ratBits hw _).trans (hsrcb k l))
    (le_max_right _ _) hfW)
    renamed (natBank_injective _) with y₂ ⟨⟨hV₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs wFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs wRes = p := ⟨_, rfl⟩
  have hV₂' : VecListAt w y₂.mem R₂ (L.map (step4BwdF (cos1 basis g))).get F₂ := by
    rw [← hR₂, ← hF₂]; exact hV₂
  have hlo₂' : F₁ + 4 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + 4 + BwdW.alloc n n d (bwdB basis L) (bwdβ basis g L) L.length := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 160, 142 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₂ : ∀ a < F₁ + 4, y₂.mem a = x₂.mem a := hmem₂
  have hmx : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hm₂ a (by omega), hmx₂ a ha]
  have hmap : L.map (step4BwdF (cos1 basis g)) = L.map (actF basis g) := rfl
  wram_exec [hR₂, hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hmx a ha,
    fun q hq => ?_⟩
  · wram_simp; rw [← hmap]; exact hV₂'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have kq : ∀ q : Fin 160, 142 ≤ q.val → q ≠ img → q ≠ frontier → q ≠ c1 → q ≠ t →
        y₂.regs q = y₁.regs q := fun q hq h₁ h₂ h₃ h₄ => by rw [k₂ q hq, g₂ q hq h₁ h₂ h₃ h₄]
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · wram_simp
      rw [kq pb (by decide) (by decide) (by decide) (by decide) (by decide), y₁pb, hPB]
    · wram_simp
      rw [kq pg (by decide) (by decide) (by decide) (by decide) (by decide), y₁pg, hPG]
    · wram_simp
      rw [kq pl (by decide) (by decide) (by decide) (by decide) (by decide), y₁pl, hPL]
    · wram_simp
      rw [kq beta (by decide) (by decide) (by decide) (by decide) (by decide), y₁beta, hbeta]
    · wram_simp
      rw [kq half (by decide) (by decide) (by decide) (by decide) (by decide), y₁half, hhalf]

end ActListW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
