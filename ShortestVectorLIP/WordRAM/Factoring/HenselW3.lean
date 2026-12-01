import ShortestVectorLIP.WordRAM.Factoring.HenselW2

/-!
# The Hensel lift of [LLL82, (3.3)] on the word RAM, III: the update of a step

One linear step of the Hensel lift `henselLift` (`Factoring/Hensel.lean`) ends with the update
`(p^j, h_j, g_j) ↦ (p^j p, h_j + p^j a, g_j + p^j b)` (`henselStep`), where `a`, `b` are lists
over `𝔽ₚ` lifted to `[0, p)` (`ofZMod`). This file implements it (`HenselUpdW`): the lifts
(`OfRes`), the linear operations `axpyL h_j p^j (ofZMod a) 0 = add h_j (smul p^j (ofZMod a))`
(`AxpyZ`, `PolyW.axpyL_zero`), and the product `p^j p` (`IntMul`, called through
`HenselUpdW.mulCall`).
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace HenselW

/-- The lifted residues are below `2 ^ Kp` for `p ≤ 2 ^ Kp`. -/
theorem ofZMod_bound {p Kp : ℕ} [NeZero p] (hKp : p ≤ 2 ^ Kp) (l : List (ZMod p)) :
    IntListBound (ofZMod l) Kp := by
  intro x hx
  have := mem_ofZMod_bounds hx
  omega

/-- A step of the Hensel lift through the linear operation. -/
theorem henselStep_eq_axpyL (p : ℕ) (f : List ℤ) (hb gb t : List (ZMod p))
    (s : ℤ × List ℤ × List ℤ) :
    henselStep p f hb gb t s = (s.1 * p,
      PolyW.axpyL s.2.1 s.1 (ofZMod (henselAOf hb t (henselE p f s))) 0,
      PolyW.axpyL s.2.2 s.1 (ofZMod (henselBOf hb gb t (henselE p f s))) 0) := by
  rw [henselStep_eq, PolyW.axpyL_zero, PolyW.axpyL_zero]
  rfl

end HenselW

/-! ### The update of a step -/

namespace HenselUpdW

/-- Input: `h_j` (an integer view; preserved). -/
abbrev ph : Fin 75 := 56
/-- Input: the length of `h_j` (preserved). -/
abbrev lh : Fin 75 := 57
/-- Input: `g_j` (an integer view; preserved). -/
abbrev pg : Fin 75 := 58
/-- Input: the length of `g_j` (preserved). -/
abbrev lg : Fin 75 := 59
/-- Input: the integer `p^j` (preserved). -/
abbrev pP : Fin 75 := 60
/-- Input: the correction `a` (a residue view; preserved). -/
abbrev pa : Fin 75 := 61
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 75 := 62
/-- Input: the correction `b` (a residue view; preserved). -/
abbrev pb : Fin 75 := 63
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 75 := 64
/-- Input: the integer `p` (preserved). -/
abbrev pint : Fin 75 := 65
/-- The radix (preserved). -/
abbrev beta : Fin 75 := 66
/-- The frontier. -/
abbrev frontier : Fin 75 := 67
/-- Output: `h_{j+1}`. -/
abbrev rh : Fin 75 := 68
/-- Output: `g_{j+1}`. -/
abbrev rg : Fin 75 := 69
/-- Output: `p^{j+1}`. -/
abbrev rP : Fin 75 := 70
/-- Constant zero. -/
abbrev zero : Fin 75 := 71
/-- The lift of `a`. -/
abbrev poa : Fin 75 := 72
/-- The lift of `b`. -/
abbrev pob : Fin 75 := 73
/-- Scratch (unused). -/
abbrev tmp : Fin 75 := 74

theorem h13 : 13 ≤ 75 := by norm_num
theorem h36 : 36 ≤ 75 := by norm_num
theorem h56 : 56 ≤ 75 := by norm_num

/-- A register of the program outside the banks. -/
theorem nb13 (j : Fin 75) (hj : 56 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb36 (j : Fin 75) (hj : 56 ≤ j.val := by decide) : ∀ i, natBank h36 i ≠ j :=
  fun i => natBank_ne h36 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb56 (j : Fin 75) (hj : 56 ≤ j.val := by decide) : ∀ i, natBank h56 i ≠ j :=
  fun i => natBank_ne h56 hj i

/-- Call `IntMul.program` in the bank `0, …, 35` of a file of `n ≥ 36` registers. -/
def mulCall {n : ℕ} (h : 36 ≤ n) (rpa rpb rbeta rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g IntMul.pa; let bpb := g IntMul.pb; let bbeta := g IntMul.beta
  let bfr := g IntMul.frontier; let bres := g IntMul.res
  ram[ bpa ← rpa; bpb ← rpb; bbeta ← rbeta; bfr ← rfr; ⟪IntMul.program.rename g⟫;
    rres ← bres; rfr ← bfr ]

/-- **Calling the product of integers.** `IntMul.exec` through `mulCall`, for caller registers
outside the bank. -/
theorem mulCall_exec {n w : ℕ} (h : 36 ≤ n) {rpa rpb rbeta rfr rres : Fin n}
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {z₁ z₂ : ℤ} {f : ℕ} (hbeta : x.regs rbeta = radix w)
    (hf : x.regs rfr = f) (hpa : IntAt w x.mem (x.regs rpa) z₁ f)
    (hpb : IntAt w x.mem (x.regs rpb) z₂ f)
    (hfit : Fits w (f + IntMul.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w (mulCall h rpa rpb rbeta rfr rres) x y
        (IntMul.time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) + 6) ∧
      y.regs rres = f ∧ IntAt w y.mem f (z₁ * z₂) (y.regs rfr) ∧
      y.regs rfr ≤ f + IntMul.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold mulCall
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (IntMul.exec hw (x₁.comap (natBank h)) (z₁ := z₁) (z₂ := z₂) (f := f)
    (by show x₁.regs (natBank h IntMul.beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (natBank h IntMul.frontier) = f; subst hx₁; wram_simp [hf])
    (by show IntAt w x₁.mem (x₁.regs (natBank h IntMul.pa)) z₁ f; rw [em₁]; subst hx₁
        wram_simp; exact hpa)
    (by show IntAt w x₁.mem (x₁.regs (natBank h IntMul.pb)) z₂ f; rw [em₁]; subst hx₁
        wram_simp; exact hpb) hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hint, hfr, hmem, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hint, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

/-- **The update** `(axpyL h_j P (ofZMod a) 0, axpyL g_j P (ofZMod b) 0, P p)`. -/
def program : Code .standard 75 := ram[
  zero ← #0;
  ⟪OfRes.call h13 pa la frontier poa⟫;
  ⟪AxpyZ.call h56 ph lh poa la pP zero beta frontier rh⟫;
  ⟪OfRes.call h13 pb lb frontier pob⟫;
  ⟪AxpyZ.call h56 pg lg pob lb pP zero beta frontier rg⟫;
  ⟪mulCall h36 pP pint beta frontier rP⟫ ]

/-- The instruction bound. -/
def time (Lh Lg La Lb K Kp : ℕ) : ℕ :=
  OfRes.time La + AxpyZ.time (max Lh La) K Kp K + OfRes.time Lb +
    AxpyZ.time (max Lg Lb) K Kp K + IntMul.time (K + 1) (Kp + 1) + 60

/-- The cells allocated. -/
def alloc (Lh Lg La Lb K Kp : ℕ) : ℕ :=
  OfRes.alloc La + AxpyZ.alloc (max Lh La) K Kp K + OfRes.alloc Lb +
    AxpyZ.alloc (max Lg Lb) K Kp K + IntMul.alloc (K + 1) (Kp + 1)

set_option maxHeartbeats 2000000 in
/-- **The update of a Hensel step on the word RAM.** For integer views `h_j` at `ph`, `g_j` at
`pg` below the frontier `F` (lengths in `lh`, `lg`, entries below `2^K`), the integers `P` at `pP`
(`|P| < 2^K`) and `p` at `pint`, residue views `a` at `pa`, `b` at `pb` (lengths in `la`, `lb`),
with `p < radix w`, `p < 2^{Kp}`, the program writes `axpyL h_j P (ofZMod a) 0`,
`axpyL g_j P (ofZMod b) 0` and the integer `P p` at addresses `≥ F` left in `rh`, `rg`, `rP`,
within `time |h_j| |g_j| |a| |b| K Kp` instructions and `alloc |h_j| |g_j| |a| |b| K Kp` cells.
Memory below `F` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 75)
    {H G : List ℤ} {P : ℤ} {a b : List (ZMod p)} {F K Kp : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (hH : IntView w x.mem (x.regs ph) H F) (hlh : x.regs lh = H.length)
    (hG : IntView w x.mem (x.regs pg) G F) (hlg : x.regs lg = G.length)
    (hP : IntAt w x.mem (x.regs pP) P F)
    (ha : ResView x.mem (x.regs pa) a F) (hla : x.regs la = a.length)
    (hb : ResView x.mem (x.regs pb) b F) (hlb : x.regs lb = b.length)
    (hpint : IntAt w x.mem (x.regs pint) (p : ℤ) F)
    (hKH : IntListBound H K) (hKG : IntListBound G K) (hKP : P.natAbs < 2 ^ K)
    (hKp : p < 2 ^ Kp)
    (hfit : Fits w (F + alloc H.length G.length a.length b.length K Kp)) :
    ∃ y, ExecWithin w program x y (time H.length G.length a.length b.length K Kp) ∧
      F ≤ y.regs rh ∧
      IntListAt w y.mem (y.regs rh) (PolyW.axpyL H P (ofZMod a) 0) (y.regs frontier) ∧
      F ≤ y.regs rg ∧
      IntListAt w y.mem (y.regs rg) (PolyW.axpyL G P (ofZMod b) 0) (y.regs frontier) ∧
      F ≤ y.regs rP ∧ IntAt w y.mem (y.regs rP) (P * p) (y.regs frontier) ∧
      y.regs frontier ≤ F + alloc H.length G.length a.length b.length K Kp ∧
      (∀ q < F, y.mem q = x.mem q) ∧
      y.regs ph = x.regs ph ∧ y.regs lh = H.length ∧ y.regs pg = x.regs pg ∧
      y.regs lg = G.length ∧ y.regs pP = x.regs pP ∧ y.regs pa = x.regs pa ∧
      y.regs la = a.length ∧ y.regs pb = x.regs pb ∧ y.regs lb = b.length ∧
      y.regs pint = x.regs pint ∧ y.regs beta = radix w := by
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PH, hPH⟩ : ∃ q, x.regs ph = q := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ q, x.regs pg = q := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ q, x.regs pP = q := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ q, x.regs pb = q := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ q, x.regs pint = q := ⟨_, rfl⟩
  rw [hPH] at hH ⊢
  rw [hPG] at hG ⊢
  rw [hPP] at hP ⊢
  rw [hPA] at ha ⊢
  rw [hPB] at hb ⊢
  rw [hPI] at hpint ⊢
  set H' := PolyW.axpyL H P (ofZMod a) 0 with hH'
  set G' := PolyW.axpyL G P (ofZMod b) 0 with hG'
  have lH' : H'.length ≤ max H.length a.length := by
    rw [hH', PolyW.length_axpyL, length_ofZMod]; omega
  have lG' : G'.length ≤ max G.length b.length := by
    rw [hG', PolyW.length_axpyL, length_ofZMod]; omega
  have bA : IntListBound (ofZMod a) Kp := HenselW.ofZMod_bound hKp.le a
  have bB : IntListBound (ofZMod b) Kp := HenselW.ofZMod_bound hKp.le b
  have tH := AxpyZ.time_mono (a := K) (b := Kp) (c := K) lH' le_rfl le_rfl le_rfl
  have aH := AxpyZ.alloc_mono (a := K) (b := Kp) (c := K) lH' le_rfl le_rfl le_rfl
  have tG := AxpyZ.time_mono (a := K) (b := Kp) (c := K) lG' le_rfl le_rfl le_rfl
  have aG := AxpyZ.alloc_mono (a := K) (b := Kp) (c := K) lG' le_rfl le_rfl le_rfl
  have dP := digitLen_natAbs_le_succ hw hKP
  have dp : digitLen w (p : ℤ).natAbs ≤ Kp + 1 :=
    digitLen_natAbs_le_succ hw (by rw [Int.natAbs_natCast]; exact hKp)
  have tM := intMul_time_mono dP dp
  have aM := intMul_alloc_mono dP dp
  have hallocv : alloc H.length G.length a.length b.length K Kp = OfRes.alloc a.length +
      AxpyZ.alloc (max H.length a.length) K Kp K + OfRes.alloc b.length +
      AxpyZ.alloc (max G.length b.length) K Kp K + IntMul.alloc (K + 1) (Kp + 1) := rfl
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have k₁ : x₁.regs pa = PA ∧ x₁.regs la = a.length ∧ x₁.regs frontier = F ∧ x₁.mem = x.mem := by
    subst hx₁
    refine ⟨?_, ?_, ?_, rfl⟩ <;> wram_simp [hPA, hla, hF]
  obtain ⟨k₁a, k₁la, k₁F, k₁m⟩ := k₁
  wram_call (OfRes.call_exec h13 (nb13 la) (nb13 frontier) (nb13 poa) (by decide) hp x₁ (l := a)
    (f := F) k₁F (by rw [k₁a, k₁m]; exact ha) k₁la (hfit.of_le (by omega)))
    with x₂ ⟨h₂r, h₂L, -, h₂F, h₂m, h₂fr⟩
  have g₂ : ∀ j : Fin 75, 56 ≤ j.val → j ≠ poa → j ≠ frontier → x₂.regs j = x₁.regs j :=
    fun j hj b₁ b₂ => h₂fr j (nb13 j hj) b₁ b₂
  set F₂ := F + OfRes.alloc a.length with hF₂
  have hm₂ : ∀ q < F, x₂.mem q = x.mem q := fun q hq => by rw [h₂m q hq, k₁m]
  have hFF₂ : F ≤ F₂ := by omega
  have k₂ : x₂.regs ph = PH ∧ x₂.regs lh = H.length ∧ x₂.regs pP = PP ∧ x₂.regs zero = 0 ∧
      x₂.regs beta = radix w ∧ x₂.regs la = a.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide) (by decide) (by decide)] <;>
      subst hx₁ <;> wram_simp [hPH, hlh, hPP, hbeta, hla]
  obtain ⟨k₂h, k₂lh, k₂P, k₂z, k₂b, k₂la⟩ := k₂
  have hH'len : (PolyW.axpyL H P (ofZMod a) 0).length = H'.length := rfl
  refine WP.seq ?_
  wram_call (AxpyZ.call_exec h56 (nb56 lh) (nb56 poa) (nb56 la) (nb56 pP) (nb56 zero)
    (nb56 beta) (nb56 frontier) (nb56 rh) (by decide) hw x₂ (a := H) (b := ofZMod a) (c := P)
    (k := 0) (f := F₂) (Ka := K) (Kb := Kp) (Kc := K) k₂b h₂F k₂z
    (by rw [k₂h]; exact (hH.mono_mem fun q hq => hm₂ q hq).mono hFF₂) k₂lh
    (by rw [h₂r]; exact (IntListAt.toView h₂L).mono le_rfl)
    (by rw [k₂la, length_ofZMod])
    (by rw [k₂P]; exact (hP.mono_mem fun q hq => hm₂ q hq).mono hFF₂) hKH bA hKP
    (hfit.of_le (by rw [hH'len]; omega)))
    with x₃ ⟨h₃r, h₃L, -, h₃F, h₃m, h₃fr⟩
  rw [← hH'] at h₃L h₃F
  have g₃ : ∀ j : Fin 75, 56 ≤ j.val → j ≠ rh → j ≠ frontier → x₃.regs j = x₂.regs j :=
    fun j hj b₁ b₂ => h₃fr j (nb56 j hj) b₁ b₂
  obtain ⟨F₃, hF₃⟩ : ∃ q, x₃.regs frontier = q := ⟨_, rfl⟩
  rw [hF₃] at h₃L h₃F
  have hm₃ : ∀ q < F, x₃.mem q = x.mem q := fun q hq => by rw [h₃m q (by omega), hm₂ q hq]
  have hF₂F₃ : F₂ ≤ F₃ := by have := h₃L.1; omega
  have k₃ : x₃.regs pb = PB ∧ x₃.regs lb = b.length ∧ x₃.regs frontier = F₃ := by
    refine ⟨?_, ?_, hF₃⟩ <;> rw [g₃ _ (by decide) (by decide) (by decide)] <;>
      rw [g₂ _ (by decide) (by decide) (by decide)] <;> subst hx₁ <;> wram_simp [hPB, hlb]
  obtain ⟨k₃b, k₃lb, k₃F⟩ := k₃
  refine WP.seq ?_
  wram_call (OfRes.call_exec h13 (nb13 lb) (nb13 frontier) (nb13 pob) (by decide) hp x₃
    (l := b) (f := F₃) k₃F
    (by rw [k₃b]; exact (hb.mono_mem fun q hq => hm₃ q hq).mono (by omega)) k₃lb
    (hfit.of_le (by omega)))
    with x₄ ⟨h₄r, h₄L, -, h₄F, h₄m, h₄fr⟩
  have g₄ : ∀ j : Fin 75, 56 ≤ j.val → j ≠ pob → j ≠ frontier → x₄.regs j = x₃.regs j :=
    fun j hj b₁ b₂ => h₄fr j (nb13 j hj) b₁ b₂
  set F₄ := F₃ + OfRes.alloc b.length with hF₄
  have hm₄ : ∀ q < F, x₄.mem q = x.mem q := fun q hq => by rw [h₄m q (by omega), hm₃ q hq]
  have hF₃F₄ : F₃ ≤ F₄ := by omega
  have thru₂ : ∀ j : Fin 75, 56 ≤ j.val → j ≠ pob → j ≠ frontier → j ≠ rh → j ≠ poa →
      x₄.regs j = x₁.regs j := fun j hj b₁ b₂ b₃ b₄ => by
    rw [g₄ j hj b₁ b₂, g₃ j hj b₃ b₂, g₂ j hj b₄ b₂]
  have k₄ : x₄.regs pg = PG ∧ x₄.regs lg = G.length ∧ x₄.regs pP = PP ∧ x₄.regs zero = 0 ∧
      x₄.regs beta = radix w ∧ x₄.regs lb = b.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [thru₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;>
      subst hx₁ <;> wram_simp [hPG, hlg, hPP, hbeta, hlb]
  obtain ⟨k₄g, k₄lg, k₄P, k₄z, k₄b, k₄lb⟩ := k₄
  have hG'len : (PolyW.axpyL G P (ofZMod b) 0).length = G'.length := rfl
  refine WP.seq ?_
  wram_call (AxpyZ.call_exec h56 (nb56 lg) (nb56 pob) (nb56 lb) (nb56 pP) (nb56 zero)
    (nb56 beta) (nb56 frontier) (nb56 rg) (by decide) hw x₄ (a := G) (b := ofZMod b) (c := P)
    (k := 0) (f := F₄) (Ka := K) (Kb := Kp) (Kc := K) k₄b h₄F k₄z
    (by rw [k₄g]; exact (hG.mono_mem fun q hq => hm₄ q hq).mono (by omega)) k₄lg
    (by rw [h₄r]; exact (IntListAt.toView h₄L).mono le_rfl)
    (by rw [k₄lb, length_ofZMod])
    (by rw [k₄P]; exact (hP.mono_mem fun q hq => hm₄ q hq).mono (by omega)) hKG bB hKP
    (hfit.of_le (by rw [hG'len]; omega)))
    with x₅ ⟨h₅r, h₅L, -, h₅F, h₅m, h₅fr⟩
  rw [← hG'] at h₅L h₅F
  have g₅ : ∀ j : Fin 75, 56 ≤ j.val → j ≠ rg → j ≠ frontier → x₅.regs j = x₄.regs j :=
    fun j hj b₁ b₂ => h₅fr j (nb56 j hj) b₁ b₂
  obtain ⟨F₅, hF₅⟩ : ∃ q, x₅.regs frontier = q := ⟨_, rfl⟩
  rw [hF₅] at h₅L h₅F
  have hm₅ : ∀ q < F, x₅.mem q = x.mem q := fun q hq => by rw [h₅m q (by omega), hm₄ q hq]
  have hF₄F₅ : F₄ ≤ F₅ := by have := h₅L.1; omega
  have k₅ : x₅.regs pP = PP ∧ x₅.regs pint = PI ∧ x₅.regs beta = radix w := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [g₅ _ (by decide) (by decide) (by decide)]
    · exact k₄P
    · rw [thru₂ pint (by decide) (by decide) (by decide) (by decide) (by decide)]
      subst hx₁; wram_simp [hPI]
    · exact k₄b
  obtain ⟨k₅P, k₅I, k₅b⟩ := k₅
  wram_call (mulCall_exec h36 (nb36 pint) (nb36 beta) (nb36 frontier) (nb36 rP) (by decide) hw x₅
    (z₁ := P) (z₂ := (p : ℤ)) (f := F₅) k₅b hF₅
    (by rw [k₅P]; exact (hP.mono_mem fun q hq => hm₅ q hq).mono (by omega))
    (by rw [k₅I]; exact (hpint.mono_mem fun q hq => hm₅ q hq).mono (by omega))
    (hfit.of_le (by omega)))
    with x₆ ⟨h₆r, h₆I, h₆F, h₆m, h₆fr⟩
  have g₆ : ∀ j : Fin 75, 56 ≤ j.val → j ≠ rP → j ≠ frontier → x₆.regs j = x₅.regs j :=
    fun j hj b₁ b₂ => h₆fr j (nb36 j hj) b₁ b₂
  have thru : ∀ j : Fin 75, 56 ≤ j.val → j ≠ rP → j ≠ frontier → j ≠ rg → j ≠ pob → j ≠ rh →
      j ≠ poa → x₆.regs j = x₁.regs j := fun j hj b₁ b₂ b₃ b₄ b₅ b₆ => by
    rw [g₆ j hj b₁ b₂, g₅ j hj b₃ b₂, thru₂ j hj b₄ b₂ b₅ b₆]
  have hrh : x₆.regs rh = F₂ := by
    rw [g₆ rh (by decide) (by decide) (by decide), g₅ rh (by decide) (by decide) (by decide),
      g₄ rh (by decide) (by decide) (by decide), h₃r]
  have hrg : x₆.regs rg = F₄ := by
    rw [g₆ rg (by decide) (by decide) (by decide), h₅r]
  obtain ⟨F₆, hF₆⟩ : ∃ q, x₆.regs frontier = q := ⟨_, rfl⟩
  rw [hF₆] at h₆I h₆F
  have hF₅F₆ : F₅ ≤ F₆ := by have := h₆I.2.2; unfold blockEnd at this; omega
  have k₁x : x₁.regs ph = PH ∧ x₁.regs lh = H.length ∧ x₁.regs pg = PG ∧ x₁.regs lg = G.length ∧
      x₁.regs pP = PP ∧ x₁.regs pa = PA ∧ x₁.regs la = a.length ∧ x₁.regs pb = PB ∧
      x₁.regs lb = b.length ∧ x₁.regs pint = PI ∧ x₁.regs beta = radix w := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hPH, hlh, hPG, hlg, hPP, hPA, hla, hPB, hlb, hPI, hbeta]
  clear hx₁
  rw [hF₆]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · have e₁ : AxpyZ.time (PolyW.axpyL H P (ofZMod a) 0).length K Kp K =
        AxpyZ.time H'.length K Kp K := rfl
    have e₂ : AxpyZ.time (PolyW.axpyL G P (ofZMod b) 0).length K Kp K =
        AxpyZ.time G'.length K Kp K := rfl
    unfold time
    omega
  · rw [hrh]; exact hFF₂
  · rw [hrh]
    refine (h₃L.mono_mem fun q hq => ?_).mono (by omega)
    rw [h₆m q (by omega), h₅m q (by omega), h₄m q hq]
  · rw [hrg]; omega
  · rw [hrg]
    exact (h₅L.mono_mem fun q hq => h₆m q hq).mono hF₅F₆
  · rw [h₆r]; omega
  · rw [h₆r]; exact h₆I
  · omega
  · rw [h₆m q (by omega), hm₅ q hq]
  · rw [thru ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.1]
  · rw [thru lh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.1]
  · rw [thru pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.1]
  · rw [thru lg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.2.1]
  · rw [thru pP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.2.2.1]
  · rw [thru pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.2.2.2.1]
  · rw [thru la (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.2.2.2.2.1]
  · rw [thru pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.2.2.2.2.2.1]
  · rw [thru lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.2.2.2.2.2.2.1]
  · rw [thru pint (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.2.2.2.2.2.2.2.1]
  · rw [thru beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₁x.2.2.2.2.2.2.2.2.2.2]

/-- Call `HenselUpdW.program` in the bank `0, …, 74` of a file of `n ≥ 75` registers. -/
def call {n : ℕ} (h : 75 ≤ n)
    (rph rlh rpg rlg rpP rpa rla rpb rlb rpint rbeta rfr rrh rrg rrP : Fin n) : Code .standard n :=
  let gg := natBank h
  let bph := gg ph; let blh := gg lh; let bpg := gg pg; let blg := gg lg; let bpP := gg pP
  let bpa := gg pa; let bla := gg la; let bpb := gg pb; let blb := gg lb; let bpint := gg pint
  let bbeta := gg beta; let bfr := gg frontier; let brh := gg rh; let brg := gg rg
  let brP := gg rP
  ram[ bph ← rph; blh ← rlh; bpg ← rpg; blg ← rlg; bpP ← rpP; bpa ← rpa; bla ← rla; bpb ← rpb;
    blb ← rlb; bpint ← rpint; bbeta ← rbeta; bfr ← rfr; ⟪program.rename gg⟫;
    rrh ← brh; rrg ← brg; rrP ← brP; rfr ← bfr ]

/-- **Calling the update.** `HenselUpdW.exec` through `call`, for caller registers outside the
bank. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 75 ≤ n)
    {rph rlh rpg rlg rpP rpa rla rpb rlb rpint rbeta rfr rrh rrg rrP : Fin n}
    (hrlh : ∀ i, natBank h i ≠ rlh) (hrpg : ∀ i, natBank h i ≠ rpg)
    (hrlg : ∀ i, natBank h i ≠ rlg) (hrpP : ∀ i, natBank h i ≠ rpP)
    (hrpa : ∀ i, natBank h i ≠ rpa) (hrla : ∀ i, natBank h i ≠ rla)
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrlb : ∀ i, natBank h i ≠ rlb)
    (hrpint : ∀ i, natBank h i ≠ rpint) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrrh : ∀ i, natBank h i ≠ rrh)
    (hrrg : ∀ i, natBank h i ≠ rrg) (hrrP : ∀ i, natBank h i ≠ rrP)
    (h₁ : rrh ≠ rrg) (h₂ : rrh ≠ rrP) (h₃ : rrh ≠ rfr) (h₄ : rrg ≠ rrP) (h₅ : rrg ≠ rfr)
    (h₆ : rrP ≠ rfr)
    (hp : p < radix w) (x : Data n) {H G : List ℤ} {P : ℤ} {a b : List (ZMod p)} {F K Kp : ℕ}
    (hbeta : x.regs rbeta = radix w) (hF : x.regs rfr = F)
    (hH : IntView w x.mem (x.regs rph) H F) (hlh : x.regs rlh = H.length)
    (hG : IntView w x.mem (x.regs rpg) G F) (hlg : x.regs rlg = G.length)
    (hP : IntAt w x.mem (x.regs rpP) P F)
    (ha : ResView x.mem (x.regs rpa) a F) (hla : x.regs rla = a.length)
    (hb : ResView x.mem (x.regs rpb) b F) (hlb : x.regs rlb = b.length)
    (hpint : IntAt w x.mem (x.regs rpint) (p : ℤ) F)
    (hKH : IntListBound H K) (hKG : IntListBound G K) (hKP : P.natAbs < 2 ^ K)
    (hKp : p < 2 ^ Kp)
    (hfit : Fits w (F + alloc H.length G.length a.length b.length K Kp)) :
    ∃ y, ExecWithin w
        (call h rph rlh rpg rlg rpP rpa rla rpb rlb rpint rbeta rfr rrh rrg rrP) x y
        (time H.length G.length a.length b.length K Kp + 16) ∧
      F ≤ y.regs rrh ∧
      IntListAt w y.mem (y.regs rrh) (PolyW.axpyL H P (ofZMod a) 0) (y.regs rfr) ∧
      F ≤ y.regs rrg ∧
      IntListAt w y.mem (y.regs rrg) (PolyW.axpyL G P (ofZMod b) 0) (y.regs rfr) ∧
      F ≤ y.regs rrP ∧ IntAt w y.mem (y.regs rrP) (P * p) (y.regs rfr) ∧
      y.regs rfr ≤ F + alloc H.length G.length a.length b.length K Kp ∧
      (∀ q < F, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rrh → j ≠ rrg → j ≠ rrP → j ≠ rfr →
        y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (HenselUpdW.exec hp (x₁.comap (natBank h)) (H := H) (G := G) (P := P) (a := a)
    (b := b) (F := F) (K := K) (Kp := Kp)
    (by show x₁.regs (natBank h beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (natBank h frontier) = F; subst hx₁; wram_simp [hF])
    (by show IntView w x₁.mem (x₁.regs (natBank h ph)) H F; rw [em₁]; subst hx₁; wram_simp
        exact hH)
    (by show x₁.regs (natBank h lh) = H.length; subst hx₁; wram_simp [hlh])
    (by show IntView w x₁.mem (x₁.regs (natBank h pg)) G F; rw [em₁]; subst hx₁; wram_simp
        exact hG)
    (by show x₁.regs (natBank h lg) = G.length; subst hx₁; wram_simp [hlg])
    (by show IntAt w x₁.mem (x₁.regs (natBank h pP)) P F; rw [em₁]; subst hx₁; wram_simp
        exact hP)
    (by show ResView x₁.mem (x₁.regs (natBank h pa)) a F; rw [em₁]; subst hx₁; wram_simp
        exact ha)
    (by show x₁.regs (natBank h la) = a.length; subst hx₁; wram_simp [hla])
    (by show ResView x₁.mem (x₁.regs (natBank h pb)) b F; rw [em₁]; subst hx₁; wram_simp
        exact hb)
    (by show x₁.regs (natBank h lb) = b.length; subst hx₁; wram_simp [hlb])
    (by show IntAt w x₁.mem (x₁.regs (natBank h pint)) (p : ℤ) F; rw [em₁]; subst hx₁
        wram_simp; exact hpint) hKH hKG hKP hKp hfit)
    renamed (natBank_injective h)
    with y ⟨⟨hrh, hH', hrg, hG', hrP, hP', hfr, hmem, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hrh, by wram_simp; exact hH', by wram_simp; exact hrg,
    by wram_simp; exact hG', by wram_simp; exact hrP, by wram_simp; exact hP',
    by wram_simp; exact hfr, fun q hq => by wram_simp; rw [hmem q hq, em₁],
    fun j hj b₁ b₂ b₃ b₄ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end HenselUpdW

end ShortestVectorLIP.WordRAM
