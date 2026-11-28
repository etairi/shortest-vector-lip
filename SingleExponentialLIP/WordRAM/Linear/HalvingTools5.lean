import SingleExponentialLIP.WordRAM.Linear.HalvingTools4
import SingleExponentialLIP.Algorithm.BalancedSplitF

/-!
# Tools of the halving step (Lemma 16) on the word RAM, part 5: `stabF` for conjugation

The instance of the encoded orbit search of `WordRAM/Linear/HalvingTools4.lean` used by
`Algorithm/BalancedSplitF.lean` for lists of matrices under conjugation compared on an invariant
subspace: `stabF M gens conjAct (agreeB Tb) Xs₀`. No numbered statement of the paper is proved
here.

## Representations

* `conjRep d gens O`: a point `Xs` (a list of matrices) at `p` is the record `[data, d, gens]`:
  the address of `Xs` (`IsoMat.MatListAt`), the dimension, and the address of the generators with
  their inverses (`GLPairListAt`), with `Xs` in the invariant set `O` (in the application, the
  orbit of `Xs₀`, whose heights are uniformly bounded: `ratBits_conjAct_orbit`).
* `tbRep d β`: the context `Tb` (`VecListAt`, entries of at most `β` bits).

## Programs

* `ConjEncW` (140 registers; `ConjActW`): the encoded action `encAct gens conjAct σ Xs`, in the
  `CitedRun` shape; `conjCode` is the `ActCode`.
* `AgreeEncW` (139 registers; `AgreeW`): the flag of `agreeB Tb Xs Ys`; `agreeCode` is the
  `EqvCode`.
-/

namespace SingleExponentialLIP.WordRAM.HalvingToolsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open PairStabW TupleTransporterW
open scoped Matrix

/-! ### Points: lists of matrices with the generators -/

/-- **Lists of matrices as points** of the encoded conjugation action: at `p` the record
`[data, d, gens]` (the matrices, the dimension, the generators with their inverses), the list in
the invariant set `O`. -/
def conjRep (d : ℕ) (gens : List (GL (Fin d) ℤ)) (O : Set (List (Mat d))) :
    PtRep (fun _ => List (Mat d)) where
  At w m p Xs f := p + 3 ≤ f ∧ m (p + 1) = d ∧ Xs ∈ O ∧ IsoMat.MatListAt w m (m p) Xs f ∧
    GLPairListAt w m (m (p + 2)) gens f
  mono_mem {_ _ _ _ _ _ _} h hm := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    refine ⟨h₁, by rw [hm _ (by omega), h₂], h₃, ?_, ?_⟩
    · rw [hm _ (by omega)]; exact VecListAt.mono_mem h₄ hm
    · rw [hm _ (by omega)]; exact h₅.mono_mem hm
  mono {_ _ _ _ _ _ _} h hf := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    exact ⟨by omega, h₂, h₃, VecListAt.mono_cosets h₄ hf, h₅.mono hf⟩
  size Xs := Xs.length

namespace ConjEncW

/-- `ConjActW.pg` in the bank. -/
abbrev cPg : Fin 140 := 107
/-- `ConjActW.pgi` in the bank. -/
abbrev cPgi : Fin 140 := 108
/-- `ConjActW.px` in the bank. -/
abbrev cPx : Fin 140 := 109
/-- `ConjActW.dd` in the bank. -/
abbrev cDd : Fin 140 := 110
/-- `ConjActW.beta` in the bank. -/
abbrev cBeta : Fin 140 := 111
/-- `ConjActW.half` in the bank. -/
abbrev cHalf : Fin 140 := 112
/-- `ConjActW.frontier` in the bank. -/
abbrev cFr : Fin 140 := 113
/-- `ConjActW.res` in the bank. -/
abbrev cRes : Fin 140 := 114
/-- Input: the permutation (`PermAt`; preserved). -/
abbrev pg : Fin 140 := 124
/-- Input: the point (preserved). -/
abbrev px : Fin 140 := 125
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin 140 := 126
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 140 := 127
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 140 := 128
/-- The first free address. -/
abbrev frontier : Fin 140 := 129
/-- Output: the image point. -/
abbrev res : Fin 140 := 130
/-- The constant `0`. -/
abbrev zero : Fin 140 := 131
/-- The constant `1`. -/
abbrev one : Fin 140 := 132
/-- The constant `2`. -/
abbrev two : Fin 140 := 133
/-- The index `σ 0`. -/
abbrev i : Fin 140 := 134
/-- The number of generators. -/
abbrev n : Fin 140 := 135
/-- The generators. -/
abbrev gp : Fin 140 := 136
/-- The dimension. -/
abbrev dv : Fin 140 := 137
/-- Scratch. -/
abbrev t : Fin 140 := 138
/-- The generator with its inverse (`GLPairAt`). -/
abbrev gi : Fin 140 := 139

/-- Conjugation by the generator `i` (`ConjActW`), and the new record. -/
def conjBranch : Code .standard 140 := ram[
  t ← gp + one; t ← t + i; gi ← *t;
  t ← *gi; cPg ← t; t ← gi + one; t ← *t; cPgi ← t;
  t ← *px; cPx ← t; cDd ← dv; cBeta ← beta; cHalf ← half; cFr ← frontier;
  ⟪ConjActW.program.rename (natBank (by norm_num))⟫;
  res ← cFr; t ← cRes; *res ← t; t ← res + one; *t ← dv; t ← res + two; *t ← gp;
  t ← t + one; frontier ← t ]

/-- The index `σ 0`, the record, and the test `σ 0 < |gens|`. -/
def genBranch : Code .standard 140 := ram[
  t ← pg + one; i ← *t; t ← px + one; dv ← *t; t ← px + two; gp ← *t; n ← *gp;
  if i < n then [ ⟪conjBranch⟫ ] else [ res ← px ] ]

/-- **The encoded conjugation action** (refines `encAct gens conjAct`). -/
def program : Code .standard 140 := ram[
  zero ← #0; one ← #1; two ← #2;
  if nn = zero then [ res ← px ] else [ ⟪genBranch⟫ ] ]

/-- The instruction bound (and bound of the cells used) for `s` matrices of dimension `d` with
entries of at most `β` bits. -/
def time (d s β : ℕ) : ℕ := ConjActW.time d s β β + ConjActW.alloc d s β β + 40

set_option maxHeartbeats 4000000 in
/-- **The encoded conjugation action on the word RAM**, in the `CitedRun` shape of an `ActCode`.
For generators `gens` keeping the invariant set `O` (`hO`), points of `O` with entries of at most `β`
bits (`hOb`), generators and inverses with entries of at most `β` bits (`hgb`), a permutation `σ`
at `pg` (`PermAt`) and a point `Xs` at `px` (`conjRep`) below the frontier `f`, the program leaves at
`res` the point `encAct gens conjAct σ Xs`: the same record when `N = 0` or `σ 0 ≥ |gens|`, and
otherwise a new record for `conjAct gens[σ 0] Xs` (`ConjActW`), within `time d |Xs| β`
instructions. -/
theorem exec {d β : ℕ} {gens : List (GL (Fin d) ℤ)} {O : Set (List (Mat d))}
    (hO : ∀ Xs ∈ O, ∀ g ∈ gens, conjAct g Xs ∈ O)
    (hOb : ∀ Xs ∈ O, ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β)
    (hgb : ∀ g ∈ gens, (∀ i j, ratBits (rm g i j) ≤ β) ∧ ∀ i j, ratBits (rm g⁻¹ i j) ≤ β)
    {w : ℕ} (x : Data 140) {N f : ℕ} {σ : Equiv.Perm (Fin N)} {Xs : List (Mat d)} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hnn : x.regs nn = N)
    (hf : x.regs frontier = f) (hσ : PermAt w x.mem (x.regs pg) σ f)
    (hp : (conjRep d gens O).At (N := N) w x.mem (x.regs px) Xs f)
    (hfit : Fits w (f + time d Xs.length β)) :
    CitedRun w program x frontier [pg, px, nn, beta, half] f (time d Xs.length β)
      fun y => (conjRep d gens O).At (N := N) w y.mem (y.regs res) (encAct gens conjAct σ Xs)
        (y.regs frontier) := by
  obtain ⟨hp₁, hp₂, hp₃, hp₄, hp₅⟩ := hp
  obtain ⟨P, hP⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  rw [hP] at hp₁ hp₂ hp₄ hp₅
  have hT : time d Xs.length β =
      ConjActW.time d Xs.length β β + ConjActW.alloc d Xs.length β β + 40 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  have hkeep : ∀ y : Data 140, y.regs pg = x.regs pg → y.regs px = x.regs px →
      y.regs nn = x.regs nn → y.regs beta = x.regs beta → y.regs half = x.regs half →
      ∀ r ∈ [pg, px, nn, beta, half], y.regs r = x.regs r := by
    intro y h₁ h₂ h₃ h₄ h₅ r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [h₁, h₂, h₃, h₄, h₅]
  unfold CitedRun program genBranch conjBranch
  by_cases hN : N = 0
  · have hact : encAct gens conjAct σ Xs = Xs := by
      unfold encAct; rw [dite_eq_right (by omega)]
    wram_exec [hnn, hN]
    refine ⟨?_, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega, fun a _ => by wram_simp,
      hkeep _ (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)⟩
    wram_simp [hP, hf]
    rw [hact]
    exact ⟨hp₁, hp₂, hp₃, hp₄, hp₅⟩
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  obtain ⟨hσ₁, hσ₂, hσ₃⟩ := hσ
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pg = v := ⟨_, rfl⟩
  rw [hQ] at hσ₁ hσ₂ hσ₃
  have hσ0 : x.mem (Q + 1) = (σ ⟨0, hN0⟩ : ℕ) := by simpa using hσ₃ ⟨0, hN0⟩
  obtain ⟨G, hG⟩ : ∃ v, x.mem (P + 2) = v := ⟨_, rfl⟩
  rw [hG] at hp₅
  have hGlen : x.mem G = gens.length := hp₅.2.1
  have hGf := hp₅.1
  have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (P + 2) := hfit.of_le (by omega)
  have hidx : encIdx σ = (σ ⟨0, hN0⟩ : ℕ) := by unfold encIdx; rw [dite_eq_left hN0]
  by_cases hlt : (σ ⟨0, hN0⟩ : ℕ) < gens.length
  swap
  · have hact : encAct gens conjAct σ Xs = Xs := by
      unfold encAct; rw [dite_eq_right (by rw [hidx]; omega)]
    wram_exec [hnn, hN, hQ, hσ0, hP, hp₂, hG, hGlen, hlt]
    refine ⟨?_, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega,
      fun a _ => by wram_simp,
      hkeep _ (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)⟩
    wram_simp [hP, hf]
    rw [hact]
    exact ⟨hp₁, hp₂, hp₃, hp₄, by rw [hG]; exact hp₅⟩
  obtain ⟨k, hkv⟩ : ∃ k, (σ ⟨0, hN0⟩ : ℕ) = k := ⟨_, rfl⟩
  rw [hkv] at hσ0 hlt hidx
  have hact : encAct gens conjAct σ Xs = conjAct gens[k] Xs := by
    unfold encAct
    rw [dite_eq_left ⟨hN0, by rw [hidx]; exact hlt⟩]
    have e : ∀ (j : ℕ) (hj : j < gens.length), j = k → gens[j] = gens[k] :=
      fun j hj e => by subst e; rfl
    rw [e _ _ hidx]
  have hgk := hp₅.2.2 k hlt
  obtain ⟨Gi, hGi⟩ : ∃ v, x.mem (G + 1 + k) = v := ⟨_, rfl⟩
  rw [hGi] at hgk
  obtain ⟨hgi₁, hgi₂, hgi₃⟩ := hgk
  have fG1 : Fits w (G + 1) := hfit.of_le (by omega)
  have fG1k : Fits w (G + 1 + k) := hfit.of_le (by omega)
  have fGi1 : Fits w (Gi + 1) := hfit.of_le (by omega)
  have hgm : gens[k] ∈ gens := List.getElem_mem hlt
  obtain ⟨hgb₁, hgb₂⟩ := hgb _ hgm
  have hXb := hOb Xs hp₃
  wram_exec [hnn, hN, hQ, hσ0, hP, hp₂, hG, hGlen, hlt, hGi, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (ConjActW.exec hw (y₁.comap (natBank (k := 124) (n := 140) (by norm_num)))
      (d := d) (g := gens[k]) (Xs := Xs) (f := f) (β := β) (ℓ := β)
      (by show y₁.regs cBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs cHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs cFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs cDd = d; subst hy₁; wram_simp)
      (by
        show IntMatTableAt w y₁.mem (y₁.regs cPg) gens[k].1 f
        rw [em₁, show y₁.regs cPg = x.mem Gi by subst hy₁; wram_simp]; exact hgi₂)
      (by
        show IntMatTableAt w y₁.mem (y₁.regs cPgi) gens[k]⁻¹.1 f
        rw [em₁, show y₁.regs cPgi = x.mem (Gi + 1) by subst hy₁; wram_simp]; exact hgi₃)
      (by
        show IsoMat.MatListAt w y₁.mem (y₁.regs cPx) Xs f
        rw [em₁, show y₁.regs cPx = x.mem P by subst hy₁; wram_simp]; exact hp₄)
      hXb (fun X hX i j => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hXb X hX i j))
      hgb₁ (fun i j => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hgb₁ i j)) hgb₂
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hM₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F', hF'⟩ : ∃ v, y₂.regs cFr = v := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ v, y₂.regs cRes = v := ⟨_, rfl⟩
  have hM₂' : IsoMat.MatListAt w y₂.mem R₀ (conjAct gens[k] Xs) F' := by
    rw [← hR₀, ← hF']; exact hM₂
  have hlo₂' : f ≤ F' := by rw [← hF']; exact hlo₂
  have hhi₂' : F' ≤ f + ConjActW.alloc d Xs.length β β := by rw [← hF']; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have k₂ : ∀ r : Fin 140, 124 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂dv : y₂.regs dv = d := by rw [k₂ dv (by decide)]; subst hy₁; wram_simp [hp₂]
  have y₂gp : y₂.regs gp = G := by rw [k₂ gp (by decide)]; subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by decide)]; subst hy₁; wram_simp
  have fF : Fits w (F' + 2 + 1) := hfit.of_le (by omega)
  have fF1 : Fits w (F' + 1) := hfit.of_le (by omega)
  have fF2 : Fits w (F' + 2) := hfit.of_le (by omega)
  wram_exec [hF', hR₀, y₂dv, y₂gp, y₂one, y₂two]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, hkeep _ ?_ ?_ ?_ ?_ ?_⟩
  · rw [hact]
    show F' + 3 ≤ _ ∧ _
    wram_simp
    refine ⟨by omega, hO Xs hp₃ _ hgm, ?_, ?_⟩
    · exact VecListAt.mono_cosets (VecListAt.mono_mem hM₂' fun a ha => by
        simp [show a ≠ F' by omega, show a ≠ F' + 1 by omega,
          show a ≠ F' + 2 by omega]) (by omega)
    · exact ((hp₅.mono_mem fun a ha => by
        simp [show a ≠ F' by omega, show a ≠ F' + 1 by omega,
          show a ≠ F' + 2 by omega, m₂ a ha]).mono (by omega))
  · wram_simp; rw [m₂ a ha]
  · wram_simp; rw [k₂ pg (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ px (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ nn (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ beta (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ half (by decide)]; subst hy₁; wram_simp

end ConjEncW


/-- **The encoded conjugation action as an `ActCode`** (the program is `ConjEncW.program` for
every instance). -/
def conjCode (d β : ℕ) (gens : List (GL (Fin d) ℤ)) (O : Set (List (Mat d)))
    (hO : ∀ Xs ∈ O, ∀ g ∈ gens, conjAct g Xs ∈ O)
    (hOb : ∀ Xs ∈ O, ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β)
    (hgb : ∀ g ∈ gens, (∀ i j, ratBits (rm g i j) ≤ β) ∧ ∀ i j, ratBits (rm g⁻¹ i j) ≤ β) :
    ActCode (conjRep d gens O) (fun σ Xs => encAct gens conjAct σ Xs) where
  r := 140
  code := ConjEncW.program
  pg := ConjEncW.pg
  px := ConjEncW.px
  nn := ConjEncW.nn
  beta := ConjEncW.beta
  half := ConjEncW.half
  frontier := ConjEncW.frontier
  res := ConjEncW.res
  roles_nodup := by decide
  time _ s := ConjEncW.time d s β
  size_act σ Xs := by
    show (encAct gens conjAct σ Xs).length = Xs.length
    unfold encAct; split_ifs <;> simp [conjAct]
  exec {_} x {_ _ _ _} hw hb hh hn hf hg hp hfit :=
    ConjEncW.exec hO hOb hgb x hw hb hh hn hf hg hp hfit

/-! ### The context: a basis of the invariant subspace -/

/-- **The context of the agreement test**: a list `Tb` of vectors (`VecListAt`) with entries of at
most `β` bits. -/
def tbRep (d β : ℕ) : PtRep (fun _ => List (Vec d)) where
  At w m p Tb f := VecListAt w m p Tb.get f ∧ ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β
  mono_mem {_ _ _ _ _ _ _} h hm := ⟨VecListAt.mono_mem h.1 hm, h.2⟩
  mono {_ _ _ _ _ _ _} h hf := ⟨VecListAt.mono_cosets h.1 hf, h.2⟩
  size Tb := Tb.length

namespace AgreeEncW

/-- `AgreeW.px` in the bank. -/
abbrev gPx : Fin 139 := 107
/-- `AgreeW.py` in the bank. -/
abbrev gPy : Fin 139 := 108
/-- `AgreeW.ptb` in the bank. -/
abbrev gPtb : Fin 139 := 109
/-- `AgreeW.dd` in the bank. -/
abbrev gDd : Fin 139 := 110
/-- `AgreeW.beta` in the bank. -/
abbrev gBeta : Fin 139 := 111
/-- `AgreeW.half` in the bank. -/
abbrev gHalf : Fin 139 := 112
/-- `AgreeW.frontier` in the bank. -/
abbrev gFr : Fin 139 := 113
/-- `AgreeW.flag` in the bank. -/
abbrev gFlag : Fin 139 := 114
/-- Input: the context `Tb` (preserved). -/
abbrev pc : Fin 139 := 129
/-- Input: the first point (preserved). -/
abbrev pa : Fin 139 := 130
/-- Input: the second point (preserved). -/
abbrev pb : Fin 139 := 131
/-- Input: the degree (unused; preserved). -/
abbrev nn : Fin 139 := 132
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 139 := 133
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 139 := 134
/-- The first free address. -/
abbrev frontier : Fin 139 := 135
/-- Output: the flag. -/
abbrev flag : Fin 139 := 136
/-- The constant `1`. -/
abbrev one : Fin 139 := 137
/-- Scratch. -/
abbrev t : Fin 139 := 138

/-- **The agreement test on points** (refines `agreeB Tb`): `AgreeW` on the matrices of the two
records, the dimension read from the context. -/
def program : Code .standard 139 := ram[
  one ← #1; t ← *pa; gPx ← t; t ← *pb; gPy ← t; gPtb ← pc; t ← pc + one; t ← *t; gDd ← t;
  gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪AgreeW.program.rename (natBank (by norm_num))⟫;
  flag ← gFlag ]

/-- The instruction bound (and bound of the cells used) for a context of `cs` vectors and points of
total size `s`. -/
def time (d β cs s : ℕ) : ℕ := AgreeW.time s cs d β β + AgreeW.alloc cs d β β + 30

set_option maxHeartbeats 2000000 in
/-- **The agreement test on points on the word RAM**, in the `CitedRun` shape of an `EqvCode`. -/
theorem exec {d β : ℕ} {gens : List (GL (Fin d) ℤ)} {O : Set (List (Mat d))}
    (hOb : ∀ Xs ∈ O, ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) {w : ℕ} (x : Data 139) {N f : ℕ}
    {Tb : List (Vec d)} {Xs Ys : List (Mat d)} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hc : (tbRep d β).At (N := N) w x.mem (x.regs pc) Tb f)
    (ha : (conjRep d gens O).At (N := N) w x.mem (x.regs pa) Xs f)
    (hb : (conjRep d gens O).At (N := N) w x.mem (x.regs pb) Ys f)
    (hfit : Fits w (f + time d β Tb.length (Xs.length + Ys.length))) :
    CitedRun w program x frontier [pc, pa, pb, nn, beta, half] f
      (time d β Tb.length (Xs.length + Ys.length))
      fun y => y.regs flag = (agreeB Tb Xs Ys).toNat := by
  obtain ⟨hc₁, hc₂⟩ := hc
  obtain ⟨-, -, ha₃, ha₄, -⟩ := ha
  obtain ⟨-, -, hb₃, hb₄, -⟩ := hb
  have hT : time d β Tb.length (Xs.length + Ys.length) =
      AgreeW.time (Xs.length + Ys.length) Tb.length d β β + AgreeW.alloc Tb.length d β β + 30 :=
    rfl
  have hTm : AgreeW.time Xs.length Tb.length d β β ≤
      AgreeW.time (Xs.length + Ys.length) Tb.length d β β := by
    unfold AgreeW.time
    have := Nat.mul_le_mul_right (AgreeW.bodyTime Tb.length d β β + 2)
      (Nat.le_add_right Xs.length Ys.length)
    omega
  have hpc := hc₁.1
  have hdd : x.mem (x.regs pc + 1) = d := hc₁.2.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fpc : Fits w (x.regs pc + 1) := hfit.of_le (by omega)
  have hXb := hOb Xs ha₃
  have hYb := hOb Ys hb₃
  unfold CitedRun program
  wram_exec [hdd]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (AgreeW.exec hw (y₁.comap (natBank (k := 129) (n := 139) (by norm_num)))
      (d := d) (Tb := Tb) (Xs := Xs) (Ys := Ys) (f := f) (β := β) (ℓ := β)
      (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs gHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs gFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs gDd = d; subst hy₁; wram_simp [hdd])
      (by
        show IsoMat.MatListAt w y₁.mem (y₁.regs gPx) Xs f
        rw [em₁, show y₁.regs gPx = x.mem (x.regs pa) by subst hy₁; wram_simp]; exact ha₄)
      (by
        show IsoMat.MatListAt w y₁.mem (y₁.regs gPy) Ys f
        rw [em₁, show y₁.regs gPy = x.mem (x.regs pb) by subst hy₁; wram_simp]; exact hb₄)
      (by
        show VecListAt w y₁.mem (y₁.regs gPtb) Tb.get f
        rw [em₁, show y₁.regs gPtb = x.regs pc by subst hy₁; wram_simp]; exact hc₁)
      hXb (fun X hX i j => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hXb X hX i j))
      hYb (fun X hX i j => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hYb X hX i j))
      hc₂ (fun t ht j => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hc₂ t ht j))
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hflag₂, hfr₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin 139, 129 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have hflag₂' : y₂.regs gFlag = if agreeB Tb Xs Ys then 1 else 0 := hflag₂
  have hfr₂' : y₂.regs gFr = f := hfr₂
  have y₂fr : y₂.regs frontier = f := by rw [k₂ frontier (by decide)]; subst hy₁; wram_simp [hf]
  wram_exec [hflag₂']
  refine ⟨?_, by wram_simp [y₂fr]; exact le_rfl, by wram_simp [y₂fr]; omega,
    fun a ha => by wram_simp; rw [hmem₂ a ha, em₁], fun r hr => ?_⟩
  · wram_simp
    cases agreeB Tb Xs Ys <;> rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (wram_simp; rw [k₂ _ (by decide)]; subst hy₁; wram_simp)

end AgreeEncW

/-- **The agreement test as an `EqvCode`** (the program is `AgreeEncW.program` for every
instance). -/
def agreeCode (d β : ℕ) (gens : List (GL (Fin d) ℤ)) (O : Set (List (Mat d)))
    (hOb : ∀ Xs ∈ O, ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β) :
    EqvCode (conjRep d gens O) (tbRep d β) (fun c a b => agreeB c a b) where
  r := 139
  code := AgreeEncW.program
  pc := AgreeEncW.pc
  pa := AgreeEncW.pa
  pb := AgreeEncW.pb
  nn := AgreeEncW.nn
  beta := AgreeEncW.beta
  half := AgreeEncW.half
  frontier := AgreeEncW.frontier
  flag := AgreeEncW.flag
  roles_nodup := by decide
  time _ cs s := AgreeEncW.time d β cs s
  exec {_} x {_ _ _ _ _} hw hb hh _ hf hc ha hb' hfit :=
    AgreeEncW.exec hOb x hw hb hh hf hc ha hb' hfit


/-! ### `stabF` for conjugation -/

/-- The orbit of `Xs₀` under conjugation by `⟨gens⟩`: the invariant set of the search. -/
def conjOrbit {d : ℕ} (gens : List (GL (Fin d) ℤ)) (Xs₀ : List (Mat d)) : Set (List (Mat d)) :=
  {Xs | ∃ g ∈ closureList gens, Xs = conjAct g Xs₀}

/-- The orbit is kept by the generators. -/
theorem conjOrbit_keep {d : ℕ} (gens : List (GL (Fin d) ℤ)) (Xs₀ : List (Mat d)) :
    ∀ Xs ∈ conjOrbit gens Xs₀, ∀ g ∈ gens, conjAct g Xs ∈ conjOrbit gens Xs₀ := by
  rintro Xs ⟨h, hh, rfl⟩ g hg
  exact ⟨g * h, Subgroup.mul_mem _ (Subgroup.subset_closure hg) hh, (conjAct_mul g h Xs₀).symm⟩

/-- The initial point is in the orbit. -/
theorem mem_conjOrbit_self {d : ℕ} (gens : List (GL (Fin d) ℤ)) (Xs₀ : List (Mat d)) :
    Xs₀ ∈ conjOrbit gens Xs₀ :=
  ⟨1, Subgroup.one_mem _, (conjAct_one Xs₀).symm⟩

/-- Uniform heights on the orbit give heights on its points. -/
theorem conjOrbit_bits {d β : ℕ} {gens : List (GL (Fin d) ℤ)} {Xs₀ : List (Mat d)}
    (hOb : ∀ g ∈ closureList gens, ∀ X ∈ conjAct g Xs₀, ∀ i j, ratBits (X i j) ≤ β) :
    ∀ Xs ∈ conjOrbit gens Xs₀, ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β := by
  rintro Xs ⟨g, hg, rfl⟩ X hX i j
  exact hOb g hg X hX i j

/-- The reference conjugation code (no generators, no points): its code part is that of every
`conjCode`, and with the right `d`, `β` its instruction bounds are those of every `conjCode`. -/
def refConj (d β : ℕ) :
    ActCode (conjRep d [] ∅) (fun σ Xs => encAct ([] : List (GL (Fin d) ℤ)) conjAct σ Xs) :=
  conjCode d β [] ∅ (fun _ h => absurd h (Set.notMem_empty _))
    (fun _ h => absurd h (Set.notMem_empty _)) (fun _ h => absurd h (List.not_mem_nil))

/-- The reference agreement code. -/
def refAgree (d β : ℕ) : EqvCode (conjRep d [] ∅) (tbRep d β) (fun c a b => agreeB c a b) :=
  agreeCode d β [] ∅ (fun _ h => absurd h (Set.notMem_empty _))

namespace StabConjW

variable {O : MembershipOracle}

/-- The bank of `StabFW` for the conjugation codes. -/
abbrev sb (C : MembershipCode O) : ℕ := StabFW.bank (refConj 0 0) (refAgree 0 0) C

section Regs

variable {C : MembershipCode O}

/-- `StabFW.pgl` in the bank. -/
abbrev fPgl : Fin (sb C + 23) := ⟨sb C, by omega⟩
/-- `StabFW.px0` in the bank. -/
abbrev fPx0 : Fin (sb C + 23) := ⟨sb C + 1, by omega⟩
/-- `StabFW.pc` in the bank. -/
abbrev fPc : Fin (sb C + 23) := ⟨sb C + 2, by omega⟩
/-- `StabFW.dd` in the bank. -/
abbrev fDd : Fin (sb C + 23) := ⟨sb C + 3, by omega⟩
/-- `StabFW.beta` in the bank. -/
abbrev fBeta : Fin (sb C + 23) := ⟨sb C + 4, by omega⟩
/-- `StabFW.half` in the bank. -/
abbrev fHalf : Fin (sb C + 23) := ⟨sb C + 5, by omega⟩
/-- `StabFW.frontier` in the bank. -/
abbrev fFr : Fin (sb C + 23) := ⟨sb C + 6, by omega⟩
/-- `StabFW.res1` in the bank. -/
abbrev fRes1 : Fin (sb C + 23) := ⟨sb C + 7, by omega⟩
/-- `StabFW.res2` in the bank. -/
abbrev fRes2 : Fin (sb C + 23) := ⟨sb C + 8, by omega⟩
/-- Input: the generators with their inverses (`GLPairListAt`; preserved). -/
abbrev pgl : Fin (sb C + 23) := ⟨sb C + 11, by omega⟩
/-- Input: the initial list of matrices (`IsoMat.MatListAt`; preserved). -/
abbrev pxs : Fin (sb C + 23) := ⟨sb C + 12, by omega⟩
/-- Input: the basis `Tb` of the invariant subspace (`VecListAt`; preserved). -/
abbrev ptb : Fin (sb C + 23) := ⟨sb C + 13, by omega⟩
/-- Input: the dimension (preserved). -/
abbrev dd : Fin (sb C + 23) := ⟨sb C + 14, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (sb C + 23) := ⟨sb C + 15, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (sb C + 23) := ⟨sb C + 16, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (sb C + 23) := ⟨sb C + 17, by omega⟩
/-- Output: the generators of the stabilizer, `(stabF …).1` (`GLListAt`). -/
abbrev res1 : Fin (sb C + 23) := ⟨sb C + 18, by omega⟩
/-- Output: the transversal, `(stabF …).2` (`GLListAt`). -/
abbrev res2 : Fin (sb C + 23) := ⟨sb C + 19, by omega⟩
/-- Scratch. -/
abbrev t : Fin (sb C + 23) := ⟨sb C + 20, by omega⟩
/-- The constant `1`. -/
abbrev one : Fin (sb C + 23) := ⟨sb C + 21, by omega⟩
/-- The constant `2`. -/
abbrev two : Fin (sb C + 23) := ⟨sb C + 22, by omega⟩

end Regs

/-- `StabFW` fits in the bank. -/
theorem le_sb (C : MembershipCode O) :
    StabFW.bank (refConj 0 0) (refAgree 0 0) C + 11 ≤ sb C + 23 := by
  unfold sb; omega

/-- **`stabF … conjAct (agreeB Tb) Xs₀` on the word RAM**: the initial record `[Xs₀, d, gens]`, then
`StabFW` with the reference conjugation and agreement codes. The program depends only on the
membership code `C`. -/
def program (C : MembershipCode O) : Code .standard (sb C + 23) := ram[
  one ← #1; two ← #2;
  t ← frontier; *t ← pxs; t ← frontier + one; *t ← dd; t ← frontier + two; *t ← pgl;
  fPx0 ← frontier; t ← t + one; frontier ← t;
  fPgl ← pgl; fPc ← ptb; fDd ← dd; fBeta ← beta; fHalf ← half; fFr ← frontier;
  ⟪(StabFW.program (refConj 0 0) (refAgree 0 0) C).rename (natBank (le_sb C))⟫;
  res1 ← fRes1; res2 ← fRes2; frontier ← fFr ]

/-- The instruction bound (dimension `d`, entries of at most `β` bits, digit bound `L`, `n`
generators, a basis of `cs` vectors, `s` matrices, an orbit of `ℓ` points). -/
def time (C : MembershipCode O) (d β L n cs s ℓ : ℕ) : ℕ :=
  StabFW.time (refConj d β) (refAgree d β) C d L n cs s ℓ + 30

/-- The cells used. -/
def alloc (C : MembershipCode O) (d β L n cs s ℓ : ℕ) : ℕ :=
  3 + StabFW.alloc (refConj d β) (refAgree d β) C d L n cs s ℓ

set_option maxHeartbeats 20000000 in
/-- **The program does not depend on the instance**: it is the reference program for every
conjugation and agreement code. -/
theorem program_eq_ref (C : MembershipCode O) {d β : ℕ} (gens : List (GL (Fin d) ℤ))
    (O' : Set (List (Mat d))) (hO : ∀ Xs ∈ O', ∀ g ∈ gens, conjAct g Xs ∈ O')
    (hOb : ∀ Xs ∈ O', ∀ X ∈ Xs, ∀ i j, ratBits (X i j) ≤ β)
    (hgb : ∀ g ∈ gens, (∀ i j, ratBits (rm g i j) ≤ β) ∧ ∀ i j, ratBits (rm g⁻¹ i j) ≤ β) :
    (StabFW.program (conjCode d β gens O' hO hOb hgb) (agreeCode d β gens O' hOb) C).rename
        (natBank (le_sb C)) =
      (StabFW.program (refConj 0 0) (refAgree 0 0) C).rename (natBank (le_sb C)) :=
  rfl

set_option maxHeartbeats 40000000 in
/-- **`stabF M gens conjAct (agreeB Tb) Xs₀` on the word RAM.** For `w ≥ 2`, the radix in `beta`,
`w / 2` in `half`, the dimension `d` in `dd`, generators `gens` with their inverses at `pgl`
(`GLPairListAt`), the list `Xs₀` at `pxs` (`IsoMat.MatListAt`) and the basis `Tb` at `ptb`
(`VecListAt`, entries of at most `β` bits) below the frontier `f`, with the hypotheses of
`stabF_spec` (a positive definite `Q`, isometric generators, `span Tb` invariant), every point of
the orbit of `Xs₀` with entries of at most `β` bits (`hOb`; Eq. (20): `ratBits_conjAct_isometry`),
generators and inverses with entries of at most `β` bits, and every element of `⟨gens⟩` of entries of
at most `L` digits, the program writes `(stabF M gens conjAct (agreeB Tb) Xs₀).1` at `res1` and
`(stabF M gens conjAct (agreeB Tb) Xs₀).2` at `res2` (`GLListAt`), within `time … ℓ` instructions for
`ℓ` the length of the orbit list (never `orbitFuel`). The program is that of `program C` for every
instance (`program_eq_ref`). -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (sb C + 23)) {d β L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {Tb : List (Vec d)} {Xs₀ : List (Mat d)}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hinv : ∀ g ∈ gens, ∀ v ∈ Submodule.span ℚ {x | x ∈ Tb},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ Tb})
    (hOb : ∀ g ∈ closureList gens, ∀ X ∈ conjAct g Xs₀, ∀ i j, ratBits (X i j) ≤ β)
    (hgb : ∀ g ∈ gens, (∀ i j, ratBits (rm g i j) ≤ β) ∧ ∀ i j, ratBits (rm g⁻¹ i j) ≤ β)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs frontier = f) (hd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLPairListAt w x.mem (x.regs pgl) gens f)
    (hX : IsoMat.MatListAt w x.mem (x.regs pxs) Xs₀ f)
    (hT : VecListAt w x.mem (x.regs ptb) Tb.get f) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hfit : Fits w (f + alloc C d β L gens.length Tb.length Xs₀.length
      (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
        (orbitFuel d)).length)) :
    ∃ y, ExecWithin w (program C) x y (time C d β L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length) ∧
      GLListAt w y.mem (y.regs res1) (stabF O gens conjAct (agreeB Tb) Xs₀).1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs res2) (stabF O gens conjAct (agreeB Tb) Xs₀).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C d β L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pgl = x.regs pgl ∧ y.regs pxs = x.regs pxs ∧
      y.regs ptb = x.regs ptb ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  set O' := conjOrbit gens Xs₀ with hO'
  have hOk := conjOrbit_keep gens Xs₀
  have hOb' := conjOrbit_bits hOb
  have hact := actSpec_conj gens Tb hinv
  have hfuel := fuel_enc hQ hgens hact Xs₀
  have hcl := closed_enc hQ hgens hact Xs₀
  have hTeq : StabFW.time (conjCode d β gens O' hOk hOb' hgb) (agreeCode d β gens O' hOb') C d L
      gens.length Tb.length Xs₀.length
      (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
        (orbitFuel d)).length =
      StabFW.time (refConj d β) (refAgree d β) C d L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length := rfl
  have hAeq : StabFW.alloc (conjCode d β gens O' hOk hOb' hgb) (agreeCode d β gens O' hOb') C d L
      gens.length Tb.length Xs₀.length
      (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
        (orbitFuel d)).length =
      StabFW.alloc (refConj d β) (refAgree d β) C d L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length := rfl
  have hal : alloc C d β L gens.length Tb.length Xs₀.length
      (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
        (orbitFuel d)).length =
      3 + StabFW.alloc (refConj d β) (refAgree d β) C d L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length := rfl
  have hTm : time C d β L gens.length Tb.length Xs₀.length
      (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
        (orbitFuel d)).length =
      StabFW.time (refConj d β) (refAgree d β) C d L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length + 30 := rfl
  have hB : StabFW.bank (refConj 0 0) (refAgree 0 0) C = sb C := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 2) := hfit.of_le (by omega)
  have ff3 : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hSf := hS.1
  have hXf := hX.1
  unfold program
  wram_exec [hf, hd]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := by
    intro a ha
    have h₁ : a ≠ f := by omega
    have h₂ : a ≠ f + 1 := by omega
    have h₃ : a ≠ f + 2 := by omega
    subst hy₁; wram_simp [h₁, h₂, h₃]
  have y₁f : y₁.mem f = x.regs pxs := by subst hy₁; wram_simp
  have y₁f1 : y₁.mem (f + 1) = d := by subst hy₁; wram_simp [hd]
  have y₁f2 : y₁.mem (f + 2) = x.regs pgl := by subst hy₁; wram_simp
  have hx₀ : (conjRep d gens O').At (N := gens.length) w y₁.mem f Xs₀ (f + 2 + 1) := by
    refine ⟨by omega, y₁f1, mem_conjOrbit_self gens Xs₀, ?_, ?_⟩
    · rw [y₁f]; exact VecListAt.mono_cosets (VecListAt.mono_mem hX fun a ha => m₁ a ha) (by omega)
    · rw [y₁f2]; exact (hS.mono_mem fun a ha => m₁ a ha).mono (by omega)
  have hc : (tbRep d β).At (N := gens.length) w y₁.mem (x.regs ptb) Tb (f + 2 + 1) :=
    ⟨VecListAt.mono_cosets (VecListAt.mono_mem hT fun a ha => m₁ a ha) (by omega), hTb⟩
  have hfS : Fits w (f + 2 + 1 + StabFW.alloc (refConj d β) (refAgree d β) C d L gens.length
      Tb.length Xs₀.length (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb)
        (encGens gens.length) Xs₀ (orbitFuel d)).length) := hfit.of_le (by omega)
  have hT₁ : StabFW.time (conjCode d β gens O' hOk hOb' hgb) (agreeCode d β gens O' hOb') C d L
      gens.length ((tbRep d β).size (N := gens.length) Tb)
      ((conjRep d gens O').size (N := gens.length) Xs₀)
      (actOrbit (fun σ Xs => encAct gens conjAct σ Xs) (fun a b => agreeB Tb a b)
        (encGens gens.length) Xs₀ (orbitFuel d)).length =
      StabFW.time (refConj d β) (refAgree d β) C d L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length := rfl
  have hA₁ : StabFW.alloc (conjCode d β gens O' hOk hOb' hgb) (agreeCode d β gens O' hOb') C d L
      gens.length ((tbRep d β).size (N := gens.length) Tb)
      ((conjRep d gens O').size (N := gens.length) Xs₀)
      (actOrbit (fun σ Xs => encAct gens conjAct σ Xs) (fun a b => agreeB Tb a b)
        (encGens gens.length) Xs₀ (orbitFuel d)).length =
      StabFW.alloc (refConj d β) (refAgree d β) C d L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length := rfl
  rw [← program_eq_ref C gens O' hOk hOb' hgb]
  wram_call (StabFW.exec (conjCode d β gens O' hOk hOb' hgb) (agreeCode d β gens O' hOb') C hw
      (y₁.comap (natBank (le_sb C))) (d := d) (L := L) (f := f + 2 + 1) (gens := gens) (c := Tb)
      (x₀ := Xs₀) (fuel := orbitFuel d)
      (by show y₁.regs fFr = f + 2 + 1; subst hy₁; wram_simp [hf])
      (by show y₁.regs fDd = d; subst hy₁; wram_simp [hd])
      (by show y₁.regs fBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs fHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by
        show GLPairListAt w y₁.mem (y₁.regs fPgl) gens (f + 2 + 1)
        rw [show y₁.regs fPgl = x.regs pgl by subst hy₁; wram_simp]
        exact (hS.mono_mem fun a ha => m₁ a ha).mono (by omega))
      (by
        show (conjRep d gens O').At (N := gens.length) w y₁.mem (y₁.regs fPx0) Xs₀ (f + 2 + 1)
        rw [show y₁.regs fPx0 = f by subst hy₁; wram_simp [hf]]; exact hx₀)
      (by
        show (tbRep d β).At (N := gens.length) w y₁.mem (y₁.regs fPc) Tb (f + 2 + 1)
        rw [show y₁.regs fPc = x.regs ptb by subst hy₁; wram_simp]; exact hc)
      hfuel hcl hL hfS)
    renamed (natBank_injective _) with y₂
      ⟨⟨hR1, hR2, hlo₂, hhi₂, hm₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs fFr = v := ⟨_, rfl⟩
  have hR1' : GLListAt w y₂.mem (y₂.regs fRes1) (stabF O gens conjAct (agreeB Tb) Xs₀).1 F₂ := by
    rw [stabF_fst_enc, ← hF₂]; exact hR1
  have hR2' : GLListAt w y₂.mem (y₂.regs fRes2) (stabF O gens conjAct (agreeB Tb) Xs₀).2 F₂ := by
    rw [stabF_snd_enc, ← hF₂]; exact hR2
  have hlo₂' : f + 2 + 1 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + 2 + 1 + StabFW.alloc (refConj d β) (refAgree d β) C d L gens.length
      Tb.length Xs₀.length (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb)
        (encGens gens.length) Xs₀ (orbitFuel d)).length := by
    rw [← hF₂, ← hA₁]; exact hhi₂
  have m₂ : ∀ a < f + 2 + 1, y₂.mem a = y₁.mem a := hm₂
  have k₂ : ∀ r : Fin (sb C + 23), sb C + 11 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  wram_exec [hF₂]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · wram_simp; exact hR1'
  · wram_simp; exact hR2'
  · wram_simp; rw [m₂ a (by omega), m₁ a ha]
  · wram_simp; rw [k₂ pgl (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ pxs (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ ptb (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ dd (by simp)]; subst hy₁; wram_simp [hd]
  · wram_simp; rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  · wram_simp; rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]

set_option maxHeartbeats 4000000 in
/-- **`stabF … conjAct (agreeB Tb) Xs₀` on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (sb C + 23) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {d β L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {Tb : List (Vec d)} {Xs₀ : List (Mat d)}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hinv : ∀ g ∈ gens, ∀ v ∈ Submodule.span ℚ {x | x ∈ Tb},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ Tb})
    (hOb : ∀ g ∈ closureList gens, ∀ X ∈ conjAct g Xs₀, ∀ i j, ratBits (X i j) ≤ β)
    (hgb : ∀ g ∈ gens, (∀ i j, ratBits (rm g i j) ≤ β) ∧ ∀ i j, ratBits (rm g⁻¹ i j) ≤ β)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs (gr frontier) = f) (hd : x.regs (gr dd) = d)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : GLPairListAt w x.mem (x.regs (gr pgl)) gens f)
    (hX : IsoMat.MatListAt w x.mem (x.regs (gr pxs)) Xs₀ f)
    (hT : VecListAt w x.mem (x.regs (gr ptb)) Tb.get f) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hfit : Fits w (f + alloc C d β L gens.length Tb.length Xs₀.length
      (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
        (orbitFuel d)).length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C d β L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length) ∧
      GLListAt w y.mem (y.regs (gr res1)) (stabF O gens conjAct (agreeB Tb) Xs₀).1
        (y.regs (gr frontier)) ∧
      GLListAt w y.mem (y.regs (gr res2)) (stabF O gens conjAct (agreeB Tb) Xs₀).2
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc C d β L gens.length Tb.length Xs₀.length
        (actOrbit (encAct gens conjAct (N := gens.length)) (agreeB Tb) (encGens gens.length) Xs₀
          (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pgl) = x.regs (gr pgl) ∧
      y.regs (gr pxs) = x.regs (gr pxs) ∧ y.regs (gr ptb) = x.regs (gr ptb) ∧
      y.regs (gr dd) = d ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hQ hgens hinv hOb hgb hL hf hd hbeta hhalf
      hS hX hT hTb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end StabConjW


/-! ### Level F: the summand equations through `IsoSum.sumMat` -/

/-- **`BalancedSplitF.sumMat` is `IsoSum.sumMat`** (the product `Π_{j ∈ I} f_j(z_u)` of the word-RAM
summand routines, `IsoSumBasisW`), for the index set `{j | j ∈ I}` of the list `I`. -/
theorem sumMat_eq_isoSum (FO : FactorOracle) {d : ℕ} (mats : List (Mat d)) (I : List ℕ) :
    Algorithm.BalancedSplitF.sumMat FO mats I =
      IsoSum.sumMat (Isotypic.minpolyFactors FO (Isotypic.centerGen mats))
        (Isotypic.centerGen mats) (Finset.univ.filter fun j => j.val ∈ I) := by
  unfold Algorithm.BalancedSplitF.sumMat IsoSum.sumMat
  congr 2
  refine List.filter_congr fun j _ => ?_
  simp

end SingleExponentialLIP.WordRAM.HalvingToolsW
