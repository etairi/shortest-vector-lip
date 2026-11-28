import SingleExponentialLIP.WordRAM.Linear.HalvingTools5

/-!
# Tools of the halving step (Lemma 16) on the word RAM, part 6: `stabF` for images of vectors

The instance of the encoded orbit search of `WordRAM/Linear/HalvingTools4.lean` used by
`Algorithm/BalancedSplitF.lean` for lists of vectors moved by `vecAct` and compared by their spans:
`stabF M gens vecAct spanEqB vs₀`. No numbered statement of the paper is proved here.

## Representations

* `vecRep d gens O`: a point `vs` (a list of vectors) at `p` is the record `[data, gens]`: the
  address of `vs` (`VecListAt`) and of the generators with their inverses (`GLPairListAt`), with `vs`
  in the invariant set `O` (in the application the orbit `vecOrbit gens vs₀`, of uniformly bounded
  heights by `ratBits_vecAct_isometry`, and of constant length).
* `unitRep`: the empty context.

## Programs

* `VecEncW` (141 registers; `VecActW`): the encoded action `encAct gens vecAct σ vs`, in the
  `CitedRun` shape; `vecCode` is the `ActCode`.
* `SpanEqEncW` (167 registers; `SpanEqW`): the flag of `spanEqB A B`; `spanCode` is the `EqvCode`.
  Its bound uses the constant length `n₀` of the points of the orbit (no monotonicity needed).
* `StabVecSpanW` (`sb C + 21` registers): the initial record, then `StabFW` with the reference
  codes; `(stabF M gens vecAct spanEqB vs₀).1` and `.2`.
-/

namespace SingleExponentialLIP.WordRAM.HalvingToolsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open PairStabW TupleTransporterW
open scoped Matrix

/-- Numerators and denominators of a rational of at most `β` bits are at most `2 ^ β`. -/
theorem num_den_le_of_ratBits {q : ℚ} {β : ℕ} (h : ratBits q ≤ β) :
    q.num.natAbs ≤ 2 ^ β ∧ q.den ≤ 2 ^ β := by
  unfold ratBits at h
  have h₁ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q.num.natAbs
  have h₂ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q.den
  exact ⟨h₁.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
    h₂.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-! ### Points: lists of vectors with the generators -/

/-- **Lists of vectors as points** of the encoded image action: at `p` the record `[data, gens]`,
the list in the invariant set `O`. -/
def vecRep (d : ℕ) (gens : List (GL (Fin d) ℤ)) (O : Set (List (Vec d))) :
    PtRep (fun _ => List (Vec d)) where
  At w m p vs f := p + 2 ≤ f ∧ vs ∈ O ∧ VecListAt w m (m p) vs.get f ∧
    GLPairListAt w m (m (p + 1)) gens f
  mono_mem {_ _ _ _ _ _ _} h hm := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    refine ⟨h₁, h₂, ?_, ?_⟩
    · rw [hm _ (by omega)]; exact VecListAt.mono_mem h₃ hm
    · rw [hm _ (by omega)]; exact h₄.mono_mem hm
  mono {_ _ _ _ _ _ _} h hf := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    exact ⟨by omega, h₂, VecListAt.mono_cosets h₃ hf, h₄.mono hf⟩
  size vs := vs.length

/-- **The empty context.** -/
def unitRep : PtRep (fun _ => Unit) where
  At _ _ _ _ _ := True
  mono_mem _ _ := trivial
  mono _ _ := trivial
  size _ := 0

namespace VecEncW

/-- `VecActW.pv` in the bank. -/
abbrev vPv : Fin 141 := 119
/-- `VecActW.pg` in the bank. -/
abbrev vPg : Fin 141 := 120
/-- `VecActW.beta` in the bank. -/
abbrev vBeta : Fin 141 := 121
/-- `VecActW.half` in the bank. -/
abbrev vHalf : Fin 141 := 122
/-- `VecActW.frontier` in the bank. -/
abbrev vFr : Fin 141 := 123
/-- `VecActW.res` in the bank. -/
abbrev vRes : Fin 141 := 124
/-- Input: the permutation (`PermAt`; preserved). -/
abbrev pg : Fin 141 := 127
/-- Input: the point (preserved). -/
abbrev px : Fin 141 := 128
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin 141 := 129
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 141 := 130
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 141 := 131
/-- The first free address. -/
abbrev frontier : Fin 141 := 132
/-- Output: the image point. -/
abbrev res : Fin 141 := 133
/-- The constant `0`. -/
abbrev zero : Fin 141 := 134
/-- The constant `1`. -/
abbrev one : Fin 141 := 135
/-- The index `σ 0`. -/
abbrev i : Fin 141 := 136
/-- The number of generators. -/
abbrev n : Fin 141 := 137
/-- The generators. -/
abbrev gp : Fin 141 := 138
/-- Scratch. -/
abbrev t : Fin 141 := 139
/-- The generator with its inverse (`GLPairAt`). -/
abbrev gi : Fin 141 := 140

/-- The image by the generator `i` (`VecActW`), and the new record. -/
def vecBranch : Code .standard 141 := ram[
  t ← gp + one; t ← t + i; gi ← *t; t ← *gi; vPg ← t;
  t ← *px; vPv ← t; vBeta ← beta; vHalf ← half; vFr ← frontier;
  ⟪VecActW.program.rename (natBank (by norm_num))⟫;
  res ← vFr; t ← vRes; *res ← t; t ← res + one; *t ← gp; t ← t + one; frontier ← t ]

/-- The index `σ 0`, the generators, and the test `σ 0 < |gens|`. -/
def genBranch : Code .standard 141 := ram[
  t ← pg + one; i ← *t; t ← px + one; gp ← *t; n ← *gp;
  if i < n then [ ⟪vecBranch⟫ ] else [ res ← px ] ]

/-- **The encoded image action** (refines `encAct gens vecAct`). -/
def program : Code .standard 141 := ram[
  zero ← #0; one ← #1;
  if nn = zero then [ res ← px ] else [ ⟪genBranch⟫ ] ]

/-- The instruction bound (and bound of the cells used) for `s` vectors of dimension `d` with
entries of at most `β` bits. -/
def time (d s β : ℕ) : ℕ := VecActW.time d s β + VecActW.alloc d s β + 40

set_option maxHeartbeats 4000000 in
/-- **The encoded image action on the word RAM**, in the `CitedRun` shape of an `ActCode`. For
generators keeping the invariant set `O` (`hO`), points of `O` with entries of at most `β` bits
(`hOb`) and generators with entries of at most `β` bits (`hgb`), the program leaves at `res` the
point `encAct gens vecAct σ vs`: the same record when `N = 0` or `σ 0 ≥ |gens|`, and otherwise a new
record for `vecAct gens[σ 0] vs` (`VecActW`), within `time d |vs| β` instructions. -/
theorem exec {d β : ℕ} {gens : List (GL (Fin d) ℤ)} {O : Set (List (Vec d))}
    (hO : ∀ vs ∈ O, ∀ g ∈ gens, vecAct g vs ∈ O)
    (hOb : ∀ vs ∈ O, ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β)
    (hgb : ∀ g ∈ gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    {w : ℕ} (x : Data 141) {N f : ℕ} {σ : Equiv.Perm (Fin N)} {vs : List (Vec d)} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hnn : x.regs nn = N)
    (hf : x.regs frontier = f) (hσ : PermAt w x.mem (x.regs pg) σ f)
    (hp : (vecRep d gens O).At (N := N) w x.mem (x.regs px) vs f)
    (hfit : Fits w (f + time d vs.length β)) :
    CitedRun w program x frontier [pg, px, nn, beta, half] f (time d vs.length β)
      fun y => (vecRep d gens O).At (N := N) w y.mem (y.regs res) (encAct gens vecAct σ vs)
        (y.regs frontier) := by
  obtain ⟨hp₁, hp₃, hp₄, hp₅⟩ := hp
  obtain ⟨P, hP⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  rw [hP] at hp₁ hp₄ hp₅
  have hT : time d vs.length β = VecActW.time d vs.length β + VecActW.alloc d vs.length β + 40 :=
    rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have hkeep : ∀ y : Data 141, y.regs pg = x.regs pg → y.regs px = x.regs px →
      y.regs nn = x.regs nn → y.regs beta = x.regs beta → y.regs half = x.regs half →
      ∀ r ∈ [pg, px, nn, beta, half], y.regs r = x.regs r := by
    intro y h₁ h₂ h₃ h₄ h₅ r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [h₁, h₂, h₃, h₄, h₅]
  unfold CitedRun program genBranch vecBranch
  by_cases hN : N = 0
  · have hact : encAct gens vecAct σ vs = vs := by
      unfold encAct; rw [dite_eq_right (by omega)]
    wram_exec [hnn, hN]
    refine ⟨?_, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega, fun a _ => by wram_simp,
      hkeep _ (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)⟩
    wram_simp [hP, hf]
    rw [hact]
    exact ⟨hp₁, hp₃, hp₄, hp₅⟩
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  obtain ⟨hσ₁, hσ₂, hσ₃⟩ := hσ
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pg = v := ⟨_, rfl⟩
  rw [hQ] at hσ₁ hσ₂ hσ₃
  have hσ0 : x.mem (Q + 1) = (σ ⟨0, hN0⟩ : ℕ) := by simpa using hσ₃ ⟨0, hN0⟩
  obtain ⟨G, hG⟩ : ∃ v, x.mem (P + 1) = v := ⟨_, rfl⟩
  rw [hG] at hp₅
  have hGlen : x.mem G = gens.length := hp₅.2.1
  have hGf := hp₅.1
  have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hidx : encIdx σ = (σ ⟨0, hN0⟩ : ℕ) := by unfold encIdx; rw [dite_eq_left hN0]
  by_cases hlt : (σ ⟨0, hN0⟩ : ℕ) < gens.length
  swap
  · have hact : encAct gens vecAct σ vs = vs := by
      unfold encAct; rw [dite_eq_right (by rw [hidx]; omega)]
    wram_exec [hnn, hN, hQ, hσ0, hP, hG, hGlen, hlt]
    refine ⟨?_, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega,
      fun a _ => by wram_simp,
      hkeep _ (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)⟩
    wram_simp [hP, hf]
    rw [hact]
    exact ⟨hp₁, hp₃, hp₄, by rw [hG]; exact hp₅⟩
  obtain ⟨k, hkv⟩ : ∃ k, (σ ⟨0, hN0⟩ : ℕ) = k := ⟨_, rfl⟩
  rw [hkv] at hσ0 hlt hidx
  have hact : encAct gens vecAct σ vs = vecAct gens[k] vs := by
    unfold encAct
    rw [dite_eq_left ⟨hN0, by rw [hidx]; exact hlt⟩]
    have e : ∀ (j : ℕ) (hj : j < gens.length), j = k → gens[j] = gens[k] :=
      fun j hj e => by subst e; rfl
    rw [e _ _ hidx]
  have hgk := hp₅.2.2 k hlt
  obtain ⟨Gi, hGi⟩ : ∃ v, x.mem (G + 1 + k) = v := ⟨_, rfl⟩
  rw [hGi] at hgk
  obtain ⟨hgi₁, hgi₂, -⟩ := hgk
  have fG1 : Fits w (G + 1) := hfit.of_le (by omega)
  have fG1k : Fits w (G + 1 + k) := hfit.of_le (by omega)
  have hgm : gens[k] ∈ gens := List.getElem_mem hlt
  have hvb := hOb vs hp₃
  wram_exec [hnn, hN, hQ, hσ0, hP, hG, hGlen, hlt, hGi, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (VecActW.exec hw (y₁.comap (natBank (k := 127) (n := 141) (by norm_num)))
      (d := d) (vs := vs) (g := gens[k]) (f := f) (β := β)
      (by show y₁.regs vBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs vHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs vFr = f; subst hy₁; wram_simp [hf])
      (by
        show VecListAt w y₁.mem (y₁.regs vPv) vs.get f
        rw [em₁, show y₁.regs vPv = x.mem P by subst hy₁; wram_simp]; exact hp₄)
      (by
        show IntMatTableAt w y₁.mem (y₁.regs vPg) gens[k].1 f
        rw [em₁, show y₁.regs vPg = x.mem Gi by subst hy₁; wram_simp]; exact hgi₂)
      hvb (hgb _ hgm) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F', hF'⟩ : ∃ v, y₂.regs vFr = v := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ v, y₂.regs vRes = v := ⟨_, rfl⟩
  have hV₂' : VecListAt w y₂.mem R₀ (vecAct gens[k] vs).get F' := by
    rw [← hR₀, ← hF']; exact hV₂
  have hlo₂' : f ≤ F' := by rw [← hF']; exact hlo₂
  have hhi₂' : F' ≤ f + VecActW.alloc d vs.length β := by rw [← hF']; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have k₂ : ∀ r : Fin 141, 127 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂gp : y₂.regs gp = G := by rw [k₂ gp (by decide)]; subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp
  have fF : Fits w (F' + 1 + 1) := hfit.of_le (by omega)
  have fF1 : Fits w (F' + 1) := hfit.of_le (by omega)
  wram_exec [hF', hR₀, y₂gp, y₂one]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, hkeep _ ?_ ?_ ?_ ?_ ?_⟩
  · rw [hact]
    show F' + 2 ≤ _ ∧ _
    wram_simp
    refine ⟨by omega, hO vs hp₃ _ hgm, ?_, ?_⟩
    · exact VecListAt.mono_cosets (VecListAt.mono_mem hV₂' fun a ha => by
        simp [show a ≠ F' by omega, show a ≠ F' + 1 by omega]) (by omega)
    · exact ((hp₅.mono_mem fun a ha => by
        simp [show a ≠ F' by omega, show a ≠ F' + 1 by omega, m₂ a ha]).mono (by omega))
  · wram_simp; rw [m₂ a ha]
  · wram_simp; rw [k₂ pg (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ px (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ nn (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ beta (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ half (by decide)]; subst hy₁; wram_simp

end VecEncW

/-- **The encoded image action as an `ActCode`** (the program is `VecEncW.program` for every
instance). -/
def vecCode (d β : ℕ) (gens : List (GL (Fin d) ℤ)) (O : Set (List (Vec d)))
    (hO : ∀ vs ∈ O, ∀ g ∈ gens, vecAct g vs ∈ O)
    (hOb : ∀ vs ∈ O, ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β)
    (hgb : ∀ g ∈ gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β) :
    ActCode (vecRep d gens O) (fun σ vs => encAct gens vecAct σ vs) where
  r := 141
  code := VecEncW.program
  pg := VecEncW.pg
  px := VecEncW.px
  nn := VecEncW.nn
  beta := VecEncW.beta
  half := VecEncW.half
  frontier := VecEncW.frontier
  res := VecEncW.res
  roles_nodup := by decide
  time _ s := VecEncW.time d s β
  size_act σ vs := by
    show (encAct gens vecAct σ vs).length = vs.length
    unfold encAct; split_ifs <;> simp [vecAct]
  exec {_} x {_ _ _ _} hw hb hh hn hf hg hp hfit :=
    VecEncW.exec hO hOb hgb x hw hb hh hn hf hg hp hfit


namespace SpanEqEncW

/-- `SpanEqW.pa` in the bank. -/
abbrev sPa : Fin 167 := 141
/-- `SpanEqW.pb` in the bank. -/
abbrev sPb : Fin 167 := 142
/-- `SpanEqW.beta` in the bank. -/
abbrev sBeta : Fin 167 := 143
/-- `SpanEqW.half` in the bank. -/
abbrev sHalf : Fin 167 := 144
/-- `SpanEqW.frontier` in the bank. -/
abbrev sFr : Fin 167 := 145
/-- `SpanEqW.flag` in the bank. -/
abbrev sFlag : Fin 167 := 146
/-- Input: the (empty) context (unused; preserved). -/
abbrev pc : Fin 167 := 158
/-- Input: the first point (preserved). -/
abbrev pa : Fin 167 := 159
/-- Input: the second point (preserved). -/
abbrev pb : Fin 167 := 160
/-- Input: the degree (unused; preserved). -/
abbrev nn : Fin 167 := 161
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 167 := 162
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 167 := 163
/-- The first free address. -/
abbrev frontier : Fin 167 := 164
/-- Output: the flag. -/
abbrev flag : Fin 167 := 165
/-- Scratch. -/
abbrev t : Fin 167 := 166

/-- **The span test on points** (refines `spanEqB`): `SpanEqW` on the vectors of the two records. -/
def program : Code .standard 167 := ram[
  t ← *pa; sPa ← t; t ← *pb; sPb ← t; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪SpanEqW.program.rename (natBank (by norm_num))⟫;
  flag ← sFlag ]

/-- The instruction bound (and bound of the cells used) for points of `n₀` vectors of dimension `d`
with entries of at most `β` bits. -/
def time (d β n₀ : ℕ) : ℕ := SpanEqW.time n₀ n₀ d β + SpanEqW.alloc n₀ n₀ d β + 20

set_option maxHeartbeats 2000000 in
/-- **The span test on points on the word RAM**, in the `CitedRun` shape of an `EqvCode`, for
points of an invariant set of lists of `n₀` vectors with entries of at most `β` bits. -/
theorem exec {d β n₀ : ℕ} {gens : List (GL (Fin d) ℤ)} {O : Set (List (Vec d))}
    (hOlen : ∀ vs ∈ O, vs.length = n₀) (hOb : ∀ vs ∈ O, ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β)
    {w : ℕ} (x : Data 167) {N f : ℕ} {A B : List (Vec d)} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (ha : (vecRep d gens O).At (N := N) w x.mem (x.regs pa) A f)
    (hb : (vecRep d gens O).At (N := N) w x.mem (x.regs pb) B f)
    (hfit : Fits w (f + time d β n₀)) :
    CitedRun w program x frontier [pc, pa, pb, nn, beta, half] f (time d β n₀)
      fun y => y.regs flag = (spanEqB A B).toNat := by
  obtain ⟨-, ha₂, ha₃, -⟩ := ha
  obtain ⟨-, hb₂, hb₃, -⟩ := hb
  have hAl := hOlen A ha₂
  have hBl := hOlen B hb₂
  have hT : time d β n₀ = SpanEqW.time n₀ n₀ d β + SpanEqW.alloc n₀ n₀ d β + 20 := rfl
  have hTs : SpanEqW.time A.length B.length d β = SpanEqW.time n₀ n₀ d β := by rw [hAl, hBl]
  have hfS : Fits w (f + SpanEqW.alloc A.length B.length d β) := by
    rw [hAl, hBl]; exact hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (SpanEqW.exec hw (y₁.comap (natBank (k := 158) (n := 167) (by norm_num)))
      (k := d) (A := A) (B := B) (b := β) (f := f)
      (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs sFr = f; subst hy₁; wram_simp [hf])
      (by
        show VecListAt w y₁.mem (y₁.regs sPa) A.get f
        rw [em₁, show y₁.regs sPa = x.mem (x.regs pa) by subst hy₁; wram_simp]; exact ha₃)
      (by
        show VecListAt w y₁.mem (y₁.regs sPb) B.get f
        rw [em₁, show y₁.regs sPb = x.mem (x.regs pb) by subst hy₁; wram_simp]; exact hb₃)
      (fun v hv j => num_den_le_of_ratBits (hOb A ha₂ v hv j))
      (fun v hv j => num_den_le_of_ratBits (hOb B hb₂ v hv j)) hfS)
    renamed (natBank_injective _) with y₂ ⟨⟨hflag₂, hfr₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin 167, 158 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have hflag₂' : y₂.regs sFlag = if spanEqB A B then 1 else 0 := hflag₂
  have y₂fr : y₂.regs frontier = f := by rw [k₂ frontier (by decide)]; subst hy₁; wram_simp [hf]
  wram_exec [hflag₂']
  refine ⟨?_, by wram_simp [y₂fr]; exact le_rfl, by wram_simp [y₂fr]; omega,
    fun a ha => by wram_simp; rw [hmem₂ a ha, em₁], fun r hr => ?_⟩
  · wram_simp
    cases spanEqB A B <;> rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (wram_simp; rw [k₂ _ (by decide)]; subst hy₁; wram_simp)

end SpanEqEncW

/-- **The span test as an `EqvCode`** (the program is `SpanEqEncW.program` for every instance). -/
def spanCode (d β n₀ : ℕ) (gens : List (GL (Fin d) ℤ)) (O : Set (List (Vec d)))
    (hOlen : ∀ vs ∈ O, vs.length = n₀) (hOb : ∀ vs ∈ O, ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β) :
    EqvCode (vecRep d gens O) unitRep (fun _ a b => spanEqB a b) where
  r := 167
  code := SpanEqEncW.program
  pc := SpanEqEncW.pc
  pa := SpanEqEncW.pa
  pb := SpanEqEncW.pb
  nn := SpanEqEncW.nn
  beta := SpanEqEncW.beta
  half := SpanEqEncW.half
  frontier := SpanEqEncW.frontier
  flag := SpanEqEncW.flag
  roles_nodup := by decide
  time _ _ _ := SpanEqEncW.time d β n₀
  exec {_} x {_ _ _ _ _} hw hb hh _ hf _ ha hb' hfit :=
    SpanEqEncW.exec hOlen hOb x hw hb hh hf ha hb' hfit

/-! ### The orbit of a list of vectors -/

/-- The orbit of `vs₀` under `⟨gens⟩`: the invariant set of the search. -/
def vecOrbit {d : ℕ} (gens : List (GL (Fin d) ℤ)) (vs₀ : List (Vec d)) : Set (List (Vec d)) :=
  {vs | ∃ g ∈ closureList gens, vs = vecAct g vs₀}

/-- The orbit is kept by the generators. -/
theorem vecOrbit_keep {d : ℕ} (gens : List (GL (Fin d) ℤ)) (vs₀ : List (Vec d)) :
    ∀ vs ∈ vecOrbit gens vs₀, ∀ g ∈ gens, vecAct g vs ∈ vecOrbit gens vs₀ := by
  rintro vs ⟨h, hh, rfl⟩ g hg
  exact ⟨g * h, Subgroup.mul_mem _ (Subgroup.subset_closure hg) hh, (vecAct_mul g h vs₀).symm⟩

/-- The initial point is in the orbit. -/
theorem mem_vecOrbit_self {d : ℕ} (gens : List (GL (Fin d) ℤ)) (vs₀ : List (Vec d)) :
    vs₀ ∈ vecOrbit gens vs₀ :=
  ⟨1, Subgroup.one_mem _, (vecAct_one vs₀).symm⟩

/-- The points of the orbit have the length of `vs₀`. -/
theorem vecOrbit_length {d : ℕ} (gens : List (GL (Fin d) ℤ)) (vs₀ : List (Vec d)) :
    ∀ vs ∈ vecOrbit gens vs₀, vs.length = vs₀.length := by
  rintro vs ⟨g, -, rfl⟩
  simp [vecAct]

/-- Uniform heights on the orbit give heights on its points. -/
theorem vecOrbit_bits {d β : ℕ} {gens : List (GL (Fin d) ℤ)} {vs₀ : List (Vec d)}
    (hOb : ∀ g ∈ closureList gens, ∀ v ∈ vecAct g vs₀, ∀ j, ratBits (v j) ≤ β) :
    ∀ vs ∈ vecOrbit gens vs₀, ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β := by
  rintro vs ⟨g, hg, rfl⟩ v hv j
  exact hOb g hg v hv j

/-- The reference image code (no generators, no points). -/
def refVec (d β : ℕ) :
    ActCode (vecRep d [] ∅) (fun σ vs => encAct ([] : List (GL (Fin d) ℤ)) vecAct σ vs) :=
  vecCode d β [] ∅ (fun _ h => absurd h (Set.notMem_empty _))
    (fun _ h => absurd h (Set.notMem_empty _)) (fun _ h => absurd h (List.not_mem_nil))

/-- The reference span code. -/
def refSpan (d β n₀ : ℕ) : EqvCode (vecRep d [] ∅) unitRep (fun _ a b => spanEqB a b) :=
  spanCode d β n₀ [] ∅ (fun _ h => absurd h (Set.notMem_empty _))
    (fun _ h => absurd h (Set.notMem_empty _))


/-! ### `stabF` for images of vectors compared by spans -/

namespace StabVecSpanW

variable {O : MembershipOracle}

/-- The bank of `StabFW` for the image and span codes. -/
abbrev sb (C : MembershipCode O) : ℕ := StabFW.bank (refVec 0 0) (refSpan 0 0 0) C

section Regs

variable {C : MembershipCode O}

/-- `StabFW.pgl` in the bank. -/
abbrev fPgl : Fin (sb C + 21) := ⟨sb C, by omega⟩
/-- `StabFW.px0` in the bank. -/
abbrev fPx0 : Fin (sb C + 21) := ⟨sb C + 1, by omega⟩
/-- `StabFW.pc` in the bank. -/
abbrev fPc : Fin (sb C + 21) := ⟨sb C + 2, by omega⟩
/-- `StabFW.dd` in the bank. -/
abbrev fDd : Fin (sb C + 21) := ⟨sb C + 3, by omega⟩
/-- `StabFW.beta` in the bank. -/
abbrev fBeta : Fin (sb C + 21) := ⟨sb C + 4, by omega⟩
/-- `StabFW.half` in the bank. -/
abbrev fHalf : Fin (sb C + 21) := ⟨sb C + 5, by omega⟩
/-- `StabFW.frontier` in the bank. -/
abbrev fFr : Fin (sb C + 21) := ⟨sb C + 6, by omega⟩
/-- `StabFW.res1` in the bank. -/
abbrev fRes1 : Fin (sb C + 21) := ⟨sb C + 7, by omega⟩
/-- `StabFW.res2` in the bank. -/
abbrev fRes2 : Fin (sb C + 21) := ⟨sb C + 8, by omega⟩
/-- Input: the generators with their inverses (`GLPairListAt`; preserved). -/
abbrev pgl : Fin (sb C + 21) := ⟨sb C + 11, by omega⟩
/-- Input: the initial list of vectors (`VecListAt`; preserved). -/
abbrev pvs : Fin (sb C + 21) := ⟨sb C + 12, by omega⟩
/-- Input: the dimension (preserved). -/
abbrev dd : Fin (sb C + 21) := ⟨sb C + 13, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (sb C + 21) := ⟨sb C + 14, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (sb C + 21) := ⟨sb C + 15, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (sb C + 21) := ⟨sb C + 16, by omega⟩
/-- Output: the generators of the stabilizer, `(stabF …).1` (`GLListAt`). -/
abbrev res1 : Fin (sb C + 21) := ⟨sb C + 17, by omega⟩
/-- Output: the transversal, `(stabF …).2` (`GLListAt`). -/
abbrev res2 : Fin (sb C + 21) := ⟨sb C + 18, by omega⟩
/-- Scratch. -/
abbrev t : Fin (sb C + 21) := ⟨sb C + 19, by omega⟩
/-- The constant `1`. -/
abbrev one : Fin (sb C + 21) := ⟨sb C + 20, by omega⟩

end Regs

/-- `StabFW` fits in the bank. -/
theorem le_sb (C : MembershipCode O) :
    StabFW.bank (refVec 0 0) (refSpan 0 0 0) C + 11 ≤ sb C + 21 := by
  unfold sb; omega

/-- **`stabF … vecAct spanEqB vs₀` on the word RAM**: the initial record `[vs₀, gens]`, then
`StabFW` with the reference image and span codes. The program depends only on `C`. -/
def program (C : MembershipCode O) : Code .standard (sb C + 21) := ram[
  one ← #1;
  t ← frontier; *t ← pvs; t ← frontier + one; *t ← pgl;
  fPx0 ← frontier; t ← t + one; frontier ← t;
  fPgl ← pgl; fPc ← frontier; fDd ← dd; fBeta ← beta; fHalf ← half; fFr ← frontier;
  ⟪(StabFW.program (refVec 0 0) (refSpan 0 0 0) C).rename (natBank (le_sb C))⟫;
  res1 ← fRes1; res2 ← fRes2; frontier ← fFr ]

/-- The instruction bound (dimension `d`, entries of at most `β` bits, digit bound `L`, `n`
generators, points of `s` vectors, an orbit of `ℓ` points). -/
def time (C : MembershipCode O) (d β L n s ℓ : ℕ) : ℕ :=
  StabFW.time (refVec d β) (refSpan d β s) C d L n 0 s ℓ + 30

/-- The cells used. -/
def alloc (C : MembershipCode O) (d β L n s ℓ : ℕ) : ℕ :=
  2 + StabFW.alloc (refVec d β) (refSpan d β s) C d L n 0 s ℓ

set_option maxHeartbeats 20000000 in
/-- **The program does not depend on the instance**: it is the reference program for every image
and span code. -/
theorem program_eq_ref (C : MembershipCode O) {d β n₀ : ℕ} (gens : List (GL (Fin d) ℤ))
    (O' : Set (List (Vec d))) (hO : ∀ vs ∈ O', ∀ g ∈ gens, vecAct g vs ∈ O')
    (hOb : ∀ vs ∈ O', ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β)
    (hgb : ∀ g ∈ gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hOlen : ∀ vs ∈ O', vs.length = n₀) :
    (StabFW.program (vecCode d β gens O' hO hOb hgb) (spanCode d β n₀ gens O' hOlen hOb) C).rename
        (natBank (le_sb C)) =
      (StabFW.program (refVec 0 0) (refSpan 0 0 0) C).rename (natBank (le_sb C)) :=
  rfl

set_option maxHeartbeats 40000000 in
/-- **`stabF M gens vecAct spanEqB vs₀` on the word RAM.** For `w ≥ 2`, the radix in `beta`,
`w / 2` in `half`, the dimension `d` in `dd`, generators `gens` with their inverses at `pgl`
(`GLPairListAt`) and the list `vs₀` at `pvs` (`VecListAt`) below the frontier `f`, with the
hypotheses of `stabF_spec` (a positive definite `Q`, isometric generators), every point of the orbit
of `vs₀` with entries of at most `β` bits (`hOb`; Eq. (20): `ratBits_vecAct_isometry`), generators
with entries of at most `β` bits, and every element of `⟨gens⟩` of entries of at most `L` digits,
the program writes `(stabF M gens vecAct spanEqB vs₀).1` at `res1` and `.2` at `res2` (`GLListAt`),
within `time … ℓ` instructions for `ℓ` the length of the orbit list (never `orbitFuel`). -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (sb C + 21)) {d β L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {vs₀ : List (Vec d)}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hOb : ∀ g ∈ closureList gens, ∀ v ∈ vecAct g vs₀, ∀ j, ratBits (v j) ≤ β)
    (hgb : ∀ g ∈ gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs frontier = f) (hd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLPairListAt w x.mem (x.regs pgl) gens f)
    (hV : VecListAt w x.mem (x.regs pvs) vs₀.get f)
    (hfit : Fits w (f + alloc C d β L gens.length vs₀.length
      (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
        (orbitFuel d)).length)) :
    ∃ y, ExecWithin w (program C) x y (time C d β L gens.length vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
          (orbitFuel d)).length) ∧
      GLListAt w y.mem (y.regs res1) (stabF O gens vecAct spanEqB vs₀).1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs res2) (stabF O gens vecAct spanEqB vs₀).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C d β L gens.length vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
          (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pgl = x.regs pgl ∧ y.regs pvs = x.regs pvs ∧
      y.regs dd = d ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set O' := vecOrbit gens vs₀ with hO'
  have hOk := vecOrbit_keep gens vs₀
  have hOb' := vecOrbit_bits hOb
  have hOlen := vecOrbit_length gens vs₀
  have hact := actSpec_span gens
  have hfuel := fuel_enc hQ hgens hact vs₀
  have hcl := closed_enc hQ hgens hact vs₀
  have hal : alloc C d β L gens.length vs₀.length
      (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
        (orbitFuel d)).length =
      2 + StabFW.alloc (refVec d β) (refSpan d β vs₀.length) C d L gens.length 0 vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
          (orbitFuel d)).length := rfl
  have hTm : time C d β L gens.length vs₀.length
      (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
        (orbitFuel d)).length =
      StabFW.time (refVec d β) (refSpan d β vs₀.length) C d L gens.length 0 vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
          (orbitFuel d)).length + 30 := rfl
  have hB : StabFW.bank (refVec 0 0) (refSpan 0 0 0) C = sb C := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hSf := hS.1
  have hVf := hV.1
  unfold program
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := by
    intro a ha
    have h₁ : a ≠ f := by omega
    have h₂ : a ≠ f + 1 := by omega
    subst hy₁; wram_simp [h₁, h₂]
  have y₁f : y₁.mem f = x.regs pvs := by subst hy₁; wram_simp
  have y₁f1 : y₁.mem (f + 1) = x.regs pgl := by subst hy₁; wram_simp
  have hx₀ : (vecRep d gens O').At (N := gens.length) w y₁.mem f vs₀ (f + 1 + 1) := by
    refine ⟨by omega, mem_vecOrbit_self gens vs₀, ?_, ?_⟩
    · rw [y₁f]; exact VecListAt.mono_cosets (VecListAt.mono_mem hV fun a ha => m₁ a ha) (by omega)
    · rw [y₁f1]; exact (hS.mono_mem fun a ha => m₁ a ha).mono (by omega)
  have hfS : Fits w (f + 1 + 1 + StabFW.alloc (refVec d β) (refSpan d β vs₀.length) C d L
      gens.length 0 vs₀.length (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB
        (encGens gens.length) vs₀ (orbitFuel d)).length) := hfit.of_le (by omega)
  have hT₁ : StabFW.time (vecCode d β gens O' hOk hOb' hgb)
      (spanCode d β vs₀.length gens O' hOlen hOb') C d L gens.length
      (unitRep.size (N := gens.length) ()) ((vecRep d gens O').size (N := gens.length) vs₀)
      (actOrbit (fun σ vs => encAct gens vecAct σ vs) (fun a b => spanEqB a b)
        (encGens gens.length) vs₀ (orbitFuel d)).length =
      StabFW.time (refVec d β) (refSpan d β vs₀.length) C d L gens.length 0 vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
          (orbitFuel d)).length := rfl
  have hA₁ : StabFW.alloc (vecCode d β gens O' hOk hOb' hgb)
      (spanCode d β vs₀.length gens O' hOlen hOb') C d L gens.length
      (unitRep.size (N := gens.length) ()) ((vecRep d gens O').size (N := gens.length) vs₀)
      (actOrbit (fun σ vs => encAct gens vecAct σ vs) (fun a b => spanEqB a b)
        (encGens gens.length) vs₀ (orbitFuel d)).length =
      StabFW.alloc (refVec d β) (refSpan d β vs₀.length) C d L gens.length 0 vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB (encGens gens.length) vs₀
          (orbitFuel d)).length := rfl
  rw [← program_eq_ref C gens O' hOk hOb' hgb hOlen]
  wram_call (StabFW.exec (vecCode d β gens O' hOk hOb' hgb)
      (spanCode d β vs₀.length gens O' hOlen hOb') C hw
      (y₁.comap (natBank (le_sb C))) (d := d) (L := L) (f := f + 1 + 1) (gens := gens) (c := ())
      (x₀ := vs₀) (fuel := orbitFuel d)
      (by show y₁.regs fFr = f + 1 + 1; subst hy₁; wram_simp [hf])
      (by show y₁.regs fDd = d; subst hy₁; wram_simp [hd])
      (by show y₁.regs fBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs fHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by
        show GLPairListAt w y₁.mem (y₁.regs fPgl) gens (f + 1 + 1)
        rw [show y₁.regs fPgl = x.regs pgl by subst hy₁; wram_simp]
        exact (hS.mono_mem fun a ha => m₁ a ha).mono (by omega))
      (by
        show (vecRep d gens O').At (N := gens.length) w y₁.mem (y₁.regs fPx0) vs₀ (f + 1 + 1)
        rw [show y₁.regs fPx0 = f by subst hy₁; wram_simp [hf]]; exact hx₀)
      trivial hfuel hcl hL hfS)
    renamed (natBank_injective _) with y₂
      ⟨⟨hR1, hR2, hlo₂, hhi₂, hm₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs fFr = v := ⟨_, rfl⟩
  have hR1' : GLListAt w y₂.mem (y₂.regs fRes1) (stabF O gens vecAct spanEqB vs₀).1 F₂ := by
    rw [stabF_fst_enc, ← hF₂]; exact hR1
  have hR2' : GLListAt w y₂.mem (y₂.regs fRes2) (stabF O gens vecAct spanEqB vs₀).2 F₂ := by
    rw [stabF_snd_enc, ← hF₂]; exact hR2
  have hlo₂' : f + 1 + 1 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + 1 + 1 + StabFW.alloc (refVec d β) (refSpan d β vs₀.length) C d L
      gens.length 0 vs₀.length (actOrbit (encAct gens vecAct (N := gens.length)) spanEqB
        (encGens gens.length) vs₀ (orbitFuel d)).length := by
    rw [← hF₂, ← hA₁]; exact hhi₂
  have m₂ : ∀ a < f + 1 + 1, y₂.mem a = y₁.mem a := hm₂
  have k₂ : ∀ r : Fin (sb C + 21), sb C + 11 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  wram_exec [hF₂]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; exact hR1'
  · wram_simp; exact hR2'
  · wram_simp; rw [m₂ a (by omega), m₁ a ha]
  · wram_simp; rw [k₂ pgl (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ pvs (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ dd (by simp)]; subst hy₁; wram_simp [hd]
  · wram_simp; rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  · wram_simp; rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]

end StabVecSpanW

end SingleExponentialLIP.WordRAM.HalvingToolsW
