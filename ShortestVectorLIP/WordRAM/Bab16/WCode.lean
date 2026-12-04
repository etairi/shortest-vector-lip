import ShortestVectorLIP.WordRAM.Bab16.WGlue
import ShortestVectorLIP.Tools.ExtractWitness

/-!
# [Bab16] on the word RAM: the code meeting `GraphIsoCode`

The word-RAM program `babProgram` decides isomorphism of vertex-colored graphs in the format of
the contract `WordRAM.GraphIsoCode` (`ShortestVectorLIP/WordRAM/OracleContracts.lean`): it converts
the two graphs into the input of the abstract machine (`glueC`), sets the label, halting label,
accumulator and stack registers, runs the main loop on the compiled program `babAM` (`amLoop`), and
copies the accumulator to the flag. `babCode : GraphIsoCode Bab16.babOracle` is the resulting
code; its time constant `babC` is a computable term built from the constant `babConst` of
`babAM_runs` (read off its proof by `extract_witness`, never by `Classical.choose`) and from
static quantities of `babAM` (its length, largest literal and static constants).

All reasoning is generic, over an arbitrary table and arbitrary constants (`babProg_exec`,
`total_le_generic`), and only instantiated at `babAM`: the compiled program and its constants are
never evaluated, not even by the kernel (arithmetic tactics on closed constants such as `babK`
would make the kernel reduce them).

* `babProg_exec`: the contract of the program on any table, from a run of the abstract machine
  (`glueC_spec`, `amLoop_sim`; every number of the first configuration is below
  `2 ^ (lit + (N + 1)²)`, `N = Γ.n + Δ.n`).
* `total_le_generic`: the time bound, `glueTime + loopTime + constants ≤ 2^{C (log₂ (N + 2))^C}`,
  through `X = 2^{(256 c + 4) (log₂ (N + 2))⁸}`: `N + 1 ≤ X`, the weight is at most
  `(base + K) X`, and the total is at most `M X³`.
* `babProgram_exec`, `babCode`: the instance at `babAM`, with `babConst_spec`.

`⟨Bab16.babOracle, babCode, trivial⟩` discharges the [Bab16] hypothesis
`∃ (O : GraphIsoOracle) (C : GraphIsoCode O), True` of the final theorem (Shell step 1 of
`spherical.tex`): the contract is met by a verified implementation of graph-iso-lean's
quasipolynomial algorithm. No numbered lemma of the paper corresponds to this file.
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-! ### The time bound (generic) -/

theorem glueTime_le {a b X : ℕ} (hX : a + b + 1 ≤ X) : glueTime a b ≤ 200 * X ^ 2 := by
  unfold glueTime graphTime
  have ha : a ≤ a + b := Nat.le_add_right a b
  have hb : b ≤ a + b := Nat.le_add_left b a
  have h1 : a * (8 * (a + b) + 58) ≤ (a + b) * (8 * (a + b) + 58) := Nat.mul_le_mul_right _ ha
  have h2 : b * (8 * (a + b) + 58) ≤ (a + b) * (8 * (a + b) + 58) := Nat.mul_le_mul_right _ hb
  have h3 : a * a ≤ (a + b) * (a + b) := Nat.mul_le_mul ha ha
  have h4 : b * b ≤ (a + b) * (a + b) := Nat.mul_le_mul hb hb
  have h5 : (a + b + 1) * (a + b + 1) ≤ X * X := Nat.mul_le_mul hX hX
  nlinarith

/-- The time constant of the program, from the constants of a compiled program: the base `A₀`
and factor `A₁` of its weight bound, its largest literal `lit`, static constant `K`, dispatch
depth `k`, entry and halting labels `e`, `h`, and the constant `c` of its weight bound. A
function, so that its instance at `babAM` is compared with `babC` by unfolding `babC` only. -/
def cExpr (A₀ A₁ lit K k e h c : ℕ) : ℕ :=
  (A₀ + A₁) * (100 * (lit + 1) + 100 * (A₀ + A₁) + 8 * K + 3 * k + 342) +
    (2 ^ k + e + h + 20) + 202 + 768 * c + 20

/-- **The time bound**, for arbitrary constants: a run of weight `W` within the bound of
`babAM_runs` (base `A₀`, factor `A₁`, constant `c`), a largest literal `lit`, static constants
at most `K`, a dispatch depth `k` and labels `e`, `h`: the conversion, the main loop and the
constants of the program take at most `citedQuasiPolyBound C (a + b)` instructions, for the
constant `C` of the statement. -/
theorem total_le_generic {A₀ A₁ lit K k e h c a b W : ℕ}
    (hW : W ≤ A₀ + A₁ * 2 ^ (c * (Nat.log 2 (a + b) + 1) ^ 8)) :
    glueTime a b + loopTime K k (lit + (a + b + 1) * (a + b + 1)) W + (2 ^ k + e + h + 20) ≤
      citedQuasiPolyBound (cExpr A₀ A₁ lit K k e h c) (a + b) := by
  unfold cExpr
  obtain ⟨N, hN⟩ : ∃ N, a + b = N := ⟨_, rfl⟩
  rw [hN] at hW ⊢
  obtain ⟨A, hA⟩ : ∃ A, A₀ + A₁ = A := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, 100 * (lit + 1) + 100 * A + 8 * K + 3 * k + 342 = D := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, 2 ^ k + e + h + 20 = C2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, A * D + C2 + 202 = M := ⟨_, rfl⟩
  rw [hA, hD, hC2, show A * D + C2 + 202 + 768 * c + 20 = M + 768 * c + 20 by omega]
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 (N + 2) = L := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [← hL]; exact Nat.log_pos (by norm_num) (by omega)
  have hLP : L ≤ L ^ 8 := Nat.le_self_pow (by norm_num) L
  obtain ⟨P, hP⟩ : ∃ P, L ^ 8 = P := ⟨_, rfl⟩
  rw [hP] at hLP
  obtain ⟨X, hX⟩ : ∃ X, 2 ^ ((256 * c + 4) * P) = X := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_two_pow
  have hNX : N + 1 ≤ X := by
    have h1 : N + 2 < 2 ^ (Nat.log 2 (N + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [hL] at h1
    have h4 : 4 * P ≤ (256 * c + 4) * P := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ (L + 1) ≤ X := by rw [← hX]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hEX : 2 ^ (c * (Nat.log 2 N + 1) ^ 8) ≤ X := by
    rw [← hX]
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : Nat.log 2 N ≤ L := by rw [← hL]; exact Nat.log_mono_right (by omega)
    have h2 : (Nat.log 2 N + 1) ^ 8 ≤ (2 * L) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have h3 : (2 * L) ^ 8 = 256 * P := by rw [← hP]; ring
    rw [h3] at h2
    calc c * (Nat.log 2 N + 1) ^ 8 ≤ c * (256 * P) := Nat.mul_le_mul_left c h2
      _ ≤ (256 * c + 4) * P := by nlinarith
  have hWX : W ≤ A * X := by
    have h1 := Nat.mul_le_mul_left A₁ hEX
    have h2 : A₀ ≤ A₀ * X := Nat.le_mul_of_pos_right _ hX1
    rw [← hA, Nat.add_mul]
    omega
  have hX12 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX1
  have hBX : lit + (N + 1) * (N + 1) ≤ (lit + 1) * X ^ 2 := by
    have h5 : (N + 1) * (N + 1) ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hNX hNX
    have h6 : lit ≤ lit * X ^ 2 := Nat.le_mul_of_pos_right _ hX12
    have e : (lit + 1) * X ^ 2 = lit * X ^ 2 + X ^ 2 := by ring
    rw [e]
    omega
  have hGX : glueTime a b ≤ 200 * X ^ 2 := glueTime_le (by omega)
  have hX2 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  have hX23 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hinner : 100 * (lit + (N + 1) * (N + 1) + W + 1) + 8 * K + 3 * k + 242 ≤ D * X ^ 2 := by
    have hAX : A * X ≤ A * X ^ 2 := Nat.mul_le_mul_left _ hX2
    have hKX : 8 * K + 3 * k + 342 ≤ (8 * K + 3 * k + 342) * X ^ 2 :=
      Nat.le_mul_of_pos_right _ hX12
    have e : D * X ^ 2 = 100 * ((lit + 1) * X ^ 2) + 100 * (A * X ^ 2) +
        (8 * K + 3 * k + 342) * X ^ 2 := by rw [← hD]; ring
    rw [e]
    omega
  have hLT : loopTime K k (lit + (N + 1) * (N + 1)) W ≤ A * D * X ^ 3 + 2 := by
    unfold loopTime
    have h1 := Nat.mul_le_mul hWX hinner
    have e : A * X * (D * X ^ 2) = A * D * X ^ 3 := by ring
    exact Nat.add_le_add_right (h1.trans e.le) 2
  have hMX : glueTime a b + loopTime K k (lit + (N + 1) * (N + 1)) W + C2 ≤ M * X ^ 3 := by
    have hX13 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX1
    have h1 : C2 ≤ C2 * X ^ 3 := Nat.le_mul_of_pos_right _ hX13
    have e : M * X ^ 3 = A * D * X ^ 3 + C2 * X ^ 3 + 202 * X ^ 3 := by rw [← hM]; ring
    rw [e]
    omega
  have hX3 : X ^ 3 = 2 ^ (3 * ((256 * c + 4) * P)) := by rw [← hX, ← pow_mul, Nat.mul_comm]
  have hM2 : M * X ^ 3 ≤ 2 ^ (M + 3 * ((256 * c + 4) * P)) := by
    rw [pow_add, hX3]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hPC : P ≤ L ^ (M + 768 * c + 20) := by
    rw [← hP]; exact Nat.pow_le_pow_right hL1 (by omega)
  have hexp : M + 3 * ((256 * c + 4) * P) ≤ (M + 768 * c + 20) * L ^ (M + 768 * c + 20) := by
    have h1 : M + 3 * ((256 * c + 4) * P) ≤ (M + 768 * c + 20) * P := by
      have : 1 ≤ P := by omega
      have h2 : M ≤ M * P := Nat.le_mul_of_pos_right _ this
      have e : (M + 768 * c + 20) * P = M * P + 768 * (c * P) + 20 * P := by ring
      have e' : 3 * ((256 * c + 4) * P) = 768 * (c * P) + 12 * P := by ring
      rw [e, e']
      omega
    exact h1.trans (Nat.mul_le_mul_left _ hPC)
  unfold citedQuasiPolyBound
  rw [hL]
  exact hMX.trans (hM2.trans (Nat.pow_le_pow_right (by norm_num) hexp))

/-! ### The program (generic) -/

/-- Every number and length of the input `babInput Γ Δ` is below `2 ^ (lit + (N + 1)²)`,
`N = Γ.n + Δ.n`. -/
theorem babInput_vbnd (lit : ℕ) (Γ Δ : Algorithm.ColoredGraph) :
    VBnd (lit + (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1)) Bab16.Ty.babInput (Bab16.babInput Γ Δ) := by
  have hB : ∀ v, v ≤ (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1) →
      v < 2 ^ (lit + (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1)) :=
    fun v hv => lt_of_le_of_lt (hv.trans (by omega)) Nat.lt_two_pow_self
  have hle := Bab16.babInput_le Γ Δ
  have hN1 : Γ.n + Δ.n ≤ (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1) := by nlinarith
  have hsz : ∀ G : Algorithm.ColoredGraph, G.n ≤ Γ.n + Δ.n →
      G.n + G.n * G.n ≤ (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1) := fun G hG => by
    nlinarith [Nat.mul_le_mul hG hG]
  have hel : ∀ arr : Array ℕ, (∀ i, GraphIso.get arr i ≤ Γ.n + Δ.n) →
      ∀ v ∈ arr.toList, v < 2 ^ (lit + (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1)) := by
    intro arr harr v hv
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_def.2 hv)
    refine hB _ (le_trans ?_ hN1)
    rw [← GraphIso.get_eq_getElem hi]
    exact harr i
  refine ⟨⟨hB _ (hle.1.trans hN1), ?_, ?_⟩, hB _ (hle.2.1.trans hN1), ?_, ?_⟩
  · change (Bab16.babStr Γ (Bab16.colorKey Γ Δ)).size < _
    rw [Bab16.size_babStr]
    exact hB _ (hsz Γ (Nat.le_add_right _ _))
  · exact hel _ hle.2.2.1
  · change (Bab16.babStr Δ (Bab16.colorKey Γ Δ)).size < _
    rw [Bab16.size_babStr]
    exact hB _ (hsz Δ (Nat.le_add_left _ _))
  · exact hel _ hle.2.2.2

/-- **The program on a table**: the input conversion, the label `entry`, the halting label `hlt`,
the accumulator and the empty stack, the main loop on `tbl` with a dispatch tree of depth `k`,
and the flag. -/
def babProg (tbl : ℕ → Bab16.Instr) (entry hlt k : ℕ) : Code .standard R := ram[
  ⟪glueC⟫; pcR ← #entry; hltR ← #hlt; accR ← zero; stkR ← zero; ⟪amLoop tbl k⟫; flag ← accR ]

/-- **The contract of the program on a table.** For a table whose every non-`halt` label is
below `hlt < 2 ^ k`, with static constants at most `K` and literals at most `lit`: if the
abstract machine runs from `entry` with the environment `[babInput Γ Δ]` to `hlt` with the
Boolean `v` in the accumulator, with weight `W`, and the conversion, the loop and the constants
fit in `T` instructions, then the program leaves `v.toNat` in `flag` within `T` instructions. -/
theorem babProg_exec {tbl : ℕ → Bab16.Instr} {entry hlt k K lit T W : ℕ} {v : Bool}
    {w : ℕ} (x : Data R) {f : ℕ} {Γ Δ : Algorithm.ColoredGraph}
    (hhalt : ∀ L, tbl L ≠ .halt → L < hlt) (hk : hlt < 2 ^ k) (hK : ∀ L, instrK (tbl L) ≤ K)
    (hlit : ∀ L, instrLit (tbl L) ≤ lit)
    (hrun : Steps tbl ⟨entry, [⟨Bab16.Ty.babInput, Bab16.babInput Γ Δ⟩], ⟨.unit, ()⟩, []⟩
      ⟨hlt, [⟨Bab16.Ty.babInput, Bab16.babInput Γ Δ⟩], ⟨.bool, v⟩, []⟩ W)
    (hT : glueTime Γ.n Δ.n + loopTime K k (lit + (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1)) W +
      (2 ^ k + entry + hlt + 20) ≤ T)
    (hw : 2 ≤ w) (hb : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hΓ : ColoredGraphAt x.mem (x.regs inA) Γ f) (hΔ : ColoredGraphAt x.mem (x.regs inB) Δ f)
    (hfit : Fits w (f + T)) :
    CitedRun w (babProg tbl entry hlt k) x frontier [inA, inB, beta, half] f T
      fun y => y.regs flag = v.toNat := by
  have hF : ∀ u, u ≤ f + T → Fits w u := fun u hu => hfit.of_le hu
  unfold CitedRun babProg
  wram_exec
  wram_call (glueC_spec hw hb hf hΓ hΔ (hF _ (by omega)))
    with y₁ ⟨hg₁, hf₁, hf₁', hm₁, hk₁, he₁⟩
  have hfe : Fits w entry := hF _ (by omega)
  have hfh : Fits w hlt := hF _ (by omega)
  have hz₁ : y₁.regs zero = 0 := hg₁.2.2.1
  wram_exec [hz₁]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂m : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hx₂f : x₂.regs frontier = y₁.regs frontier := by subst hx₂; wram_simp
  have hg₂ : Glob w x₂ := by
    subst hx₂
    exact ⟨by wram_simp [hg₁.1], by wram_simp [hg₁.2.1], by wram_simp [hg₁.2.2.1],
      by wram_simp; exact hg₁.2.2.2⟩
  have hcfg : CfgRep w x₂ ⟨entry, [⟨Bab16.Ty.babInput, Bab16.babInput Γ Δ⟩],
      ⟨.unit, ()⟩, []⟩ := by
    subst hx₂
    exact ⟨by wram_simp, by wram_simp; exact he₁, trivial, trivial⟩
  have hbnd : CfgBnd (lit + (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1))
      ⟨entry, [⟨Bab16.Ty.babInput, Bab16.babInput Γ Δ⟩], ⟨.unit, ()⟩, []⟩ :=
    ⟨fun u hu => by
      rw [List.mem_singleton] at hu
      subst hu
      exact babInput_vbnd lit Γ Δ, trivial, fun _ h => absurd h List.not_mem_nil⟩
  have hlit' : ∀ L, instrLit (tbl L) < 2 ^ (lit + (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1)) := fun L =>
    lt_of_le_of_lt ((hlit L).trans (by omega)) Nat.lt_two_pow_self
  wram_call (amLoop_sim (K := K) hw hhalt hk hK hlit' (hF _ (by omega)) hrun rfl
    (lit + (Γ.n + Δ.n + 1) * (Γ.n + Δ.n + 1)) x₂ le_rfl hcfg hg₂ hbnd
    (by subst hx₂; wram_simp) (by rw [hx₂f]; exact hF _ (by omega))) with y₃ ⟨hG₃, hc₃⟩
  have hacc : y₃.regs accR = v.toNat := hc₃.2.2.1
  wram_exec [hacc]
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hG₃
  refine ⟨by wram_simp, by wfin, by wfin, fun q hq => ?_, fun j hj => ?_⟩
  · wram_simp
    rw [hG3 q (by omega), hx₂m, hm₁ q hq]
  · have hj' : j ∈ keepS := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    have hne : j ≠ flag ∧ j ≠ pcR ∧ j ≠ hltR ∧ j ≠ accR ∧ j ≠ stkR := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨n1, n2, n3, n4, n5⟩ := hne
    wram_simp
    rw [hG4 j hj']
    subst hx₂
    wram_simp
    exact hk₁ j hj

/-- The depth of the dispatch tree of a program: `2 ^ amDepth code` exceeds its length. -/
def amDepth (code : List Bab16.Instr) : ℕ := Nat.log 2 code.length + 1

theorem lt_two_pow_amDepth {l : List Bab16.Instr} {h : ℕ} (hl : l.length = h + 1) :
    h < 2 ^ amDepth l := by
  have h1 : l.length < 2 ^ (Nat.log 2 l.length + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  unfold amDepth
  omega

/-- In the table of a compiled program, every label of an instruction other than `halt` is below
the halting label. -/
theorem amCode_lt_of_ne_halt {a b i t : Ty} (P : Proc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t) :
    ∀ L, amTable (amCode P E) L ≠ .halt → L < haltLabel P E :=
  amTable_lt_of_ne_halt (length_amCode P E) (placed_amCode P E).2.2.2

/-- The halting label of a compiled program is below `2` to its dispatch depth. -/
theorem haltLabel_lt_amDepth {a b i t : Ty} (P : Proc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var t) :
    haltLabel P E < 2 ^ amDepth (amCode P E) :=
  lt_two_pow_amDepth (length_amCode P E)

/-! ### The instance at `babAM` -/

/-- The constant of `babAM_runs`, read off its proof (a computable term). -/
extract_witness babConst := babAM_runs

/-- The depth of the dispatch tree. -/
def babDepth : ℕ := amDepth babAM

/-- The largest static constant of an instruction of `babAM`. -/
def babK : ℕ := codeMax instrK babAM

/-- **The time constant** of `babCode` (a computable term, never evaluated). -/
def babC : ℕ :=
  cExpr babAMBase babAMK (codeLit babAM) babK babDepth babAMEntry babAMHalt babConst

/-- **The word-RAM program for [Bab16]**: `babProg` on the table of `babAM`. One fixed program:
it depends on no instance data. -/
def babProgram : Code .standard R := babProg (amTable babAM) babAMEntry babAMHalt babDepth

/-! The facts about `babAM` below are instances of generic lemmas about `amCode P E`: the kernel
and the elaborator then only unfold `babAM`, `babAMHalt`, `babDepth` and `babC` against their
definitions. Comparing closed terms that are not equal up to such unfoldings (`babAM.length`
with `(amCode P E).length`, `2 ^ babDepth` with another power, or `babC` with an arithmetic
expression) makes them evaluate the compiled program instead. -/

theorem babAM_lt_of_ne_halt : ∀ L, amTable babAM L ≠ .halt → L < babAMHalt :=
  amCode_lt_of_ne_halt (GraphIso.Main.qpSolver 192 181).proc Bab16.babEntry

theorem lt_two_pow_of_eq {h k n : ℕ} (hk : k = n) (hn : h < 2 ^ n) : h < 2 ^ k := hk ▸ hn

theorem babDepth_eq :
    babDepth = amDepth (amCode (GraphIso.Main.qpSolver 192 181).proc Bab16.babEntry) := rfl

theorem babAMHalt_lt : babAMHalt < 2 ^ babDepth :=
  lt_two_pow_of_eq babDepth_eq
    (haltLabel_lt_amDepth (GraphIso.Main.qpSolver 192 181).proc Bab16.babEntry)

theorem instrK_halt : instrK .halt = 0 := rfl

theorem babK_spec : ∀ L, instrK (amTable babAM L) ≤ babK := le_codeMax instrK_halt babAM

/-- **The contract of `babProgram`**: from two vertex-colored graphs at `inA`, `inB` below the
frontier `f`, it leaves `(babOracle.run Γ Δ).toNat` in `flag` within
`citedQuasiPolyBound babC (Γ.n + Δ.n)` instructions, allocating at the frontier only and keeping
`inA`, `inB`, `beta` and `half`. -/
theorem babProgram_exec {w : ℕ} (x : Data R) {f : ℕ} {Γ Δ : Algorithm.ColoredGraph}
    (hw : 2 ≤ w) (hb : x.regs beta = radix w) (_hh : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hΓ : ColoredGraphAt x.mem (x.regs inA) Γ f)
    (hΔ : ColoredGraphAt x.mem (x.regs inB) Δ f)
    (hfit : Fits w (f + citedQuasiPolyBound babC (Γ.n + Δ.n))) :
    CitedRun w babProgram x frontier [inA, inB, beta, half] f
      (citedQuasiPolyBound babC (Γ.n + Δ.n))
      fun y => y.regs flag = (Bab16.babOracle.run Γ Δ).toNat := by
  obtain ⟨W, hW, hWle⟩ := babConst_spec Γ Δ ⟨.unit, ()⟩
  unfold babProgram
  exact babProg_exec x babAM_lt_of_ne_halt babAMHalt_lt babK_spec (instrLit_amTable_le babAM) hW
    (total_le_generic hWle) hw hb hf hΓ hΔ hfit

/-- **[Bab16] on the word RAM.** The program `babProgram` meets the contract `GraphIsoCode` of
the oracle `Bab16.babOracle` (isomorphism of vertex-colored graphs), with the computable time
constant `babC`. -/
def babCode : GraphIsoCode Bab16.babOracle where
  r := R
  code := babProgram
  pa := inA
  pb := inB
  beta := beta
  half := half
  frontier := frontier
  flag := flag
  roles_nodup := by decide
  c := babC
  exec := babProgram_exec

end ShortestVectorLIP.WordRAM.Bab16
