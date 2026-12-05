import CFSG.LieType.Chevalley.C2E6StdMatrixModel
import Certificates.Kernel.Misc.E6StdSlp
import CFSG.Monster.B.E6.StdF4RadicalGroup
import CFSG.Certificates.Kernel.Common.Harness

/-!
# A `3`-local certificate in `F₄(2) ≤ ²E₆(2)`, checked in the kernel (M10 data plan §5, D5)

Seven elements of AxiomMath/CFSG's model of `²E₆(2)` (`C2E6Std.stdGroup`, linear maps of the
78-dimensional adjoint module over `𝔽₄`), all in its subgroup `F₄(2)`
(`CFSG.Monster.B.E6.StdF4Radical.groupJ`, the elements with `𝔽₂`-rational matrices):

* `gZ, gA, gB` (`e₀, e₁, e₂`) generate the non-toral elementary abelian `3³` of `F₄(2)`
  (normalizer `3³:SL₃(3)`, inside `L₄(3) ≤ F₄(2)`; found with GAP, see
  `docs/notes/CF-special-c-handoff.md`);
* `gH` has order `13` and normalizes it: `h e₀ h⁻¹ = e₁²`, `h e₁ h⁻¹ = e₀² e₁ e₂`,
  `h e₂ h⁻¹ = e₀ e₂`;
* `gU, gU2` (`u, u′`) are transvections of order `3` with center `e₀`: with `q = (e₁, e₂, u, u′)`
  and `z = e₀`, `qᵢ⁻¹ qⱼ⁻¹ qᵢ qⱼ = z^{Mᵢⱼ}` for the table `mTab`, so `⟨q⟩ = 3^{1+4}`;
* `gT` inverts `e₀`: `t e₀ t⁻¹ = e₀²`.

Each element is a word in the eight `𝔽₂`-rational letters of the library's model
(`MatrixModel.letters` `0, 3, 6, 7`: root elements `x_a(1)`; `8, 9, 10, 11`: Weyl elements),
`jElt w = lineProdG jLetters w`. All relations are checked by one kernel evaluation
(`certCheck_eq_true`, `quickRfl`) with the library's packed arithmetic (a 78×78 matrix over `𝔽₄`
is a 156×156 matrix over `𝔽₂` packed in one `ℕ`, `CFSG.KC.Misc.E6Std.Rep`, `mulB`, `letterB`);
the soundness of the packing is the library's (`rep_letterB`, `rep_lineB`, `rep_mulB`,
`eq_iff_of_rep`). Membership in `groupJ` comes from the vanishing of the `ω`-bits
(`ratK`): an `𝔽₂`-rational matrix is fixed by the entrywise Frobenius `betaGL`.

## Main results

* `gZ_mem_groupJ`, …, `gT_mem_groupJ`.
* `gZ_pow_three`, …; `commute_gZ_gA`, …; `cube_ne_one`; `conj_gH_gZ`, `conj_gH_gA`,
  `conj_gH_gB`, `gH_pow_thirteen`; `commutator_q`; `conj_gT_gZ`; `gZ_ne_one`.
-/

set_option maxRecDepth 100000

namespace ShortestVectorLIP.Degree.E6TwistedCert

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.C2E6Overlap
  CFSG.LieType.Chevalley.C2E6Std CFSG.LieType.Chevalley.C2E6Std.MatrixModel
  CFSG.KC.Misc CFSG.KC.Misc.E6Std CFSG.Monster.B.Classical.E6Adjoint

/-! ### Kernel helpers -/

/-- Conjunction, reducing well in the kernel. -/
noncomputable def andK (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a

/-- Negation, reducing well in the kernel. -/
noncomputable def notK (b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false b

/-- `∀ i < n, f i`, reducing well in the kernel. -/
noncomputable def allK (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => andK (f i) ih) n

/-- Evaluate `y` once (to a literal) before continuing with `k`. -/
noncomputable def letK (y : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k 0) (fun n _ => k (Nat.succ n)) y

theorem andK_eq (a b : Bool) : andK a b = (a && b) := by cases a <;> rfl

theorem notK_eq (b : Bool) : notK b = !b := by cases b <;> rfl

theorem letK_eq (y : ℕ) (k : ℕ → Bool) : letK y k = k y := by cases y <;> rfl

theorem allK_true {n : ℕ} {f : ℕ → Bool} (h : allK n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change andK (f n) (allK n f) = true at h
    rw [andK_eq, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

/-! ### The words -/

/-- The word (over `jLetters`) of `e₀` (the center `z` of the `3^{1+4}`). -/
def wordZ : List ℕ := [
  7, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 2, 5, 6, 3, 5, 1,
  2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2,
  4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2,
  3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6,
  5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6,
  7, 2, 1, 6, 3, 6, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5,
  2, 3, 6, 2, 7, 3, 4, 1, 2, 5, 1, 7, 3, 5, 0, 0, 6, 3, 1, 2, 4, 5, 0, 4, 2, 1, 2, 1, 6, 3, 6, 1,
  2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5, 2, 3, 6, 2, 5, 1, 7,
  6, 4, 5, 1, 6, 5, 2, 6, 0, 7, 7, 6, 0, 1, 6, 4, 2, 0, 1, 2, 2, 0, 6, 2, 7, 2, 1, 2, 5, 6, 3, 5,
  1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1,
  2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2,
  5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0,
  5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 7, 2, 1, 6, 3, 6, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6,
  5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5, 2, 3, 6, 2, 7, 3, 4, 1, 2, 5, 1, 7, 3, 5, 0, 0, 6, 3, 1, 2, 4,
  5, 0, 4, 2, 1, 2, 5, 6, 3, 1, 5, 6, 7, 3, 6, 5, 6, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5,
  1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1,
  2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4,
  0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 4, 1, 5, 1, 6, 5, 4, 6, 3, 5, 3, 0, 4, 7, 0, 6, 4, 7, 7,
  1, 6, 5, 1, 6, 2, 1, 3, 2, 3, 1, 2, 5, 6, 1, 2, 5, 1, 6, 7, 3, 6, 2, 5, 6, 2, 0, 1, 4, 5, 6, 5,
  0, 4, 7]

/-- The word (over `jLetters`) of `e₁`. -/
def wordA : List ℕ := [
  2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 2, 5, 6, 3, 5, 1, 2,
  7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4,
  5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3,
  6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 7, 2, 1, 6, 3, 6, 1, 2, 1, 2, 5, 6, 3, 5,
  1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5, 2, 3, 6, 2, 7, 3, 4, 1, 2, 5, 1, 7, 3, 5,
  0, 0, 6, 3, 1, 2, 4, 5, 0, 4, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1,
  5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 3, 1, 2, 3, 1, 2, 5, 2, 7,
  1, 6, 7, 3, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3,
  5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4,
  1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1,
  5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 0, 1, 6, 5, 4, 7, 2, 5, 0, 7, 3,
  7, 0, 1, 5, 2, 3, 3, 2, 1, 0, 1, 2, 3, 6, 2, 7, 4, 5, 3, 3, 1, 4, 3, 6, 2, 1, 3, 7, 2, 7, 5, 6,
  1, 1, 6, 7, 0, 1, 1, 2, 1, 2, 5, 6, 3, 1, 5, 6, 7, 3, 6, 5, 6, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6,
  4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0,
  6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2,
  5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 4, 1, 5, 1, 6, 5, 4, 6, 3, 5, 3, 0, 4, 7, 0,
  6, 4, 7, 7, 1, 6, 5, 1, 6, 5, 1, 6, 1, 5, 1, 7, 6, 2, 3, 0, 1, 2, 3, 4, 5, 6, 5, 0, 7, 3, 6, 5,
  2, 4, 0, 5]

/-- The word (over `jLetters`) of `e₂`. -/
def wordB : List ℕ := [
  6, 1, 6, 7, 4, 5, 3, 6, 1, 5, 4, 0, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5,
  2, 1, 2, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4,
  2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 5, 6, 7, 2, 5, 6, 1, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6,
  1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 4, 0, 5, 4, 2, 1, 3, 6, 0, 0, 5,
  3, 7, 1, 5, 2, 1, 4, 3, 7, 2, 6, 3, 2, 5, 1, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5,
  3, 6, 5, 2, 1, 2, 1, 6, 3, 6, 1, 2, 7, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3,
  2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 0, 7, 6, 1, 1, 6, 5,
  7, 2, 7, 3, 1, 2, 6, 3, 4, 1, 3, 3, 5, 4, 7, 2, 6, 3, 2, 1, 0, 1, 2, 3, 3, 2, 5, 1, 0, 7, 3, 7,
  0, 5, 2, 7, 4, 5, 6, 1, 0, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3,
  6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6,
  5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6,
  5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 3, 7, 6, 1, 7, 2,
  5, 2, 1, 3, 2, 1, 3, 2, 1, 6, 1, 5, 6, 1, 7, 7, 4, 6, 0, 7, 4, 0, 3, 5, 3, 6, 4, 5, 6, 1, 5, 1,
  4, 1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2,
  1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2,
  6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 6, 5, 6,
  3, 7, 6, 5, 1, 3, 6, 5, 2, 1, 2, 4, 0, 5, 4, 2, 1, 3, 6, 0, 0, 5, 3, 7, 1, 5, 2, 1, 4, 3, 7, 2,
  6, 3, 2, 5, 1, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 1, 6, 3, 6,
  1, 2, 7, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4,
  2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 7, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1,
  5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1]

/-- The word (over `jLetters`) of `h` (order `13`). -/
def wordH : List ℕ := [
  1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7,
  4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 7, 2, 1, 6, 3, 6, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4,
  1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5, 2, 3, 6, 2, 7, 3, 4, 1, 2, 5, 1, 7, 3, 5, 0, 0, 6, 3, 1,
  2, 4, 5, 0, 4, 2, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1,
  2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4,
  0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6,
  4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1,
  2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2,
  4, 5, 0, 6, 4, 6, 7, 2, 1, 6, 3, 6, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5,
  0, 6, 4, 6, 1, 5, 2, 3, 6, 2, 7, 3, 4, 1, 2, 5, 1, 7, 3, 5, 0, 0, 6, 3, 1, 2, 4, 5, 0, 4, 2, 1,
  2, 1, 6, 3, 6, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5, 2,
  3, 6, 2, 5, 1, 7, 6, 4, 5, 1, 6, 5, 2, 6, 0, 7, 7, 6, 0, 1, 6, 4, 2, 0, 1, 2, 2, 0, 6, 2, 7, 3,
  7, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1,
  7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 7, 3, 1, 2, 3, 1, 2, 3, 1, 2, 5, 2, 7, 1, 6, 7, 3, 2,
  1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6,
  4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0,
  6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2,
  5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 0, 1, 6, 5, 4, 7, 2, 5, 0, 7, 3, 7, 0, 1, 5, 2,
  3, 3, 2, 1, 0, 1, 2, 3, 6, 2, 7, 4, 5, 3, 3, 1, 4, 3, 6, 2, 1, 3, 7, 2, 7, 5, 6, 1, 1, 6, 7, 0,
  1, 2, 1, 3, 2, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5, 2,
  3, 6, 5, 6, 2, 7, 6, 2, 5, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3,
  1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6,
  4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0,
  6, 4, 6, 1, 0, 5, 2, 5, 4, 7, 2, 5, 1, 0, 6, 5]

/-- The word (over `jLetters`) of `u`. -/
def wordU : List ℕ := [
  7, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1,
  7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 7, 2, 1, 6, 3, 6, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6,
  4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5, 2, 3, 6, 2, 7, 3, 4, 1, 2, 5, 1, 7, 3, 5, 0, 0, 6, 3,
  1, 2, 4, 5, 0, 4, 2, 1, 3, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6,
  2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7,
  6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5,
  0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6,
  2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 3, 2, 5, 6, 3, 1, 5, 6, 7, 3, 6, 5, 6, 2, 1,
  2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4,
  0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6,
  4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 4, 1, 5, 1, 6, 5,
  4, 6, 3, 5, 3, 0, 4, 7, 0, 6, 4, 7, 7, 1, 6, 5, 1, 6, 3, 1, 2, 3, 1, 2, 3, 1, 2, 5, 2, 7, 1, 6,
  7, 3, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1,
  2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2,
  4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2,
  3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 0, 1, 6, 5, 4, 7, 2, 5, 0, 7, 3, 7, 0,
  1, 5, 2, 3, 3, 2, 1, 0, 1, 2, 3, 6, 2, 7, 4, 5, 3, 3, 1, 4, 3, 6, 2, 1, 3, 7, 2, 7, 5, 6, 1, 1,
  6, 7, 0, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5,
  1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 7, 2, 1, 6, 3, 6, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7,
  6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 5, 2, 3, 6, 2, 7, 3, 4, 1, 2, 5, 1, 7, 3, 5, 0, 0, 6,
  3, 1, 2, 4, 5, 0, 4, 2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2,
  4, 5, 0, 6, 4, 6, 6, 5, 1, 2, 7, 3, 6, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5,
  0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6,
  2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 0, 4, 5, 1, 6, 2, 5, 0, 7, 6, 2, 5, 0, 4, 6,
  5, 0, 1]

/-- The word (over `jLetters`) of `u′`. -/
def wordU2 : List ℕ := [
  3, 7, 2, 5, 6, 3, 7, 5, 6, 2, 0, 1, 5, 4, 0, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2,
  6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 6, 5, 2,
  6, 7, 6, 5, 2, 6, 1, 7, 2, 5, 1, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2,
  1, 2, 7, 2, 1, 2, 3, 2, 1, 2, 1, 0, 7, 6, 1, 1, 6, 5, 7, 2, 7, 3, 1, 2, 6, 3, 4, 1, 3, 3, 5, 4,
  7, 2, 6, 3, 2, 1, 0, 1, 2, 3, 3, 2, 5, 1, 0, 7, 3, 7, 0, 5, 2, 7, 4, 5, 6, 1, 0, 6, 4, 6, 0, 5,
  4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7,
  2, 1, 5, 3, 6, 5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6,
  4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1,
  4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 3, 7, 6, 1, 7, 2, 5, 2, 1, 3, 2, 1, 3, 2, 1, 6, 1, 5, 6, 1,
  7, 7, 4, 6, 0, 7, 4, 0, 3, 5, 3, 6, 4, 5, 6, 1, 5, 1, 4, 1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0,
  4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2,
  1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1,
  5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 6, 5, 6, 3, 7, 6, 5, 1, 3, 6, 5, 2, 6, 4, 6, 0, 5,
  4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7,
  2, 1, 5, 3, 6, 5, 4, 0, 5, 4, 2, 1, 3, 6, 0, 0, 5, 3, 7, 1, 5, 2, 1, 4, 3, 7, 2, 6, 3, 2, 5, 1,
  6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 1, 6, 3, 6, 1, 2, 7, 6, 4,
  6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1,
  4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5,
  1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1,
  4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5,
  3, 6, 5, 2, 1, 7, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 7, 2, 6,
  0, 2, 2, 1, 0, 2, 4, 6, 1, 0, 6, 7, 7, 0, 6, 2, 5, 6, 1, 5, 4, 6, 7, 1, 5, 2, 6, 3, 2, 5, 1, 6,
  4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 1, 6, 3, 6, 1, 2, 1, 2, 4, 0,
  5, 4, 2, 1, 3, 6, 0, 0, 5, 3, 7, 1, 5, 2, 1, 4, 3, 7, 2, 6, 3, 2, 5, 1, 6, 4, 6, 0, 5, 4, 2, 1,
  5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2, 1, 6, 3, 6, 1, 2, 7, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6,
  5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6,
  5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5, 2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4,
  2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 6, 4, 6, 0, 5, 4, 2, 1, 4, 6, 5, 0, 4, 7, 1, 5,
  2, 6, 3, 2, 5, 1, 3, 6, 4, 6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 3, 6, 4,
  6, 0, 5, 4, 2, 1, 5, 6, 1, 4, 6, 7, 2, 1, 5, 3, 6, 5, 2, 1, 2]

/-- The word (over `jLetters`) of `t` (inverts `e₀`). -/
def wordT : List ℕ := [
  3, 7, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1,
  2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2,
  4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2,
  3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1,
  6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4,
  6, 2, 5, 6, 3, 1, 5, 6, 7, 3, 6, 5, 6, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5,
  0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3,
  5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4,
  1, 2, 4, 5, 0, 6, 4, 6, 1, 4, 1, 5, 1, 6, 5, 4, 6, 3, 5, 3, 0, 4, 7, 0, 6, 4, 7, 7, 1, 6, 5, 1,
  6, 2, 5, 6, 3, 1, 5, 6, 7, 3, 6, 5, 6, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5,
  0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3,
  5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4,
  1, 2, 4, 5, 0, 6, 4, 6, 1, 4, 1, 5, 1, 6, 5, 4, 6, 3, 5, 3, 0, 4, 7, 0, 6, 4, 7, 7, 1, 6, 5, 1,
  6, 1, 2, 3, 1, 2, 3, 1, 2, 5, 2, 7, 1, 6, 7, 3, 2, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1,
  2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1, 6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5,
  2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4, 6, 1, 2, 5, 6, 3, 5, 1, 2, 7, 6, 4, 1,
  6, 5, 1, 2, 4, 5, 0, 6, 4, 6, 3, 1, 5, 2, 3, 6, 2, 5, 1, 7, 4, 0, 5, 6, 4, 1, 2, 4, 5, 0, 6, 4,
  6, 0, 1, 6, 5, 4, 7, 2, 5, 0, 7, 3, 7, 0, 1, 5, 2, 3, 3, 2, 1, 0, 1, 2, 3, 6, 2, 7, 4, 5, 3, 3,
  1, 4, 3, 6, 2, 1, 3, 7, 2, 7, 5, 6, 1, 1, 6, 7, 0, 1, 2, 7, 1, 5, 6, 3, 5, 6, 2, 7, 6, 5, 6, 2,
  1, 0, 4, 5, 6, 1, 0, 2, 5, 4, 7, 6, 1, 0, 5, 1, 4, 6]
/-! ### The letters and the elements -/

/-- The eight `𝔽₂`-rational letters of the library's model of `²E₆(2)`: `letters` with indices
`0, 3, 6, 7` (root elements `x_a(1)`) and `8, 9, 10, 11` (Weyl elements). -/
noncomputable def jLetters : Array (ModGL Tag.E6 K) :=
  #[letters.getD 0 1, letters.getD 3 1, letters.getD 6 1, letters.getD 7 1,
    letters.getD 8 1, letters.getD 9 1, letters.getD 10 1, letters.getD 11 1]

/-- The packed matrices of `jLetters`, computed in the kernel from the library's tables. -/
noncomputable def jVals : List ℕ :=
  [letterB bracketCodes formBits 0, letterB bracketCodes formBits 3,
    letterB bracketCodes formBits 6, letterB bracketCodes formBits 7,
    letterB bracketCodes formBits 8, letterB bracketCodes formBits 9,
    letterB bracketCodes formBits 10, letterB bracketCodes formBits 11]

/-- The element of a word over `jLetters`. -/
noncomputable def jElt (w : List ℕ) : ModGL Tag.E6 K := lineProdG jLetters w

/-- `e₀ = z`. -/
noncomputable def gZ : ModGL Tag.E6 K := jElt wordZ
/-- `e₁`. -/
noncomputable def gA : ModGL Tag.E6 K := jElt wordA
/-- `e₂`. -/
noncomputable def gB : ModGL Tag.E6 K := jElt wordB
/-- `h`, of order `13`. -/
noncomputable def gH : ModGL Tag.E6 K := jElt wordH
/-- `u`. -/
noncomputable def gU : ModGL Tag.E6 K := jElt wordU
/-- `u′`. -/
noncomputable def gU2 : ModGL Tag.E6 K := jElt wordU2
/-- `t`. -/
noncomputable def gT : ModGL Tag.E6 K := jElt wordT

/-! ### The kernel check -/

/-- `z^i a^j b^k`, packed. -/
noncomputable def cubeN (z a b i j k : ℕ) : ℕ := mulB (mulB (powB z i) (powB a j)) (powB b k)

/-- `x² y² x y` (`= x⁻¹ y⁻¹ x y` for `x, y` of order `3`), packed. -/
noncomputable def commN (x y : ℕ) : ℕ := mulB (mulB (mulB (mulB x x) (mulB y y)) x) y

/-- The commutator exponents `Mᵢⱼ` of `q = (e₁, e₂, u, u′)`: `qᵢ⁻¹ qⱼ⁻¹ qᵢ qⱼ = z^{Mᵢⱼ}`. -/
def mTab : List (List ℕ) := [[0, 0, 2, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 2, 0, 0]]

/-- No `ω`-coefficient: the packed matrix has all entries in `𝔽₂`. -/
noncomputable def ratK (x : ℕ) : Bool :=
  allK 78 fun k => allK 78 fun l => notK (Nat.testBit x (312 * k + 2 * l + 1))

/-- The `3³:13` relations. -/
noncomputable def checkCube (z a b h : ℕ) : Bool :=
  andK (Nat.beq (powB z 3) oneB) <| andK (Nat.beq (powB a 3) oneB) <|
  andK (Nat.beq (powB b 3) oneB) <|
  andK (Nat.beq (mulB z a) (mulB a z)) <| andK (Nat.beq (mulB z b) (mulB b z)) <|
  andK (Nat.beq (mulB a b) (mulB b a)) <|
  andK (allK 3 fun i => allK 3 fun j => allK 3 fun k =>
    Bool.rec (motive := fun _ => Bool) (notK (Nat.beq (cubeN z a b i j k) oneB)) true
      (Nat.beq (i + j + k) 0)) <|
  andK (Nat.beq (mulB h z) (mulB (cubeN z a b 0 2 0) h)) <|
  andK (Nat.beq (mulB h a) (mulB (cubeN z a b 2 1 1) h)) <|
  andK (Nat.beq (mulB h b) (mulB (cubeN z a b 1 0 1) h)) <|
  Nat.beq (powB h 13) oneB

/-- The `3^{1+4}` relations and the inverting element. -/
noncomputable def checkExtra (z a b u u2 t : ℕ) : Bool :=
  andK (Nat.beq (powB u 3) oneB) <| andK (Nat.beq (powB u2 3) oneB) <|
  andK (notK (Nat.beq z oneB)) <|
  andK (Nat.beq (mulB u z) (mulB z u)) <| andK (Nat.beq (mulB u2 z) (mulB z u2)) <|
  andK (allK 4 fun i => allK 4 fun j =>
    Nat.beq (commN (nthV [a, b, u, u2] i) (nthV [a, b, u, u2] j))
      (powB z (nthV (nthLL mTab i) j))) <|
  Nat.beq (mulB t z) (mulB (mulB z z) t)

/-- All checks, on the packed letters `V`. -/
noncomputable def certCheck (V : List ℕ) : Bool :=
  letK (lineB V wordZ) fun z => letK (lineB V wordA) fun a => letK (lineB V wordB) fun b =>
  letK (lineB V wordH) fun h => letK (lineB V wordU) fun u => letK (lineB V wordU2) fun u2 =>
  letK (lineB V wordT) fun t =>
  andK (checkCube z a b h) <| andK (checkExtra z a b u u2 t) <|
  andK (ratK z) <| andK (ratK a) <| andK (ratK b) <| andK (ratK h) <| andK (ratK u) <|
  andK (ratK u2) (ratK t)

/-- **The kernel check** (about 6000 packed multiplications). -/
theorem certCheck_eq_true :
    (letK (letterB bracketCodes formBits 0) fun v₀ =>
      letK (letterB bracketCodes formBits 3) fun v₁ =>
      letK (letterB bracketCodes formBits 6) fun v₂ =>
      letK (letterB bracketCodes formBits 7) fun v₃ =>
      letK (letterB bracketCodes formBits 8) fun v₄ =>
      letK (letterB bracketCodes formBits 9) fun v₅ =>
      letK (letterB bracketCodes formBits 10) fun v₆ =>
      letK (letterB bracketCodes formBits 11) fun v₇ =>
      certCheck [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]) = true := by
  quickRfl

theorem certCheck_jVals : certCheck jVals = true := by
  have h := certCheck_eq_true
  simp only [letK_eq] at h
  exact h

end ShortestVectorLIP.Degree.E6TwistedCert
