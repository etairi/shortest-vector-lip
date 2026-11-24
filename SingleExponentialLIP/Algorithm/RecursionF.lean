import SingleExponentialLIP.Algorithm.Step3F
import SingleExponentialLIP.Algorithm.Step4F
import SingleExponentialLIP.Algorithm.Step5F
import SingleExponentialLIP.Algorithm.AnswerF
import SingleExponentialLIP.Cost.PotentialTreeFuel

/-!
# Level F: the recursion of Algorithm 1.1 and `Shell_D` (Proposition 2)

In *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, the
lattice call `L(K, K')` (Algorithm 1.1) and the finite comparison `Shell_D(X, X')` (§3.3) call each
other. Every step already exists as a Level-F function that takes the recursive calls as arguments
(`latticeStepF`, `branchF`, `baseCaseF`, `step3F`, `step4F`, `step5F`). This module ties them by
structural recursion on a fuel parameter and proves Proposition 2 ("Algorithm 1.1 and `Shell_D`
terminate and compute their respective full transporters") for the executed recursion with linear
fuel; this gives Theorem 1's output specification for `lipF`, with no hypothesis on the recursive
calls left.

## The procedure

* `headRho2F G Y`: the squared radius of a configuration, read off its first point. The finite
  solver of Steps 4 and 5 receives only point lists (the centered fibers and levels passed on by
  `R_D`, `rD`); these are spherical (`form_of_mem_centeredF`), so their squared radius is the
  squared norm of any of their points (`sqMinF` reads `λ₁²` off a shell in the same way).
  `centeredSolverF S G G' D` is the solver `Y Y' ↦ S D Y (headRho2F G Y) Y' (headRho2F G' Y')` of
  Steps 4 and 5, with the same block `D`.
* `shellStepF SO PF BS MO HO GO S L G G' D X rho2 X' rho2'`: one step of `Shell_D` in execution
  order: `branchF` (Steps 1–2); `none` on a rejection; `baseCaseF` in the two base cases of Step 1;
  `step3F` with the lattice solver `L` (Step 3); `step4F` and `step5F` with `L` and
  `centeredSolverF S` (Steps 4 and 5).
* `latticeF … fuel B B'` and `shellF … fuel D X rho2 X' rho2'`, by mutual structural recursion on
  the fuel: `latticeF (fuel + 1) = latticeStepF PF HO VO (shellF fuel)` (Algorithm 1.1; its shell
  calls `Shell_D` have block `D = |B|` and the squared minima as squared radii) and
  `shellF (fuel + 1) = shellStepF … (shellF fuel) (latticeF fuel)`; both are `none` at fuel `0`.
  All oracles are parameters, each carrying its specification: `PointFilter` (Corollary 1),
  `BalancedSplit` (Lemma 16), `MembershipOracle` ([KL90]), `HermiteOracle` ([KB79]),
  `VoronoiOracle` ([MV13]), `GraphIsoOracle` ([Bab16]) and `ShrunkSubspaceOracle` ([FSG23]).
* `lipF … G G'` (Algorithm 1.1, line 20): `toAnswerF` of the lattice call on the input bases
  `inputBasisF n`, `inputBasisF n'` with fuel `fuelBound n = 6n + 2` (the rank test of line 1 is
  the first test of `latticeStepF`).

## Main results

* `ShellCallInv`: the standing hypotheses of a finite call (duplicate-free lists on spheres of
  squared radii `rho2`, `rho2'`, centered when `|X| ≤ 1`). Every executed finite call satisfies
  them: the shells of a lattice call (`shellCallInv_shellOf`, with `exists_of_mem_shellChainF`) and
  the centered fibers and levels of Steps 4 and 5 (`shellCallInv_centeredF`).
* **The fuel decreases along every executed call** (the termination order of Proposition 2, made
  linear as in `Cost/PotentialTreeFuel.lean`, `fuelBound D = 6D + 2`,
  `finiteFuelBound D d = 5D + d + 1`): shells of a rank-`D` lattice span at most `D` dimensions
  (`finrank_span_shellOf_le`); in Step 3 both lattice calls have rank `r` with `3r < 2d`
  (`step3_ranks_of_branchF_eq_cut3`); in Step 4 the label lattice has `3r ≤ d` and every centered
  fiber has smaller dimension (`step4_ranks_of_branchF_eq_cut4`); in Step 5 every star lattice has
  `2r ≤ d` and every executed centered level has smaller dimension
  (`step5_ranks_of_branchF_eq_stars`). These are Eq. (18) and the dimension drop of the finite
  children. The Step 5 bound is derived from the executed greedy pivots `greedyPivotsF` (the chain
  stops with `d ≤ 2 dim U`, `le_two_mul_rankF_greedyPivotsF`, Lemma 7), not from the pivots of the
  potential call tree.
* **Proposition 2** (`recursionF_spec`, by induction on the fuel): for independent bases `B`, `B'`
  and fuel at least `fuelBound |B|`, `latticeF … fuel` meets `LatticeCallSpec` on `(B, B')`
  (`latticeCallSpec_latticeF`, `latticeCallSpec_latticeF_of_finrank`, `optRealizes_latticeF`);
  under `ShellCallInv`, with `d = dim ⟨X⟩ ≤ D` and fuel at least `finiteFuelBound D d`,
  `shellF … fuel D X rho2 X' rho2'` computes `Iso(X, X')` (`computesTransporter_shellF`,
  `computesTransporter_shellF_shellOf`).
* **Theorem 1, the output** (`isCompactIso_lipF`, `lipF_eq_none_iff`): for positive definite
  rational `G`, `G'`, `lipF … G G'` is `none` exactly when `Iso(G, G') = ∅`, and otherwise a pair
  `(U, S)` with `U ∈ Iso(G, G')`, `⟨S⟩ = Aut(G)` and `Iso(G, G') = U Aut(G)`.

## Notes

* The standing hypotheses beyond duplicate-freeness are those the steps use: the rejections of
  Steps 1–2 compare the given squared radii (`pointTransporter_eq_empty_of_branchF_eq_reject` needs
  spherical lists), the base case `|X| ≤ 1` returns the zero-space map (correct for centered
  configurations, `computesTransporter_baseCaseF`), and `d ≤ D` enters the fuel arithmetic
  (`fuelBound_add_one_le`). A shell of a nonzero lattice has at least two points
  (`two_le_length_shellOf`), and the children of Steps 4 and 5 are centered.
* The proof of Proposition 2 follows the paper: the lattice step is Proposition 1 (Lemma 3,
  `optRealizes_latticeStepF_of_calls`), and the finite step is the branch of `branchF`: soundness of
  the rejections, Step 1 (`computesTransporter_baseCaseF`), Eq. (13)
  (`step3F_spec_of_branchF_eq_cut3`), Corollary 2 with Lemma 18 (`step4F_spec_of_branchF_eq_cut4`)
  and Eq. (19) with the union in compact form (`step5F_spec_of_branchF_eq_stars`). Every step
  specification assumes correctness only on the executed calls, which the induction provides.
* The executed recursion is not compared with the potential call tree here; its call tree and node
  bound are a separate task. Costs and heights are not treated.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### The procedure -/

section Defs

/-- The squared radius of a configuration, read off its first point (`0` for the empty list): for a
spherical list it is the common squared norm (`form_eq_headRho2F`). -/
def headRho2F (G : Matrix (Fin n) (Fin n) ℚ) (Y : List (Vec n)) : ℚ :=
  form G (Y.headD 0) (Y.headD 0)

/-- **The finite solver of Steps 4 and 5**: the comparison `Y Y' ↦ Shell_D(Y, Y')` of the centered
configurations passed on by `R_D` (`rD`), in the same block `D`, with the squared radii read off the
configurations (`headRho2F`). -/
def centeredSolverF (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : ℕ)
    (Y : List (Vec n)) (Y' : List (Vec n')) : Option (CosetF n n') :=
  S D Y (headRho2F G Y) Y' (headRho2F G' Y')

/-- **One step of `Shell_D(X, X')`** (§3.3, in execution order), for the block `D`, squared radii
`rho2`, `rho2'`, a finite solver `S` (`S D Y r Y' r'` is `Shell_D(Y, Y')`) and a lattice solver
`L` (`L B B'` is `L(ℤB, ℤB')`): Steps 1–2 (`branchF`) choose between a rejection (`none`), the two
base cases of Step 1 (`baseCaseF`: the zero-space map for `|X| = |X'| ≤ 1`, the Gram-graph
transporter in a small window), Step 3 (`step3F`, two calls of `L`), Step 4 (`step4F`, a call of `L`
and calls of `S` on centered fibers) and Step 5 (`step5F`, calls of `S` on centered levels and of
`L` on the star complements). -/
def shellStepF (SO : ShrunkSubspaceOracle) (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (GO : GraphIsoOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : ℕ)
    (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ) : Option (CosetF n n') :=
  match branchF SO HO D G G' X X' rho2 rho2' with
  | .reject => none
  | .trivial => baseCaseF GO HO G G' X X'
  | .gramGraph => baseCaseF GO HO G G' X X'
  | .cut3 W W' => step3F PF HO L G G' X X' W W'
  | .cut4 W W' => step4F BS PF MO HO (centeredSolverF S G G' D) L G G' X X' W W'
  | .stars => step5F PF MO HO (centeredSolverF S G G' D) L G G' X X' rho2 rho2'

variable (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

mutual
/-- **The lattice call** `L(ℤB, ℤB')` of Algorithm 1.1 with fuel: `none` at fuel `0`; otherwise
`latticeStepF` (rank test, projection chain with the signature tests, shell calls, backward lifts)
with the finite solver `shellF` one fuel level down (block `D = |B|`). -/
def latticeF : ℕ → List (Vec n) → List (Vec n') → Option (CosetF n n')
  | 0, _, _ => none
  | fuel + 1, B, B' => latticeStepF PF HO VO (shellF fuel) G G' B B'
/-- **The finite call** `Shell_D(X, X')` (§3.3) with fuel, for configurations `X`, `X'` with squared
radii `rho2`, `rho2'`: `none` at fuel `0`; otherwise one step `shellStepF` with the finite solver
`shellF` and the lattice solver `latticeF` one fuel level down. -/
def shellF : ℕ → ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')
  | 0, _, _, _, _, _ => none
  | fuel + 1, D, X, rho2, X', rho2' =>
    shellStepF SO PF BS MO HO GO (shellF fuel) (latticeF fuel) G G' D X rho2 X' rho2'
end

/-- **Algorithm 1.1 at Level F** (input: Gram matrices `G`, `G'` in their integral bases): the
lattice call on the input bases `inputBasisF n`, `inputBasisF n'` with fuel `fuelBound n = 6n + 2`
(Proposition 2), converted to the output format of Theorem 1 in the input bases (`toAnswerF`,
line 20). -/
def lipF : Answer n n' :=
  toAnswerF (latticeF PF BS MO HO VO GO SO G G' (fuelBound n) (inputBasisF n) (inputBasisF n'))

end Defs

/-! ### Unfolding -/

section Unfold

variable (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- With no fuel the lattice call returns `none`. -/
@[simp]
theorem latticeF_zero (B : List (Vec n)) (B' : List (Vec n')) :
    latticeF PF BS MO HO VO GO SO G G' 0 B B' = none := rfl

/-- One unfolding of the lattice call: Algorithm 1.1 with the finite calls one level down. -/
theorem latticeF_succ (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    latticeF PF BS MO HO VO GO SO G G' (fuel + 1) B B' =
      latticeStepF PF HO VO (shellF PF BS MO HO VO GO SO G G' fuel) G G' B B' := rfl

/-- With no fuel the finite call returns `none`. -/
@[simp]
theorem shellF_zero (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ) :
    shellF PF BS MO HO VO GO SO G G' 0 D X rho2 X' rho2' = none := rfl

/-- One unfolding of the finite call: one step of `Shell_D` with the calls one level down. -/
theorem shellF_succ (fuel D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n'))
    (rho2' : ℚ) :
    shellF PF BS MO HO VO GO SO G G' (fuel + 1) D X rho2 X' rho2' =
      shellStepF SO PF BS MO HO GO (shellF PF BS MO HO VO GO SO G G' fuel)
        (latticeF PF BS MO HO VO GO SO G G' fuel) G G' D X rho2 X' rho2' := rfl

/-- The solver of Steps 4 and 5 reads the squared radii off the configurations. -/
theorem centeredSolverF_apply (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (D : ℕ) (Y : List (Vec n)) (Y' : List (Vec n')) :
    centeredSolverF S G G' D Y Y' = S D Y (headRho2F G Y) Y' (headRho2F G' Y') := rfl

variable {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')}
  {L : List (Vec n) → List (Vec n') → Option (CosetF n n')} {D : ℕ} {X : List (Vec n)}
  {rho2 : ℚ} {X' : List (Vec n')} {rho2' : ℚ}

/-- `Shell_D` after a rejection of Steps 1–2. -/
theorem shellStepF_of_reject (h : branchF SO HO D G G' X X' rho2 rho2' = .reject) :
    shellStepF SO PF BS MO HO GO S L G G' D X rho2 X' rho2' = none := by
  rw [shellStepF, h]

/-- `Shell_D` in the base case `|X| = |X'| ≤ 1`. -/
theorem shellStepF_of_trivial (h : branchF SO HO D G G' X X' rho2 rho2' = .trivial) :
    shellStepF SO PF BS MO HO GO S L G G' D X rho2 X' rho2' = baseCaseF GO HO G G' X X' := by
  rw [shellStepF, h]

/-- `Shell_D` in the base case of a small window. -/
theorem shellStepF_of_gramGraph (h : branchF SO HO D G G' X X' rho2 rho2' = .gramGraph) :
    shellStepF SO PF BS MO HO GO S L G G' D X rho2 X' rho2' = baseCaseF GO HO G G' X X' := by
  rw [shellStepF, h]

/-- `Shell_D` in the Step 3 branch. -/
theorem shellStepF_of_cut3 {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF SO HO D G G' X X' rho2 rho2' = .cut3 W W') :
    shellStepF SO PF BS MO HO GO S L G G' D X rho2 X' rho2' = step3F PF HO L G G' X X' W W' := by
  rw [shellStepF, h]

/-- `Shell_D` in the Step 4 branch. -/
theorem shellStepF_of_cut4 {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF SO HO D G G' X X' rho2 rho2' = .cut4 W W') :
    shellStepF SO PF BS MO HO GO S L G G' D X rho2 X' rho2' =
      step4F BS PF MO HO (centeredSolverF S G G' D) L G G' X X' W W' := by
  rw [shellStepF, h]

/-- `Shell_D` in the Step 5 branch. -/
theorem shellStepF_of_stars (h : branchF SO HO D G G' X X' rho2 rho2' = .stars) :
    shellStepF SO PF BS MO HO GO S L G G' D X rho2 X' rho2' =
      step5F PF MO HO (centeredSolverF S G G' D) L G G' X X' rho2 rho2' := by
  rw [shellStepF, h]

end Unfold

/-! ### Small facts -/

section Basic

variable {G : Matrix (Fin n) (Fin n) ℚ}

/-- On a spherical list, the head squared radius is the common squared norm. -/
theorem form_eq_headRho2F {Y : List (Vec n)} {r : ℚ} (h : ∀ y ∈ Y, form G y y = r) :
    ∀ y ∈ Y, form G y y = headRho2F G Y := by
  cases Y with
  | nil => exact fun y hy => absurd hy List.not_mem_nil
  | cons y₀ Y =>
    intro y hy
    rw [h y hy, headRho2F, List.headD_cons, h y₀ List.mem_cons_self]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Fin n → E}

/-- A squared radius attained on a list is nonnegative. -/
theorem rho2_nonneg_of_forall_form_eq (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) {X : List (Vec n)}
    {rho2 : ℚ} (hs : ∀ x ∈ X, form G x x = rho2) {x : Vec n} (hx : x ∈ X) : 0 ≤ rho2 := by
  rw [← hs x hx]
  have h := norm_sq_realize_eq_form hb x
  have h0 : (0 : ℝ) ≤ form G x x := h ▸ sq_nonneg _
  exact_mod_cast h0

/-- A duplicate-free spherical list with at least two points has a positive squared radius. -/
theorem rho2_pos_of_two_le_length (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} {rho2 : ℚ} (hX : X.Nodup)
    (hs : ∀ x ∈ X, form G x x = rho2) (h2 : 2 ≤ X.length) : 0 < rho2 := by
  obtain ⟨x, y, l, rfl⟩ : ∃ x y l, X = x :: y :: l := by
    rcases X with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp at h2
    · simp at h2
    · exact ⟨x, y, l, rfl⟩
  have hxy : x ≠ y := fun h => (List.nodup_cons.1 hX).1 (by rw [h]; exact List.mem_cons_self)
  by_contra hle
  have hx0 : x = 0 := by
    by_contra hx
    have h1 := form_self_pos hb hbli hx
    rw [hs x List.mem_cons_self] at h1
    exact hle h1
  have hy0 : y = 0 := by
    by_contra hy
    have h1 := form_self_pos hb hbli hy
    rw [hs y (List.mem_cons_of_mem _ List.mem_cons_self)] at h1
    exact hle h1
  exact hxy (hx0.trans hy0.symm)

/-- The center of a centered set is the origin (also for the empty set). -/
theorem center_centered_eq_zero (F : Finset E) : center (centered F) = 0 := by
  rcases F.eq_empty_or_nonempty with h | h
  · have hc : centered F = ∅ := by
      rw [← Finset.card_eq_zero, card_centered, h, Finset.card_empty]
    rw [hc, center_empty]
  · exact center_centered h

end Basic

/-! ### The standing hypotheses of a finite call -/

section Inv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

/-- **The standing hypotheses of a finite call** `Shell_D(X, X')` (the hypotheses (5) of §3 used
by the steps): duplicate-free point lists on spheres of squared radii `rho2`, `rho2'`, centered
when `|X| ≤ 1` (the base case "a centered singleton is `{0}`"). -/
structure ShellCallInv (b : Fin n → E) (b' : Fin n' → E) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n'))
    (rho2' : ℚ) : Prop where
  /-- `X` lists each point once. -/
  nodup : X.Nodup
  /-- `X'` lists each point once. -/
  nodup' : X'.Nodup
  /-- `X` lies on the sphere of squared radius `rho2`. -/
  form_eq : ∀ x ∈ X, form G x x = rho2
  /-- `X'` lies on the sphere of squared radius `rho2'`. -/
  form_eq' : ∀ x ∈ X', form G' x x = rho2'
  /-- Small configurations are centered. -/
  center_eq : X.length ≤ 1 →
    center (X.map (realize b)).toFinset = 0 ∧ center (X'.map (realize b')).toFinset = 0

end Inv

section Realized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-! ### Correct answers -/

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- A correct finite answer, as an optional realizing coset. -/
theorem optRealizes_of_computesTransporter {P P' : Finset E} {r : Option (CosetF n n')}
    (h : ComputesTransporter b b' G G' P P' r) :
    CosetF.OptRealizes G G' b b' r (pointTransporter P P') := by
  rcases r with _ | C
  · exact h.1.1 rfl
  · exact h.2 C rfl

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The output specifications of Steps 3–5 give correct answers. -/
theorem computesTransporter_of_spec {P P' : Finset E} {r : Option (CosetF n n')}
    {p : CosetF n n' → Prop}
    (h : (r = none ↔ pointTransporter P P' = ∅) ∧ ∀ C, r = some C → C.Valid G G' ∧ p C ∧
      C.Realizes b b' (span ℝ (P : Set E)) (span ℝ (P' : Set E)) (pointTransporter P P')) :
    ComputesTransporter b b' G G' P P' r :=
  ⟨h.1, fun C hC => ⟨(h.2 C hC).1, (h.2 C hC).2.2⟩⟩

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- An optional coset realizing the lattice transporter meets the lattice call specification. -/
theorem latticeCallSpec_of_optRealizes (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')} {B : List (Vec n)}
    {B' : List (Vec n')}
    (h : CosetF.OptRealizes G G' b b' (L B B')
      (latticeTransporter (latticeOf b B) (latticeOf b' B'))) :
    LatticeCallSpec G G' b b' L B B' where
  eq_none_iff := h.eq_none_iff hb hb'
  valid_realizes C hC := by
    rw [hC] at h
    exact h

/-! ### The shells of the projection chain -/

omit [DecidableEq E] in
/-- **The members of the Level-F projection chain** are the pairs (shell, squared minimum) of
nonempty independent bases of rank at most that of the starting basis. -/
theorem exists_of_mem_shellChainF (HO : HermiteOracle) (VO : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {fuel : ℕ} {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {p : List (Vec n) × ℚ}
    (hp : p ∈ shellChainF HO VO G fuel B) :
    ∃ B₀ : List (Vec n), LinearIndependent ℚ B₀.get ∧ B₀ ≠ [] ∧ B₀.length ≤ B.length ∧
      p = (shellOf VO G B₀, sqMinF VO G B₀) := by
  induction fuel generalizing B with
  | zero => simp at hp
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hBne
    · simp at hp
    · rw [shellChainF_succ_of_ne_nil HO VO G fuel hBne] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨B, hB, hBne, le_rfl, rfl⟩
      · obtain ⟨B₀, hB₀, hne, hlen, he⟩ := ih (linearIndependent_quotientF HO VO G B) hp
        have hlt := length_quotientF_lt HO VO hQ hb hbQ hbli hB hBne
        exact ⟨B₀, hB₀, hne, by omega, he⟩

omit [DecidableEq E] in
/-- The points of a shell have squared norm `sqMinF`. -/
theorem form_eq_sqMinF_of_mem_shellOf (VO : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {x : Vec n} (hx : x ∈ shellOf VO G B) :
    form G x x = sqMinF VO G B := by
  have hK := locallyFinite_latticeOf_of_gram hb B
  have h := (form_eq_minNorm_sq_of_mem_shellOf VO hb hbli hB hK hx).trans
    (sqMinF_eq VO hb hbli hB hK).symm
  exact_mod_cast h

omit [DecidableEq E] in
/-- The shell of a nonzero lattice has at least two points (`v` and `-v`). -/
theorem two_le_length_shellOf (VO : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get)
    (hBne : B ≠ []) : 2 ≤ (shellOf VO G B).length := by
  have hK := locallyFinite_latticeOf_of_gram hb B
  rw [length_shellOf VO hb hbli hB hK]
  obtain ⟨v, hv⟩ := shortestShell_nonempty hK (exists_ne_zero_latticeOf hbli hB hBne)
  have hv0 : v ≠ 0 := (mem_shortestShell.1 hv).2.1
  have hne : v ≠ -v := by
    intro h
    apply hv0
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      exact add_neg_cancel v
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact Finset.one_lt_card.2 ⟨v, hv, -v, neg_mem_shortestShell hv, hne⟩

/-- A shell of a basis spans at most as many dimensions as the basis has vectors. -/
theorem finrank_span_shellOf_le (VO : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) :
    Module.finrank ℝ (span ℝ (((shellOf VO G B).map (realize b)).toFinset : Set E)) ≤
      B.length := by
  have hK := locallyFinite_latticeOf_of_gram hb B
  rw [toFinset_map_realize_shellOf VO hb hbli hB hK, length_eq_finrank hbli hB]
  exact Submodule.finrank_mono (shellSpan_le _ hK)

/-- **The finite calls of a lattice call satisfy the standing hypotheses**: shells of nonempty
independent bases (with their squared minima) on the source side and of independent bases on the
target side. -/
theorem shellCallInv_shellOf (VO : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {B₀ : List (Vec n)} {B₀' : List (Vec n')}
    (hB₀ : LinearIndependent ℚ B₀.get) (hB₀' : LinearIndependent ℚ B₀'.get) (hne : B₀ ≠ []) :
    ShellCallInv b b' G G' (shellOf VO G B₀) (sqMinF VO G B₀) (shellOf VO G' B₀')
      (sqMinF VO G' B₀') where
  nodup := nodup_shellOf VO hb hbli hB₀
  nodup' := nodup_shellOf VO hb' hbli' hB₀'
  form_eq _ hx := form_eq_sqMinF_of_mem_shellOf VO hb hbli hB₀ hx
  form_eq' _ hx := form_eq_sqMinF_of_mem_shellOf VO hb' hbli' hB₀' hx
  center_eq h1 := absurd h1 (by have := two_le_length_shellOf VO hb hbli hB₀ hne; omega)

/-- **Centered subconfigurations satisfy the standing hypotheses** (the finite children of
Steps 4 and 5, with the squared radii read off the configurations). -/
theorem shellCallInv_centeredF (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') {F : List (Vec n)} {F' : List (Vec n')}
    {r r' : ℚ} (hF : F.Nodup) (hF' : F'.Nodup) (hFs : ∀ x ∈ F, form G x x = r)
    (hF's : ∀ x ∈ F', form G' x x = r') :
    ShellCallInv b b' G G' (centeredF G F) (headRho2F G (centeredF G F)) (centeredF G' F')
      (headRho2F G' (centeredF G' F')) where
  nodup := nodup_centeredF hF
  nodup' := nodup_centeredF hF'
  form_eq := form_eq_headRho2F fun _ hy => form_of_mem_centeredF hQ hb hbQ hFs hy
  form_eq' := form_eq_headRho2F fun _ hy => form_of_mem_centeredF hQ' hb' hbQ' hF's hy
  center_eq _ := ⟨by rw [toFinset_map_centeredF hQ hb hbQ]; exact center_centered_eq_zero _,
    by rw [toFinset_map_centeredF hQ' hb' hbQ']; exact center_centered_eq_zero _⟩

/-- **The radius of a centered child**: for a nonempty spherical list `F` (squared radius `rho2`,
radius `ρ`), the radius read off `F − o_F` is the centered radius of §3: `centeredRadius F ρ =
√(headRho2F G (F − o_F))`. -/
theorem centeredRadius_eq_sqrt_headRho2F (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) {rho2 : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) {F : List (Vec n)} (hF : ∀ x ∈ F, form G x x = rho2) (hne : F ≠ []) :
    centeredRadius (F.map (realize b)).toFinset ρ = Real.sqrt (headRho2F G (centeredF G F)) := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil F hne
  have hy : x - centerF G F ∈ centeredF G F := List.mem_map.2 ⟨x, hx, rfl⟩
  have h1 := form_of_mem_centeredF hQ hb hbQ hF hy
  have h2 := form_eq_headRho2F (fun _ hz => form_of_mem_centeredF hQ hb hbQ hF hz) _ hy
  rw [centeredRadius_eq_sqrt hQ hb hbQ hρ F, ← h1, h2]

/-! ### The fuel decreases along the executed recursive calls -/

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- `spanBasis` of an integral basis has `dim ⟨X⟩` vectors. -/
theorem length_spanBasis_spanBasis_eq_finrank (HO : HermiteOracle) (hbli : LinearIndependent ℝ b)
    (X : List (Vec n)) :
    (spanBasis HO (spanBasis HO X)).length =
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
  rw [length_spanBasis HO hbli, latticeOf_spanBasis, latticeSpan_latticeOf,
    ← coe_toFinset_map_realize]

/-- **Step 3: the two lattice calls have small rank** (Eq. (18), `r < 2d/3`). In the Step 3
branch, the bases `sectionBasis` of `J ∩ W` and `projBasis` of `π_{W⊥} J` have fewer than `2d/3`
vectors, `d = dim ⟨X⟩ ≥ 1`. -/
theorem step3_ranks_of_branchF_eq_cut3 (SO : ShrunkSubspaceOracle) (HO : HermiteOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')} (hX : X.Nodup)
    (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2)
    {W : List (Vec n)} {W' : List (Vec n')}
    (hbr : branchF SO HO D G G' X X' rho2 rho2' = .cut3 W W') :
    1 ≤ Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ∧
      3 * (sectionBasis HO G (spanBasis HO X) W).length <
        2 * Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ∧
      3 * (projBasis HO G (spanBasis HO X) W).length <
        2 * Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
  have hne : branchF SO HO D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have h3 : (branchF SO HO D G G' X X' rho2 rho2').IsCut3 := by
    rw [hbr]
    exact True.intro
  obtain ⟨-, -, hlt⟩ := (isCut3_branchF_iff_length hne).1 h3
  have hWeq := (eq_starCutF_of_branchF_eq_cut3 hbr).1
  rw [← hWeq] at hlt
  have hrho : rho2 = rho2' := (branchTestsPass_of_branchF hne hnl).rho2_eq
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hrho]
  obtain ⟨hW, -⟩ := span_realize_of_branchF_eq_cut hb hb' hbli hbli' hX hX' hρ hρ' (Or.inl hbr)
  have he : Module.finrank ℝ (span ℝ (realize b '' {x | x ∈ W})) = W.length := by
    rw [hW, hWeq, length_starCutF_eq_finrank_realCut SO HO hb hbli hρ hX]
  have hd : (spanBasis HO X).length =
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) :=
    length_spanBasis_eq_finrank_span_toFinset HO hbli X
  have h1 : (sectionBasis HO G (spanBasis HO X) W).length ≤ W.length := by
    rw [length_sectionBasis HO hQ hb hbQ hbli, ← he]
    exact finrank_latticeSpan_cutLattice_le _ _
  have hWle : span ℝ (realize b '' {x | x ∈ W}) ≤ latticeSpan (latticeOf b (spanBasis HO X)) := by
    rw [hW, latticeOf_spanBasis, latticeSpan_latticeOf, ← coe_toFinset_map_realize]
    exact realCut_le_span ρ
  have h2 := length_projBasis_add HO hQ hb hbQ hbli (spanBasis HO X) W hWle
  rw [he, length_spanBasis_spanBasis_eq_finrank HO hbli X] at h2
  rw [← hd] at h2 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Step 4: the label lattice has small rank and the fibers drop in dimension** (Eq. (18),
`r ≤ d/3`, and the termination order of Proposition 2). In the Step 4 branch, the basis of the
label lattice `ℤY` has at most `d/3` vectors, `d = dim ⟨X⟩ ≥ 1`, and every centered fiber
`F_y − o` spans fewer than `d` dimensions. -/
theorem step4_ranks_of_branchF_eq_cut4 (SO : ShrunkSubspaceOracle) (HO : HermiteOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) {W : List (Vec n)} {W' : List (Vec n')}
    (hbr : branchF SO HO D G G' X X' rho2 rho2' = .cut4 W W') :
    1 ≤ Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ∧
      3 * (step4LatticeArgsF HO G G' X X' W W').1.length ≤
        Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ∧
      ∀ p : Vec n × Vec n',
        Module.finrank ℝ (span ℝ
            (((step4SolverArgsF HO G G' X X' W W' p).1.map (realize b)).toFinset : Set E)) <
          Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
  have hne : branchF SO HO D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hc : (branchF SO HO D G G' X X' rho2 rho2').IsCut := by
    rw [hbr]
    exact True.intro
  have h3 : ¬(branchF SO HO D G G' X X' rho2 rho2').IsCut3 := by
    rw [hbr]
    exact id
  have hrho : rho2 = rho2' := (branchTestsPass_of_branchF hne hnl).rho2_eq
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hrho]
  obtain ⟨hleaf, hcut⟩ := (isCut_branchF_iff hb hbli hbli' hX hX' hρ hne).1 hc
  have hst : ¬(Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) <
      3 * min (Module.finrank ℝ (realCut (X.map (realize b)).toFinset ρ))
        (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) -
          Module.finrank ℝ (realCut (X.map (realize b)).toFinset ρ))) :=
    fun hs => h3 ((isCut3_branchF_iff hb hbli hbli' hX hX' hρ hne).2 ⟨hleaf, hcut, hs⟩)
  obtain ⟨hW, hW'⟩ := span_realize_of_branchF_eq_cut hb hb' hbli hbli' hX hX' hρ hρ' (Or.inr hbr)
  have hWli : LinearIndependent ℚ W.get := by
    rw [(eq_starCutF_of_branchF_eq_cut4 hbr).1]
    exact linearIndependent_starCutF SO HO G X rho2
  have hW'li : LinearIndependent ℚ W'.get := by
    rw [(eq_starCutF_of_branchF_eq_cut4 hbr).2]
    exact linearIndependent_starCutF SO HO G' X' rho2'
  have hWV : span ℝ (realize b '' {x | x ∈ W}) ≤
      span ℝ ((X.map (realize b)).toFinset : Set E) := by
    rw [hW]
    exact realCut_le_span ρ
  have hW'V : span ℝ (realize b' '' {x | x ∈ W'}) ≤
      span ℝ ((X'.map (realize b')).toFinset : Set E) := by
    rw [hW']
    exact realCut_le_span ρ
  have hJ := locallyFinite_closure_toFinset_map_realize hb X
  obtain ⟨he0, hed⟩ := realCut_pos_lt hJ ρ hcut
  have hCV := smallSide_le (realCut_le_span (X := (X.map (realize b)).toFinset) ρ)
  have hdC := finrank_smallSide (realCut_le_span (X := (X.map (realize b)).toFinset) ρ)
  have hC0 : smallSide (realCut (X.map (realize b)).toFinset ρ)
      (span ℝ ((X.map (realize b)).toFinset : Set E)) ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdC
    omega
  refine ⟨by omega, ?_, fun p => ?_⟩
  · obtain ⟨hlat, -⟩ := latticeOf_step4LatticeArgsF HO hQ hQ' hb hb' hbQ hbQ' hbli hbli' hWli
      hW'li hWV hW'V
    rw [hW] at hlat
    have hlen : (step4LatticeArgsF HO G G' X X' W W').1.length =
        Module.finrank ℝ (latticeSpan (latticeOf b (step4LatticeArgsF HO G G' X X' W W').1)) :=
      length_eq_finrank hbli (linearIndependent_spanBasis HO _)
    rw [hlat, latticeSpan_closure, span_labels hCV, hdC] at hlen
    omega
  · rw [(toFinset_map_step4SolverArgsF HO hQ hQ' hb hb' hbQ hbQ' hbli hbli' hWli hW'li hWV hW'V
      p).1, hW]
    exact finrank_span_centered_fiber_lt hCV hC0 _

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- A centered exact level of a nonzero point spans fewer dimensions than the configuration. -/
theorem finrank_span_centered_level_lt_of_ne_zero {X : Finset E} {ρ : ℝ} (hρ : ρ ≠ 0) {z : E}
    (hz : z ∈ X) (hz0 : z ≠ 0) (a : ℝ) :
    Module.finrank ℝ (span ℝ (centered (level X ρ a z) : Set E)) <
      Module.finrank ℝ (span ℝ (X : Set E)) := by
  have hC : (ℝ ∙ z) ≤ span ℝ (X : Set E) :=
    (span_singleton_le_iff_mem _ _).2 (subset_span (Finset.mem_coe.2 hz))
  have hle := finrank_span_centered_add_le (level_subset X ρ a z) hC
    (direction_level_le X hρ a z)
  rw [finrank_span_singleton hz0] at hle
  omega

/-- **Step 5: the star lattices have small rank and the levels drop in dimension** (Eq. (18),
`r ≤ d/2`, and the termination order of Proposition 2), derived from the executed greedy pivots
(`greedyPivotsF`), with no reference to the pivots of the potential tree. In the Step 5 branch,
for every tuple `w` the basis of `π_{U⊥} J` has at most `d/2` vectors, `d = dim ⟨X⟩ ≥ 1` (the
greedy chain stops with `d ≤ 2 dim U`, Lemma 7), and every executed centered level spans fewer
than `d` dimensions. -/
theorem step5_ranks_of_branchF_eq_stars (SO : ShrunkSubspaceOracle) (HO : HermiteOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (hXs : ∀ x ∈ X, form G x x = rho2)
    (hbr : branchF SO HO D G G' X X' rho2 rho2' = .stars) :
    1 ≤ Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ∧
      (∀ ws : List (Vec n'),
        2 * (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1.length ≤
          Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E))) ∧
      ∀ q ∈ step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2),
        Module.finrank ℝ (span ℝ (((step5SolverArgsF G G' X X' rho2 rho2'
            (greedyPivotsF G X rho2) q).1.map (realize b)).toFinset : Set E)) <
          Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
  have hne : branchF SO HO D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hp.rho2_eq]
  obtain ⟨hleaf, hcut⟩ := (branchF_eq_stars_iff hb hbli hbli' hX hX' hρ hne).1 hbr
  have hcard := card_toFinset_map hbli hX
  have hX2 : 2 ≤ (X.map (realize b)).toFinset.card := by
    have := hp.one_lt_length
    omega
  have hwin : largeShellCutoff D ≤ window (X.map (realize b)).toFinset.card := by
    rw [hcard]
    exact hp.largeShellCutoff_le
  have hZ : (eligible (X.map (realize b)).toFinset ρ).Nonempty := eligible_nonempty hX2 hwin
  have := hZ.coe_sort
  have h0 : dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) = 0 :=
    le_antisymm (not_lt.1 hcut) (dichotomyMax_nonneg _)
  have hpos : 0 < rho2 := rho2_pos_of_two_le_length hb hbli hX hXs hp.one_lt_length
  have hne0 : ∀ x ∈ (X.map (realize b)).toFinset, x ≠ 0 := by
    intro x hx h0
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    have h1 := norm_sq_realize_eq_form hb y
    rw [h0, norm_zero, hXs y hy] at h1
    have h2 : (rho2 : ℝ) = 0 := by rw [← h1]; ring
    exact hpos.ne' (by exact_mod_cast h2)
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    have h1 : ((rho2 : ℚ) : ℝ) = 0 := by rw [← hρ]; ring
    exact hpos.ne' (by exact_mod_cast h1)
  have hJ := locallyFinite_closure_toFinset_map_realize hb X
  obtain ⟨z₁, hz₁⟩ := hZ
  have hz₁X := eligible_subset _ _ hz₁
  have hz₁0 := hne0 z₁ hz₁X
  set z : eligible (X.map (realize b)).toFinset ρ := ⟨z₁, hz₁⟩ with hzdef
  have hR : 0 < totalRank (ratStar (X.map (realize b)).toFinset ρ) := by
    have hstar : 1 ≤ Module.finrank ℚ (ratStar (X.map (realize b)).toFinset ρ z) := by
      rw [finrank_ratStar hJ ρ z]
      have hzmem : z₁ ∈ span ℝ (star (X.map (realize b)).toFinset ρ z₁ : Set E) :=
        subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      have hne0' : span ℝ (star (X.map (realize b)).toFinset ρ z₁ : Set E) ≠ ⊥ := fun h =>
        hz₁0 (by rw [h] at hzmem; exact (Submodule.mem_bot ℝ).1 hzmem)
      exact Nat.one_le_iff_ne_zero.2 fun h0 => hne0' (Submodule.finrank_eq_zero.1 h0)
    unfold totalRank
    exact lt_of_lt_of_le hstar
      (Finset.single_le_sum
        (f := fun y => Module.finrank ℚ (ratStar (X.map (realize b)).toFinset ρ y))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ z))
  have hgreedy := le_two_mul_rankF_greedyPivotsF hb hbli hX hρ h0 hR
  have hd : rankF X = Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) :=
    rankF_eq_finrank_span hbli X
  refine ⟨?_, fun ws => ?_, fun q hq => ?_⟩
  · have hC : (ℝ ∙ z₁) ≤ span ℝ ((X.map (realize b)).toFinset : Set E) :=
      (span_singleton_le_iff_mem _ _).2 (subset_span (Finset.mem_coe.2 hz₁X))
    have h1 := Submodule.finrank_mono hC
    rw [finrank_span_singleton hz₁0] at h1
    exact h1
  · have hsub : ∀ x ∈ starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2),
        x ∈ X := by
      intro x hx
      obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (mem_eligibleF.1 ((greedyPivotsF_spec G X rho2).2 _ hz)).1
      · exact (mem_neighborsF.1 hx).1
    have hWle : span ℝ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
        (greedyPivotsF G X rho2)}) ≤ latticeSpan (latticeOf b (spanBasis HO X)) := by
      rw [latticeOf_spanBasis, latticeSpan_latticeOf]
      exact span_mono (Set.image_mono fun x hx => hsub x hx)
    have h2 := length_projBasis_add HO hQ hb hbQ hbli (spanBasis HO X) _ hWle
    rw [← rankF_eq_finrank hbli, length_spanBasis_spanBasis_eq_finrank HO hbli X] at h2
    show 2 * (projBasis HO G (spanBasis HO X) (starsOfF G X rho2 (thresholdF G X rho2)
      (greedyPivotsF G X rho2))).length ≤ _
    omega
  · have hq1 := fst_lt_of_mem_step5LevelTriplesF hq
    have hz : (greedyPivotsF G X rho2).getD q.1 0 ∈ greedyPivotsF G X rho2 := by
      rw [List.getD_eq_getElem _ _ hq1]
      exact List.getElem_mem hq1
    have hzX : (greedyPivotsF G X rho2).getD q.1 0 ∈ X :=
      (mem_eligibleF.1 ((greedyPivotsF_spec G X rho2).2 _ hz)).1
    have hzr : realize b ((greedyPivotsF G X rho2).getD q.1 0) ∈ (X.map (realize b)).toFinset :=
      List.mem_toFinset.2 (List.mem_map_of_mem hzX)
    rw [(toFinset_map_step5SolverArgsF hQ hQ' hb hb' hbQ hbQ' hbli hbli' hρ hρ' _ q).1]
    exact finrank_span_centered_level_lt_of_ne_zero hρ0 hzr (hne0 _ hzr) _

/-! ### Proposition 2 -/

/-- **Proposition 2 at Level F** (termination and exactness of Algorithm 1.1 and `Shell_D`), by
induction on the fuel. For independent families `b`, `b'` with Gram matrices `G`, `G'` in rational
forms `Q`, `Q'`:

* **lattice calls**: for independent bases `B`, `B'` and fuel at least `fuelBound |B| = 6|B| + 2`,
  `latticeF … fuel` meets `LatticeCallSpec` on `(B, B')`: it is `none` exactly when
  `Iso(ℤB, ℤB') = ∅` and otherwise a valid coset realizing `latticeTransporter`;
* **finite calls**: under the standing hypotheses `ShellCallInv` (duplicate-free spherical lists,
  centered when `|X| ≤ 1`), with `d = dim ⟨X⟩ ≤ D` and fuel at least
  `finiteFuelBound D d = 5D + d + 1`, `shellF … fuel D X rho2 X' rho2'` computes the transporter
  `Iso(X, X')` (`ComputesTransporter`).

The induction step is the case analysis of Proposition 2's proof: the lattice step is
Proposition 1 (`optRealizes_latticeStepF_of_calls`, Lemma 3), and the finite step follows the
branch of `branchF` (soundness of rejections, Step 1, Eq. (13), Corollary 2, Eq. (19)), with the
recursive calls correct by induction since their fuel bounds are smaller
(`step3_ranks_of_branchF_eq_cut3`, `step4_ranks_of_branchF_eq_cut4`,
`step5_ranks_of_branchF_eq_stars`, `finiteFuelBound_add_one_le`, `fuelBound_add_one_le`,
`finiteFuelBound_lt`). -/
theorem recursionF_spec (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (fuel : ℕ) :
    (∀ (B : List (Vec n)) (B' : List (Vec n')), LinearIndependent ℚ B.get →
      LinearIndependent ℚ B'.get → fuelBound B.length ≤ fuel →
      LatticeCallSpec G G' b b' (latticeF PF BS MO HO VO GO SO G G' fuel) B B') ∧
    (∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ShellCallInv b b' G G' X rho2 X' rho2' →
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D →
      finiteFuelBound D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E))) ≤
        fuel →
      ComputesTransporter b b' G G' (X.map (realize b)).toFinset (X'.map (realize b')).toFinset
        (shellF PF BS MO HO VO GO SO G G' fuel D X rho2 X' rho2')) := by
  induction fuel with
  | zero =>
    refine ⟨fun B B' _ _ hf => ?_, fun D X rho2 X' rho2' _ _ hf => ?_⟩
    · unfold fuelBound at hf
      omega
    · unfold finiteFuelBound at hf
      omega
  | succ f ih =>
    obtain ⟨ihL, ihF⟩ := ih
    refine ⟨fun B B' hB hB' hf => ?_, fun D X rho2 X' rho2' h hdim hf => ?_⟩
    · -- the lattice call: Proposition 1 with the finite calls correct by induction
      apply latticeCallSpec_of_optRealizes hb hb'
      rw [latticeF_succ]
      refine optRealizes_latticeStepF_of_calls PF HO VO _ hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
        fun p hp => ?_
      have hp' := (latticeStepCallsF_isPrefix HO VO (shellF PF BS MO HO VO GO SO G G' f) G G'
        B B').subset hp
      obtain ⟨⟨X, q⟩, ⟨X', q'⟩⟩ := p
      obtain ⟨hp1, hp2⟩ := List.of_mem_zip hp'
      obtain ⟨B₀, hB₀, hB₀ne, hB₀len, he⟩ := exists_of_mem_shellChainF HO VO hQ hb hbQ hbli hB hp1
      obtain ⟨B₀', hB₀', -, -, he'⟩ := exists_of_mem_shellChainF HO VO hQ' hb' hbQ' hbli' hB' hp2
      simp only [Prod.mk.injEq] at he he'
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := he'
      apply optRealizes_of_computesTransporter
      have hd := (finrank_span_shellOf_le VO hb hbli hB₀).trans hB₀len
      refine ihF B.length _ _ _ _ (shellCallInv_shellOf VO hb hb' hbli hbli' hB₀ hB₀' hB₀ne) hd ?_
      have := finiteFuelBound_add_one_le hd
      dsimp only
      omega
    · -- the finite call: the branch of Steps 1–2
      rw [shellF_succ]
      rcases hbr : branchF SO HO D G G' X X' rho2 rho2' with _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
      · -- a rejection
        rw [shellStepF_of_reject PF BS MO HO GO SO G G' hbr]
        exact computesTransporter_none (pointTransporter_eq_empty_of_branchF_eq_reject hb hb'
          hbli hbli' h.nodup h.nodup' h.form_eq h.form_eq' hbr)
      · -- `|X| = |X'| ≤ 1`
        rw [shellStepF_of_trivial PF BS MO HO GO SO G G' hbr]
        exact computesTransporter_baseCaseF GO HO hb hb' hbli hbli' h.nodup h.nodup' h.center_eq
      · -- a small window
        rw [shellStepF_of_gramGraph PF BS MO HO GO SO G G' hbr]
        exact computesTransporter_baseCaseF GO HO hb hb' hbli hbli' h.nodup h.nodup' h.center_eq
      all_goals
        have hne : branchF SO HO D G G' X X' rho2 rho2' ≠ .reject := by
          rw [hbr]
          exact fun h => by cases h
        have hnl : ¬(branchF SO HO D G G' X X' rho2 rho2').IsLeaf := by
          rw [hbr]
          exact id
        have hp := branchTestsPass_of_branchF hne hnl
        obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
          List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
        have hρ : Real.sqrt (rho2 : ℝ) ^ 2 = rho2 :=
          sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb h.form_eq hx₀)
      · -- Step 3: two lattice calls of rank `< 2d/3`
        obtain ⟨hd1, hr1, hr2⟩ := step3_ranks_of_branchF_eq_cut3 SO HO hQ hb hbQ hbli hb' hbli'
          h.nodup h.nodup' hρ hbr
        rw [shellStepF_of_cut3 PF BS MO HO GO SO G G' hbr]
        refine computesTransporter_of_spec (step3F_spec_of_branchF_eq_cut3 PF SO HO hQ hb hbQ hbli
          hQ' hb' hbQ' hbli' h.nodup h.nodup' hρ hbr ?_ ?_)
        · refine ihL _ _ (linearIndependent_sectionBasis HO G _ W)
            (linearIndependent_sectionBasis HO G' _ W') ?_
          have := fuelBound_add_one_le hdim hd1 hr1.le
          omega
        · refine ihL _ _ (linearIndependent_projBasis HO G _ W)
            (linearIndependent_projBasis HO G' _ W') ?_
          have := fuelBound_add_one_le hdim hd1 hr2.le
          omega
      · -- Step 4: the label lattice of rank `≤ d/3` and fibers of smaller dimension
        obtain ⟨hd1, hr, hfib⟩ := step4_ranks_of_branchF_eq_cut4 SO HO hQ hQ' hb hb' hbQ hbQ' hbli
          hbli' h.nodup h.nodup' hρ hbr
        rw [shellStepF_of_cut4 PF BS MO HO GO SO G G' hbr]
        refine computesTransporter_of_spec (step4F_spec_of_branchF_eq_cut4 BS PF MO SO HO hQ hQ'
          hb hb' hbQ hbQ' hbli hbli' h.nodup h.nodup' hρ hbr ?_ fun p _ => ?_)
        · refine ihL _ _ (linearIndependent_spanBasis HO _) (linearIndependent_spanBasis HO _) ?_
          have := fuelBound_add_one_le (r := (step4LatticeArgsF HO G G' X X' W W').1.length) hdim
            hd1 (by omega)
          omega
        · have hlt := hfib p
          rw [centeredSolverF_apply]
          refine ihF D _ _ _ _ (shellCallInv_centeredF hQ hQ' hb hb' hbQ hbQ'
            (h.nodup.filter _) (h.nodup'.filter _)
            (fun x hx => h.form_eq x (List.mem_filter.1 hx).1)
            (fun x hx => h.form_eq' x (List.mem_filter.1 hx).1)) (by omega) ?_
          have := finiteFuelBound_lt (D := D) hlt
          omega
      · -- Step 5: levels of smaller dimension and star lattices of rank `≤ d/2`
        obtain ⟨hd1, hr, hlev⟩ := step5_ranks_of_branchF_eq_stars SO HO hQ hQ' hb hb' hbQ hbQ'
          hbli hbli' h.nodup h.nodup' hρ h.form_eq hbr
        rw [shellStepF_of_stars PF BS MO HO GO SO G G' hbr]
        refine computesTransporter_of_spec (step5F_spec_of_branchF_eq_stars PF MO SO HO hQ hQ' hb
          hb' hbQ hbQ' hbli hbli' h.nodup h.nodup' hρ hbr (fun q hq => ?_) fun ws _ => ?_)
        · have hlt := hlev q hq
          rw [centeredSolverF_apply]
          refine ihF D _ _ _ _ (shellCallInv_centeredF hQ hQ' hb hb' hbQ hbQ'
            (nodup_levelF h.nodup _ _) (nodup_levelF h.nodup' _ _)
            (fun x hx => h.form_eq x (mem_levelF.1 hx).1)
            (fun x hx => h.form_eq' x (mem_levelF.1 hx).1)) (by omega) ?_
          have := finiteFuelBound_lt (D := D) hlt
          omega
        · refine ihL _ _ (linearIndependent_projBasis HO G _ _)
            (linearIndependent_projBasis HO G' _ _) ?_
          have := fuelBound_add_one_le
            (r := (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1.length)
            hdim hd1 (by have := hr ws; omega)
          omega

/-- **Proposition 2, lattice calls**: with fuel at least `fuelBound |B|`, the lattice call
`latticeF … fuel` on independent bases `B`, `B'` meets `LatticeCallSpec` (it is `none` exactly
when `Iso(ℤB, ℤB') = ∅`, and otherwise a valid coset realizing `latticeTransporter`). -/
theorem latticeCallSpec_latticeF (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {fuel : ℕ}
    {B : List (Vec n)} {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) (hfuel : fuelBound B.length ≤ fuel) :
    LatticeCallSpec G G' b b' (latticeF PF BS MO HO VO GO SO G G' fuel) B B' :=
  (recursionF_spec PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli' fuel).1 B B' hB hB' hfuel

/-- **Proposition 2, lattice calls of rank `D`**: the same with the fuel bound stated for the rank
`D = dim ⟨ℤB⟩` of the source lattice. -/
theorem latticeCallSpec_latticeF_of_finrank (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {fuel : ℕ} {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hfuel : fuelBound (Module.finrank ℝ (latticeSpan (latticeOf b B))) ≤ fuel) :
    LatticeCallSpec G G' b b' (latticeF PF BS MO HO VO GO SO G G' fuel) B B' :=
  latticeCallSpec_latticeF PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
    (by rwa [length_eq_finrank hbli hB])

/-- **Proposition 2, lattice calls**, as an optional realizing coset: `latticeF … fuel B B'`
realizes `Iso(ℤB, ℤB') = latticeTransporter (latticeOf b B) (latticeOf b' B')`. -/
theorem optRealizes_latticeF (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {fuel : ℕ}
    {B : List (Vec n)} {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) (hfuel : fuelBound B.length ≤ fuel) :
    CosetF.OptRealizes G G' b b' (latticeF PF BS MO HO VO GO SO G G' fuel B B')
      (latticeTransporter (latticeOf b B) (latticeOf b' B')) := by
  have h := latticeCallSpec_latticeF PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB'
    hfuel
  rcases hL : latticeF PF BS MO HO VO GO SO G G' fuel B B' with _ | C
  · exact h.eq_none_iff.1 hL
  · exact h.valid_realizes C hL

/-- **Proposition 2, finite calls**: under the standing hypotheses `ShellCallInv`, with
`d = dim ⟨X⟩ ≤ D` and fuel at least `finiteFuelBound D d`, the finite call
`shellF … fuel D X rho2 X' rho2'` computes `Iso(X, X')` (`ComputesTransporter`). -/
theorem computesTransporter_shellF (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {fuel D : ℕ} {X : List (Vec n)} {rho2 : ℚ}
    {X' : List (Vec n')} {rho2' : ℚ} (h : ShellCallInv b b' G G' X rho2 X' rho2')
    (hdim : Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D)
    (hfuel : finiteFuelBound D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
      ≤ fuel) :
    ComputesTransporter b b' G G' (X.map (realize b)).toFinset (X'.map (realize b')).toFinset
      (shellF PF BS MO HO VO GO SO G G' fuel D X rho2 X' rho2') :=
  (recursionF_spec PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli' fuel).2 D X rho2 X'
    rho2' h hdim hfuel

/-- **Proposition 2, the shell calls of a lattice call**: for nonempty independent `B₀` and
independent `B₀'`, the finite call on the shells `X(ℤB₀)`, `X(ℤB₀')` with block `D ≥ |B₀|` and
fuel at least `finiteFuelBound D |B₀|` computes their transporter. -/
theorem computesTransporter_shellF_shellOf (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {fuel D : ℕ} {B₀ : List (Vec n)} {B₀' : List (Vec n')}
    (hB₀ : LinearIndependent ℚ B₀.get) (hB₀' : LinearIndependent ℚ B₀'.get) (hne : B₀ ≠ [])
    (hD : B₀.length ≤ D) (hfuel : finiteFuelBound D B₀.length ≤ fuel) :
    ComputesTransporter b b' G G' ((shellOf VO G B₀).map (realize b)).toFinset
      ((shellOf VO G' B₀').map (realize b')).toFinset
      (shellF PF BS MO HO VO GO SO G G' fuel D (shellOf VO G B₀) (sqMinF VO G B₀)
        (shellOf VO G' B₀') (sqMinF VO G' B₀')) := by
  have hd := finrank_span_shellOf_le VO hb hbli hB₀
  refine computesTransporter_shellF PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    (shellCallInv_shellOf VO hb hb' hbli hbli' hB₀ hB₀' hne) (hd.trans hD) ?_
  unfold finiteFuelBound at hfuel ⊢
  omega

end Realized

/-! ### The top level: Theorem 1's output -/

section Top

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Algorithm 1.1 computes a compact answer** (Theorem 1's output specification at Level F, with
Proposition 2): for positive definite rational Gram matrices `G`, `G'`, the answer `lipF … G G'`
is correct: `none` exactly when `Iso(G, G') = ∅`, and otherwise `(U, S)` with `U ∈ Iso(G, G')`,
`⟨S⟩ = Aut(G)` and `Iso(G, G') = U Aut(G)`. The only hypotheses are on the input; the oracles
carry their specifications. -/
theorem isCompactIso_lipF (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hG : G.PosDef) (hG' : G'.PosDef) :
    (lipF PF BS MO HO VO GO SO G G').IsCompactIso G G' := by
  classical
  exact isCompactIso_toAnswerF_of_inputBasisF hG hG'
    (optRealizes_latticeF PF BS MO HO VO GO SO (isRationalForm_pairForm hG hG')
      (isRationalForm_pairForm hG hG') (inner_srcVec hG) (inner_tgtVec hG')
      (fun i => srcVec_mem_pairForm i) (fun j => tgtVec_mem_pairForm j)
      (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG')
      (linearIndependent_inputBasisF n) (linearIndependent_inputBasisF n')
      (by rw [length_inputBasisF]))

/-- **The empty case of Theorem 1 at Level F**: `lipF … G G' = none` exactly when
`Iso(G, G') = ∅`. -/
theorem lipF_eq_none_iff (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hG : G.PosDef) (hG' : G'.PosDef) :
    lipF PF BS MO HO VO GO SO G G' = none ↔ isoMatrices G G' = ∅ := by
  have h := isCompactIso_lipF PF BS MO HO VO GO SO hG hG'
  constructor
  · intro h0
    rw [h0] at h
    exact h
  · intro h0
    rcases h1 : lipF PF BS MO HO VO GO SO G G' with _ | ⟨U, S⟩
    · rfl
    · rw [h1] at h
      have hU := h.1
      rw [h0] at hU
      exact absurd hU (Set.notMem_empty U)

end Top

end SingleExponentialLIP.Algorithm
