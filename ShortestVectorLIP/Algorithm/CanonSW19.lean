import ShortestVectorLIP.Algorithm.SW19.OracleBound
import ShortestVectorLIP.Algorithm.SchreierSims
import ShortestVectorLIP.WordRAM.OracleContracts

/-!
# The [SW19] canonical labeling oracle

The cited canonical labeling algorithm of [SW19, Theorem 17 of the full version] enters the
formalization as the oracle structure `Algorithm.CanonLabelingOracle`
(`Algorithm/CitedOracles.lean`): a canonical labeling coset of `(X, ρ⟨S⟩)` for every hereditarily
finite object `X` over `Fin N` and every labeling coset `ρ⟨S⟩`, with (CL1) and (CL2) as stated
there. This module implements it with the algorithm of Schweitzer and Wiebking, formalized in
`ShortestVectorLIP.Algorithm.SW19` (milestone M9): CL_Point (Lemma 3), CL_Match restricted to the
diagonal (Lemma 5), CL_Int (Lemma 8), CL_Hyper (Lemma 12), CL_Set (Lemma 15) and CL_Object
(Theorem 17), over a coset toolkit built on a membership oracle. With `schreierSimsOracle`
(`Algorithm/SchreierSims.lean`), `CanonLabelingOracle` is no longer a hypothesis of Level F.

## The function

`(sw19OracleOf O).run X ρ S = SW19.sw19Run O X (ρ, S)`: the request `.obj N X (ρ, S)` answered by
the fuel recursion `GMachine.fuelRec SW19.sw19Ans₀ (SW19.sw19Step O)` of the one step function
`SW19.sw19Step O` (`assemble` over the six procedures, plan D2), with the computable fuel
`SW19.sw19Fuel N X = SW19.potObj N X + 1`, and read back on `Fin N`. The fuel is the potential of
the request plus one: the call tree below a valid request `r` has at most `SW19.reqPot r` nodes
(`Algorithm/SW19/Oracle.lean`), and with fuel above the potential the fuel recursion agrees with
the procedures tied by well-founded recursion (`SW19.fuelRec_sw19Step`).

## Main results

* `sw19OracleOf O : CanonLabelingOracle` for every membership oracle `O`: (CL1) and (CL2) from
  `SW19.isCL_sw19Run` (the step specifications of stages F4–F7 composed by
  `Algorithm/SW19/Knot.lean` and transported to the fuel recursion by `fuelRec_eq_of_fix`).
* `sw19OracleOf_run_size`: the output-size bound of the word-RAM contract
  `WordRAM.CanonLabelingCode.run_size` with `c = 2`:
  `|(run X ρ S).2| ≤ citedExpPolyBound 2 N (N + hfObjSize X + |S|) = 2^{2N} (2 (s + 1))²`. Every
  output is a pruned coset or the input coset (`SW19.length_sw19Run_snd_le`: at most
  `max |S| (2N)²` generators).
* `sw19Oracle := sw19OracleOf schreierSimsOracle`, with `sw19Oracle_run_eq` (the run is the fuel
  recursion, by `rfl`) and `sw19Oracle_run_size`.
* `potObj_le_citedExpPolyBound`, `sw19Fuel_le_citedExpPolyBound`: the potential of the root
  request (which bounds the number of nodes of the call tree) and the fuel are at most
  `citedExpPolyBound 84 N (N + hfObjSize X + |S|)` (plus one for the fuel), from
  `SW19.potObj_le_closed` (`Algorithm/SW19/OracleBound.lean`) and `sw19_objSize_eq_hfObjSize`.

## References

* [SW19] P. Schweitzer, D. Wiebking, *A unifying method for the design of algorithms canonizing
  combinatorial objects*, STOC 2019, 1247–1258; full version arXiv:1806.07466v2.
-/

namespace ShortestVectorLIP.Algorithm

open ShortestVectorLIP.WordRAM

/-- **[SW19, Theorem 17]** as a `CanonLabelingOracle`, with the coset toolkit of the membership
oracle `O`: the run is the computable fuel recursion `SW19.sw19Run O`. -/
def sw19OracleOf (O : MembershipOracle) : CanonLabelingOracle :=
  SW19.toOracle (fun X D => SW19.sw19Run O X D) (SW19.isCL_sw19Run O)

/-- The oracle runs `SW19.sw19Run`. -/
theorem sw19OracleOf_run (O : MembershipOracle) {N : ℕ} (X : HFObj N) (ρ : Equiv.Perm (Fin N))
    (S : List (Equiv.Perm (Fin N))) : (sw19OracleOf O).run X ρ S = SW19.sw19Run O X (ρ, S) :=
  rfl

/-- The run is the fuel recursion of the one step function at `.obj N X (ρ, S)`, with fuel
`potObj N X + 1`. -/
theorem sw19OracleOf_run_eq (O : MembershipOracle) {N : ℕ} (X : HFObj N)
    (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))) :
    (sw19OracleOf O).run X ρ S = (GMachine.fuelRec SW19.sw19Ans₀ (SW19.sw19Step O)
      (SW19.sw19Fuel N X) (.obj N X (ρ, S))).get N :=
  rfl

/-- **The output-size bound of the [SW19] oracle** (`WordRAM.CanonLabelingCode.run_size` with
`c = 2`): at most `max |S| (2N)² ≤ 2^{2N} (2 (s + 1))²` output generators, where
`s = N + hfObjSize X + |S|`. -/
theorem sw19OracleOf_run_size (O : MembershipOracle) {N : ℕ} (X : HFObj N)
    (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))) :
    ((sw19OracleOf O).run X ρ S).2.length ≤ citedExpPolyBound 2 N (N + hfObjSize X + S.length) := by
  rw [sw19OracleOf_run]
  refine (SW19.length_sw19Run_snd_le O X (ρ, S)).trans ?_
  have hN : N ≤ N + hfObjSize X + S.length := by omega
  have hS : S.length ≤ N + hfObjSize X + S.length := by omega
  unfold citedExpPolyBound
  generalize N + hfObjSize X + S.length = s at hN hS ⊢
  have h₁ : (2 * (s + 1)) ^ 2 ≤ 2 ^ (2 * N) * (2 * (s + 1)) ^ 2 :=
    Nat.le_mul_of_pos_left _ (by positivity)
  refine le_trans (max_le ?_ ?_) h₁
  · calc S.length ≤ 2 * (s + 1) := by omega
      _ ≤ (2 * (s + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  · rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- The tree size of `Algorithm/SW19/KeysSer.lean` is `hfObjSize` (on lists). -/
theorem sw19_objListSize_eq_hfObjListSize {N : ℕ} :
    ∀ l : List (HFObj N), (∀ X ∈ l, SW19.Keys.objSize X = hfObjSize X) →
      SW19.Keys.objListSize l = hfObjListSize l
  | [], _ => by rw [SW19.Keys.objListSize, hfObjListSize]
  | X :: l, h => by
    rw [SW19.Keys.objListSize, hfObjListSize, h X List.mem_cons_self,
      sw19_objListSize_eq_hfObjListSize l fun Y hY => h Y (List.mem_cons_of_mem _ hY)]

/-- The tree size of `Algorithm/SW19/KeysSer.lean` is `hfObjSize`. -/
theorem sw19_objSize_eq_hfObjSize {N : ℕ} (X : HFObj N) : SW19.Keys.objSize X = hfObjSize X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v => rw [SW19.Keys.objSize, hfObjSize]
  | coset ρ S => rw [SW19.Keys.objSize, hfObjSize]
  | tuple l ih => rw [SW19.Keys.objSize, hfObjSize, sw19_objListSize_eq_hfObjListSize l ih]
  | set l ih => rw [SW19.Keys.objSize, hfObjSize, sw19_objListSize_eq_hfObjListSize l ih]

/-- **The potential of the root request in the contract's terms**: the call tree of the [SW19]
recursion below `.obj N X (ρ, S)` has at most `potObj N X ≤ citedExpPolyBound 84 N s` nodes,
`s = N + hfObjSize X + |S|` (`SW19.potObj_le_closed`). -/
theorem potObj_le_citedExpPolyBound {N : ℕ} (X : HFObj N) (S : List (Equiv.Perm (Fin N))) :
    SW19.potObj N X ≤ citedExpPolyBound 84 N (N + hfObjSize X + S.length) := by
  refine (SW19.potObj_le_closed X).trans ?_
  rw [sw19_objSize_eq_hfObjSize]
  unfold citedExpPolyBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)

/-- **The fuel of the [SW19] oracle in the contract's terms**:
`sw19Fuel N X ≤ citedExpPolyBound 84 N (N + hfObjSize X + |S|) + 1`. -/
theorem sw19Fuel_le_citedExpPolyBound {N : ℕ} (X : HFObj N) (S : List (Equiv.Perm (Fin N))) :
    SW19.sw19Fuel N X ≤ citedExpPolyBound 84 N (N + hfObjSize X + S.length) + 1 :=
  Nat.succ_le_succ (potObj_le_citedExpPolyBound X S)

/-- **The oracle of [SW19, Theorem 17] with Schreier–Sims membership** (`schreierSimsOracle`,
[Knu91]): replaces the cited result [SW19] (`CitedResults.CL`). -/
def sw19Oracle : CanonLabelingOracle :=
  sw19OracleOf schreierSimsOracle

/-- The run of `sw19Oracle` is the fuel recursion of `SW19.sw19Step schreierSimsOracle`. -/
theorem sw19Oracle_run_eq {N : ℕ} (X : HFObj N) (ρ : Equiv.Perm (Fin N))
    (S : List (Equiv.Perm (Fin N))) :
    sw19Oracle.run X ρ S = (GMachine.fuelRec SW19.sw19Ans₀ (SW19.sw19Step schreierSimsOracle)
      (SW19.sw19Fuel N X) (.obj N X (ρ, S))).get N :=
  rfl

/-- The output-size bound of `sw19Oracle`, in the form of `CanonLabelingCode.run_size` with
`c = 2`. -/
theorem sw19Oracle_run_size {N : ℕ} (X : HFObj N) (ρ : Equiv.Perm (Fin N))
    (S : List (Equiv.Perm (Fin N))) :
    (sw19Oracle.run X ρ S).2.length ≤ citedExpPolyBound 2 N (N + hfObjSize X + S.length) :=
  sw19OracleOf_run_size schreierSimsOracle X ρ S

end ShortestVectorLIP.Algorithm
