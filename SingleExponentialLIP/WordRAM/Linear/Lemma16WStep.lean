import SingleExponentialLIP.WordRAM.Linear.Lemma16WTail
import SingleExponentialLIP.WordRAM.Linear.Lemma16WSummand3
import SingleExponentialLIP.WordRAM.Linear.Lemma16WTerm2
import SingleExponentialLIP.WordRAM.Linear.Lemma16WSym
import SingleExponentialLIP.WordRAM.Linear.Lemma16WChain

/-!
# Lemma 16 on the word RAM: the halving step, Level-F facts and the register file

The halving step of Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors* (Lemma 14, Section 5.1; `halvingStepD` of `WordRAM/Linear/Lemma16WF.lean`,
through `frontF`, `summandF`, `balTailF` and `homStepD`) is implemented on the word RAM in
`WordRAM/Linear/Lemma16WStep2.lean`, …, `Lemma16WStep6.lean`, as an instance of the contract
`StepCode` of `WordRAM/Linear/Lemma16WLoop.lean`. This file collects the Level-F facts those
routines need and fixes their shared register file. No numbered statement of the paper is proved
here.

## Level F

* `matsBits` (the largest bit length of an entry of a list of matrices), `ratBits_le_matsBits`;
  `factL` (a bound on the lengths `Tsᵢ ++ gR` of the factor lists of Lemma 10's action),
  `le_factL`; `scaled_rm` (integral matrices are `IsoAlg.Scaled _ 1 _`).
* `symChain_true_fst`, `symChain_false_fst`, `kerGensF_chain_true`, `kerGensF_chain_false`: the
  restricted actions of `halvingStepD` and `homStepD` are the actions of the extended chains.
* **`large_inv`**: in the large case of the dichotomy (`pickF … = .large i`), the generators of
  `P₀` (`(frontF M s₀ D).2.1.1`) preserve `T' = T ∩ E_i` (`eqsSub (D.eqs ++ rowsOf (sumMat …
  [i]))`). This is the field `inv` of `HomCtx` built inside the proof of `halvingStepF_spec`
  (`Algorithm/BalancedSplitF.lean`), whose argument is repeated here: `P₀` normalizes `N₁`, so it
  permutes the ambient `N₁`-isotypic summands and preserves the unique summand meeting `T` in
  dimension `> 2d/3`. It is the hypothesis of the orbit searches of `homStepD` (`StabConjW`).
* `stabF_fst_le`: the stabilizer computed by `stabF` for the conjugation action lies in the group.

## The register file

`StepW.nn MC CQ CF + 19` registers: the nineteen role registers `SR.*` of `StepCode` at
`0, …, 18`, scratch registers at `19, …, 95`, and the called programs in the bank `96 + j`
(`StepW.bank`, of size `StepW.bk MC CQ CF`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open scoped Matrix

/-! ### Level F: bit lengths and counts -/

section Bits

variable {d : ℕ}

/-- The largest bit length of an entry of a list of matrices. -/
def matsBits (l : List (Mat d)) : ℕ :=
  PointFilterW.Heights.lmax (l.map PointFilterW.Heights.matBits)

/-- Every entry of a matrix of the list has at most `matsBits` bits. -/
theorem ratBits_le_matsBits {l : List (Mat d)} {X : Mat d} (hX : X ∈ l) (i j : Fin d) :
    ratBits (X i j) ≤ matsBits l :=
  (PointFilterW.Heights.ratBits_le_matBits X i j).trans
    (PointFilterW.Heights.le_lmax (List.mem_map_of_mem hX))

/-- A bound on the lengths `Tsᵢ ++ gR` of the factor lists of Lemma 10's action: the longest
factor list plus the number of radical generators. -/
def factL (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (S : List (GL (Fin d) ℤ)) :
    ℕ :=
  PointFilterW.Heights.lmax ((Lemma10.factorsF P16 O15 O11 O6 S).map List.length) +
    (RadicalRemoval.radicalPerms P16 S).length

/-- `factL` bounds the lengths of the factor lists. -/
theorem le_factL (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle) (S : List (GL (Fin d) ℤ)) :
    ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ factL P16 O15 O11 O6 S := by
  intro T hT
  have h := PointFilterW.Heights.le_lmax (List.mem_map_of_mem (f := List.length) hT)
  unfold factL
  omega

/-- An integral matrix with entries of absolute value at most `N` is `Scaled _ 1 N`. -/
theorem scaled_rm {g : GL (Fin d) ℤ} {N : ℕ} (h : ∀ i j, (g.1 i j).natAbs ≤ N) :
    IsoAlg.Scaled (rm g) 1 N := fun i j =>
  ⟨g.1 i j, by rw [Nat.cast_one, one_mul]; rfl, h i j⟩

end Bits

/-! ### Level F: the extended chains -/

section Chains

variable {d : ℕ}

/-- The degree after a halving to `Ω₁`. -/
theorem symChain_true_fst (s₀ : SymAct d) (bs : List Bool) :
    (symChain s₀ (bs ++ [true])).1 = (symChain s₀ bs).1 / 2 := by
  rw [symChain_append_singleton, halfSym_true_fst]

/-- The degree after a halving to `Ω₂`. -/
theorem symChain_false_fst (s₀ : SymAct d) (bs : List Bool) :
    (symChain s₀ (bs ++ [false])).1 = (symChain s₀ bs).1 - (symChain s₀ bs).1 / 2 := by
  rw [symChain_append_singleton, halfSym_false_fst]

/-- The kernel on `Ω₁` (`N₁` of `halvingStepD`) is the kernel of the action of the chain extended
by `true`. -/
theorem kerGensF_chain_true (M : MembershipOracle) (s₀ : SymAct d) (bs : List Bool)
    (gens : List (GL (Fin d) ℤ)) :
    kerGensF M gens (symChain s₀ (bs ++ [true])).2 =
      kerGensF M gens
        (restrictSym (lowList (symChain s₀ bs).1) (nodup_lowList _) (symChain s₀ bs).2) := by
  rw [symChain_append_singleton]
  rfl

/-- The kernel on `Ω₂` (`N₂` of `homStepD`) is the kernel of the action of the chain extended by
`false`. -/
theorem kerGensF_chain_false (M : MembershipOracle) (s₀ : SymAct d) (bs : List Bool)
    (gens : List (GL (Fin d) ℤ)) :
    kerGensF M gens (symChain s₀ (bs ++ [false])).2 =
      kerGensF M gens
        (restrictSym (highList (symChain s₀ bs).1) (nodup_highList _) (symChain s₀ bs).2) := by
  rw [symChain_append_singleton]
  rfl

end Chains

/-! ### Level F: the large summand is preserved by `P₀` -/

section Large

open Matrix Submodule Module Halving

variable {w : ℕ}

/-- **`P₀` preserves the large summand** (the field `inv` of `HomCtx` in the large case of the
proof of `halvingStepF_spec`, for a state `⟨m, gens, sym, eqs⟩` satisfying (21)): if the dichotomy
on the dimensions of the `N₁`-isotypic intersections returns a large summand `i`, the generators of
`P₀` preserve `T ∩ E_i`. -/
theorem large_inv_gen (M : MembershipOracle) (FO : FactorOracle) {Q : Isotypic.Mat w}
    (hQ : Q.PosDef) {m : ℕ} {gens : List (GL (Fin w) ℤ)} {sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)}
    {eqs : List (Vec w)} (hst : StateInv Q ⟨m, gens, sym, eqs⟩) {i : ℕ}
    (heq : pickF w (dimsF FO ((kerGensF M (stabF M (stabF M gens (finsetAct sym)
      (fun a b => decide (a = b)) (lowList m).toFinset).1 conjAct (agreeB (eqsBasis eqs))
      ((kerGensF M gens sym).map rm)).1 (restrictSym (lowList m) (nodup_lowList m) sym)).map rm)
      eqs) = .large i) :
    ∀ g ∈ (stabF M (stabF M gens (finsetAct sym) (fun a b => decide (a = b))
      (lowList m).toFinset).1 conjAct (agreeB (eqsBasis eqs)) ((kerGensF M gens sym).map rm)).1,
      PreservesT (eqsSub (eqs ++ rowsOf (sumMat FO ((kerGensF M (stabF M (stabF M gens
        (finsetAct sym) (fun a b => decide (a = b)) (lowList m).toFinset).1 conjAct
        (agreeB (eqsBasis eqs)) ((kerGensF M gens sym).map rm)).1
        (restrictSym (lowList m) (nodup_lowList m) sym)).map rm) [i]))) (rm g) := by
  classical
  set r₁ := stabF M gens (finsetAct sym) (fun a b => decide (a = b)) (lowList m).toFinset
    with hr₁
  set kg := kerGensF M gens sym with hkgdef
  set r₂ := stabF M r₁.1 conjAct (agreeB (eqsBasis eqs)) (kg.map rm) with hr₂
  set n₁ := kerGensF M r₂.1 (restrictSym (lowList m) (nodup_lowList m) sym) with hn₁def
  have hTb : span ℚ {x | x ∈ eqsBasis eqs} = eqsSub eqs := span_eqsBasis eqs
  have hinvΓ : ∀ g ∈ closureList gens, PreservesT (eqsSub eqs) (rm g) := invariant_closure hst.inv
  have hlt : 2 * w < 3 * finrank ℚ (eqsSub eqs) := hst.lt
  -- `P_s`: the setwise stabilizer of `Ω₁`
  have hact₁ := actSpec_finset gens sym hst.mul
  obtain ⟨hmem₁, -, -⟩ := stabF_isLeftTransversal M hQ hst.iso (x₀ := (lowList m).toFinset) hact₁
  have hiso₁ := stabF_iso M hQ hst.iso (finsetAct sym) (fun a b => decide (a = b))
    (lowList m).toFinset
  have hPs : ∀ g, g ∈ closureList r₁.1 ↔
      g ∈ closureList gens ∧ ∀ x, sym g x ∈ lowList m ↔ x ∈ lowList m := by
    intro g
    rw [hmem₁]
    simp only [finsetAct]
    rw [finset_image_eq_iff]
    simp only [List.mem_toFinset]
  have hPsΓ : closureList r₁.1 ≤ closureList gens := fun g hg => ((hPs g).1 hg).1
  -- `ker σ`
  have hkg := mem_closure_kerGensF M hQ hst.iso sym hst.mul
  have hkgΓ : ∀ c ∈ kg, c ∈ closureList gens := fun c hc =>
    ((hkg c).1 (Subgroup.subset_closure hc)).1
  have hkginv : ∀ c ∈ kg, PreservesT (eqsSub eqs) (rm c) := fun c hc => hinvΓ c (hkgΓ c hc)
  have hkgmats : ∀ X ∈ kg.map rm, PreservesT (eqsSub eqs) X := by
    intro X hX
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hX
    exact hkginv c hc
  -- `P₀ = P_s ∩ C(F)`
  have hinv₁ : ∀ g ∈ r₁.1, PreservesT (eqsSub eqs) (rm g) := fun g hg =>
    hinvΓ g (hPsΓ (Subgroup.subset_closure hg))
  have hiso₂ := stabF_iso M hQ hiso₁ conjAct (agreeB (eqsBasis eqs)) (kg.map rm)
  have hmem₂ := mem_conjStab_iff M hQ hiso₁ hTb hinv₁ hkgmats
  have hP₀Ps : closureList r₂.1 ≤ closureList r₁.1 := fun g hg => ((hmem₂ g).1 hg).1
  have hP₀Γ : closureList r₂.1 ≤ closureList gens := hP₀Ps.trans hPsΓ
  -- `N₁ = ker(P₀ → Sym(Ω₁))`
  have hlowP₀ : ∀ g ∈ closureList r₂.1, ∀ x, sym g x ∈ lowList m ↔ x ∈ lowList m :=
    fun g hg => ((hPs g).1 (hP₀Ps hg)).2
  have hmulP₀ : ∀ g ∈ closureList r₂.1, ∀ h ∈ closureList r₂.1,
      restrictSym (lowList m) (nodup_lowList m) sym (g * h) =
        restrictSym (lowList m) (nodup_lowList m) sym g *
          restrictSym (lowList m) (nodup_lowList m) sym h := fun g hg h hh =>
    restrictSym_mul _ (hst.mul g (hP₀Γ hg) h (hP₀Γ hh)) (hlowP₀ g hg) (hlowP₀ h hh)
  have hn₁ := mem_closure_kerGensF M hQ hiso₂ (restrictSym (lowList m) (nodup_lowList m) sym)
    hmulP₀
  have hiso_n₁ := kerGensF_iso M hQ hiso₂ (restrictSym (lowList m) (nodup_lowList m) sym)
  have hker₁ : ∀ g, g ∈ closureList n₁ ↔
      g ∈ closureList r₂.1 ∧ ∀ x ∈ lowList m, sym g x = x := by
    intro g
    rw [hn₁]
    constructor
    · rintro ⟨hg, h1⟩
      exact ⟨hg, (restrictSym_eq_one_iff _ (hlowP₀ g hg)).1 h1⟩
    · rintro ⟨hg, h1⟩
      exact ⟨hg, (restrictSym_eq_one_iff _ (hlowP₀ g hg)).2 h1⟩
  have hn₁P₀ : ∀ n ∈ n₁, n ∈ closureList r₂.1 := fun n hn =>
    ((hker₁ n).1 (Subgroup.subset_closure hn)).1
  have hn₁inv : ∀ X ∈ n₁.map rm, PreservesT (eqsSub eqs) X := by
    intro X hX
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
    exact hinvΓ n (hP₀Γ (hn₁P₀ n hn))
  obtain ⟨-, e₁, he₁⟩ := semisimple_and_idemData FO hQ hiso_n₁
  -- `P₀` normalizes `N₁`, hence permutes the ambient summands
  have hnormal : ∀ g ∈ closureList r₂.1, ∀ n ∈ n₁, g * n * g⁻¹ ∈ closureList n₁ := by
    intro g hg n hn
    rw [hker₁]
    have hnP₀ := hn₁P₀ n hn
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hnP₀) (Subgroup.inv_mem _ hg), ?_⟩
    exact fix_conj (fun a ha b hb => hst.mul a (hP₀Γ ha) b (hP₀Γ hb)) hg hnP₀
      (hlowP₀ _ (Subgroup.inv_mem _ hg)) ((hker₁ n).1 (Subgroup.subset_closure hn)).2
  have hfinU := finite_units_of hQ hiso_n₁
  have hred₁ := @Isotypic.isReduced_center_genAlg _ (n₁.map rm) _ hfinU.1 hfinU.2
  have hperm : ∀ g ∈ closureList r₂.1, ∃ π : Equiv.Perm (Fin (Isotypic.numSummands FO
      (n₁.map rm))), ∀ i, (ES FO (n₁.map rm) i).map (rm g).mulVecLin =
        ES FO (n₁.map rm) (π i) := fun g hg =>
    Isotypic.exists_perm_isotypicSummand FO hred₁ (glUnits w g)
      (conjBy_mem_genAlg_iff hQ hiso_n₁ (hnormal g hg) (hnormal g⁻¹ (Subgroup.inv_mem _ hg)))
  have hTmap : ∀ g ∈ closureList r₂.1, (eqsSub eqs).map (rm g).mulVecLin = eqsSub eqs :=
    fun g hg => map_eq_of_preservesT (hinvΓ g (hP₀Γ hg)) (hinvΓ _ (Subgroup.inv_mem _ (hP₀Γ hg)))
  -- the dichotomy on the `N₁`-isotypic intersections
  have hsum : ∑ j, finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) j) = finrank ℚ (eqsSub eqs) :=
    (finrank_eq_sum_inf_ES he₁ hn₁inv).symm
  obtain ⟨hlarge, -⟩ := pickF_spec (w := w)
    (fun j => finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) j)) (by rw [hsum]; exact hlt)
  rw [dimsF_eq] at heq
  obtain ⟨hin, hid⟩ := hlarge i heq
  have hT'eq := eqsSub_sumMat_singleton (FO := FO) (mats := n₁.map rm) eqs ⟨i, hin⟩
  intro g hg' v hv
  have hg : g ∈ closureList r₂.1 := Subgroup.subset_closure hg'
  rw [show [i] = [(⟨i, hin⟩ : Fin _).val] from rfl, hT'eq] at hv ⊢
  obtain ⟨π, hπ⟩ := hperm g hg
  have hmap := map_inf_iSup_ES (hTmap g hg) hπ {⟨i, hin⟩}
  simp only [Finset.image_singleton, Finset.mem_singleton, iSup_iSup_eq_left] at hmap
  by_cases hπi : π ⟨i, hin⟩ = ⟨i, hin⟩
  · rw [hπi] at hmap
    rw [← hmap]
    exact Submodule.mem_map_of_mem hv
  · exfalso
    have hd1 : finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) (π ⟨i, hin⟩)) =
        finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩) := by
      rw [← hmap]
      exact (Submodule.equivMapOfInjective _ (injective_rm_mulVecLin g) _).finrank_eq.symm
    have hdisj : Disjoint (eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩)
        (eqsSub eqs ⊓ ES FO (n₁.map rm) (π ⟨i, hin⟩)) :=
      (iSupIndep_inf_ES (eqsSub eqs)).pairwiseDisjoint (Ne.symm hπi)
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq
      (eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩) (eqsSub eqs ⊓ ES FO (n₁.map rm) (π ⟨i, hin⟩))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h3
    have h4 := Submodule.finrank_mono (sup_le (inf_le_left :
      eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩ ≤ eqsSub eqs) (inf_le_left :
      eqsSub eqs ⊓ ES FO (n₁.map rm) (π ⟨i, hin⟩) ≤ eqsSub eqs))
    have hTw : finrank ℚ (eqsSub eqs) ≤ w := (Submodule.finrank_le _).trans (by simp)
    have : 2 * w < 3 * finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩) := hid
    omega

end Large

section LargeD

variable {d : ℕ}

/-- **`P₀` preserves the large summand**, on first-order states (`large_inv_gen` for
`D.toHState s₀`, through `frontF`). -/
theorem large_inv (M : MembershipOracle) (FO : FactorOracle) {s₀ : SymAct d} {Q : Mat d}
    (hQ : Q.PosDef) {D : HData d} (hinv : StateInv Q (D.toHState s₀)) {i : ℕ}
    (heq : pickF d (dimsF FO (frontF M s₀ D).2.2 D.eqs) = .large i) :
    ∀ g ∈ (frontF M s₀ D).2.1.1,
      PreservesT (eqsSub (D.eqs ++ rowsOf (sumMat FO (frontF M s₀ D).2.2 [i]))) (rm g) :=
  large_inv_gen M FO hQ hinv heq

/-- The span of a basis of `T'` is preserved by the generators of `P₀`, in the large case. -/
theorem large_inv_span (M : MembershipOracle) (FO : FactorOracle) {s₀ : SymAct d} {Q : Mat d}
    (hQ : Q.PosDef) {D : HData d} (hinv : StateInv Q (D.toHState s₀)) {i : ℕ}
    (heq : pickF d (dimsF FO (frontF M s₀ D).2.2 D.eqs) = .large i) :
    ∀ g ∈ (frontF M s₀ D).2.1.1, ∀ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis
      (D.eqs ++ rowsOf (sumMat FO (frontF M s₀ D).2.2 [i]))},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ eqsBasis
        (D.eqs ++ rowsOf (sumMat FO (frontF M s₀ D).2.2 [i]))} := by
  intro g hg v hv
  rw [span_eqsBasis] at hv ⊢
  exact large_inv M FO hQ hinv heq g hg v hv

/-- **The conjugation stabilizer lies in the group**: for isometric generators of a positive
definite form whose action preserves the span of `Tb`, `⟨(stabF M gens conjAct (agreeB Tb) Xs).1⟩
≤ ⟨gens⟩`. -/
theorem stabF_conj_le (M : MembershipOracle) {Q : Mat d} (hQ : Q.PosDef)
    {gens : List (GL (Fin d) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) {Tb : List (Vec d)}
    (hT : ∀ g ∈ gens, ∀ v ∈ Submodule.span ℚ {x | x ∈ Tb},
      rm g *ᵥ v ∈ Submodule.span ℚ {x | x ∈ Tb}) (Xs : List (Mat d)) :
    closureList (stabF M gens conjAct (agreeB Tb) Xs).1 ≤ closureList gens := fun g hg =>
  (((stabF_isLeftTransversal M hQ hgens (x₀ := Xs) (actSpec_conj gens Tb hT)).1 g).1 hg).1

end LargeD

/-! ### The register file -/

namespace StepW

variable {M : MembershipOracle} {OL : SimpleQuotientRepOracle} {FO : FactorOracle}

/-- The size of the bank of the called programs. -/
def bk (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO) : ℕ :=
  HalvingToolsW.StabFinsetW.sb MC + HalvingToolsW.StabConjW.sb MC + MC.r + SymW.kR MC CQ +
    CF.r + HalvingToolsW.StabVecSpanW.sb MC + 1000

/-- The number of registers beyond the nineteen role registers: the own registers are
`0, …, 95`, the bank starts at `96`. -/
def nn (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO) : ℕ :=
  bk MC CQ CF + 77

/-- The bank: register `j` of a called program is register `96 + j`. -/
def bank (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO) {k : ℕ}
    (h : k ≤ bk MC CQ CF) (j : Fin k) : Fin (nn MC CQ CF + 19) :=
  ⟨96 + j.val, by unfold nn; have := j.2; omega⟩

/-- The bank is injective. -/
theorem bank_injective (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (CF : FactorCode FO) {k : ℕ} (h : k ≤ bk MC CQ CF) : (bank MC CQ CF h).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 95`. -/
theorem bank_ne (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    {k : ℕ} (h : k ≤ bk MC CQ CF) (j : Fin k) (i : Fin (nn MC CQ CF + 19)) (hi : i.val < 96) :
    bank MC CQ CF h j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

section Fit

variable (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)

/-- `FinsetLowW` fits the bank. -/
theorem hFL : 11 ≤ bk MC CQ CF := by unfold bk; omega
/-- `StabFinsetW` fits the bank. -/
theorem hSF : HalvingToolsW.StabFinsetW.sb MC + 22 ≤ bk MC CQ CF := by unfold bk; omega
/-- `KerGensW` fits the bank. -/
theorem hKG : MC.r + 249 ≤ bk MC CQ CF := by unfold bk; omega
/-- `RmListW` fits the bank. -/
theorem hRM : 30 ≤ bk MC CQ CF := by unfold bk; omega
/-- `EqsBasisW` fits the bank. -/
theorem hEB : 132 ≤ bk MC CQ CF := by unfold bk; omega
/-- `GLPairsOfW` fits the bank. -/
theorem hGP : 178 ≤ bk MC CQ CF := by unfold bk; omega
/-- `StabConjW` fits the bank. -/
theorem hSC : HalvingToolsW.StabConjW.sb MC + 23 ≤ bk MC CQ CF := by unfold bk; omega
/-- `ChainExtW` fits the bank. -/
theorem hCE : 10 ≤ bk MC CQ CF := by unfold bk; omega
/-- `SymListW` fits the bank. -/
theorem hSL : 32 + (32 + SymW.kR MC CQ) ≤ bk MC CQ CF := by unfold bk; omega
/-- `CentBasisW` fits the bank. -/
theorem hCB : 145 ≤ bk MC CQ CF := by unfold bk; omega
/-- `IsoAlgBasisW` fits the bank. -/
theorem hAB : 177 ≤ bk MC CQ CF := by unfold bk; omega
/-- `ResRankW` fits the bank. -/
theorem hRR : 149 ≤ bk MC CQ CF := by unfold bk; omega
/-- `ProdTransW` fits the bank. -/
theorem hPT : 101 ≤ bk MC CQ CF := by unfold bk; omega
/-- `SummandW` fits the bank. -/
theorem hSU : 32 + SummandW.bkSize CF ≤ bk MC CQ CF := by unfold bk SummandW.bkSize; omega
/-- `BalTailW` fits the bank. -/
theorem hBT : 32 + BalTailW.bk MC ≤ bk MC CQ CF := by unfold bk BalTailW.bk; omega

end Fit

section Regs

variable {MC : MembershipCode M} {CQ : SimpleQuotientRepCode OL} {CF : FactorCode FO}

/-! #### The role registers (`SR.*`) -/

/-- The degree of the action. -/
abbrev m : Fin (nn MC CQ CF + 19) := ⟨0, by omega⟩
/-- The generators (`GLListAt`). -/
abbrev pgl : Fin (nn MC CQ CF + 19) := ⟨1, by omega⟩
/-- The generators with inverses (`GLPairListAt`). -/
abbrev pgp : Fin (nn MC CQ CF + 19) := ⟨2, by omega⟩
/-- The symbol permutations of the generators (`PermListAt`). -/
abbrev pperm : Fin (nn MC CQ CF + 19) := ⟨3, by omega⟩
/-- The chain (`WordsAt`). -/
abbrev pbits : Fin (nn MC CQ CF + 19) := ⟨4, by omega⟩
/-- The length of the chain. -/
abbrev nbits : Fin (nn MC CQ CF + 19) := ⟨5, by omega⟩
/-- The equations of `T` (`VecListAt`). -/
abbrev peqs : Fin (nn MC CQ CF + 19) := ⟨6, by omega⟩
/-- The socle factors of Lemma 10. -/
abbrev pT : Fin (nn MC CQ CF + 19) := ⟨7, by omega⟩
/-- The radical generators of Lemma 10. -/
abbrev pR : Fin (nn MC CQ CF + 19) := ⟨8, by omega⟩
/-- The indices `I_B` of Lemma 10. -/
abbrev pB : Fin (nn MC CQ CF + 19) := ⟨9, by omega⟩
/-- The number of indices `I_B`. -/
abbrev nB : Fin (nn MC CQ CF + 19) := ⟨10, by omega⟩
/-- The dimension `d`. -/
abbrev dd : Fin (nn MC CQ CF + 19) := ⟨11, by omega⟩
/-- `radix w`. -/
abbrev beta : Fin (nn MC CQ CF + 19) := ⟨12, by omega⟩
/-- `w / 2`. -/
abbrev half : Fin (nn MC CQ CF + 19) := ⟨13, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (nn MC CQ CF + 19) := ⟨14, by omega⟩
/-- Output: the tag of the outcome. -/
abbrev tag : Fin (nn MC CQ CF + 19) := ⟨15, by omega⟩
/-- Output: the generators of `H`. -/
abbrev oH : Fin (nn MC CQ CF + 19) := ⟨16, by omega⟩
/-- Output: the transversal. -/
abbrev oT : Fin (nn MC CQ CF + 19) := ⟨17, by omega⟩
/-- Output: the basis of `S`. -/
abbrev oS : Fin (nn MC CQ CF + 19) := ⟨18, by omega⟩

/-! #### Scratch registers -/

/-- Constant one. -/
abbrev one : Fin (nn MC CQ CF + 19) := ⟨19, by unfold nn; omega⟩
/-- Constant two. -/
abbrev two : Fin (nn MC CQ CF + 19) := ⟨20, by unfold nn; omega⟩
/-- Constant zero. -/
abbrev zero : Fin (nn MC CQ CF + 19) := ⟨21, by unfold nn; omega⟩
/-- The set `Ω₁` (`FinsetAt`). -/
abbrev pS1 : Fin (nn MC CQ CF + 19) := ⟨22, by unfold nn; omega⟩
/-- `r₁.1`, the generators of `P_s` (`GLListAt`). -/
abbrev pr1a : Fin (nn MC CQ CF + 19) := ⟨23, by unfold nn; omega⟩
/-- `r₁.2`, the transversal of `P_s` (`GLListAt`). -/
abbrev pt1 : Fin (nn MC CQ CF + 19) := ⟨24, by unfold nn; omega⟩
/-- The generators of `ker σ` (`GLListAt`). -/
abbrev pkg : Fin (nn MC CQ CF + 19) := ⟨25, by unfold nn; omega⟩
/-- Their matrices (`IsoMat.MatListAt`). -/
abbrev pkgm : Fin (nn MC CQ CF + 19) := ⟨26, by unfold nn; omega⟩
/-- The basis of `T` (`VecListAt`). -/
abbrev pTb : Fin (nn MC CQ CF + 19) := ⟨27, by unfold nn; omega⟩
/-- `r₁.1` with inverses (`GLPairListAt`). -/
abbrev pr1p : Fin (nn MC CQ CF + 19) := ⟨28, by unfold nn; omega⟩
/-- `r₂.1`, the generators of `P₀` (`GLListAt`). -/
abbrev pg2 : Fin (nn MC CQ CF + 19) := ⟨29, by unfold nn; omega⟩
/-- `r₂.2`, the transversal of `P₀` (`GLListAt`). -/
abbrev pt2 : Fin (nn MC CQ CF + 19) := ⟨30, by unfold nn; omega⟩
/-- The chain extended by `true` (`WordsAt`). -/
abbrev pchT : Fin (nn MC CQ CF + 19) := ⟨31, by unfold nn; omega⟩
/-- The permutations of `r₂.1` on `Ω₁` (`PermListAt`). -/
abbrev psymT : Fin (nn MC CQ CF + 19) := ⟨32, by unfold nn; omega⟩
/-- `m / 2`. -/
abbrev mh : Fin (nn MC CQ CF + 19) := ⟨33, by unfold nn; omega⟩
/-- The generators of `N₁` (`GLListAt`). -/
abbrev pn1 : Fin (nn MC CQ CF + 19) := ⟨34, by unfold nn; omega⟩
/-- Their matrices `mats₁` (`IsoMat.MatListAt`). -/
abbrev pmats : Fin (nn MC CQ CF + 19) := ⟨35, by unfold nn; omega⟩
/-- `r₂.1` with inverses (`GLPairListAt`). -/
abbrev pg2p : Fin (nn MC CQ CF + 19) := ⟨36, by unfold nn; omega⟩
/-- The flag of the summand. -/
abbrev stag : Fin (nn MC CQ CF + 19) := ⟨40, by unfold nn; omega⟩
/-- The list of the summand (`VecListAt`). -/
abbrev psum : Fin (nn MC CQ CF + 19) := ⟨41, by unfold nn; omega⟩
/-- `r₁.2` with inverses (`GLPairListAt`). -/
abbrev pt1p : Fin (nn MC CQ CF + 19) := ⟨42, by unfold nn; omega⟩
/-- `r₂.2` with inverses (`GLPairListAt`). -/
abbrev pt2p : Fin (nn MC CQ CF + 19) := ⟨43, by unfold nn; omega⟩
/-- The transversal `prodTransversal r₁.2 r₂.2` (`GLPairListAt`). -/
abbrev ptr : Fin (nn MC CQ CF + 19) := ⟨44, by unfold nn; omega⟩
/-- The basis `Tb'` of `T'` (`VecListAt`). -/
abbrev pTb2 : Fin (nn MC CQ CF + 19) := ⟨50, by unfold nn; omega⟩
/-- The basis `Bb` of `End_A(T')` (`IsoMat.MatListAt`). -/
abbrev pBb : Fin (nn MC CQ CF + 19) := ⟨51, by unfold nn; omega⟩
/-- The basis of the algebra `A` (`IsoMat.MatListAt`). -/
abbrev pAb : Fin (nn MC CQ CF + 19) := ⟨52, by unfold nn; omega⟩
/-- `resRank Tb' (algBasis mats₁)`. -/
abbrev rk1 : Fin (nn MC CQ CF + 19) := ⟨53, by unfold nn; omega⟩
/-- `resRank Tb' Bb`. -/
abbrev rk2 : Fin (nn MC CQ CF + 19) := ⟨54, by unfold nn; omega⟩
/-- `r₃.1` (`GLListAt`). -/
abbrev pr3a : Fin (nn MC CQ CF + 19) := ⟨56, by unfold nn; omega⟩
/-- `r₃.2` (`GLListAt`). -/
abbrev pr3b : Fin (nn MC CQ CF + 19) := ⟨57, by unfold nn; omega⟩
/-- `r₃.1` with inverses (`GLPairListAt`). -/
abbrev pr3p : Fin (nn MC CQ CF + 19) := ⟨58, by unfold nn; omega⟩
/-- The permutations of `r₃.1` (`PermListAt`). -/
abbrev psym3 : Fin (nn MC CQ CF + 19) := ⟨59, by unfold nn; omega⟩
/-- `r₃.2` with inverses (`GLPairListAt`). -/
abbrev pr3bp : Fin (nn MC CQ CF + 19) := ⟨60, by unfold nn; omega⟩
/-- The chain extended by `false` (`WordsAt`). -/
abbrev pchF : Fin (nn MC CQ CF + 19) := ⟨61, by unfold nn; omega⟩
/-- `m - m / 2`. -/
abbrev mh2 : Fin (nn MC CQ CF + 19) := ⟨62, by unfold nn; omega⟩
/-- The generators of `N₂` (`GLListAt`). -/
abbrev pn2 : Fin (nn MC CQ CF + 19) := ⟨63, by unfold nn; omega⟩
/-- Their matrices (`IsoMat.MatListAt`). -/
abbrev pn2m : Fin (nn MC CQ CF + 19) := ⟨64, by unfold nn; omega⟩
/-- `r₄.1` (`GLListAt`). -/
abbrev pr4a : Fin (nn MC CQ CF + 19) := ⟨65, by unfold nn; omega⟩
/-- `r₄.2` (`GLListAt`). -/
abbrev pr4b : Fin (nn MC CQ CF + 19) := ⟨66, by unfold nn; omega⟩
/-- The permutations of `r₄.1` (`PermListAt`). -/
abbrev psym4 : Fin (nn MC CQ CF + 19) := ⟨67, by unfold nn; omega⟩
/-- The generators of `N₂ ∩ P₂` (`GLListAt`). -/
abbrev pn2b : Fin (nn MC CQ CF + 19) := ⟨68, by unfold nn; omega⟩
/-- Their matrices `mats₂` (`IsoMat.MatListAt`). -/
abbrev pmats2 : Fin (nn MC CQ CF + 19) := ⟨69, by unfold nn; omega⟩
/-- `r₄.2` with inverses (`GLPairListAt`). -/
abbrev pr4bp : Fin (nn MC CQ CF + 19) := ⟨70, by unfold nn; omega⟩
/-- The product `prodTransversal r₃.2 r₄.2` (`GLPairListAt`). -/
abbrev pp : Fin (nn MC CQ CF + 19) := ⟨71, by unfold nn; omega⟩
/-- The flag of the second summand. -/
abbrev stag2 : Fin (nn MC CQ CF + 19) := ⟨72, by unfold nn; omega⟩
/-- The list of the second summand (`VecListAt`). -/
abbrev psum2 : Fin (nn MC CQ CF + 19) := ⟨73, by unfold nn; omega⟩
/-- `r₄.1` with inverses (`GLPairListAt`). -/
abbrev pr4p : Fin (nn MC CQ CF + 19) := ⟨74, by unfold nn; omega⟩

end Regs

/-- The own registers outside `W` keep their values. -/
def Keeps (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    (x y : Data (nn MC CQ CF + 19)) (W : List (Fin (nn MC CQ CF + 19))) : Prop :=
  ∀ i : Fin (nn MC CQ CF + 19), i.val < 96 → i ∉ W → y.regs i = x.regs i

end StepW

end SingleExponentialLIP.WordRAM.Lemma16W
