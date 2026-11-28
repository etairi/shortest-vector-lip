import SingleExponentialLIP.Cost.Lemma16Time3
import SingleExponentialLIP.WordRAM.Linear.Lemma16WStepFinal

/-!
# Lemma 16 on the word RAM: the sizes inside a halving step (Level F)

The instruction bound `StepW.stepTime` of the halving-step code of Lemma 16 (Lemma 14 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, Section 5.1;
`WordRAM/Linear/Lemma16WStep8.lean`) is charged at the actual intermediate values of the step: orbit
lengths of the stabilizer searches, numbers of generators of stabilizers, kernels and pointwise
stabilizers, the bit lengths of the equations and of the bases of `T`, of the algebra
`A = ℚ[N₁]` and of `B = End_A(T)`, and the parameters of Lemma 15's summand computation. This file
bounds them at Level F, uniformly in the dimension `d` and the bit length of the Gram matrix. No
numbered statement of the paper is proved here.

## Main results

* Orbit searches: `one_le_length_stabF_snd` (every orbit list contains the start point),
  `length_orbit_eq_stabF` (the encoded orbit list is the transversal of `stabF`),
  `length_stabF_fst_le`, `length_kerGensF_le` (pruned lists of isometries: at most `2 d²`),
  `length_stabGensAt_combined_le` (pointwise stabilizers in the combined action on `3^d + k ≤
  3^d + 17 d` points: at most `(3^d + 17 d)²` generators, `HalvingToolsW.length_stabGensAt_le`).
* `ht_le_ratBits`, `ratBits_eqsBasis_le_of_bits` (kernel bases from bit bounds).
* `length_algBasis_le`, `matsBits_algBasis_le` (the algebra basis: at most `d²` words of length at
  most `d² + 1`, entries of at most `wordBits d 1 N (d² + 1) + 2` bits for integral generators with
  entries at most `N`).
* `length_centBasis_le`, `matsBits_centBasis_le` (the basis of `End_A(T)`: at most `d²` matrices
  with entries of at most `2 bsS1 (d²) (centBits d β)` bits, from the coefficient rows of
  `centEqs`).
* Lemma 15's summand parameters for integral generators with entries at most `2^I`
  (`summandParams_le`): the denominator `cenDen ≤ 2^{bsK1 d I}`, the numerators
  `zNum ≤ 2^{bsZ1 d I}`, the number of factors `≤ d`, the cited factoring bound
  `facBound ≤ citedPolyBound c (facSize d I)`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16Time

open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer Lemma16W
  PointFilterW.Heights

variable {d : ℕ}

/-! ### Orbit searches and pruned lists -/

/-- **Every orbit list contains the start point**, so the transversal of `stabF` is nonempty. -/
theorem one_le_length_stabF_snd (M : MembershipOracle) (gens : List (GL (Fin d) ℤ)) {X : Type*}
    (act : GL (Fin d) ℤ → X → X) (r : X → X → Bool) (x₀ : X) :
    1 ≤ (stabF M gens act r x₀).2.length := by
  obtain ⟨l, hl⟩ := actOrbit_eq_cons (subAct gens act) r (subGens gens) x₀ (orbitFuel d)
  show 1 ≤ ((actOrbit (subAct gens act) r (subGens gens) x₀ (orbitFuel d)).map
    fun e => SLP.eval gens e.2).length
  rw [List.length_map, hl, List.length_cons]
  omega

/-- **The encoded orbit list is the transversal of `stabF`** (`stabF_snd_enc`). -/
theorem length_orbit_eq_stabF (M : MembershipOracle) (gens : List (GL (Fin d) ℤ)) {X : Type*}
    (act : GL (Fin d) ℤ → X → X) (r : X → X → Bool) (x₀ : X) :
    (actOrbit (HalvingToolsW.encAct gens act (N := gens.length)) r
        (HalvingToolsW.encGens gens.length) x₀ (orbitFuel d)).length =
      (stabF M gens act r x₀).2.length := by
  rw [HalvingToolsW.stabF_snd_enc, List.length_map]

/-- **The generators of a stabilizer of isometries** (a pruned list, Lemma 8): at most `2 d²`. -/
theorem length_stabF_fst_le (M : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {gens : List (GL (Fin d) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) {X : Type*}
    (act : GL (Fin d) ℤ → X → X) (r : X → X → Bool) (x₀ : X) :
    (stabF M gens act r x₀).1.length ≤ 2 * (d * d) :=
  (answerHt_length_matPrune_le M hQ _ (stabF_iso M hQ hgens act r x₀)).trans
    (log_three_pow_sq_le d)

/-- **The generators of a kernel of isometries** (a pruned list, Lemma 8): at most `2 d²`. -/
theorem length_kerGensF_le (M : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {gens : List (GL (Fin d) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) {k : ℕ}
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin k)) : (kerGensF M gens α).length ≤ 2 * (d * d) :=
  (answerHt_length_matPrune_le M hQ _ (kerGensF_iso M hQ hgens α)).trans (log_three_pow_sq_le d)

/-- The generators of the pointwise stabilizer in the combined action on `3^d + k` points, for at
most `17 d` symbols: at most `(3^d + 17 d)²`. -/
theorem length_stabGensAt_combined_le (M : MembershipOracle) (S : List (GL (Fin d) ℤ)) {k : ℕ}
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin k)) (pts : List (Fin (3 ^ d + k))) (hk : k ≤ 17 * d) :
    (RadicalRemoval.stabGensAt M S (combinedPermFun α) pts).length ≤
      (3 ^ d + 17 * d) * (3 ^ d + 17 * d) :=
  (HalvingToolsW.length_stabGensAt_le M S _ pts).trans (Nat.mul_le_mul (by omega) (by omega))

/-- A factor of a product of positive numbers is at most the product. -/
theorem left_le_of_mul_le {a b T : ℕ} (hb : 1 ≤ b) (h : a * b ≤ T) : a ≤ T :=
  (Nat.le_mul_of_pos_right a hb).trans h

/-- A factor of a product of positive numbers is at most the product. -/
theorem right_le_of_mul_le {a b T : ℕ} (ha : 1 ≤ a) (h : a * b ≤ T) : b ≤ T :=
  (Nat.le_mul_of_pos_left b ha).trans h

/-! ### Heights and bits -/

/-- **The height is at most the bit length**: `ht q ≤ ratBits q`. -/
theorem ht_le_ratBits (q : ℚ) : ht q ≤ ratBits q := by
  rw [ht_le_iff]
  have h₁ : q.num.natAbs < 2 ^ (Nat.log 2 q.num.natAbs + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h₂ : q.den < 2 ^ (Nat.log 2 q.den + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h₃ : 1 ≤ 2 ^ (Nat.log 2 q.num.natAbs + 1) := Nat.one_le_two_pow
  have h₄ : 1 ≤ 2 ^ (Nat.log 2 q.den + 1) := Nat.one_le_two_pow
  have h₅ : 2 ≤ 2 ^ (Nat.log 2 q.num.natAbs + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Nat.log 2 q.num.natAbs + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₆ : 2 ≤ 2 ^ (Nat.log 2 q.den + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Nat.log 2 q.den + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ ratBits q = 2 ^ (Nat.log 2 q.num.natAbs + 1) * 2 ^ (Nat.log 2 q.den + 1) := by
    rw [ratBits, ← pow_add]
  rw [e]
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

/-- **Kernel bases from bit bounds**: for equations with entries of at most `β` bits, the kernel
basis has entries of at most `2 bsS1 d β` bits (`ht_eqsBasis_le`, `ht_le_ratBits`). -/
theorem ratBits_eqsBasis_le_of_bits {eqs : List (Vec d)} {β : ℕ}
    (h : ∀ v ∈ eqs, ∀ i, ratBits (v i) ≤ β) :
    ∀ s ∈ eqsBasis eqs, ∀ i, ratBits (s i) ≤ 2 * BSBounds.bsS1 d β := fun s hs i =>
  (GramRealizeW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2
    (BSBounds.ht_eqsBasis_le (fun v hv j => (ht_le_ratBits _).trans (h v hv j)) s hs i))

/-! ### The algebra basis `A = ℚ[mats]` -/

/-- **The algebra basis has at most `d²` elements** (a free list in `M_d(ℚ)`). -/
theorem length_algBasis_le (mats : List (Mat d)) : (algBasis mats).length ≤ d * d :=
  IsoAlg.length_le_of_free (IsoAlg.free_algBasis mats)

/-- An integer with absolute value at most `2^b` has at most `b + 2` bits. -/
theorem ratBits_intCast_le_of_le_two_pow {z : ℤ} {b : ℕ} (h : z.natAbs ≤ 2 ^ b) :
    ratBits (z : ℚ) ≤ b + 2 := by
  have hl : Nat.log 2 z.natAbs ≤ b := by
    rcases Nat.eq_zero_or_pos z.natAbs with h0 | h0
    · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
    · exact (Nat.log_mono_right h).trans (by rw [Nat.log_pow (by norm_num)])
  unfold ratBits
  simp only [Rat.num_intCast, Rat.den_intCast, Nat.log_one_right]
  omega

/-- **The entries of the algebra basis** of integral matrices with entries at most `N`: at most
`wordBits d 1 N (d² + 1) + 2` bits (words of length at most `d² + 1`, `IsWord.scaled`). -/
theorem matsBits_algBasis_le {mats : List (Mat d)} {N : ℕ}
    (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 N) :
    Lemma16W.matsBits (algBasis mats) ≤ IsoAlg.wordBits d 1 N (d * d + 1) + 2 := by
  refine PointFilterClosed.lmax_le_of fun a ha => ?_
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ha
  have hs := (IsoAlg.words_algBasis mats A hA).scaled one_pos hint
  rw [one_pow] at hs
  refine PointFilterClosed.matBits_le_of fun i j => ?_
  obtain ⟨z, hz, hzN⟩ := hs i j
  have hz' : A i j = (z : ℚ) := by
    rw [← hz]
    push_cast
    ring
  rw [hz']
  exact ratBits_intCast_le_of_le_two_pow (hzN.trans (IsoAlg.wordBound_le _ _ _ _))

/-! ### The basis of `B = End_A(T)` -/

/-- **The basis of `End_A(T)` has at most `d²` elements** (a kernel basis in `ℚ^{d²}`). -/
theorem length_centBasis_le (eqs Tb : List (Vec d)) (mats : List (Mat d)) :
    (centBasis eqs Tb mats).length ≤ d * d := by
  have h := congrArg List.length (HalvingToolsW.map_flat_centBasis eqs Tb mats)
  rw [List.length_map] at h
  rw [h]
  exact length_eqsBasis_le _

/-- **The entries of the basis of `End_A(T)`**: for equations, basis vectors and matrices with
entries of at most `β` bits, at most `2 bsS1 (d²) (centBits d β)` bits (the kernel basis of the
coefficient rows of `centEqs`, `ratBits_centRows`). -/
theorem matsBits_centBasis_le {eqs Tb : List (Vec d)} {mats : List (Mat d)} {β : ℕ}
    (heb : ∀ r ∈ eqs, ∀ j, ratBits (r j) ≤ β) (hTb : ∀ t ∈ Tb, ∀ j, ratBits (t j) ≤ β)
    (hMb : ∀ n ∈ mats, ∀ i j, ratBits (n i j) ≤ β) :
    Lemma16W.matsBits (centBasis eqs Tb mats) ≤
      2 * BSBounds.bsS1 (d * d) (HalvingToolsW.centBits d β) := by
  have hrows := HalvingToolsW.ratBits_centRows (w := 2) le_rfl heb hTb hMb
  have hker := ratBits_eqsBasis_le_of_bits hrows
  refine PointFilterClosed.lmax_le_of fun a ha => ?_
  obtain ⟨X, hX, rfl⟩ := List.mem_map.1 ha
  refine PointFilterClosed.matBits_le_of fun i j => ?_
  have hmem : flatEquiv d X ∈ eqsBasis ((centEqs eqs Tb mats).map HalvingToolsW.coefRow) := by
    rw [← HalvingToolsW.map_flat_centBasis]
    exact List.mem_map_of_mem hX
  have := hker _ hmem (finProdFinEquiv (i, j))
  have e : flatEquiv d X (finProdFinEquiv (i, j)) = X i j := by
    show X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = X i j
    rw [Equiv.symm_apply_apply]
  rw [e] at this
  exact this

/-! ### Lemma 15's summand parameters -/

/-- The size bound of the integer minimal polynomial of the center generator, for integral
generators with entries at most `2^I`: `(d + 1) ((d + 2) bsK2 d I + 2)`. -/
def facSize (d I : ℕ) : ℕ := (d + 1) * ((d + 2) * BSBounds.bsK2 d I + 2)

/-- **The integer minimal polynomial of the center generator** has size at most `facSize d I`
(`centerGen_bounds`, `pow_bounds`, `minpolyCoeffs_bounds`, `natAbs_minpolyZ_le`). -/
theorem intListSize_minpolyZ_le {mats : List (Mat d)} {I : ℕ}
    (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 (2 ^ I)) :
    intListSize (minpolyZ (centerGen mats)) ≤ facSize d I := by
  obtain ⟨hD, hDK, hNZ⟩ := BSBounds.centerGen_bounds mats hint
  have hz := IsoSum.centerGen_scaled mats one_pos hint
  have hpow := BSBounds.pow_bounds hD hz hDK hNZ
  have hK := BSBounds.minpolyCoeffs_bounds hpow
  have hx := (BSBounds.natAbs_minpolyZ_le hK).1
  have hlen := BSBounds.length_minpolyZ (centerGen mats)
  set K := BSBounds.sebExp (d + 1) ((d + 2) * (d * (BSBounds.bsK1 d I + BSBounds.bsZ1 d I + d + 1)))
    with hKdef
  have hK2 : K = BSBounds.bsK2 d I := by
    rw [hKdef]
    unfold BSBounds.bsK2 BSBounds.bsB1
    rfl
  have hbit : ∀ y ∈ (minpolyZ (centerGen mats)).map intBitSize, y ≤ (d + 2) * K + 1 := by
    intro y hy
    obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hy
    have h₁ := hx x hxm
    unfold intBitSize
    have h₂ : Nat.log 2 x.natAbs ≤ (d + 2) * K := by
      rcases Nat.eq_zero_or_pos x.natAbs with h0 | h0
      · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
      · exact (Nat.log_mono_right h₁).trans (by rw [Nat.log_pow (by norm_num)])
    omega
  have hsum := List.sum_le_length_nsmul ((minpolyZ (centerGen mats)).map intBitSize)
    ((d + 2) * K + 1) hbit
  rw [List.length_map, smul_eq_mul] at hsum
  unfold intListSize facSize
  rw [← hK2]
  have h3 : (minpolyZ (centerGen mats)).length * ((d + 2) * K + 1) ≤
      (d + 1) * ((d + 2) * K + 1) := Nat.mul_le_mul_right _ hlen
  have e : (d + 1) * ((d + 2) * K + 2) = (d + 1) * ((d + 2) * K + 1) + (d + 1) := by ring
  omega

/-- **The parameters of Lemma 15's summand computation** for integral generators with entries at
most `2^I` (Level F): the number of generators of the center basis, the denominator and numerators
of the center generator, the number of factors of its minimal polynomial and the cited factoring
bound. -/
theorem summandParams_le (FO : FactorOracle) {d : ℕ} (CF : FactorCode FO) {mats : List (Mat d)}
    {I : ℕ} (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 (2 ^ I)) :
    (centerBasis mats).length ≤ d * d ∧ IsoSum.cenDen mats 1 ≤ 2 ^ BSBounds.bsK1 d I ∧
      IsoSum.zNum mats 1 (2 ^ I) ≤ 2 ^ BSBounds.bsZ1 d I ∧
      (minpolyFactors FO (centerGen mats)).length ≤ d ∧
      IsotypicW.facBound CF mats ≤ citedPolyBound CF.c (facSize d I) := by
  obtain ⟨-, hDK, hNZ⟩ := BSBounds.centerGen_bounds mats hint
  exact ⟨BSBounds.length_centerBasis_le mats, hDK.le, hNZ, numSummands_le FO mats,
    citedPolyBound_mono le_rfl (intListSize_minpolyZ_le hint)⟩

end SingleExponentialLIP.WordRAM.Lemma16Time
