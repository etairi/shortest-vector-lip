import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd
import ShortestVectorLIPWithCFSG.Degree.Classical.Symplectic

/-!
# Degree bounds for the orthogonal catalog groups `B r q` (`q` odd) and `D r q` (M10 data plan §4)

Work package D2 (classical part), orthogonal models, and the assembled type-`B`, `C`, `D` results.
TauCeti's catalog groups `B r q = Ω_{2r+1}(q)` (`q` odd, `r ≥ 3`) and `D r q = PΩ⁺_{2r}(q)`
(`r ≥ 4`) are isomorphic to CFSG's projective orthogonal groups
`StatedProj (StatedOmega (StatedQuadOdd r K))` and `StatedProj (StatedOmega (StatedQuadPlus r K))`
(`CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd`,
`CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid`; the bridges of
`CFSGCorollary.twoGenerated_B`, `twoGenerated_D`), where `StatedOmega Q` is the commutator
subgroup of the isometry group of `Q`. This is definitionally the group
`⁅isometrySubgroup Q, isometrySubgroup Q⁆` of `Groups/Degree/Classical/Siegel.lean`
(`statedOmega_quadOdd_eq`, `statedOmega_quadPlus_eq`), which contains every Siegel transformation
(`siegelX_mem_omega_odd`, …: they are commutators of Siegel transformations). So the type-`D`
Heisenberg bound `q ^ (2 r − 4)` of `siegel_pow_le_finrank_of_cover` applies; the Schur multiplier
(`CFSG.LieType.Steinberg.CentralExt.GriessClassical.pomegaOdd_row`, `pomegaPlus_row`) is prime to
`p` except for `O₇(3)` (multiplier `6`) and `O⁺₈(2)` (multiplier `2²`).

The root data of CFSGCorollary for these families (`SpinOdd.exists_steinbergData`,
`SpinPlus.exists_steinbergData`) lives on the spin groups; the argument here uses their images,
the explicit Siegel matrices in `Ω`, directly.

## Main results

* `degreeBound_statedProj_omegaOdd`, `degreeBound_statedProj_omegaPlus`: `DegreeBound` with bound
  `q ^ (2 (m + 1))` for rank `m + 3` (not `O₇(3)`, resp. not `O⁺₈(2)`).
* `degreeBound_typeB_odd`, `degreeBound_typeB` (all four cases of `degB`),
  **`degreeBound_typeB_all`**: `DegreeBound (B r q) (degB r q p e)` for every valid index other than
  `Sp₆(2)` and `O₇(3)`; **`degreeBound_typeD_all`**: `DegreeBound (D r q) (degD r q)` for every
  valid index other than `O⁺₈(2)`.
* Covers of order prime to `p` for every index: `le_finrank_typeB_odd_of_coprime_ker`,
  `le_finrank_typeB_of_coprime_ker` (`r ≥ 3`, both parities), `le_finrank_typeD_of_coprime_ker`;
  the special rows of plan §5: `le_finrank_typeB_three_three_of_coprime_ker` (`O₇(3)`, kernel prime
  to `3`: `9 ≤ dim W`) and `le_finrank_typeD_four_two_of_odd_ker` (`O⁺₈(2)`, odd kernel:
  `16 ≤ dim W`). The covers with `3 ∣ |Z|`, resp. `2 ∣ |Z|`, are left to the special-group package.

## References

* `docs/notes/M10-data-plan.md`, §3, §4 (rows `B_r` q odd, `D_r`), §5 (rows `O₇(3)`, `O⁺₈(2)`).
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Open CFSG.RankThree.PerfectCover CFSG.Blueprint.Multiplier

section Omega

variable {K : Type} [Field K]

/-- CFSG's `Ω` of the split form is the commutator subgroup of its isometry group. -/
theorem statedOmega_quadPlus_eq (n : ℕ) :
    StatedOmega (StatedQuadPlus n K) =
      ⁅isometrySubgroup (quadFormPlus n K), isometrySubgroup (quadFormPlus n K)⁆ :=
  rfl

/-- CFSG's `Ω` of the odd form is the commutator subgroup of its isometry group. -/
theorem statedOmega_quadOdd_eq (n : ℕ) :
    StatedOmega (StatedQuadOdd n K) =
      ⁅isometrySubgroup (quadFormOdd n K), isometrySubgroup (quadFormOdd n K)⁆ :=
  rfl

variable [Finite K]

/-- **The type-`D` bound on `PΩ⁺_{2(m+3)}(q)`** for central extensions of order prime to `p`. -/
theorem le_finrank_statedProj_omegaPlus_of_cover {p : ℕ} [CharP K p] (m : ℕ) {L : Type}
    [Group L] [Finite L] {π : L →* StatedProj (StatedOmega (StatedQuadPlus (m + 3) K))}
    (hπ : IsCoprimeCentralExt π p) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    Nat.card K ^ (2 * (m + 1)) ≤ finrank ℂ W :=
  siegel_pow_le_finrank_of_cover (HyperbolicFrame.plus (m + 3))
    (StatedOmega (StatedQuadPlus (m + 3) K))
    (fun _ _ hij t => by rw [statedOmega_quadPlus_eq]; exact siegelX_mem_omega_plus hij t)
    (fun i j t => by rw [statedOmega_quadPlus_eq]; exact siegelY_mem_omega_plus i j t)
    (QuotientGroup.mk' _) (statedProj_mk_eq_one _) hπ ρ hρ

/-- **The type-`D` bound on `Ω_{2(m+3)+1}(q)`** for central extensions of order prime to `p`. -/
theorem le_finrank_statedProj_omegaOdd_of_cover {p : ℕ} [CharP K p] (m : ℕ) {L : Type}
    [Group L] [Finite L] {π : L →* StatedProj (StatedOmega (StatedQuadOdd (m + 3) K))}
    (hπ : IsCoprimeCentralExt π p) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    Nat.card K ^ (2 * (m + 1)) ≤ finrank ℂ W :=
  siegel_pow_le_finrank_of_cover (HyperbolicFrame.odd (m + 3))
    (StatedOmega (StatedQuadOdd (m + 3) K))
    (fun _ _ hij t => by rw [statedOmega_quadOdd_eq]; exact siegelX_mem_omega_odd hij t)
    (fun i j t => by rw [statedOmega_quadOdd_eq]; exact siegelY_mem_omega_odd i j t)
    (QuotientGroup.mk' _) (statedProj_mk_eq_one _) hπ ρ hρ

end Omega

section Multiplier

/-- The exceptional part of the multiplier of `Ω_{2n+1}(p^f)` is trivial except for `O₇(3)`. -/
theorem exceptionalOrders_POmegaOdd {n p f : ℕ} (h : ¬(n = 3 ∧ p = 3 ∧ f = 1)) :
    exceptionalOrders .POmegaOdd n p f = (1, 1) := by
  unfold exceptionalOrders
  split <;> simp_all

/-- The exceptional part of the multiplier of `PΩ⁺_{2n}(p^f)` is trivial except for `O⁺₈(2)`. -/
theorem exceptionalOrders_POmegaPlus {n p f : ℕ} (h : ¬(n = 4 ∧ p = 2 ∧ f = 1)) :
    exceptionalOrders .POmegaPlus n p f = (1, 1) := by
  unfold exceptionalOrders
  split <;> simp_all

/-- CFSG's projective odd orthogonal group is a classical model of type `POmegaOdd`. -/
theorem statedClassicalModel_statedProj_omegaOdd {K : Type} [Field K] [Finite K] {n p f : ℕ}
    (hp : p.Prime) (hf : 0 < f) (hK : Nat.card K = p ^ f) (hn : 3 ≤ n) (hp2 : p ≠ 2) :
    StatedClassicalModel (StatedProj (StatedOmega (StatedQuadOdd n K))) .POmegaOdd n p f :=
  ⟨⟨hp, hf, hn, hp2⟩, K, inferInstance, inferInstance, hK, ⟨MulEquiv.refl _⟩⟩

/-- CFSG's projective split orthogonal group is a classical model of type `POmegaPlus`. -/
theorem statedClassicalModel_statedProj_omegaPlus {K : Type} [Field K] [Finite K] {n p f : ℕ}
    (hp : p.Prime) (hf : 0 < f) (hK : Nat.card K = p ^ f) (hn : 4 ≤ n) :
    StatedClassicalModel (StatedProj (StatedOmega (StatedQuadPlus n K))) .POmegaPlus n p f :=
  ⟨⟨hp, hf, hn⟩, K, inferInstance, inferInstance, hK, ⟨MulEquiv.refl _⟩⟩

end Multiplier

section Model

variable {K : Type} [Field K] [Finite K]

/-- **`DegreeBound` for `Ω_{2(m+3)+1}(q)`, `q = p ^ f` odd** (plan §4 row `B_r`): bound
`q ^ (2 (m + 1))`, for every `(m, q)` other than `O₇(3)`. -/
theorem degreeBound_statedProj_omegaOdd {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (hp2 : p ≠ 2)
    (hK : Nat.card K = p ^ f) (m : ℕ) (h33 : ¬(m = 0 ∧ p ^ f = 3)) :
    DegreeBound (StatedProj (StatedOmega (StatedQuadOdd (m + 3) K))) ((p ^ f) ^ (2 * (m + 1))) := by
  have : CharP K p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic hp hf hK
  have hq : 5 ≤ p ^ f ∨ (p ^ f = 3 ∧ 4 ≤ m + 3) := by
    rcases five_le_or_eq_three_of_odd_prime_pow hp hp2 hf with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by omega⟩
  have hM : Nat.Coprime p (Nat.card (hopfMultiplier
      (StatedProj (StatedOmega (StatedQuadOdd (m + 3) K))))) := by
    obtain ⟨-, ⟨e⟩⟩ := CFSG.LieType.Steinberg.CentralExt.GriessClassical.pomegaOdd_row
      (statedClassicalModel_statedProj_omegaOdd hp hf hK (by omega) hp2) hq
    refine coprime_natCard_hopfMultiplier_of_griess hp hf (fun _ => hp2) (by simp) ?_ e
    refine exceptionalOrders_POmegaOdd fun h => h33 ⟨by omega, ?_⟩
    obtain ⟨-, rfl, rfl⟩ := h
    rfl
  refine degreeBound_of_coprime_hopfMultiplier (p := p) hM ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := le_finrank_statedProj_omegaOdd_of_cover m hπ ρ hρ
  rwa [hK] at h

/-- **`DegreeBound` for `PΩ⁺_{2(m+3)}(q)`, `m ≥ 1`** (plan §4 row `D_r`): bound
`q ^ (2 (m + 1))`, for every `(m, q)` other than `O⁺₈(2)`. -/
theorem degreeBound_statedProj_omegaPlus {p f : ℕ} (hp : p.Prime) (hf : 0 < f)
    (hK : Nat.card K = p ^ f) (m : ℕ) (hm : 1 ≤ m) (h42 : ¬(m = 1 ∧ p ^ f = 2)) :
    DegreeBound (StatedProj (StatedOmega (StatedQuadPlus (m + 3) K)))
      ((p ^ f) ^ (2 * (m + 1))) := by
  have : CharP K p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic hp hf hK
  have hq2 : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow hf.ne' p)
  have hq : 3 ≤ p ^ f ∨ (p ^ f = 2 ∧ 5 ≤ m + 3) := by
    rcases Nat.lt_or_ge (p ^ f) 3 with h | h
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl h
  have hM : Nat.Coprime p (Nat.card (hopfMultiplier
      (StatedProj (StatedOmega (StatedQuadPlus (m + 3) K))))) := by
    obtain ⟨-, ⟨e⟩⟩ := CFSG.LieType.Steinberg.CentralExt.GriessClassical.pomegaPlus_row
      (statedClassicalModel_statedProj_omegaPlus hp hf hK (by omega)) hq
    refine coprime_natCard_hopfMultiplier_of_griess hp hf (by simp) (by simp) ?_ e
    refine exceptionalOrders_POmegaPlus fun h => h42 ⟨by omega, ?_⟩
    obtain ⟨-, rfl, rfl⟩ := h
    rfl
  refine degreeBound_of_coprime_hopfMultiplier (p := p) hM ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := le_finrank_statedProj_omegaPlus_of_cover m hπ ρ hρ
  rwa [hK] at h

end Model

section Catalog

/-- **The degree bound for `B_r(q) = Ω_{2r+1}(q)`, `q` odd, `r ≥ 3`** (plan §4 row `B_r`): for
every valid index other than `O₇(3)`, `DegreeBound (B r q) (degB r q p e) = q ^ (2 r − 4)`. -/
theorem degreeBound_typeB_odd (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (hp : q.p ≠ 2) (hr : 3 ≤ r) (h33 : ¬(r = 3 ∧ q.card = 3)) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.B r q, hv⟩)
      (degB r q.card q.p q.exponent) := by
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) =
      q.p ^ q.exponent := ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.B r q, hv⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h33' : ¬(m = 0 ∧ q.p ^ q.exponent = 3) := fun h =>
    h33 ⟨by omega, by rw [PrimePower.card_def]; exact h.2⟩
  have h := (degreeBound_statedProj_omegaOdd q.prime_p q.exponent_pos hp hcard m h33').of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd (m + 3) q hv hp
      hr).symm
  rw [degB, ite_eq_right (by omega), PrimePower.card_def,
    show 2 * (m + 3) - 4 = 2 * (m + 1) by omega]
  exact h

/-- **The degree bound for type `B`** (plan §4 rows `B₂`, `B_r` q odd, `Sp_{2r}(2^f)`): for every
valid index other than `Sp₆(2)` and `O₇(3)`, `DegreeBound (B r q) (degB r q p e)`. -/
theorem degreeBound_typeB (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (h32 : ¬(r = 3 ∧ q.card = 2)) (h33 : ¬(r = 3 ∧ q.card = 3)) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.B r q, hv⟩)
      (degB r q.card q.p q.exponent) := by
  have hr2 : 2 ≤ r :=
    ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr
  · exact degreeBound_typeB_two q hv
  · by_cases hp : q.p = 2
    · exact degreeBound_typeB_even r q hv hp hr h32
    · exact degreeBound_typeB_odd r q hv hp hr h33

/-- **The degree bound for every type-`B` catalog entry except `Sp₆(2)` and `O₇(3)`**, on
TauCeti's index group. -/
theorem degreeBound_typeB_all (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (h32 : ¬(r = 3 ∧ q.card = 2)) (h33 : ¬(r = 3 ∧ q.card = 3)) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.B r q, hv⟩).Group (degB r q.card q.p q.exponent) :=
  degreeBound_typeB r q hv h32 h33

/-- **The degree bound for `D_r(q) = PΩ⁺_{2r}(q)`, `r ≥ 4`** (plan §4 row `D_r`): for every valid
index other than `O⁺₈(2)`, `DegreeBound (D r q) (degD r q) = q ^ (2 r − 4)`. -/
theorem degreeBound_typeD (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.D r q).Valid)
    (h42 : ¬(r = 4 ∧ q.card = 2)) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.D r q, hv⟩) (degD r q.card) := by
  have hr : 4 ≤ r := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D r q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D r q, hv⟩) =
      q.p ^ q.exponent := ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.D r q, hv⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h42' : ¬(m = 1 ∧ q.p ^ q.exponent = 2) := fun h =>
    h42 ⟨by omega, by rw [PrimePower.card_def]; exact h.2⟩
  have h := (degreeBound_statedProj_omegaPlus q.prime_p q.exponent_pos hcard m (by omega)
    h42').of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid (m + 3) q
      hv).symm
  rw [degD, PrimePower.card_def, show 2 * (m + 3) - 4 = 2 * (m + 1) by omega]
  exact h

/-- **The degree bound for every type-`D` catalog entry except `O⁺₈(2)`**, on TauCeti's index
group. -/
theorem degreeBound_typeD_all (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.D r q).Valid)
    (h42 : ¬(r = 4 ∧ q.card = 2)) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.D r q, hv⟩).Group (degD r q.card) :=
  degreeBound_typeD r q hv h42

/-- **`B_r(q)`, `q` odd, `r ≥ 3`, covers of order prime to `p`** (every valid index, including
`O₇(3)`): `q ^ (2 r − 4) ≤ dim W`. -/
theorem le_finrank_typeB_odd_of_coprime_ker (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hp : q.p ≠ 2) (hr : 3 ≤ r) {L : Type} [Group L]
    [Finite L] (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.B r q, hv⟩)
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    q.card ^ (2 * r - 4) ≤ finrank ℂ W := by
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) =
      q.p ^ q.exponent := ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.B r q, hv⟩
  have : CharP ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) q.p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic q.prime_p
      q.exponent_pos hcard
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h := le_finrank_statedProj_omegaOdd_of_cover m
    (IsCoprimeCentralExt.map_mulEquiv ⟨hπ, hker, hcop⟩
      (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd (m + 3) q hv
        hp hr)) ρ hρ
  rw [hcard, ← PrimePower.card_def] at h
  rwa [show 2 * (m + 3) - 4 = 2 * (m + 1) by omega]

/-- **Type `B`, `r ≥ 3`, covers of order prime to `p`** (every valid index, both parities,
including `Sp₆(2)` and `O₇(3)`): `q ^ (2 r − 4) ≤ dim W`. -/
theorem le_finrank_typeB_of_coprime_ker (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hr : 3 ≤ r) {L : Type} [Group L] [Finite L]
    (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.B r q, hv⟩) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : q.card ^ (2 * r - 4) ≤ finrank ℂ W := by
  by_cases hp : q.p = 2
  · exact le_finrank_typeB_even_of_coprime_ker r q hv hp hr π hπ hker hcop ρ hρ
  · exact le_finrank_typeB_odd_of_coprime_ker r q hv hp hr π hπ hker hcop ρ hρ

/-- **Type `D`, covers of order prime to `p`** (every valid index, including `O⁺₈(2)`):
`q ^ (2 r − 4) ≤ dim W`. -/
theorem le_finrank_typeD_of_coprime_ker (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.D r q).Valid) {L : Type} [Group L] [Finite L]
    (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.D r q, hv⟩) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : q.card ^ (2 * r - 4) ≤ finrank ℂ W := by
  have hr : 4 ≤ r := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D r q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D r q, hv⟩) =
      q.p ^ q.exponent := ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.D r q, hv⟩
  have : CharP ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D r q, hv⟩) q.p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic q.prime_p
      q.exponent_pos hcard
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h := le_finrank_statedProj_omegaPlus_of_cover m
    (IsCoprimeCentralExt.map_mulEquiv ⟨hπ, hker, hcop⟩
      (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid (m + 3) q
        hv)) ρ hρ
  rw [hcard, ← PrimePower.card_def] at h
  rwa [show 2 * (m + 3) - 4 = 2 * (m + 1) by omega]

/-- The prime of a prime power `q` with `q.card = ℓ` prime is `ℓ`. -/
theorem primePower_p_eq_of_card_eq_prime {q : PrimePower} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hq : q.card = ℓ) : q.p = ℓ := by
  have hdvd : q.p ∣ ℓ := by
    rw [← hq, PrimePower.card_def]
    exact dvd_pow_self _ q.exponent_pos.ne'
  exact (Nat.prime_dvd_prime_iff_eq q.prime_p hℓ).mp hdvd

/-- **`O₇(3)`, covers with kernel of order prime to `3`** (plan §5 row `O₇(3)`; `B 3 q`, `q = 3`):
every faithful complex representation has dimension at least `9 = 3 ^ 2`. (The covers with
`3 ∣ |Z|` and the bound `7 = R₆₀` for them are left to the special-group package.) -/
theorem le_finrank_typeB_three_three_of_coprime_ker (q : PrimePower)
    (hv : (LieTypeIndex.B 3 q).Valid) (hq : q.card = 3) {L : Type} [Group L] [Finite L]
    (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.B 3 q, hv⟩) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hcop : Nat.Coprime 3 (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : 9 ≤ finrank ℂ W := by
  have hp : q.p = 3 := primePower_p_eq_of_card_eq_prime Nat.prime_three hq
  have h := le_finrank_typeB_of_coprime_ker 3 q hv le_rfl π hπ hker (by rw [hp]; exact hcop) ρ hρ
  rwa [hq] at h

/-- **`O⁺₈(2)`, covers with kernel of odd order** (plan §5 row `O⁺₈(2)`; `D 4 q`, `q = 2`): every
faithful complex representation has dimension at least `16 = 2 ^ 4`. (The double covers are left
to the special-group package.) -/
theorem le_finrank_typeD_four_two_of_odd_ker (q : PrimePower)
    (hv : (LieTypeIndex.D 4 q).Valid) (hq : q.card = 2) {L : Type} [Group L] [Finite L]
    (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.D 4 q, hv⟩) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hodd : Odd (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : 16 ≤ finrank ℂ W := by
  have hp : q.p = 2 := primePower_p_eq_of_card_eq_prime Nat.prime_two hq
  have h := le_finrank_typeD_of_coprime_ker 4 q hv π hπ hker
    (by rw [hp, Nat.coprime_two_left]; exact hodd) ρ hρ
  rwa [hq] at h

end Catalog

end ShortestVectorLIP.Degree
