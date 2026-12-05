import CFSG.Adapters.LinearCatalog
import CFSG.LieType.Steinberg.CentralExt.PSLAlternating
import CFSGCorollary.LieType.Chevalley.SpecialLinear
import ShortestVectorLIPWithCFSG.Degree.Multiplier
import ShortestVectorLIP.Groups.Degree.SpecialLinear

/-!
# Degree bounds for the groups of Lie type `A`: `PSL_{r+1}(q)` (M10 data plan §4, D1 test family)

`DegreeBound` (`Groups/Degree/Transport.lean`) for the catalog groups `A r q = PSL_{r+1}(q)` of
TauCeti's classification list, from the classification-free bounds of
`Groups/Degree/SpecialLinear.lean` and three library facts:

* the bridge `CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv` from TauCeti's carrier
  of `A r q` to Mathlib's `PSL(r + 1, GaloisField p e)` (`q = p ^ e`); composed with the quotient
  map it is the cover `typeACover r q hv` of the catalog group by `SL_{r+1}(q)`, the group carrying
  the Steinberg data `CFSGCorollary.SL.exists_steinbergData` (whose root elements are the
  transvections, `CFSG.LieType.Steinberg.SL.x_eq`);
* Griess's Schur multiplier of `PSL_n(q)`, `CFSG.LieType.Steinberg.CentralExt.SLClosed.griess_psl`:
  `gcd(n, q − 1)` times an exceptional part that is trivial except for `L₂(4)`, `L₃(2)`, `L₄(2)`,
  `L₂(9)` (which are not valid type-A indices: TauCeti lists them as `A₅`, `L₂(7)`, `A₈`, `A₆`) and
  `L₃(4)`;
* `CFSG.GH74.Generic.card_ker_dvd_hopfMultiplier` (through `Degree/Multiplier.lean`).

So for every valid index other than `L₃(4)` the multiplier is prime to `p`, every perfect central
extension of `A r q` has kernel of order prime to `p`, the transvections lift (toolkit T0), and
the Heisenberg bound of the highest-root parabolic (`r ≥ 2`) or the root-group bound (`r = 1`)
applies to all covers.

## Main results

* `natCard_hopfMultiplier_psl`, `coprime_natCard_hopfMultiplier_psl`: the multiplier of
  `PSL_n(p^f)` and its coprimality to `p`.
* `degreeBound_psl`: `DegreeBound PSL_{m+3}(q) ((q − 1) q^(m+1))` (trivial exceptional part);
  `degreeBound_psl_two`: `DegreeBound PSL₂(q) ((q − 1)/2)` (`q ≥ 4`, trivial exceptional part).
* `typeACover`, `typeACover_surjective`, `typeACover_ker`: the bridge from the catalog to the
  root-data model `SL_{r+1}(q)`.
* `exists_steinbergData_heisenberg`: the families `slZ`, `slX i`, `slY i` of
  `Groups/Degree/SpecialLinear.lean` are the root elements of the highest root
  `highestRootA m = α₁ + ⋯ + α_{m+2}`, of `prefixRootA m i = ε₁ − ε_{i+2}` and of
  `suffixRootA m i = ε_{i+2} − ε_{m+3}` (all roots, `mem_roots_*`) in the Steinberg data of
  `CFSGCorollary.SL.exists_steinbergData`: the Heisenberg radical of the highest-root parabolic.
* `degreeBound_typeA` (`r ≥ 2`, not `L₃(4)`): `DegreeBound (A r q) ((q − 1) q^(r−1))`;
  `degreeBound_typeA_one`: `DegreeBound (A 1 q) ((q − 1)/2)`; `degreeBound_typeA_all`: both, as
  `DegreeBound (CFSGIndex.lie ⟨A r q, hv⟩).Group (typeABound r q.card)`.
* `le_finrank_typeA_of_odd_ker`: for `L₃(4)` (`A 2 q`, `q = 4`), the bound `12` for the perfect
  central extensions with kernel of odd order; the covers with even center (multiplier `3 × 4²`)
  are left to the special-group package (plan §5, row `L₃(4)`).

## References

* `docs/notes/M10-data-plan.md`, §3, §4 (rows `A₁`, `A_r`), §5 (row `L₃(4)`).
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.RankThree.PerfectCover
open scoped MatrixGroups

section PSL

variable (p f : ℕ) [Fact p.Prime]

/-- **The Schur multiplier of `PSL_n(p^f)`** (Griess; AxiomMath/CFSG,
`CFSG.LieType.Steinberg.CentralExt.SLClosed.griess_psl`): its order is `gcd(n, p^f − 1)` times
the two exceptional factors `griessPSLExceptional n (p^f)`. -/
theorem natCard_hopfMultiplier_psl {n : ℕ} (hf : 0 < f) (hn : 2 ≤ n)
    (hsmall : n = 2 → 4 ≤ p ^ f) :
    Nat.card (hopfMultiplier PSL(n, GaloisField p f)) =
      Nat.gcd n (p ^ f - 1) * ((CFSG.Open.griessPSLExceptional n (p ^ f)).1 *
        (CFSG.Open.griessPSLExceptional n (p ^ f)).2) := by
  obtain ⟨-, ⟨e⟩⟩ := CFSG.LieType.Steinberg.CentralExt.SLClosed.griess_psl p f n hf hn hsmall
  rw [natCard_hopfMultiplier_eq_griess, Nat.card_congr e.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_zmod, Nat.card_zmod]

/-- **The multiplier of `PSL_n(p^f)` is prime to `p`** when its exceptional part is trivial
(the generic part `gcd(n, p^f − 1)` divides `p^f − 1`). -/
theorem coprime_natCard_hopfMultiplier_psl {n : ℕ} (hf : 0 < f) (hn : 2 ≤ n)
    (hsmall : n = 2 → 4 ≤ p ^ f)
    (hexc : CFSG.Open.griessPSLExceptional n (p ^ f) = (1, 1)) :
    Nat.Coprime p (Nat.card (hopfMultiplier PSL(n, GaloisField p f))) := by
  rw [natCard_hopfMultiplier_psl p f hf hn hsmall, hexc, mul_one, mul_one]
  exact coprime_gcd_right_of_coprime (coprime_pow_sub_one Fact.out hf)

/-- **`DegreeBound` for `PSL_{m+3}(q)`**, `q = p^f`, when the exceptional part of the multiplier
is trivial: every faithful irreducible complex representation of every finite perfect central
extension has dimension at least `(q − 1) q^(m+1)`. -/
theorem degreeBound_psl (m : ℕ) (hf : 0 < f)
    (hexc : CFSG.Open.griessPSLExceptional (m + 3) (p ^ f) = (1, 1)) :
    DegreeBound PSL(m + 3, GaloisField p f) ((p ^ f - 1) * (p ^ f) ^ (m + 1)) := by
  refine degreeBound_of_coprime_hopfMultiplier (p := p)
    (coprime_natCard_hopfMultiplier_psl p f hf (by omega) (fun h => by omega) hexc) ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := card_sub_one_mul_pow_le_finrank_of_cover (F := GaloisField p f) (p := p) m
    (QuotientGroup.mk' _) (QuotientGroup.ker_mk' _).le hπ ρ hρ
  rwa [GaloisField.card p f hf.ne'] at h

/-- **`DegreeBound` for `PSL₂(q)`**, `q = p^f ≥ 4`, when the exceptional part of the multiplier is
trivial (`q ≠ 4, 9`): the bound `(q − 1)/2`. -/
theorem degreeBound_psl_two (hf : 0 < f) (hq : 4 ≤ p ^ f)
    (hexc : CFSG.Open.griessPSLExceptional 2 (p ^ f) = (1, 1)) :
    DegreeBound PSL(2, GaloisField p f) ((p ^ f - 1) / 2) := by
  refine degreeBound_of_coprime_hopfMultiplier (p := p)
    (coprime_natCard_hopfMultiplier_psl p f hf le_rfl (fun _ => hq) hexc) ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := card_sub_one_le_two_mul_finrank_of_cover (F := GaloisField p f) (p := p)
    (QuotientGroup.mk' _) (QuotientGroup.ker_mk' _).le hπ ρ hρ
  rw [GaloisField.card p f hf.ne'] at h
  omega

end PSL

section Catalog

/-- **The bridge from the catalog to the root-data model** (as inside
`CFSGCorollary.twoGenerated_A`): the surjection `SL_{r+1}(q) →* A r q`, the quotient map to
`PSL_{r+1}(q)` followed by `CFSG.ClassicalModels.linearCatalogCandidateEquivPSL`. -/
noncomputable def typeACover (r : ℕ) (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.A r q).Valid) :
    Matrix.SpecialLinearGroup (Fin (r + 1)) (GaloisField q.p q.exponent) →*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.A r q, hv⟩ :=
  (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv).symm.toMonoidHom.comp
    (QuotientGroup.mk' _)

theorem typeACover_surjective (r : ℕ) (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.A r q).Valid) : Function.Surjective (typeACover r q hv) :=
  (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv).symm.surjective.comp
    (QuotientGroup.mk'_surjective _)

theorem typeACover_ker (r : ℕ) (q : PrimePower) [Fact q.p.Prime]
    (hv : (LieTypeIndex.A r q).Valid) :
    (typeACover r q hv).ker =
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (r + 1)) (GaloisField q.p q.exponent)) := by
  ext x
  rw [MonoidHom.mem_ker, typeACover, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- The exceptional part of the multiplier is trivial for a valid index `A (m + 2) q` other
than `L₃(4)`. -/
theorem griessPSLExceptional_typeA (m : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.A (m + 2) q).Valid) (h34 : ¬(m = 0 ∧ q.card = 4)) :
    CFSG.Open.griessPSLExceptional (m + 3) (q.p ^ q.exponent) = (1, 1) := by
  have hdup := ((LieTypeIndex.valid_iff _).1 hv).2
  rw [LieTypeIndex.isDuplicateRepresentative_iff] at hdup
  simp only [PrimePower.card_def] at hdup h34
  unfold CFSG.Open.griessPSLExceptional
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The exceptional part of the multiplier is trivial for a valid index `A 1 q`. -/
theorem griessPSLExceptional_typeA_one (q : PrimePower) (hv : (LieTypeIndex.A 1 q).Valid) :
    CFSG.Open.griessPSLExceptional 2 (q.p ^ q.exponent) = (1, 1) := by
  have hdup := ((LieTypeIndex.valid_iff _).1 hv).2
  have h4 : q.p ^ q.exponent ≠ 4 := fun h =>
    hdup ((LieTypeIndex.isDuplicateRepresentative_iff _).2 (Or.inl ⟨rfl, Or.inl h⟩))
  have h9 : q.p ^ q.exponent ≠ 9 := fun h =>
    hdup ((LieTypeIndex.isDuplicateRepresentative_iff _).2 (Or.inl ⟨rfl, Or.inr (Or.inr h)⟩))
  unfold CFSG.Open.griessPSLExceptional
  simp [h4, h9]

/-- **The degree bound for `A_r(q) = PSL_{r+1}(q)`, `r ≥ 2`** (plan §4, row `A_r`): for every
valid index other than `L₃(4)`, every faithful irreducible complex representation of every finite
perfect central extension of the catalog group has dimension at least `(q − 1) q^(r−1)`. -/
theorem degreeBound_typeA (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid)
    (hr : 2 ≤ r) (h34 : ¬(r = 2 ∧ q.card = 4)) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.A r q, hv⟩)
      ((q.card - 1) * q.card ^ (r - 1)) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hexc := griessPSLExceptional_typeA m q hv (fun h => h34 ⟨by omega, h.2⟩)
  have h := (degreeBound_psl q.p q.exponent m q.exponent_pos hexc).of_mulEquiv
    (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL (m + 2) q hv).symm
  rwa [PrimePower.card_def, show m + 2 - 1 = m + 1 by omega]

/-- **The degree bound for `A₁(q) = PSL₂(q)`** (plan §4, row `A₁`): for every valid index
(`q ≥ 7`, `q ≠ 9`), the bound `(q − 1)/2`. -/
theorem degreeBound_typeA_one (q : PrimePower) (hv : (LieTypeIndex.A 1 q).Valid) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.A 1 q, hv⟩) ((q.card - 1) / 2) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hrange := ((LieTypeIndex.valid_iff _).1 hv).1
  rw [LieTypeIndex.inStandardRange_iff] at hrange
  have hq : 4 ≤ q.p ^ q.exponent := by
    have := hrange.2 rfl
    rwa [PrimePower.card_def] at this
  have h := (degreeBound_psl_two q.p q.exponent q.exponent_pos hq
    (griessPSLExceptional_typeA_one q hv)).of_mulEquiv
      (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 q hv).symm
  rwa [PrimePower.card_def]

/-- The type-A degree bound: `(q − 1)/2` for `r = 1`, `(q − 1) q^(r−1)` for `r ≥ 2`. -/
def typeABound (r q : ℕ) : ℕ :=
  if r = 1 then (q - 1) / 2 else (q - 1) * q ^ (r - 1)

/-- **The degree bound for every type-A catalog entry except `L₃(4)`**, on TauCeti's index
group: `DegreeBound (CFSGIndex.lie ⟨A r q, hv⟩).Group (typeABound r q.card)`. -/
theorem degreeBound_typeA_all (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid)
    (h34 : ¬(r = 2 ∧ q.card = 4)) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group (typeABound r q.card) := by
  have hr : 1 ≤ r := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1).1
  unfold typeABound
  split_ifs with h1
  · subst h1
    exact degreeBound_typeA_one q hv
  · exact degreeBound_typeA r q hv (by omega) h34

/-- **`L₃(4)`, covers of odd order** (plan §5, row `L₃(4)`, `|Z| ∈ {1, 3}`): every faithful
complex representation of a finite central extension of `A 2 q` (`q = 4`) whose kernel has odd
order has dimension at least `12 = (4 − 1) · 4`. -/
theorem le_finrank_typeA_of_odd_ker (q : PrimePower) (hv : (LieTypeIndex.A 2 q).Valid)
    (hq : q.card = 4) {L : Type} [Group L] [Finite L]
    (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.A 2 q, hv⟩) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hodd : Odd (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : 12 ≤ finrank ℂ W := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  rw [PrimePower.card_def] at hq
  have hp2 : q.p = 2 := by
    have hdvd : q.p ∣ 2 ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = q.p ^ q.exponent by omega]
      exact dvd_pow_self _ q.exponent_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).mp
      (q.prime_p.dvd_of_dvd_pow hdvd)
  let e := CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 2 q hv
  have hk : (e.toMonoidHom.comp π).ker = π.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff]
  have hπ' : IsCoprimeCentralExt (e.toMonoidHom.comp π) q.p :=
    ⟨e.surjective.comp hπ, hk.symm ▸ hker, by
      rw [hk, hp2, Nat.coprime_two_left]
      exact hodd⟩
  have h := card_sub_one_mul_pow_le_finrank_of_cover (F := GaloisField q.p q.exponent)
    (p := q.p) 0 (QuotientGroup.mk' _) (QuotientGroup.ker_mk' _).le hπ' ρ hρ
  rw [GaloisField.card q.p q.exponent q.exponent_pos.ne', hq] at h
  simpa using h

end Catalog

section Steinberg

open CFSG.LieType.Universal.SpecialLinear (toStd)

variable (m : ℕ)

/-- The highest root `α₁ + ⋯ + α_{m+2} = ε₁ − ε_{m+3}` of `A_{m+2}`, in simple-root
coordinates. -/
def highestRootA : Fin (m + 2) → ℤ := fun _ => 1

/-- The root `α₁ + ⋯ + α_{i+1} = ε₁ − ε_{i+2}` of `A_{m+2}` (`i < m + 1`). -/
def prefixRootA (i : Fin (m + 1)) : Fin (m + 2) → ℤ := fun k => if k.1 ≤ i.1 then 1 else 0

/-- The root `α_{i+2} + ⋯ + α_{m+2} = ε_{i+2} − ε_{m+3}` of `A_{m+2}` (`i < m + 1`). -/
def suffixRootA (i : Fin (m + 1)) : Fin (m + 2) → ℤ := fun k => if i.1 < k.1 then 1 else 0

theorem toStd_highestRootA :
    toStd (m + 2) (highestRootA m) = Pi.single 0 1 - Pi.single (Fin.last (m + 2)) 1 := by
  funext a
  simp only [toStd, highestRootA, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero,
    Fin.val_last]
  split_ifs <;> omega

theorem toStd_prefixRootA (i : Fin (m + 1)) :
    toStd (m + 2) (prefixRootA m i) = Pi.single 0 1 - Pi.single (slMid m i) 1 := by
  funext a
  simp only [toStd, prefixRootA, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero,
    slMid]
  split_ifs <;> omega

theorem toStd_suffixRootA (i : Fin (m + 1)) :
    toStd (m + 2) (suffixRootA m i) =
      Pi.single (slMid m i) 1 - Pi.single (Fin.last (m + 2)) 1 := by
  funext a
  simp only [toStd, suffixRootA, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_last,
    slMid]
  split_ifs <;> omega

theorem mem_roots_highestRootA :
    highestRootA m ∈ CFSG.LieType.RootSystem.roots
      (CFSG.LieType.Universal.SpecialLinear.isFiniteType_A (m + 2)) ∅ := by
  rw [CFSG.LieType.Universal.SpecialLinear.roots_eq]
  exact ⟨_, _, zero_ne_last_fin_add_three m, toStd_highestRootA m⟩

theorem mem_roots_prefixRootA (i : Fin (m + 1)) :
    prefixRootA m i ∈ CFSG.LieType.RootSystem.roots
      (CFSG.LieType.Universal.SpecialLinear.isFiniteType_A (m + 2)) ∅ := by
  rw [CFSG.LieType.Universal.SpecialLinear.roots_eq]
  exact ⟨_, _, zero_ne_slMid i, toStd_prefixRootA m i⟩

theorem mem_roots_suffixRootA (i : Fin (m + 1)) :
    suffixRootA m i ∈ CFSG.LieType.RootSystem.roots
      (CFSG.LieType.Universal.SpecialLinear.isFiniteType_A (m + 2)) ∅ := by
  rw [CFSG.LieType.Universal.SpecialLinear.roots_eq]
  exact ⟨_, _, slMid_ne_last i, toStd_suffixRootA m i⟩

/-- **The Heisenberg radical of the highest-root parabolic in the library's Steinberg data**: the
Steinberg data of type `A_{m+2}` on `SL_{m+3}(F)` with unit commutator constants
(`CFSGCorollary.SL.exists_steinbergData`) has as root elements of `highestRootA m`,
`prefixRootA m i` and `suffixRootA m i` exactly the transvection families `slZ m`, `slX m i`,
`slY m i` of `card_sub_one_mul_pow_le_finrank_of_cover`. -/
theorem exists_steinbergData_heisenberg (F : Type) [Field F] [Finite F] :
    ∃ data : CFSGCorollary.SteinbergData (CartanMatrix.A (m + 2))
        (CFSG.LieType.Universal.SpecialLinear.isFiniteType_A (m + 2)) F
        (Matrix.SpecialLinearGroup (Fin (m + 2 + 1)) F),
      data.HasUnitCommutatorConstants ∧ (∀ t, data.rootElement (highestRootA m) t = slZ m t) ∧
        (∀ i a, data.rootElement (prefixRootA m i) a = slX m i a) ∧
        ∀ i b, data.rootElement (suffixRootA m i) b = slY m i b := by
  obtain ⟨data, hx, hunit⟩ := CFSGCorollary.SL.exists_steinbergData (m + 2) (by omega) F
  refine ⟨data, hunit, fun t => ?_, fun i a => ?_, fun i b => ?_⟩ <;> rw [hx]
  · exact CFSG.LieType.Steinberg.SL.x_eq _ (toStd_highestRootA m) t
  · exact CFSG.LieType.Steinberg.SL.x_eq _ (toStd_prefixRootA m i) a
  · exact CFSG.LieType.Steinberg.SL.x_eq _ (toStd_suffixRootA m i) b

end Steinberg

end ShortestVectorLIP.Degree
