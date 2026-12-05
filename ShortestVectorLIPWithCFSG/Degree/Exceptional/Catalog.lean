import CFSG.LieType.Steinberg.CentralExt.GriessExceptional
import ShortestVectorLIP.Groups.Degree.Arith.Formulas
import ShortestVectorLIPWithCFSG.Degree.Bridges
import ShortestVectorLIPWithCFSG.Degree.Multiplier
import ShortestVectorLIPWithCFSG.Degree.Exceptional.Adjoint

/-!
# Degree bounds for the exceptional catalog groups `E₆, E₇, E₈, F₄, G₂` (M10 data plan §4, D2)

`DegreeBound` (`Groups/Degree/Transport.lean`) for the catalog groups
`(CFSGIndex.lie ⟨LieTypeIndex.τ q, hv⟩).Group` of TauCeti's classification list, `τ` one of
`E6, E7, E8, F4, G2`, with the bounds `degE6 q = q^10`, `degE7 q = q^16`, `degE8 q = q^28`,
`degF4 q = q^4`, `degG2 q = q (q − 1)` of `Groups/Degree/Arith/Formulas.lean` (plan §4), from

* the bounds on the covers of order prime to `p` of CFSG's adjoint groups
  (`ShortestVectorLIPWithCFSG/Degree/Exceptional/Adjoint.lean`);
* the bridges `nonempty_adjointGroup_mulEquiv_E6`, …
  (`ShortestVectorLIPWithCFSG/Degree/Bridges.lean`) from the catalog group to
  `adjointGroup τ (GaloisField p e)`, `q = p ^ e`;
* the Schur multipliers (Griess's table, AxiomMath/CFSG
  `CFSG.LieType.Steinberg.CentralExt.GriessExceptional.e6_row`, `e7_row`, `e8_row`, `f4_row`,
  `g2_row`): `gcd(3, q − 1)`, `gcd(2, q − 1)`, `1`, `1` (`q ≠ 2`), `1` (`q ≠ 3, 4`), all prime to
  `p`; so every perfect central extension is a central extension of order prime to `p`
  (`degreeBound_of_coprime_hopfMultiplier`, `Degree/Multiplier.lean`).

The three groups with exceptional multiplier of order divisible by `p`, `F₄(2)` (multiplier `2`),
`G₂(3)` (`3`) and `G₂(4)` (`2`), are excluded from `degreeBound_F4`, `degreeBound_G2`; for them
(and for every valid `q`) `le_finrank_F4_of_coprime_ker` and `le_finrank_G2_of_coprime_ker` bound
the central extensions whose kernel has order prime to `p` (the other covers are left to the
special-group package, plan §5).

## Main results

* `degreeBound_E6`, `degreeBound_E7`, `degreeBound_E8`:
  `DegreeBound (CFSGIndex.lie ⟨E6 q, hv⟩).Group (degE6 q.card)` etc., for every valid index;
* `degreeBound_F4` (`q ≠ 2`), `degreeBound_G2` (`q ≠ 3, 4`);
* `le_finrank_F4_of_coprime_ker`, `le_finrank_G2_of_coprime_ker`: all valid `q`, central
  extensions with kernel of order prime to `p`;
* the multipliers: `natCard_hopfMultiplier_of_griessRow`, `coprime_natCard_hopfMultiplier_E6`, ….

## References

* `docs/notes/M10-data-plan.md`, §3, §4 (rows `E₆, E₇, E₈`, `F₄`, `G₂`), §5 (rows `G₂(3)`, `G₂(4)`,
  `F₄(2)`).
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Blueprint.Chevalley CFSG.RankThree.PerfectCover
open CFSG.Blueprint.Multiplier (genericOrders exceptionalOrders generic exceptional)
open CFSG.LieType.Steinberg.CentralExt.GriessExceptional (e6_row e7_row e8_row f4_row g2_row)

section Multiplier

/-- The order of CFSG's multiplier group `generic t n p f × exceptional t n p f` (Griess's
table). -/
theorem natCard_generic_prod_exceptional (t : CFSG.Open.StatedLieTag) (n p f : ℕ) :
    Nat.card (generic t n p f × exceptional t n p f) =
      (genericOrders t n p f).1 * (genericOrders t n p f).2 *
        ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  have hz : ∀ a : ℕ, Nat.card (Multiplicative (ZMod a)) = a := fun a => Nat.card_zmod a
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, hz, hz, hz, hz]

/-- **The Schur multiplier from a row of Griess's table**: if CFSG's Griess multiplier of `X` is
`generic t n p f × exceptional t n p f`, then the Hopf multiplier has the product of the four
table entries as its order. -/
theorem natCard_hopfMultiplier_of_griessRow {X : Type} [Group X] {t : CFSG.Open.StatedLieTag}
    {n p f : ℕ}
    (h : commutator X = ⊤ ∧
      Nonempty (CFSG.Open.griessHopfMultiplier X ≃* generic t n p f × exceptional t n p f)) :
    Nat.card (hopfMultiplier X) =
      (genericOrders t n p f).1 * (genericOrders t n p f).2 *
        ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  obtain ⟨-, ⟨e⟩⟩ := h
  rw [natCard_hopfMultiplier_eq_griess, Nat.card_congr e.toEquiv,
    natCard_generic_prod_exceptional]

/-- The catalog group of an exceptional index is a model in CFSG's sense
(`CFSG.Models.LieModel`), with the tag `t` named by the index. -/
theorem lieModel_catalog {t : CFSG.Open.StatedLieTag} (d : ValidLieTypeIndex) {p f : ℕ}
    (hadm : CFSG.Open.StatedLieAdmissible t 0 p f) (hd : CFSG.Models.NamesTag d.1 t p f) :
    CFSG.Models.LieModel d.Group t 0 p f :=
  ⟨hadm, .inr ⟨rfl, d, hd, ⟨MulEquiv.refl _⟩⟩⟩

/-- No exceptional multipliers for `E₆`, `E₇`, `E₈` in Griess's table. -/
theorem exceptionalOrders_E {t : CFSG.Open.StatedLieTag} (ht : t = .E6 ∨ t = .E7 ∨ t = .E8)
    (n p f : ℕ) : exceptionalOrders t n p f = (1, 1) := by
  rcases ht with rfl | rfl | rfl <;> rfl

/-- The only exceptional multiplier of `F₄(q)` is that of `F₄(2)`. -/
theorem exceptionalOrders_F4 {p f : ℕ} (h : ¬(p = 2 ∧ f = 1)) :
    exceptionalOrders .F4 0 p f = (1, 1) := by
  unfold exceptionalOrders
  split <;> simp_all

/-- The only exceptional multipliers of `G₂(q)` are those of `G₂(3)` and `G₂(4)`. -/
theorem exceptionalOrders_G2 {p f : ℕ} (h2 : ¬(p = 2 ∧ f = 2)) (h3 : ¬(p = 3 ∧ f = 1)) :
    exceptionalOrders .G2 0 p f = (1, 1) := by
  unfold exceptionalOrders
  split <;> simp_all

/-- A product of table entries prime to `p`, with trivial exceptional part, is prime to `p`. -/
theorem coprime_tableOrder {t : CFSG.Open.StatedLieTag} {n p f : ℕ} (hp : p.Prime) (hf : 0 < f)
    (ht : t = .POmegaOdd → p ≠ 2) (htm : t = .POmegaMinus → 0 < n)
    (he : exceptionalOrders t n p f = (1, 1)) :
    Nat.Coprime p ((genericOrders t n p f).1 * (genericOrders t n p f).2 *
      ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2)) := by
  obtain ⟨h1, h2⟩ := coprime_genericOrders t n hp hf ht htm
  rw [he]
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right h1 h2) (Nat.coprime_one_right p)

/-- **The multiplier of `E₆(q)` is prime to `p`** (`gcd(3, q − 1)`). -/
theorem coprime_natCard_hopfMultiplier_E6 (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid) :
    Nat.Coprime q.p (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨LieTypeIndex.E6 q, hv⟩).Group)) := by
  rw [natCard_hopfMultiplier_of_griessRow (e6_row
    (lieModel_catalog (t := .E6) ⟨_, hv⟩ ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨rfl, rfl⟩))]
  exact coprime_tableOrder q.prime_p q.exponent_pos (by simp) (by simp)
    (exceptionalOrders_E (Or.inl rfl) _ _ _)

/-- **The multiplier of `E₇(q)` is prime to `p`** (`gcd(2, q − 1)`). -/
theorem coprime_natCard_hopfMultiplier_E7 (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid) :
    Nat.Coprime q.p (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨LieTypeIndex.E7 q, hv⟩).Group)) := by
  rw [natCard_hopfMultiplier_of_griessRow (e7_row
    (lieModel_catalog (t := .E7) ⟨_, hv⟩ ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨rfl, rfl⟩))]
  exact coprime_tableOrder q.prime_p q.exponent_pos (by simp) (by simp)
    (exceptionalOrders_E (Or.inr (Or.inl rfl)) _ _ _)

/-- **The multiplier of `E₈(q)` is prime to `p`** (it is trivial). -/
theorem coprime_natCard_hopfMultiplier_E8 (q : PrimePower) (hv : (LieTypeIndex.E8 q).Valid) :
    Nat.Coprime q.p (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨LieTypeIndex.E8 q, hv⟩).Group)) := by
  rw [natCard_hopfMultiplier_of_griessRow (e8_row
    (lieModel_catalog (t := .E8) ⟨_, hv⟩ ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨rfl, rfl⟩))]
  exact coprime_tableOrder q.prime_p q.exponent_pos (by simp) (by simp)
    (exceptionalOrders_E (Or.inr (Or.inr rfl)) _ _ _)

/-- **The multiplier of `F₄(q)`, `q ≠ 2`, is prime to `p`** (it is trivial). -/
theorem coprime_natCard_hopfMultiplier_F4 (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid)
    (hq : q.card ≠ 2) :
    Nat.Coprime q.p (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group)) := by
  have h2 : 2 ≤ q.card := by
    rw [PrimePower.card_def]
    exact q.prime_p.two_le.trans (Nat.le_self_pow q.exponent_pos.ne' _)
  have h3 : 3 ≤ q.p ^ q.exponent := by rw [← PrimePower.card_def]; omega
  rw [natCard_hopfMultiplier_of_griessRow (f4_row
    (lieModel_catalog (t := .F4) ⟨_, hv⟩ ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨rfl, rfl⟩) h3)]
  refine coprime_tableOrder q.prime_p q.exponent_pos (by simp) (by simp)
    (exceptionalOrders_F4 fun h => ?_)
  rw [h.1, h.2] at h3
  norm_num at h3

/-- **The multiplier of `G₂(q)`, `q ≠ 3, 4`, is prime to `p`** (it is trivial). -/
theorem coprime_natCard_hopfMultiplier_G2 (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid)
    (hq3 : q.card ≠ 3) (hq4 : q.card ≠ 4) :
    Nat.Coprime q.p (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group)) := by
  have hr : 3 ≤ q.card := by
    have := ((LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1)
    simpa using this
  have h5 : 5 ≤ q.p ^ q.exponent := by rw [← PrimePower.card_def]; omega
  rw [natCard_hopfMultiplier_of_griessRow (g2_row
    (lieModel_catalog (t := .G2) ⟨_, hv⟩ ⟨q.prime_p, q.exponent_pos, rfl, by omega⟩ ⟨rfl, rfl⟩)
    h5)]
  refine coprime_tableOrder q.prime_p q.exponent_pos (by simp) (by simp)
    (exceptionalOrders_G2 (fun h => ?_) (fun h => ?_))
  · rw [h.1, h.2] at h5
    norm_num at h5
  · rw [h.1, h.2] at h5
    norm_num at h5

end Multiplier

section Catalog

/-- Composing a central extension of order prime to `p` with an isomorphism. -/
private theorem isCoprimeCentralExt_comp_mulEquiv {L X Y : Type*} [Group L] [Group X] [Group Y]
    {π : L →* X} {p : ℕ} (hπ : IsCoprimeCentralExt π p) (e : X ≃* Y) :
    IsCoprimeCentralExt (e.toMonoidHom.comp π) p := by
  have hk : (e.toMonoidHom.comp π).ker = π.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff]
  exact ⟨e.surjective.comp hπ.surjective, hk.symm ▸ hπ.ker_le_center, hk.symm ▸ hπ.coprime⟩

/-- `|GaloisField p e| = q`. -/
theorem natCard_galoisField_primePower (q : PrimePower) [Fact q.p.Prime] :
    Nat.card (GaloisField q.p q.exponent) = q.card := by
  rw [GaloisField.card _ _ q.exponent_pos.ne', PrimePower.card_def]

/-- **`E₆(q)`** (plan §4): every faithful irreducible complex representation of every finite
perfect central extension of the catalog group `E₆(q)` has dimension at least `q^10`. -/
theorem degreeBound_E6 (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E6 q, hv⟩).Group (degE6 q.card) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨e⟩ := nonempty_adjointGroup_mulEquiv_E6 q hv
  refine degreeBound_of_coprime_hopfMultiplier (coprime_natCard_hopfMultiplier_E6 q hv) ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := pow_le_finrank_adjointGroup_E6_of_cover (F := GaloisField q.p q.exponent)
    (isCoprimeCentralExt_comp_mulEquiv hπ e.symm) ρ hρ
  rwa [natCard_galoisField_primePower] at h

/-- **`E₇(q)`** (plan §4): the bound `q^16`. -/
theorem degreeBound_E7 (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E7 q, hv⟩).Group (degE7 q.card) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨e⟩ := nonempty_adjointGroup_mulEquiv_E7 q hv
  refine degreeBound_of_coprime_hopfMultiplier (coprime_natCard_hopfMultiplier_E7 q hv) ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := pow_le_finrank_adjointGroup_E7_of_cover (F := GaloisField q.p q.exponent)
    (isCoprimeCentralExt_comp_mulEquiv hπ e.symm) ρ hρ
  rwa [natCard_galoisField_primePower] at h

/-- **`E₈(q)`** (plan §4): the bound `q^28`. -/
theorem degreeBound_E8 (q : PrimePower) (hv : (LieTypeIndex.E8 q).Valid) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E8 q, hv⟩).Group (degE8 q.card) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨e⟩ := nonempty_adjointGroup_mulEquiv_E8 q hv
  refine degreeBound_of_coprime_hopfMultiplier (coprime_natCard_hopfMultiplier_E8 q hv) ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := pow_le_finrank_adjointGroup_E8_of_cover (F := GaloisField q.p q.exponent)
    (isCoprimeCentralExt_comp_mulEquiv hπ e.symm) ρ hρ
  rwa [natCard_galoisField_primePower] at h

/-- **`F₄(q)`, central extensions of order prime to `p`** (every valid `q`, including `F₄(2)`):
every faithful complex representation of a finite central extension of the catalog group `F₄(q)`
whose kernel has order prime to `p` has dimension at least `q^4`. -/
theorem le_finrank_F4_of_coprime_ker (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid)
    {L : Type} [Group L] [Finite L] (π : L →* (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group)
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    degF4 q.card ≤ finrank ℂ W := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨e⟩ := nonempty_adjointGroup_mulEquiv_F4 q hv
  have h := pow_le_finrank_adjointGroup_F4_of_cover (F := GaloisField q.p q.exponent)
    (isCoprimeCentralExt_comp_mulEquiv (π := π) ⟨hπ, hker, hcop⟩ e.symm) ρ hρ
  rwa [natCard_galoisField_primePower] at h

/-- **`F₄(q)`, `q ≠ 2`** (plan §4): the bound `q^4` for all perfect central extensions. -/
theorem degreeBound_F4 (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid) (hq : q.card ≠ 2) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group (degF4 q.card) := by
  refine degreeBound_of_coprime_hopfMultiplier (coprime_natCard_hopfMultiplier_F4 q hv hq) ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  exact le_finrank_F4_of_coprime_ker q hv π hπ.surjective hπ.ker_le_center hπ.coprime ρ hρ

/-- **`G₂(q)`, central extensions of order prime to `p`** (every valid `q ≥ 3`, including
`G₂(3)`, `G₂(4)`): every faithful complex representation of a finite central extension of the
catalog group `G₂(q)` whose kernel has order prime to `p` has dimension at least `q (q − 1)`. -/
theorem le_finrank_G2_of_coprime_ker (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid)
    {L : Type} [Group L] [Finite L] (π : L →* (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group)
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    degG2 q.card ≤ finrank ℂ W := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨e⟩ := nonempty_adjointGroup_mulEquiv_G2 q hv
  have h := card_sub_one_mul_le_finrank_adjointGroup_G2_of_cover
    (F := GaloisField q.p q.exponent)
    (isCoprimeCentralExt_comp_mulEquiv (π := π) ⟨hπ, hker, hcop⟩ e.symm) ρ hρ
  rw [natCard_galoisField_primePower, mul_comm] at h
  exact h

/-- **`G₂(q)`, `q ≠ 3, 4`** (plan §4): the bound `q (q − 1)` for all perfect central
extensions. -/
theorem degreeBound_G2 (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid) (hq3 : q.card ≠ 3)
    (hq4 : q.card ≠ 4) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group (degG2 q.card) := by
  refine degreeBound_of_coprime_hopfMultiplier
    (coprime_natCard_hopfMultiplier_G2 q hv hq3 hq4) ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  exact le_finrank_G2_of_coprime_ker q hv π hπ.surjective hπ.ker_le_center hπ.coprime ρ hρ

end Catalog

end ShortestVectorLIP.Degree
