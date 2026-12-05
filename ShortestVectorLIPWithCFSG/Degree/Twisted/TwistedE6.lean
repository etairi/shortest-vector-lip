import CFSGCorollary.LieType.Twisted.TwistedE6.TwoGenerated
import CFSG.Adapters.TauCetiExceptional.EvenAll
import CFSG.LieType.Simplicity.Exceptional
import CFSG.LieType.Steinberg.TwistedE6.Clause0
import CFSG.LieType.Steinberg.TwistedE6.Local
import CFSG.LieType.Steinberg.CentralExt.TwistedE6Torus
import CFSG.LieType.Chevalley.RootCommutatorReduction
import ShortestVectorLIPWithCFSG.Degree.Twisted.Multiplier
import ShortestVectorLIP.Groups.Degree.Twisted.Torus
import ShortestVectorLIP.Groups.Degree.Arith.Formulas
import ShortestVectorLIP.Groups.Fitting.Quasisimple

/-!
# Degree bounds for the groups `²E₆(q)` (M10 data plan §4, row `²E₆`)

`DegreeBound` for TauCeti's catalog groups `twistedE6 q` with the bound `q⁴`
(`degTwistedE6 q`), configuration (H) of the plan on the `ρ`-fixed `D₄` subsystem. The model is
CFSG's `fixedGroup K θ` (the fixed points of the graph-field automorphism of the minuscule `E₆`
group over `K = GF(q²)`, `θ c = c ^ q`), which maps onto the catalog group
(`CFSG.LieType.Simplicity.twistedIsogeny`, `CFSG.TauCetiBridge.Even.chevalleyBridgesAll`, as in
`CFSGCorollary.twoGenerated_twistedE6`); since `fixedGroup K θ` is quasisimple
(`CFSG.LieType.Steinberg.TwistedE6.fixedGroup_isQuasisimple_of_four_le_card`), the kernel is
central.

The highest root `α̃ = (1,2,2,3,2,1)` (Bourbaki numbering) and the four pairs of `ρ`-fixed roots
`γᵢ + δᵢ = α̃` with `α₂`-coefficient `1` (`e6Gam`, `e6Del`: `010000 + 112321`,
`010100 + 112221`, `011110 + 111211`, `011210 + 111111`, M10 Phase 0b, Table C) give the
Heisenberg group: the root elements `x_γ(c)` with `θ c = c` lie in `fixedGroup K θ` (twist sign
`+1` on `ρ`-fixed roots, `CFSG.LieType.Steinberg.TwistedE6.xFixed`), `x_{α̃}` commutes with all
of them, `x_{γᵢ}` and `x_{γⱼ}` commute, `x_{δⱼ}` and `x_{γᵢ}` commute for `i ≠ j` (the sums
have `α₂`-coefficient `2` and are not `α̃`, hence not roots), and
`[x_{δᵢ}(b), x_{γᵢ}(a)] = x_{α̃}(± b a)` (`MinData.Valid.commutator_xm_commSign`). The Heisenberg
lemma over the fixed field `F_q` (toolkit T0 + T2) gives `q⁴` for every central extension whose
kernel has order prime to `p`. `x_{α̃}(1)` is not central: its commutator with `x_{−α₂}(1)` is
the nontrivial root element `x_{α̃−α₂}(±1)`.

## Main results

* `pow_four_le_finrank_twistedE6_of_cover`: the bound for quotients of `fixedGroup K θ` with
  central kernel.
* `degreeBound_twistedE6_all` (`q ≠ 2`):
  `DegreeBound (CFSGIndex.lie ⟨twistedE6 q, hv⟩).Group (degTwistedE6 q.card)`.
* `le_finrank_twistedE6_of_coprime_ker`: the same bound for every central extension whose kernel
  has order prime to `p`, for every `q` (for `²E₆(2)` the covers of odd order, plan §5).

## References

* `docs/notes/M10-data-plan.md`, §4 (row `²E₆`), §5 (row `²E₆(2)`);
  `docs/notes/M10-phase0b.md`, Table C.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.TwistedE6 (fixedGroup xFixed xFixed_val rho)
open CFSG.LieType.Steinberg.Minuscule (e6Data_valid)
open CFSG.LieType.Steinberg.CentralExt.TwistedE6Closed (fixedSubfield theta_coe
  card_fixedSubfield_of_card theta_theta_of_card)
open scoped commutatorElement

/-! ## Roots -/

/-- The highest root `α̃ = (1, 2, 2, 3, 2, 1)` of `E₆`. -/
def e6High : Fin (Tag.rank .E6) → ℤ := ![1, 2, 2, 3, 2, 1]

/-- The four `ρ`-fixed roots with `α₂`-coefficient `1` and `α₁`-coefficient `0`. -/
def e6Gam : Fin 4 → Fin (Tag.rank .E6) → ℤ :=
  ![![0, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 1, 1, 1, 0], ![0, 1, 1, 2, 1, 0]]

/-- Their partners `δᵢ = α̃ − γᵢ`. -/
def e6Del : Fin 4 → Fin (Tag.rank .E6) → ℤ :=
  ![![1, 1, 2, 3, 2, 1], ![1, 1, 2, 2, 2, 1], ![1, 1, 1, 2, 1, 1], ![1, 1, 1, 1, 1, 1]]

/-- The negative simple root `−α₂`. -/
def e6NegA2 : Fin (Tag.rank .E6) → ℤ := ![0, -1, 0, 0, 0, 0]

theorem isRoot_e6High : IsRoot .E6 e6High :=
  CFSG.LieType.Chevalley.RootOps.isRootB_iff.1 (by decide)

theorem isRoot_e6Gam (i : Fin 4) : IsRoot .E6 (e6Gam i) :=
  CFSG.LieType.Chevalley.RootOps.isRootB_iff.1 (by revert i; decide)

theorem isRoot_e6Del (i : Fin 4) : IsRoot .E6 (e6Del i) :=
  CFSG.LieType.Chevalley.RootOps.isRootB_iff.1 (by revert i; decide)

theorem isRoot_e6NegA2 : IsRoot .E6 e6NegA2 :=
  CFSG.LieType.Chevalley.RootOps.isRootB_iff.1 (by decide)

theorem isRoot_e6High_add_e6NegA2 : IsRoot .E6 (e6High + e6NegA2) :=
  CFSG.LieType.Chevalley.RootOps.isRootB_iff.1 (by decide)

theorem not_isRoot_of_isRootB {v : Fin (Tag.rank .E6) → ℤ}
    (h : CFSG.LieType.Chevalley.RootOps.isRootB .E6 v = false) : ¬ IsRoot .E6 v := fun hv => by
  rw [← CFSG.LieType.Chevalley.RootOps.isRootB_iff, h] at hv
  exact Bool.false_ne_true hv

theorem rho_e6High : rho e6High = e6High := by decide

theorem rho_e6Gam (i : Fin 4) : rho (e6Gam i) = e6Gam i := by revert i; decide

theorem rho_e6Del (i : Fin 4) : rho (e6Del i) = e6Del i := by revert i; decide

theorem rho_e6NegA2 : rho e6NegA2 = e6NegA2 := by decide

theorem e6Del_add_e6Gam (i : Fin 4) : e6Del i + e6Gam i = e6High := by revert i; decide

theorem e6Del_add_e6Gam_ne_zero (i j : Fin 4) : e6Del j + e6Gam i ≠ 0 := by revert i j; decide

theorem not_isRoot_e6Del_add_e6Gam {i j : Fin 4} (hji : j ≠ i) :
    ¬ IsRoot .E6 (e6Del j + e6Gam i) :=
  not_isRoot_of_isRootB (by revert i j; decide)

theorem e6High_add_e6Gam_ne_zero (i : Fin 4) : e6High + e6Gam i ≠ 0 := by revert i; decide

theorem not_isRoot_e6High_add_e6Gam (i : Fin 4) : ¬ IsRoot .E6 (e6High + e6Gam i) :=
  not_isRoot_of_isRootB (by revert i; decide)

theorem e6Del_add_e6High_ne_zero (i : Fin 4) : e6Del i + e6High ≠ 0 := by revert i; decide

theorem not_isRoot_e6Del_add_e6High (i : Fin 4) : ¬ IsRoot .E6 (e6Del i + e6High) :=
  not_isRoot_of_isRootB (by revert i; decide)

theorem e6Gam_add_e6Gam_ne_zero (i j : Fin 4) : e6Gam i + e6Gam j ≠ 0 := by revert i j; decide

theorem not_isRoot_e6Gam_add_e6Gam (i j : Fin 4) : ¬ IsRoot .E6 (e6Gam i + e6Gam j) :=
  not_isRoot_of_isRootB (by revert i j; decide)

/-! ## Root elements of `fixedGroup K θ` and their relations -/

section Relations

variable {k : Type} [Field k] (θ : k →+* k)

/-- Two root elements commute if the sum of the roots is not a root. -/
theorem xm_commute_of_not_isRoot {γ δ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ)
    (hδ : IsRoot .E6 δ) (hne : γ + δ ≠ 0) (hnr : ¬ IsRoot .E6 (γ + δ)) (c d : k) :
    e6Data_valid.xm k γ c * e6Data_valid.xm k δ d = e6Data_valid.xm k δ d * e6Data_valid.xm k γ c :=
  commutatorElement_eq_one_iff_mul_comm.mp ((e6Data_valid.commutator_xm k hγ hδ hne).2 hnr c d)

/-- The center `t ↦ x_{α̃}(t)` over the fixed field. -/
noncomputable def e6Z (t : fixedSubfield θ) : fixedGroup k θ :=
  xFixed θ isRoot_e6High rho_e6High (t : k) (theta_coe θ t)

/-- `a ↦ x_{γᵢ}(a)` over the fixed field. -/
noncomputable def e6X (i : Fin 4) (a : fixedSubfield θ) : fixedGroup k θ :=
  xFixed θ (isRoot_e6Gam i) (rho_e6Gam i) (a : k) (theta_coe θ a)

/-- `b ↦ x_{δᵢ}(b)` over the fixed field. -/
noncomputable def e6Y (i : Fin 4) (b : fixedSubfield θ) : fixedGroup k θ :=
  xFixed θ (isRoot_e6Del i) (rho_e6Del i) (b : k) (theta_coe θ b)

theorem e6Z_add (s t : fixedSubfield θ) : e6Z θ (s + t) = e6Z θ s * e6Z θ t :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, e6Z, e6Z, e6Z, xFixed_val, xFixed_val, xFixed_val, Subfield.coe_add,
      e6Data_valid.xm_add])

theorem e6Z_commute_e6X (t : fixedSubfield θ) (i : Fin 4) (a : fixedSubfield θ) :
    e6Z θ t * e6X θ i a = e6X θ i a * e6Z θ t :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, e6Z, e6X, xFixed_val, xFixed_val]
    exact xm_commute_of_not_isRoot isRoot_e6High (isRoot_e6Gam i) (e6High_add_e6Gam_ne_zero i)
      (not_isRoot_e6High_add_e6Gam i) _ _)

theorem e6Y_commute_e6Z (i : Fin 4) (b t : fixedSubfield θ) :
    e6Y θ i b * e6Z θ t = e6Z θ t * e6Y θ i b :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, e6Z, e6Y, xFixed_val, xFixed_val]
    exact xm_commute_of_not_isRoot (isRoot_e6Del i) isRoot_e6High (e6Del_add_e6High_ne_zero i)
      (not_isRoot_e6Del_add_e6High i) _ _)

theorem e6X_commute_e6X (i j : Fin 4) (a a' : fixedSubfield θ) :
    e6X θ i a * e6X θ j a' = e6X θ j a' * e6X θ i a :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, e6X, e6X, xFixed_val, xFixed_val]
    exact xm_commute_of_not_isRoot (isRoot_e6Gam i) (isRoot_e6Gam j)
      (e6Gam_add_e6Gam_ne_zero i j) (not_isRoot_e6Gam_add_e6Gam i j) _ _)

theorem e6Y_commute_e6X {i j : Fin 4} (hji : j ≠ i) (b a : fixedSubfield θ) :
    e6Y θ j b * e6X θ i a = e6X θ i a * e6Y θ j b :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, e6Y, e6X, xFixed_val, xFixed_val]
    exact xm_commute_of_not_isRoot (isRoot_e6Del j) (isRoot_e6Gam i)
      (e6Del_add_e6Gam_ne_zero i j) (not_isRoot_e6Del_add_e6Gam hji) _ _)

/-- The commutator sign of the pair `(δᵢ, γᵢ)`. -/
noncomputable def e6Sign (i : Fin 4) : ℤ :=
  e6Data_valid.commSign k (e6Del i) (e6Gam i)

theorem e6Sign_eq (i : Fin 4) : e6Sign (k := k) i = 1 ∨ e6Sign (k := k) i = -1 :=
  e6Data_valid.commSign_eq_one_or k (e6Del i) (e6Gam i)

/-- **The Heisenberg relation**: `x_{δᵢ}(b) x_{γᵢ}(a) x_{δᵢ}(b)⁻¹ = x_{γᵢ}(a) x_{α̃}(s b a)`. -/
theorem e6Y_conj_e6X (i : Fin 4) (b a t : fixedSubfield θ)
    (ht : (t : k) = (e6Sign (k := k) i : k) * b * a) :
    e6Y θ i b * e6X θ i a * (e6Y θ i b)⁻¹ = e6X θ i a * e6Z θ t := by
  have hc : ⁅e6Y θ i b, e6X θ i a⁆ = e6Z θ t := Subtype.ext (by
    rw [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, Subgroup.coe_inv, ← commutatorElement_def, e6Y, e6X, e6Z, xFixed_val,
      xFixed_val, xFixed_val,
      e6Data_valid.commutator_xm_commSign k (isRoot_e6Del i) (isRoot_e6Gam i)
        (e6Del_add_e6Gam_ne_zero i i) (by rw [e6Del_add_e6Gam]; exact isRoot_e6High),
      e6Del_add_e6Gam, ht]
    rfl)
  rw [commutatorElement_def] at hc
  calc e6Y θ i b * e6X θ i a * (e6Y θ i b)⁻¹ =
      e6Y θ i b * e6X θ i a * (e6Y θ i b)⁻¹ * (e6X θ i a)⁻¹ * e6X θ i a := by group
    _ = e6Z θ t * e6X θ i a := by rw [hc]
    _ = e6X θ i a * e6Z θ t := (e6Z_commute_e6X θ t i a)

/-- `x_{α̃}(c)` is not central for `c ≠ 0`. -/
theorem e6Z_not_mem_center (t : fixedSubfield θ) (ht : t ≠ 0) :
    e6Z θ t ∉ Subgroup.center (fixedGroup k θ) := by
  intro hcen
  have hw := Subgroup.mem_center_iff.mp hcen
    (xFixed θ isRoot_e6NegA2 rho_e6NegA2 (1 : k) (map_one θ))
  have hcomm : ⁅e6Data_valid.xm k e6High (t : k), e6Data_valid.xm k e6NegA2 (1 : k)⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    have h := congrArg Subtype.val hw
    rw [Subgroup.coe_mul, Subgroup.coe_mul, xFixed_val, e6Z, xFixed_val] at h
    exact h.symm
  rw [e6Data_valid.commutator_xm_commSign k isRoot_e6High isRoot_e6NegA2 (by decide)
    isRoot_e6High_add_e6NegA2, ← e6Data_valid.xm_zero k (e6High + e6NegA2)] at hcomm
  have h0 := e6Data_valid.xm_injective k isRoot_e6High_add_e6NegA2 hcomm
  have hs := e6Data_valid.commSign_eq_one_or k e6High e6NegA2
  rcases hs with hs | hs <;> rw [hs] at h0 <;> simp at h0 <;> exact ht h0

end Relations

/-! ## The bound -/

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **The degree bound for quotients of `²E₆`** (plan §4, row `²E₆`, configuration (H)): let
`k` be a finite field with `q²` elements of characteristic `p`, `θ c = c ^ q`,
`φ : fixedGroup k θ →* X` with central kernel, and `π : L →* X` a central extension whose kernel
has order prime to `p`. Every faithful representation of `L` has dimension at least `q⁴`. -/
theorem pow_four_le_finrank_twistedE6_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {k : Type} [Field k] [Finite k] {p q : ℕ} [CharP k p]
    {θ : k →+* k} (hk : Nat.card k = q ^ 2) (hθq : ∀ c : k, θ c = c ^ q) {X : Type*} [Group X]
    (φ : fixedGroup k θ →* X) (hφ : φ.ker ≤ Subgroup.center (fixedGroup k θ)) {L : Type*}
    [Group L] [Finite L] {π : L →* X} (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W))
    (hρ : Function.Injective ρ) : q ^ 4 ≤ finrank K W := by
  have hpe : ∀ g : fixedGroup k θ, (∃ γ, ∃ hγ : IsRoot .E6 γ, ∃ hfix : rho γ = γ, ∃ c hc,
      g = xFixed θ hγ hfix c hc) → IsPElement p (φ g) := by
    rintro g ⟨γ, hγ, hfix, c, hc, rfl⟩
    have hpow : ∀ m : ℕ, e6Data_valid.xm k γ c ^ m = e6Data_valid.xm k γ (m * c) := by
      intro m
      induction m with
      | zero => rw [pow_zero, Nat.cast_zero, zero_mul, e6Data_valid.xm_zero]
      | succ m ih => rw [pow_succ, ih, ← e6Data_valid.xm_add, Nat.cast_succ, add_one_mul]
    refine IsPElement.map ⟨1, Subtype.ext ?_⟩ φ
    rw [pow_one, SubmonoidClass.coe_pow, xFixed_val, OneMemClass.coe_one, hpow,
      CharP.cast_eq_zero, zero_mul, e6Data_valid.xm_zero]
  have key := card_mul_prod_card_le_finrank_of_heisenberg_center_torus_of_cover hπ ρ hρ
    (M := fun _ : Fin 4 => fixedSubfield θ) (N := fun _ : Fin 4 => fixedSubfield θ)
    (fun t => φ (e6Z θ t)) (fun i a => φ (e6X θ i a)) (fun i b => φ (e6Y θ i b))
    (fun i a => AddMonoidHom.mulLeft ((e6Sign (k := k) i : fixedSubfield θ) * a))
    (fun _ : Unit => 1) (fun _ => 1)
    (fun t => hpe _ ⟨_, _, _, _, _, rfl⟩) (fun i a => hpe _ ⟨_, _, _, _, _, rfl⟩)
    (fun i b => hpe _ ⟨_, _, _, _, _, rfl⟩)
    (fun s t => by rw [e6Z_add, map_mul])
    (fun t i a => by rw [← map_mul, ← map_mul, e6Z_commute_e6X])
    (fun i j a a' => by rw [← map_mul, ← map_mul, e6X_commute_e6X])
    (fun i b t => by rw [← map_mul, ← map_mul, e6Y_commute_e6Z])
    (fun i j b a hji => by rw [← map_mul, ← map_mul, e6Y_commute_e6X θ hji])
    (fun i b a => by
      rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, e6Y_conj_e6X θ i b a _ ?_]
      simp only [AddMonoidHom.coe_mulLeft, Subfield.coe_mul]
      push_cast
      ring)
    (fun i b hb t => by
      have hs : (e6Sign (k := k) i : fixedSubfield θ) ≠ 0 := by
        rcases e6Sign_eq (k := k) i with h | h <;> rw [h] <;> simp
      refine ⟨t * ((e6Sign (k := k) i : fixedSubfield θ) * b)⁻¹, ?_⟩
      simp only [AddMonoidHom.coe_mulLeft]
      field_simp)
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ t => by rw [inv_one, one_mul, mul_one, one_mul]) (t₀ := 1) (by
      intro h1
      exact e6Z_not_mem_center θ 1 one_ne_zero (hφ (MonoidHom.mem_ker.mpr h1)))
  rw [Nat.card_unique, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_fixedSubfield_of_card θ hk hθq] at key
  exact key

/-- **The bound for the catalog group `²E₆(q)`** and its central extensions of order prime to
`p` (through `twistedIsogeny` and the catalogue bridge; the kernel is central because
`fixedGroup K θ` is quasisimple). -/
theorem degTwistedE6_le_finrank_of_coprimeCentralExt [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid)
    {L : Type*} [Group L] [Finite L] {π : L →* (CFSGIndex.lie ⟨.twistedE6 q, hv⟩).Group}
    (hπ : IsCoprimeCentralExt π q.p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) :
    degTwistedE6 q.card ≤ finrank K W := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hn : 2 * q.exponent ≠ 0 := by have := q.exponent_pos; omega
  have hKc : Nat.card (GaloisField q.p (2 * q.exponent)) = q.card ^ 2 := by
    rw [GaloisField.card q.p _ hn, PrimePower.card_def, ← pow_mul, mul_comm]
  set F := GaloisField q.p (2 * q.exponent)
  let θ : F →+* F := iterateFrobenius F q.p q.exponent
  have hθq : ∀ c : F, θ c = c ^ q.card := fun c => by
    rw [PrimePower.card_def]
    exact iterateFrobenius_def _ _ c
  have hθ : ∀ c : F, θ (θ c) = c := theta_theta_of_card hKc hθq
  have hq2 : 2 ≤ q.card :=
    q.prime_p.two_le.trans (Nat.le_self_pow (by have := q.exponent_pos; omega) _)
  have hK4 : 4 ≤ Nat.card F := by rw [hKc]; nlinarith
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.twistedE6 q hv F hKc θ hθq
  let φ := (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center _))).comp
    (CFSG.LieType.Simplicity.twistedIsogeny θ hθ hK4)
  have hsurj : Function.Surjective φ := e.surjective.comp ((QuotientGroup.mk'_surjective _).comp
    (CFSG.LieType.Simplicity.twistedIsogeny_surjective θ hθ hK4))
  have hQ := CFSG.LieType.Steinberg.TwistedE6.fixedGroup_isQuasisimple_of_four_le_card θ hθ hK4
  have hQ' : ShortestVectorLIP.IsQuasisimple (fixedGroup F θ) := ⟨hQ.1, hQ.2.1⟩
  have hnt : Nontrivial (CFSGIndex.lie ⟨.twistedE6 q, hv⟩).Group := by
    obtain ⟨a, b, hab⟩ :=
      (CFSG.LieType.Simplicity.isQuasisimple_derived_twistedFixedGroup θ hθ hK4).2.2
    have : Nontrivial (CFSG.Blueprint.DerivedCentralQuotient
        (CFSG.Blueprint.twistedFixedGroup .E6 F θ)) :=
      ⟨⟨a * b, b * a, hab⟩⟩
    exact e.symm.toEquiv.nontrivial
  have hφ : φ.ker ≤ Subgroup.center (fixedGroup F θ) := by
    rcases hQ'.le_center_or_eq_top φ.ker with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx⟩ := @exists_ne _ hnt 1
      obtain ⟨g, rfl⟩ := hsurj x
      exact hx (MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top g))
  have key := pow_four_le_finrank_twistedE6_of_cover hKc hθq φ hφ hπ ρ hρ
  exact key

/-- **`DegreeBound` for `²E₆(q)`, `q ≠ 2`** (plan §4, row `²E₆`): every faithful irreducible
complex representation of every finite perfect central extension of the catalog group has
dimension at least `degTwistedE6 q = q⁴`. -/
theorem degreeBound_twistedE6_all (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid)
    (h2 : q.card ≠ 2) :
    DegreeBound (CFSGIndex.lie ⟨.twistedE6 q, hv⟩).Group (degTwistedE6 q.card) :=
  degreeBound_of_coprime_hopfMultiplier (coprime_natCard_hopfMultiplier_twistedE6 q hv h2)
    fun _ _ _ _ hπ _ _ _ _ ρ hρ => degTwistedE6_le_finrank_of_coprimeCentralExt q hv hπ ρ hρ

/-- **`²E₆(q)`, central extensions with kernel of order prime to `p`**, for every `q` (for
`²E₆(2)` the covers of odd order, plan §5): the bound `degTwistedE6 q = q⁴`. -/
theorem le_finrank_twistedE6_of_coprime_ker (q : PrimePower)
    (hv : (LieTypeIndex.twistedE6 q).Valid) {L : Type} [Group L] [Finite L]
    (π : L →* (CFSGIndex.lie ⟨.twistedE6 q, hv⟩).Group) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : degTwistedE6 q.card ≤ finrank ℂ W :=
  degTwistedE6_le_finrank_of_coprimeCentralExt q hv ⟨hπ, hker, hcop⟩ ρ hρ

end ShortestVectorLIP.Degree
