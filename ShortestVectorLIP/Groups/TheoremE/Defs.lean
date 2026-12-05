import Mathlib
import ShortestVectorLIP.Cited.Structural
import ShortestVectorLIP.Groups.HM16.Defs
import ShortestVectorLIP.Groups.Fitting.Defs

/-!
# Theorem E: definitions (M10, workstream WS0)

Milestone M10 replaces the cited `RobinsonBound` and `CollinsTheoremA` (`Cited/Structural.lean`)
by one induction, *Theorem E* of `docs/notes/M10-study.md`, §5. For a class `Q` of finite groups
closed under isomorphisms, normal subgroups and quotients, and a bound `β : ℕ → ℕ` (monotone,
`β k ≥ 60` for `k ≥ 1`), it proves

* **(A)** every finite `G ≤ GL(n, ℂ)` in `Q` has a nilpotent normal subgroup of index at most
  `β(n)^{n-1}`;
* **(B)** every `H ≤ Sym(t)` in `Q` has `|H| ≤ β(t)^{t-1}`,

from a single input **(CF_{Q,β})** about quasisimple groups. This file fixes the encodings in
which Theorem E, its case interfaces (`Groups/TheoremE/Interfaces.lean`) and its assembly
(`Groups/TheoremE/Assembly.lean`) are stated, with the basic API.

## Definitions

* `IsIsoInvariant P`: the property `P` of groups is invariant under isomorphism. The class `Q`
  is `CompositionFactorsSatisfy · P` (`Cited/Structural.lean`) for such a `P`; its closure under
  subnormal subgroups and quotients is `ShortestVectorLIP.Groups.Fitting.CompositionFactors`
  (work package A).
* `AnyGroup` (the class of all groups) and `IsAlternatingAbove c` (isomorphic to `Alt_m`,
  `m > c`, the complement of `NotAlternatingAbove c`).
* `IsAdmissibleBound β`: `β` is monotone and `β k ≥ 60` for `k ≥ 1`.
* `HasNilpotentNormalOfIndexLE G k`: `G` has a nilpotent normal subgroup of index at most `k`,
  the conclusion of `RobinsonBound` (for finite `G`: `[G : F(G)] ≤ k`).
* `FittingBound P n k`, `PermBound P t k`: (A) and (B) for one dimension `n` (degree `t`) and one
  bound `k`, for groups with a faithful representation on an `n`-dimensional complex space
  (acting faithfully on `t` points). These are the forms of the induction hypotheses of the case
  interfaces; the matrix forms are `StatementA`, `StatementB` (`Interfaces.lean`).
* `repStabilizer ρ`: for `ρ : L →* M`, the automorphisms `α` of `L` with `ρ ∘ α` conjugate to
  `ρ` in `M`.
* `CFInput P s`: the input (CF) with a bound function `s`; (CF_{Q,β}) is
  `CFInput P fun d => β d ^ (d - 1)`.

## Main results

* `isIsoInvariant_anyGroup`, `isIsoInvariant_notAlternatingAbove`,
  `isIsoInvariant_isAlternatingAbove`, `compositionFactorsSatisfy_anyGroup`,
  `notAlternatingAbove_or_isAlternatingAbove`.
* `isAdmissibleBound_sixty` (`β ≡ 60`), `isAdmissibleBound_two_mul_pow` (`β n = (2n)^20`),
  `IsAdmissibleBound.pow_le_pow`, `IsAdmissibleBound.one_le_pow`.
* Transport: `fittingBound_of_subgroup`, `permBound_of_subgroup` (it suffices to treat subgroups
  of `GL(V)` and `Sym(X)`), `FittingBound.exists_of_subgroup`, `FittingBound.exists_of_gl`,
  `PermBound.card_le_of_subgroup`, `PermBound.card_le_of_fin`.
* Small cases: `mul_comm_of_finrank_le_one`, `fittingBound_of_le_one`, `permBound_of_le_one`.
* (CF): `repStabilizer_comp_mulEquiv`, `isIrreducibleLin_map_conjEquiv`, and
  `CFInput.card_repStabilizer_le_of_linear`, the input for a representation on an arbitrary
  finite-dimensional space (as it arises for a component acting on a constituent).

## Conventions

* Linear groups are subgroups `G : Subgroup (V ≃ₗ[ℂ] V)` of a finite-dimensional complex space
  `V`, with the notions `HM16.IsIrreducibleLin` and `HM16.IsPrimitiveLin` of
  `Groups/HM16/Defs.lean` (generic in the field). Matrix groups `GL (Fin n) ℂ` enter through
  `HM16.glEquiv` and `HM16.mapGL`.
* Quasisimple groups are `ShortestVectorLIP.IsQuasisimple` (`Groups/Fitting/Defs.lean`: perfect,
  with simple central quotient).
* Everything lives in universe `0`, like `RobinsonBound` on subgroups of `GL (Fin n) ℂ`:
  properties of groups are `P : ∀ (Q : Type) [Group Q], Prop`.

## References

* `docs/notes/M10-study.md`, §5 (Theorem E, (CF_{Q,β})) and §6 (work packages).
* [Rob24] G. R. Robinson, *Bounding the order of complex linear groups and permutation groups
  with selected composition factors*, Trans. Amer. Math. Soc. 377 (2024), 2205–2230.
* [Col07] M. J. Collins, *On Jordan's theorem for complex linear groups*, J. Group Theory 10
  (2007), 411–423.
-/

open Matrix

namespace ShortestVectorLIP.TheoremE

/-! ## Properties of groups -/

section Properties

/-- A property of groups is **invariant under isomorphism**. This is the hypothesis `hPP'` of
`CompositionFactorsSatisfy.of_mulEquiv` and `hP` of `CompositionFactorsSatisfy.of_normal` (at
universe `0`), which makes the class `CompositionFactorsSatisfy · P` closed under isomorphisms,
subnormal subgroups and quotients. -/
def IsIsoInvariant (P : ∀ (Q : Type) [Group Q], Prop) : Prop :=
  ∀ (Q Q' : Type) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q'

/-- The property satisfied by every group: `CompositionFactorsSatisfy · AnyGroup` is the class of
all groups, used for the uniform Jordan bound (`docs/notes/M10-study.md`, §5.5). -/
def AnyGroup : ∀ (Q : Type) [Group Q], Prop :=
  fun _ _ => True

/-- `Q` is isomorphic to an alternating group `Alt_m` with `m > c`, the complement of
`NotAlternatingAbove c` (`notAlternatingAbove_or_isAlternatingAbove`). -/
def IsAlternatingAbove (c : ℕ) (Q : Type) [Group Q] : Prop :=
  ∃ m : ℕ, c < m ∧ Nonempty (Q ≃* alternatingGroup (Fin m))

theorem isIsoInvariant_anyGroup : IsIsoInvariant AnyGroup :=
  fun _ _ _ _ _ _ => trivial

theorem isIsoInvariant_notAlternatingAbove (c : ℕ) : IsIsoInvariant (NotAlternatingAbove c) :=
  fun _ _ _ _ e h => h.of_mulEquiv e

theorem isIsoInvariant_isAlternatingAbove (c : ℕ) : IsIsoInvariant (IsAlternatingAbove c) := by
  rintro Q Q' _ _ e ⟨m, hm, ⟨f⟩⟩
  exact ⟨m, hm, ⟨e.symm.trans f⟩⟩

/-- Every group lies in the class of all groups. -/
theorem compositionFactorsSatisfy_anyGroup (G : Type) [Group G] :
    CompositionFactorsSatisfy G AnyGroup :=
  fun _ _ _ _ _ => trivial

/-- A group is not isomorphic to `Alt_m` for any `m > c`, or it is isomorphic to one. -/
theorem notAlternatingAbove_or_isAlternatingAbove (c : ℕ) (Q : Type) [Group Q] :
    NotAlternatingAbove c Q ∨ IsAlternatingAbove c Q := by
  by_cases h : IsAlternatingAbove c Q
  · exact Or.inr h
  · exact Or.inl fun m hm => ⟨fun e => h ⟨m, hm, ⟨e⟩⟩⟩

end Properties

/-! ## The bound `β` -/

section Bounds

/-- **The conditions on `β`** in Theorem E (`docs/notes/M10-study.md`, §5.1): `β` is monotone
and `β k ≥ 60` for `k ≥ 1`. The instances used are `β ≡ 60` (`isAdmissibleBound_sixty`, for
`RobinsonBound`) and `β n = (2n)^{20}` (`isAdmissibleBound_two_mul_pow`, for the uniform Jordan
bound). -/
structure IsAdmissibleBound (β : ℕ → ℕ) : Prop where
  /-- `β` is monotone. -/
  monotone : Monotone β
  /-- `β k ≥ 60` for `k ≥ 1`. -/
  sixty_le : ∀ k : ℕ, 1 ≤ k → 60 ≤ β k

/-- `β ≡ 60` is admissible. -/
theorem isAdmissibleBound_sixty : IsAdmissibleBound fun _ => 60 :=
  ⟨monotone_const, fun _ _ => le_rfl⟩

/-- `β n = (2n)^{20}` is admissible. -/
theorem isAdmissibleBound_two_mul_pow : IsAdmissibleBound fun n => (2 * n) ^ 20 := by
  refine ⟨?_, fun k hk => ?_⟩
  · intro a b hab
    exact Nat.pow_le_pow_left (by omega) 20
  · calc 60 ≤ 2 ^ 20 := by norm_num
      _ ≤ (2 * k) ^ 20 := Nat.pow_le_pow_left (by omega) 20

namespace IsAdmissibleBound

variable {β : ℕ → ℕ}

theorem pos (hβ : IsAdmissibleBound β) {k : ℕ} (hk : 1 ≤ k) : 0 < β k := by
  have := hβ.sixty_le k hk
  omega

/-- `β k ^ a ≤ β n ^ b` for `k ≤ n`, `n ≥ 1` and `a ≤ b`. -/
theorem pow_le_pow (hβ : IsAdmissibleBound β) {k n a b : ℕ} (hkn : k ≤ n) (hn : 1 ≤ n)
    (hab : a ≤ b) : β k ^ a ≤ β n ^ b :=
  (Nat.pow_le_pow_left (hβ.monotone hkn) a).trans (Nat.pow_le_pow_right (hβ.pos hn) hab)

/-- `60 ^ a ≤ β n ^ a` for `n ≥ 1`. -/
theorem sixty_pow_le (hβ : IsAdmissibleBound β) {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    60 ^ a ≤ β n ^ a :=
  Nat.pow_le_pow_left (hβ.sixty_le n hn) a

/-- The bound `β n ^ (n - 1)` of Theorem E is at least `1`. -/
theorem one_le_pow (hβ : IsAdmissibleBound β) (n : ℕ) : 1 ≤ β n ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.one_le_pow _ _ (hβ.pos hn)

end IsAdmissibleBound

end Bounds

/-! ## Nilpotent normal subgroups of bounded index -/

section NilpotentNormal

/-- `G` has a **nilpotent normal subgroup of index at most `k`**: the conclusion of
`RobinsonBound`. For a finite group this is `[G : F(G)] ≤ k` for the Fitting subgroup
`F(G) = fittingSubgroup G`, which contains every nilpotent normal subgroup. -/
def HasNilpotentNormalOfIndexLE (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ N.index ≤ k

variable {G : Type*} [Group G] {k : ℕ}

/-- Monotonicity in the bound. -/
theorem HasNilpotentNormalOfIndexLE.mono (h : HasNilpotentNormalOfIndexLE G k) {k' : ℕ}
    (hkk' : k ≤ k') : HasNilpotentNormalOfIndexLE G k' := by
  obtain ⟨N, hN, hNn, hNk⟩ := h
  exact ⟨N, hN, hNn, hNk.trans hkk'⟩

/-- Transport along an isomorphism (`exists_isNilpotent_normal_index_le_of_mulEquiv`). -/
theorem HasNilpotentNormalOfIndexLE.of_mulEquiv {H : Type*} [Group H]
    (h : HasNilpotentNormalOfIndexLE H k) (e : G ≃* H) : HasNilpotentNormalOfIndexLE G k :=
  exists_isNilpotent_normal_index_le_of_mulEquiv e h

/-- A nilpotent group is its own nilpotent normal subgroup of index `1`. -/
theorem hasNilpotentNormalOfIndexLE_of_isNilpotent [Group.IsNilpotent G] (hk : 1 ≤ k) :
    HasNilpotentNormalOfIndexLE G k :=
  ⟨⊤, inferInstance, inferInstance, by rw [Subgroup.index_top]; exact hk⟩

end NilpotentNormal

/-! ## The statements (A) and (B) for one dimension -/

section Statements

/-- **Statement (A) of Theorem E** at dimension `n` with bound `k`, in representation form:
every finite group `H` in the class `CompositionFactorsSatisfy · P` with a faithful
representation on an `n`-dimensional complex vector space has a nilpotent normal subgroup of
index at most `k`. The induction hypotheses of the case interfaces have this form: it applies
directly to the groups induced on subspaces and multiplicity spaces. `fittingBound_of_subgroup`
reduces it to subgroups of `GL(V)`, and `FittingBound.exists_of_gl` gives the matrix form. -/
def FittingBound (P : ∀ (Q : Type) [Group Q], Prop) (n k : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H], CompositionFactorsSatisfy H P →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ ρ : H →* (V ≃ₗ[ℂ] V), Function.Injective ρ →
        HasNilpotentNormalOfIndexLE H k

/-- **Statement (B) of Theorem E** at degree `t` with bound `k`, in action form: every group `H`
in the class `CompositionFactorsSatisfy · P` acting faithfully on a set of `t` points has at most
`k` elements. `permBound_of_subgroup` reduces it to subgroups of `Sym(X)`. -/
def PermBound (P : ∀ (Q : Type) [Group Q], Prop) (t k : ℕ) : Prop :=
  ∀ (H : Type) [Group H], CompositionFactorsSatisfy H P →
    ∀ (X : Type) [Finite X], Nat.card X = t → ∀ ρ : H →* Equiv.Perm X,
      Function.Injective ρ → Nat.card H ≤ k

variable {P : ∀ (Q : Type) [Group Q], Prop}

/-- Monotonicity of (A) in the bound. -/
theorem FittingBound.mono {n k k' : ℕ} (h : FittingBound P n k) (hkk' : k ≤ k') :
    FittingBound P n k' :=
  fun H _ _ hH V _ _ _ hV ρ hρ => (h H hH V hV ρ hρ).mono hkk'

/-- Monotonicity of (B) in the bound. -/
theorem PermBound.mono {t k k' : ℕ} (h : PermBound P t k) (hkk' : k ≤ k') :
    PermBound P t k' :=
  fun H _ hH X _ hX ρ hρ => (h H hH X hX ρ hρ).trans hkk'

/-- (A) for a finite linear group `G ≤ GL(V)`. -/
theorem FittingBound.exists_of_subgroup {n k : ℕ} (h : FittingBound P n k) {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V = n)
    (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G] (hG : CompositionFactorsSatisfy G P) :
    HasNilpotentNormalOfIndexLE G k :=
  h G hG V hV G.subtype G.subtype_injective

/-- (A) for a finite group of invertible complex `n × n` matrices. -/
theorem FittingBound.exists_of_gl {n k : ℕ} (h : FittingBound P n k)
    (G : Subgroup (GL (Fin n) ℂ)) [Finite G] (hG : CompositionFactorsSatisfy G P) :
    HasNilpotentNormalOfIndexLE G k :=
  h G hG (Fin n → ℂ) (Module.finrank_fin_fun ℂ)
    ((HM16.glEquiv (Fin n) ℂ).toMonoidHom.comp G.subtype)
    ((HM16.glEquiv (Fin n) ℂ).injective.comp G.subtype_injective)

/-- **Reduction of (A) to linear groups.** If every finite subgroup of `GL(V)` in the class,
`dim V = n`, has a nilpotent normal subgroup of index at most `k`, then `FittingBound P n k`: a
faithful representation maps `H` isomorphically onto its image. -/
theorem fittingBound_of_subgroup (hP : IsIsoInvariant P) {n k : ℕ}
    (h : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G],
        CompositionFactorsSatisfy G P → HasNilpotentNormalOfIndexLE G k) :
    FittingBound P n k := by
  intro H _ _ hH V _ _ _ hV ρ hρ
  have : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  let e : H ≃* ρ.range := MonoidHom.ofInjective hρ
  exact (h V hV ρ.range (hH.of_mulEquiv hP e)).of_mulEquiv e

/-- (B) for a permutation group `H ≤ Sym(X)`. -/
theorem PermBound.card_le_of_subgroup {t k : ℕ} (h : PermBound P t k) {X : Type} [Finite X]
    (hX : Nat.card X = t) (H : Subgroup (Equiv.Perm X)) (hH : CompositionFactorsSatisfy H P) :
    Nat.card H ≤ k :=
  h H hH X hX H.subtype H.subtype_injective

/-- (B) for a permutation group `H ≤ Sym(t)`. -/
theorem PermBound.card_le_of_fin {t k : ℕ} (h : PermBound P t k)
    (H : Subgroup (Equiv.Perm (Fin t))) (hH : CompositionFactorsSatisfy H P) : Nat.card H ≤ k :=
  h.card_le_of_subgroup (Nat.card_eq_fintype_card.trans (Fintype.card_fin t)) H hH

/-- **Reduction of (B) to permutation groups.** If every `H ≤ Sym(X)` in the class, `|X| = t`,
has at most `k` elements, then `PermBound P t k`. -/
theorem permBound_of_subgroup (hP : IsIsoInvariant P) {t k : ℕ}
    (h : ∀ (X : Type) [Finite X], Nat.card X = t → ∀ H : Subgroup (Equiv.Perm X),
      CompositionFactorsSatisfy H P → Nat.card H ≤ k) : PermBound P t k := by
  intro H _ hH X _ hX ρ hρ
  let e : H ≃* ρ.range := MonoidHom.ofInjective hρ
  rw [Nat.card_congr e.toEquiv]
  exact h X hX ρ.range (hH.of_mulEquiv hP e)

end Statements

/-! ## Dimension and degree at most one -/

section Small

/-- Linear automorphisms of a space of dimension at most one commute (they are scalars). -/
theorem mul_comm_of_finrank_le_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hV : Module.finrank K V ≤ 1) (f g : V ≃ₗ[K] V) :
    f * g = g * f := by
  rcases Nat.lt_or_ge (Module.finrank K V) 1 with h0 | h1
  · have : Subsingleton V := (Module.finrank_zero_iff (R := K)).mp (by omega)
    exact LinearEquiv.ext fun x => Subsingleton.elim _ _
  · have h1 : Module.finrank K V = 1 := le_antisymm hV h1
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h1
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hscal : ∀ (h : V ≃ₗ[K] V) (a : K), a • x = h x → ∀ v, h v = a • v := by
      intro h a ha v
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1 hx v
      rw [map_smul, ← ha, smul_comm]
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one h1 hx (f x)
    obtain ⟨b, hb⟩ := exists_smul_eq_of_finrank_eq_one h1 hx (g x)
    refine LinearEquiv.ext fun v => ?_
    change f (g v) = g (f v)
    rw [hscal g b hb v, map_smul, hscal f a ha v, map_smul, hscal g b hb v]
    exact smul_comm b a v

variable {P : ∀ (Q : Type) [Group Q], Prop}

/-- **(A) in dimension at most one**: a group with a faithful representation of degree `≤ 1` is
abelian, hence nilpotent. -/
theorem fittingBound_of_le_one {n : ℕ} (hn : n ≤ 1) : FittingBound P n 1 := by
  intro H _ _ _ V _ _ _ hV ρ hρ
  have : IsMulCommutative H := isMulCommutative_iff.2 fun a b => hρ (by
    rw [map_mul, map_mul]
    exact mul_comm_of_finrank_le_one (hV ▸ hn) _ _)
  exact hasNilpotentNormalOfIndexLE_of_isNilpotent le_rfl

/-- **(B) in degree at most one**: `Sym(X)` is trivial for `|X| ≤ 1`. -/
theorem permBound_of_le_one {t : ℕ} (ht : t ≤ 1) : PermBound P t 1 := by
  intro H _ _ X _ hX ρ hρ
  calc Nat.card H ≤ Nat.card (Equiv.Perm X) := Nat.card_le_card_of_injective ρ hρ
    _ = (Nat.card X).factorial := Nat.card_perm
    _ ≤ 1 := by
      rw [hX]
      interval_cases t <;> simp

end Small

/-! ## The input (CF) -/

section CF

/-- **The stabilizer of a representation in `Aut L`**: the automorphisms `α` of `L` for which
`ρ ∘ α` is conjugate to `ρ` in the target group, that is `ρ (α x) = g * ρ x * g⁻¹` for one `g`
and all `x`. For `ρ : L →* GL (Fin d) ℂ` or `ρ : L →* (W ≃ₗ[ℂ] W)` this is the stabilizer in
`Aut(L)` of the isomorphism class of the module `W` (`docs/notes/M10-study.md`, §5.1:
`{α ∈ Aut(L) : W^α ≅ W}`). -/
def repStabilizer {L M : Type*} [Group L] [Group M] (ρ : L →* M) : Subgroup (MulAut L) where
  carrier := {α | ∃ g : M, ∀ x : L, ρ (α x) = g * ρ x * g⁻¹}
  mul_mem' := by
    rintro α β ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨g * h, fun x => ?_⟩
    rw [MulAut.mul_apply, hg, hh]
    group
  one_mem' := ⟨1, fun x => by simp⟩
  inv_mem' := by
    rintro α ⟨g, hg⟩
    refine ⟨g⁻¹, fun x => ?_⟩
    have h := hg (α⁻¹ x)
    rw [MulAut.inv_apply, MulEquiv.apply_symm_apply] at h
    rw [MulAut.inv_apply, inv_inv, h]
    group

theorem mem_repStabilizer {L M : Type*} [Group L] [Group M] {ρ : L →* M} {α : MulAut L} :
    α ∈ repStabilizer ρ ↔ ∃ g : M, ∀ x : L, ρ (α x) = g * ρ x * g⁻¹ :=
  Iff.rfl

/-- The stabilizer does not change under an isomorphism of the target group. -/
theorem repStabilizer_comp_mulEquiv {L M M' : Type*} [Group L] [Group M] [Group M']
    (ρ : L →* M) (φ : M ≃* M') : repStabilizer (φ.toMonoidHom.comp ρ) = repStabilizer ρ := by
  ext α
  simp only [mem_repStabilizer, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨φ.symm g, fun x => φ.injective ?_⟩
    rw [hg x, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  · rintro ⟨g, hg⟩
    exact ⟨φ g, fun x => by rw [hg x, map_mul, map_mul, map_inv]⟩

/-- Irreducibility is preserved by transporting a linear group along a linear isomorphism. -/
theorem isIrreducibleLin_map_conjEquiv {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] (e : V ≃ₗ[F] V') {G : Subgroup (V ≃ₗ[F] V)}
    (hG : HM16.IsIrreducibleLin G) :
    HM16.IsIrreducibleLin (G.map (HM16.conjEquiv e).toMonoidHom) := by
  obtain ⟨hnt, hinv⟩ := hG
  refine ⟨e.injective.nontrivial, fun W hW => ?_⟩
  have hU : HM16.IsInvariantLin G (W.comap (e : V →ₗ[F] V')) := by
    intro g hg v hv
    rw [Submodule.mem_comap] at hv ⊢
    have := hW _ ⟨g, hg, rfl⟩ (e v) hv
    rwa [MulEquiv.coe_toMonoidHom, HM16.conjEquiv_apply, LinearEquiv.symm_apply_apply] at this
  rcases hinv _ hU with h | h
  · refine Or.inl (eq_bot_iff.mpr fun w hw => ?_)
    have hmem : e.symm w ∈ W.comap (e : V →ₗ[F] V') := by
      rw [Submodule.mem_comap]
      simpa using hw
    rw [h, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    simpa using congrArg e hmem
  · refine Or.inr (eq_top_iff.mpr fun w _ => ?_)
    have hmem : e.symm w ∈ W.comap (e : V →ₗ[F] V') := by
      rw [h]
      exact Submodule.mem_top
    rw [Submodule.mem_comap] at hmem
    simpa using hmem

/-- **The input (CF_{Q,s})** (`docs/notes/M10-study.md`, §5.1, with a general bound function
`s`; (CF_{Q,β}) is `CFInput P fun d => β d ^ (d - 1)`): for every finite quasisimple group `L`
whose central quotient `L ⧸ Z(L)` has the property `P`, and every faithful irreducible
representation `ρ : L →* GL (Fin d) ℂ`, the automorphisms `α` of `L` with `ρ ∘ α` conjugate to
`ρ` form a subgroup of `Aut(L)` of order at most `s d`.

In Theorem E it bounds the action of the normalizer of a component `Lᵢ` on `Lᵢ`, through the
faithful irreducible constituent of `Lᵢ` (the case `LinearPrimitiveComponentCase`). Only the
quotient `L ⧸ Z(L)` is required to have `P`, since that is what the class
`CompositionFactorsSatisfy · P` gives for a component. In dimension `0` there is no irreducible
representation (`HM16.IsIrreducibleLin` asks for a nonzero space). The form for a representation
on an arbitrary finite-dimensional space is `CFInput.card_repStabilizer_le_of_linear`. -/
def CFInput (P : ∀ (Q : Type) [Group Q], Prop) (s : ℕ → ℕ) : Prop :=
  ∀ (L : Type) [Group L] [Finite L], IsQuasisimple L → P (L ⧸ Subgroup.center L) →
    ∀ (d : ℕ) (ρ : L →* GL (Fin d) ℂ), Function.Injective ρ →
      HM16.IsIrreducibleLin (HM16.mapGL ρ.range) → Nat.card (repStabilizer ρ) ≤ s d

variable {P : ∀ (Q : Type) [Group Q], Prop} {s : ℕ → ℕ}

/-- Monotonicity of (CF) in the bound. -/
theorem CFInput.mono (h : CFInput P s) {s' : ℕ → ℕ} (hss' : ∀ d, s d ≤ s' d) : CFInput P s' :=
  fun L _ _ hL hX d ρ hρ hirr => (h L hL hX d ρ hρ hirr).trans (hss' d)

/-- (CF) for a smaller class of quasisimple groups. -/
theorem CFInput.of_imp (h : CFInput P s) {P' : ∀ (Q : Type) [Group Q], Prop}
    (hP'P : ∀ (Q : Type) [Group Q], P' Q → P Q) : CFInput P' s :=
  fun L _ _ hL hX d ρ hρ hirr => h L hL (hP'P _ hX) d ρ hρ hirr

/-- **(CF) for a representation on an arbitrary finite-dimensional space**: for a faithful
irreducible `ρ : L →* (W ≃ₗ[ℂ] W)`, the automorphisms `α` of `L` with `ρ ∘ α` conjugate to `ρ`
number at most `s (dim W)`. (Choose a basis of `W`; conjugation in `GL(W)` and in
`GL (Fin d) ℂ` correspond.) -/
theorem CFInput.card_repStabilizer_le_of_linear (h : CFInput P s) {L : Type} [Group L]
    [Finite L] (hL : IsQuasisimple L) (hX : P (L ⧸ Subgroup.center L)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) (hirr : HM16.IsIrreducibleLin ρ.range) :
    Nat.card (repStabilizer ρ) ≤ s (Module.finrank ℂ W) := by
  set d := Module.finrank ℂ W
  let e : W ≃ₗ[ℂ] (Fin d → ℂ) :=
    LinearEquiv.ofFinrankEq W (Fin d → ℂ) (Module.finrank_fin_fun ℂ).symm
  let φ : (W ≃ₗ[ℂ] W) ≃* GL (Fin d) ℂ := (HM16.conjEquiv e).trans (HM16.glEquiv (Fin d) ℂ).symm
  have hmap : HM16.mapGL (φ.toMonoidHom.comp ρ).range =
      ρ.range.map (HM16.conjEquiv e).toMonoidHom := by
    rw [HM16.mapGL, MonoidHom.range_comp, Subgroup.map_map]
    congr 1
    exact MonoidHom.ext fun g => (HM16.glEquiv (Fin d) ℂ).apply_symm_apply _
  have key := h L hL hX d (φ.toMonoidHom.comp ρ) (φ.injective.comp hρ)
    (hmap ▸ isIrreducibleLin_map_conjEquiv e hirr)
  rwa [repStabilizer_comp_mulEquiv] at key

end CF

end ShortestVectorLIP.TheoremE
