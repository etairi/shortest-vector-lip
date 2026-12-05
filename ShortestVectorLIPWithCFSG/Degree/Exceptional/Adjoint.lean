import CFSGCorollary.LieType.Chevalley.Adjoint
import CFSGCorollary.LieType.Steinberg.Diagonal
import CFSG.Blueprint.ChevalleyRootArtifact
import CFSG.LieType.Chevalley.PinnedBridge
import CFSG.LieType.Steinberg.RankTwo.G2Comm
import ShortestVectorLIP.Groups.Degree.Exceptional.RootHeisenberg

/-!
# Degree bounds for the covers of the exceptional adjoint groups (M10 data plan §4, D2)

For `τ ∈ {E₆, E₇, E₈, F₄, G₂}`, a finite field `F` of characteristic `p` and a central extension
`π : L →* adjointGroup τ F` of CFSG's adjoint Chevalley group whose kernel has order prime to `p`,
every faithful representation of `L` over an algebraically closed field of characteristic zero
has dimension at least `q^10`, `q^16`, `q^28`, `q^4`, resp. `(q − 1) q` (`q = |F|`). This is the
uniform argument of `docs/notes/M10-data-plan.md`, §4 (the Heisenberg radical of the parabolic
subgroup of the highest root, `Groups/Degree/Exceptional/RootHeisenberg.lean`), applied to the
Steinberg systems of CFSGCorollary on the adjoint groups:

* `E₆, E₇, E₈`: `CFSGCorollary.exists_steinbergSystem_adjointGroup` (root elements
  `xPar (rootOperatorFamily τ)`, unit commutator constants);
* `F₄`: the same Steinberg system, with the commutator constants `±1` of
  `CFSGCorollary.commutator_xPar_pair_F4` for the four pairs of long roots (that lemma needs
  `γ − (α̃ − γ)` not to be a root, checked in `not_mem_artifactRoots_f4Half`; the three pairs of
  short roots are not used: by Chevalley's structure constants `N = ±(r + 1)` with `r = 1` their
  constant is `±2`, which vanishes in characteristic `2`);
* `G₂`: `CFSGCorollary.exists_steinbergSystem_adjointGroup_G2` (pinned root elements), the long
  pair `(b, 3a + b)` with constant `±1` (from CFSG's commutator table `g2CommPairsOne`, entry
  `(0, 3) ↦ (1, 1, 7, 1)`, in the `xPar` normalization, transported along
  `CFSG.LieType.Chevalley.RootOperatorFamily.pinnedX_eq_eltUnit`), and the torus
  `CFSGCorollary.weylTorusElement` of the long simple root, which scales `X_{3a+2b}` by `t`.

The root-system facts (CFSG's labelling of the simple roots) are checked by `decide +kernel` on
CFSG's root lists `Tag.artifactRoots` (`CFSG.Blueprint.Chevalley.isRoot_iff_mem_artifactRoots`),
bundled in `IsHeisenbergConfig`: the level functional is the coordinate `k` of the simple root
attached to the extended node (`α₂`, `α₁`, `α₈`, `α₁`, `α₂` = long simple root of Bourbaki's
labelling for `E₆`, `E₇`, `E₈`, `F₄`, `G₂`), every root has level `≤ 2`, the highest root is the
only root of level `2`, and the half `γ` is a list of roots of level `1`, one from each chosen
pair `{γ, α̃ − γ}`.

## Main results

* `IsHeisenbergConfig` and its consequences `IsHeisenbergConfig.isRoot_top`,
  `IsHeisenbergConfig.level_le_two`, …; the configurations `isHeisenbergConfig_E6`, `…_E7`,
  `…_E8`, `…_F4`, `…_G2` (`10`, `16`, `28`, `4`, `1` pairs).
* `pow_le_finrank_adjointGroup_E_of_cover` (`E₆`, `E₇`, `E₈`, any configuration),
  `pow_le_finrank_adjointGroup_E6_of_cover`, `…_E7_…`, `…_E8_…`,
  `pow_le_finrank_adjointGroup_F4_of_cover`,
  `card_sub_one_mul_le_finrank_adjointGroup_G2_of_cover`: the bounds above;
  `commutatorElement_xPar_G2_long`: the long-pair commutator of `G₂`.

The catalog groups and their multipliers are in
`ShortestVectorLIPWithCFSG/Degree/Exceptional/Catalog.lean`.

## References

* `docs/notes/M10-data-plan.md`, §4 (rows `E₆, E₇, E₈`, `F₄`, `G₂`); `docs/notes/M10-phase0b.md`
  (the `G₂` long-pair constant).
-/

namespace ShortestVectorLIP.Degree

open Module CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint (xPar xPar_injective xPar_zero xPar_of_isRoot)
open CFSG.LieType.Chevalley (rootOperatorFamily isFiniteType_cartan)
open scoped commutatorElement

section Config

/-- **A Heisenberg configuration in the root system of type `τ`**, in decidable form over CFSG's
list of roots `τ.artifactRoots`: every root has `k`-th coordinate at most `2`, and `α₀` (a root
with `k`-th coordinate `2`) is the only root with `k`-th coordinate `2`; the half `γ` consists of
roots `γ i` with `k`-th coordinate `1` such that `α₀ - γ i` is a root, `γ` is injective and no
`γ i + γ j` equals `α₀`. -/
def IsHeisenbergConfig (τ : Tag) (k : Fin τ.rank) (α₀ : Fin τ.rank → ℤ) {m : ℕ}
    (γ : Fin m → Fin τ.rank → ℤ) : Prop :=
  (∀ l ∈ τ.artifactRoots, l.getD k.1 0 ≤ 2 ∧ (l.getD k.1 0 = 2 → l = List.ofFn α₀)) ∧
    List.ofFn α₀ ∈ τ.artifactRoots ∧ α₀ k = 2 ∧
    (∀ i, List.ofFn (γ i) ∈ τ.artifactRoots ∧ List.ofFn (α₀ - γ i) ∈ τ.artifactRoots ∧
      γ i k = 1) ∧
    (∀ i j, List.ofFn (γ i) = List.ofFn (γ j) → i = j) ∧
    ∀ i j, List.ofFn (γ i + γ j) ≠ List.ofFn α₀

variable {τ : Tag} {k : Fin τ.rank} {α₀ : Fin τ.rank → ℤ} {m : ℕ} {γ : Fin m → Fin τ.rank → ℤ}

/-- CFSG's root set of the adjoint Steinberg systems is `{γ | IsRoot τ γ}`. -/
theorem mem_roots_cartan_iff (τ : Tag) (β : Fin τ.rank → ℤ) :
    β ∈ CFSG.LieType.RootSystem.roots (isFiniteType_cartan τ) ∅ ↔ IsRoot τ β := by
  rw [CFSG.LieType.Steinberg.Adjoint.roots_eq_setOf_isRoot]
  rfl

/-- The top `α₀` of a configuration is a root. -/
theorem IsHeisenbergConfig.isRoot_top (hc : IsHeisenbergConfig τ k α₀ γ) : IsRoot τ α₀ :=
  isRoot_iff_mem_artifactRoots.2 hc.2.1

/-- The top `α₀` has level `2`. -/
theorem IsHeisenbergConfig.top_apply (hc : IsHeisenbergConfig τ k α₀ γ) : α₀ k = 2 :=
  hc.2.2.1

/-- Every root has level (`k`-th coordinate) at most `2`, and only `α₀` has level `2`. -/
theorem IsHeisenbergConfig.level_le_two (hc : IsHeisenbergConfig τ k α₀ γ)
    {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) : β k ≤ 2 ∧ (β k = 2 → β = α₀) := by
  have h := hc.1 _ (isRoot_iff_mem_artifactRoots.1 hβ)
  have hk : (List.ofFn β).getD k.1 0 = β k := by simp
  rw [hk] at h
  exact ⟨h.1, fun h2 => List.ofFn_injective (h.2 h2)⟩

/-- The members `γ i` of the half are roots. -/
theorem IsHeisenbergConfig.isRoot_half (hc : IsHeisenbergConfig τ k α₀ γ) (i : Fin m) :
    IsRoot τ (γ i) :=
  isRoot_iff_mem_artifactRoots.2 (hc.2.2.2.1 i).1

/-- The partners `α₀ - γ i` are roots. -/
theorem IsHeisenbergConfig.isRoot_partner (hc : IsHeisenbergConfig τ k α₀ γ) (i : Fin m) :
    IsRoot τ (α₀ - γ i) :=
  isRoot_iff_mem_artifactRoots.2 (hc.2.2.2.1 i).2.1

/-- The members of the half have level `1`. -/
theorem IsHeisenbergConfig.half_apply (hc : IsHeisenbergConfig τ k α₀ γ) (i : Fin m) :
    γ i k = 1 :=
  (hc.2.2.2.1 i).2.2

/-- The half is an injective family. -/
theorem IsHeisenbergConfig.injective (hc : IsHeisenbergConfig τ k α₀ γ) :
    Function.Injective γ :=
  fun i j h => hc.2.2.2.2.1 i j (congrArg List.ofFn h)

/-- No two members of the half (equal or not) sum to `α₀`. -/
theorem IsHeisenbergConfig.add_ne (hc : IsHeisenbergConfig τ k α₀ γ) (i j : Fin m) :
    γ i + γ j ≠ α₀ :=
  fun h => hc.2.2.2.2.2 i j (congrArg List.ofFn h)

/-- The level functional of a configuration: the `k`-th coordinate. -/
theorem IsHeisenbergConfig.level (hc : IsHeisenbergConfig τ k α₀ γ) :
    ∀ β ∈ CFSG.LieType.RootSystem.roots (isFiniteType_cartan τ) ∅,
      Pi.evalAddMonoidHom (fun _ => ℤ) k β ≤ 2 ∧
        (Pi.evalAddMonoidHom (fun _ => ℤ) k β = 2 → β = α₀) :=
  fun β hβ => hc.level_le_two ((mem_roots_cartan_iff τ β).1 hβ)

/-- A root of level `3` or more does not exist; in the form used for `F₄`'s commutators. -/
theorem IsHeisenbergConfig.not_isRoot_of_three_le (hc : IsHeisenbergConfig τ k α₀ γ)
    {β : Fin τ.rank → ℤ} (hβ : 3 ≤ β k) : ¬IsRoot τ β :=
  fun h => absurd (hc.level_le_two h).1 (by omega)

end Config

section Data

/-- The highest root `α₁ + 2α₂ + 2α₃ + 3α₄ + 2α₅ + α₆` of `E₆` (CFSG's labelling). -/
def e6HighestRoot : Fin Tag.E6.rank → ℤ := ![1, 2, 2, 3, 2, 1]

/-- One root from each of the `10` pairs `{γ, α̃ − γ}` of roots of `E₆` with `α₂`-coefficient
`1`. -/
def e6Half : Fin 10 → Fin Tag.E6.rank → ℤ :=
  ![![0, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 1, 0], ![0, 1, 0, 1, 1, 1],
    ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 0],
    ![0, 1, 1, 2, 1, 1], ![0, 1, 1, 2, 2, 1]]

/-- The coordinate of `α₂` in `E₆`. -/
def e6Level : Fin Tag.E6.rank := ⟨1, by decide⟩

/-- The highest root `2α₁ + 2α₂ + 3α₃ + 4α₄ + 3α₅ + 2α₆ + α₇` of `E₇`. -/
def e7HighestRoot : Fin Tag.E7.rank → ℤ := ![2, 2, 3, 4, 3, 2, 1]

/-- One root from each of the `16` pairs of roots of `E₇` with `α₁`-coefficient `1`. -/
def e7Half : Fin 16 → Fin Tag.E7.rank → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0],
    ![1, 0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 0, 0, 0], ![1, 1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 0, 0], ![1, 1, 1, 2, 1, 1, 0],
    ![1, 1, 1, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 1, 0], ![1, 1, 1, 2, 2, 1, 1],
    ![1, 1, 1, 2, 2, 2, 1]]

/-- The coordinate of `α₁` in `E₇`. -/
def e7Level : Fin Tag.E7.rank := ⟨0, by decide⟩

/-- The highest root `2α₁ + 3α₂ + 4α₃ + 6α₄ + 5α₅ + 4α₆ + 3α₇ + 2α₈` of `E₈`. -/
def e8HighestRoot : Fin Tag.E8.rank → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- One root from each of the `28` pairs of roots of `E₈` with `α₈`-coefficient `1`. -/
def e8Half : Fin 28 → Fin Tag.E8.rank → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 1, 1, 1],
    ![0, 1, 0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 1, 1, 1],
    ![0, 1, 1, 2, 2, 1, 1, 1], ![0, 1, 1, 2, 2, 2, 1, 1], ![0, 1, 1, 2, 2, 2, 2, 1],
    ![1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 1, 1, 1],
    ![1, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 2, 1, 1], ![1, 1, 1, 2, 2, 2, 2, 1],
    ![1, 1, 2, 2, 1, 1, 1, 1], ![1, 1, 2, 2, 2, 1, 1, 1], ![1, 1, 2, 2, 2, 2, 1, 1],
    ![1, 1, 2, 2, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 1, 1, 1], ![1, 1, 2, 3, 2, 2, 1, 1],
    ![1, 1, 2, 3, 2, 2, 2, 1], ![1, 1, 2, 3, 3, 2, 1, 1], ![1, 1, 2, 3, 3, 2, 2, 1],
    ![1, 1, 2, 3, 3, 3, 2, 1]]

/-- The coordinate of `α₈` in `E₈`. -/
def e8Level : Fin Tag.E8.rank := ⟨7, by decide⟩

/-- The highest root `2α₁ + 3α₂ + 4α₃ + 2α₄` of `F₄` (`α₁, α₂` long). -/
def f4HighestRoot : Fin Tag.F4.rank → ℤ := ![2, 3, 4, 2]

/-- One long root from each of the `4` pairs of long roots of `F₄` with `α₁`-coefficient `1`
(partners `[1, 3, 4, 2]`, `[1, 2, 4, 2]`, `[1, 2, 2, 2]`, `[1, 2, 2, 0]`). -/
def f4Half : Fin 4 → Fin Tag.F4.rank → ℤ :=
  ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 2, 0], ![1, 1, 2, 2]]

/-- The coordinate of `α₁` in `F₄`. -/
def f4Level : Fin Tag.F4.rank := ⟨0, by decide⟩

/-- The highest root `3a + 2b` of `G₂` (CFSG's labelling: coordinate `0` is the long simple root
`b`, coordinate `1` the short simple root `a`). -/
def g2HighestRoot : Fin Tag.G2.rank → ℤ := ![2, 3]

/-- The long root `3a + b` of `G₂`; its partner is the long simple root `b`. -/
def g2Half : Fin 1 → Fin Tag.G2.rank → ℤ := ![![1, 3]]

/-- The coordinate of the long simple root `b` in `G₂`. -/
def g2Level : Fin Tag.G2.rank := ⟨0, by decide⟩

/-- The configuration of `E₆` (`10` pairs), checked by `decide +kernel`. -/
theorem isHeisenbergConfig_E6 : IsHeisenbergConfig .E6 e6Level e6HighestRoot e6Half := by
  unfold IsHeisenbergConfig
  decide +kernel

/-- The configuration of `E₇` (`16` pairs), checked by `decide +kernel`. -/
theorem isHeisenbergConfig_E7 : IsHeisenbergConfig .E7 e7Level e7HighestRoot e7Half := by
  unfold IsHeisenbergConfig
  decide +kernel

/-- The configuration of `E₈` (`28` pairs), checked by `decide +kernel`. -/
theorem isHeisenbergConfig_E8 : IsHeisenbergConfig .E8 e8Level e8HighestRoot e8Half := by
  unfold IsHeisenbergConfig
  decide +kernel

/-- The configuration of `F₄` (the `4` pairs of long roots), checked by `decide +kernel`. -/
theorem isHeisenbergConfig_F4 : IsHeisenbergConfig .F4 f4Level f4HighestRoot f4Half := by
  unfold IsHeisenbergConfig
  decide +kernel

/-- The four pairs of `f4Half` are pairs of long roots: `γ − (α̃ − γ)` is not a root. -/
theorem not_mem_artifactRoots_f4Half (i : Fin 4) :
    List.ofFn (f4Half i - (f4HighestRoot - f4Half i)) ∉ Tag.F4.artifactRoots := by
  revert i
  decide +kernel

/-- The configuration of `G₂` (the long pair `(b, 3a + b)`), checked by `decide +kernel`. -/
theorem isHeisenbergConfig_G2 : IsHeisenbergConfig .G2 g2Level g2HighestRoot g2Half := by
  unfold IsHeisenbergConfig
  decide +kernel

end Data

section Bounds

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **The root elements of the highest root are nontrivial**: `xPar F α₀ 1 ≠ 1` for a root
`α₀`. -/
theorem xPar_one_ne_one {τ : Tag} {F : Type} [Field F] {α₀ : Fin τ.rank → ℤ}
    (hα₀ : IsRoot τ α₀) : xPar (rootOperatorFamily τ) α₀ (1 : F) ≠ 1 := fun h =>
  one_ne_zero (xPar_injective hα₀ (h.trans (xPar_zero α₀).symm))

/-- **`E₆`, `E₇`, `E₈`: the Heisenberg bound on the covers of the adjoint group.** For a
configuration with `m` pairs, every faithful representation of every central extension of
`adjointGroup τ F` (`F` finite of characteristic `p`) whose kernel has order prime to `p` has
dimension at least `|F|^m`. -/
theorem pow_le_finrank_adjointGroup_E_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {k : Fin τ.rank}
    {α₀ : Fin τ.rank → ℤ} {m : ℕ} {γ : Fin m → Fin τ.rank → ℤ}
    (hc : IsHeisenbergConfig τ k α₀ γ) {F : Type} [Field F] [Finite F] {p : ℕ} [CharP F p]
    {L : Type*} [Group L] [Finite L] {π : L →* ↥(adjointGroup τ F)}
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) :
    Nat.card F ^ m ≤ finrank K W := by
  obtain ⟨S, hS, hunit⟩ := CFSGCorollary.exists_steinbergSystem_adjointGroup (Or.inr hτ) F
  have hne : τ ≠ Tag.F4 := by rcases hτ with rfl | rfl | rfl <;> decide
  have hR := mem_roots_cartan_iff τ
  refine pow_le_finrank_of_rootData_unit_of_cover hπ ρ hρ S.rootElement_add
    S.rootElement_commute (hunit hne) (Pi.evalAddMonoidHom (fun _ => ℤ) k)
    ((hR _).2 hc.isRoot_top) hc.top_apply hc.level γ (fun i => (hR _).2 (hc.isRoot_half i))
    (fun i => (hR _).2 (hc.isRoot_partner i)) hc.half_apply hc.injective hc.add_ne (t₀ := 1) ?_
  rw [hS]
  exact xPar_one_ne_one hc.isRoot_top

/-- **`E₆`**: the bound `q^10` on the covers of `adjointGroup E₆ F` of order prime to `p`. -/
theorem pow_le_finrank_adjointGroup_E6_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {F : Type} [Field F] [Finite F] {p : ℕ} [CharP F p] {L : Type*}
    [Group L] [Finite L] {π : L →* ↥(adjointGroup .E6 F)} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) : Nat.card F ^ 10 ≤ finrank K W :=
  pow_le_finrank_adjointGroup_E_of_cover (Or.inl rfl) isHeisenbergConfig_E6 hπ ρ hρ

/-- **`E₇`**: the bound `q^16` on the covers of `adjointGroup E₇ F` of order prime to `p`. -/
theorem pow_le_finrank_adjointGroup_E7_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {F : Type} [Field F] [Finite F] {p : ℕ} [CharP F p] {L : Type*}
    [Group L] [Finite L] {π : L →* ↥(adjointGroup .E7 F)} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) : Nat.card F ^ 16 ≤ finrank K W :=
  pow_le_finrank_adjointGroup_E_of_cover (Or.inr (Or.inl rfl)) isHeisenbergConfig_E7 hπ ρ hρ

/-- **`E₈`**: the bound `q^28` on the covers of `adjointGroup E₈ F` of order prime to `p`. -/
theorem pow_le_finrank_adjointGroup_E8_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {F : Type} [Field F] [Finite F] {p : ℕ} [CharP F p] {L : Type*}
    [Group L] [Finite L] {π : L →* ↥(adjointGroup .E8 F)} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) : Nat.card F ^ 28 ≤ finrank K W :=
  pow_le_finrank_adjointGroup_E_of_cover (Or.inr (Or.inr rfl)) isHeisenbergConfig_E8 hπ ρ hρ

/-- **`F₄`: the bound `q^4` on the covers of `adjointGroup F₄ F` of order prime to `p`**, from
the four pairs of long roots of level `1` (commutator constants `±1`,
`CFSGCorollary.commutator_xPar_pair_F4`). -/
theorem pow_le_finrank_adjointGroup_F4_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {F : Type} [Field F] [Finite F] {p : ℕ} [CharP F p] {L : Type*}
    [Group L] [Finite L] {π : L →* ↥(adjointGroup .F4 F)} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) : Nat.card F ^ 4 ≤ finrank K W := by
  obtain ⟨S, hS, -⟩ := CFSGCorollary.exists_steinbergSystem_adjointGroup (Or.inl rfl) F
  have hc := isHeisenbergConfig_F4
  have hR := mem_roots_cartan_iff Tag.F4
  refine pow_le_finrank_of_rootData_of_cover hπ ρ hρ S.rootElement_add S.rootElement_commute
    (Pi.evalAddMonoidHom (fun _ => ℤ) f4Level) ((hR _).2 hc.isRoot_top) hc.top_apply hc.level
    f4Half (fun i => (hR _).2 (hc.isRoot_half i)) (fun i => (hR _).2 (hc.isRoot_partner i))
    hc.half_apply hc.injective hc.add_ne (fun i => ?_) (t₀ := 1) ?_
  · have hsum : f4HighestRoot - f4Half i + f4Half i = f4HighestRoot := sub_add_cancel _ _
    obtain ⟨ε, hε, hcomm⟩ := CFSGCorollary.commutator_xPar_pair_F4 (K := F)
      (hc.isRoot_partner i) (hc.isRoot_half i) (by rw [hsum]; exact hc.isRoot_top)
      (fun h => not_mem_artifactRoots_f4Half i (isRoot_iff_mem_artifactRoots.1 h))
      (hc.not_isRoot_of_three_le (by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hc.top_apply, hc.half_apply i]
        norm_num))
      (hc.not_isRoot_of_three_le (by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hc.top_apply, hc.half_apply i]
        norm_num))
    refine ⟨(ε : F), by rcases hε with rfl | rfl <;> simp, fun s t => ?_⟩
    rw [hS, ← commutatorElement_def, hcomm s t, hsum]
  · rw [hS]
    exact xPar_one_ne_one hc.isRoot_top

/-- **The long pair of `G₂` in the `xPar` normalization**:
`[x_b(c), x_{3a+b}(d)] = x_{3a+2b}(c d)` (CFSG's commutator table `g2CommPairsOne`, entry
`(0, 3) ↦ [(1, 1, 7, 1)]`; root `0` is `b`, root `3` is `3a + b`, root `7` is `3a + 2b`). -/
theorem commutatorElement_xPar_G2_long {F : Type} [Field F] (c d : F) :
    ⁅xPar (rootOperatorFamily .G2) (g2HighestRoot - g2Half 0) c,
        xPar (rootOperatorFamily .G2) (g2Half 0) d⁆ =
      xPar (rootOperatorFamily .G2) g2HighestRoot (c * d) := by
  have hb : CFSG.LieType.Steinberg.RankTwo.g2CommRoot 0 = g2HighestRoot - g2Half 0 :=
    List.ofFn_injective (by decide +kernel)
  have h3 : CFSG.LieType.Steinberg.RankTwo.g2CommRoot 3 = g2Half 0 :=
    List.ofFn_injective (by decide +kernel)
  have h7 : CFSG.LieType.Steinberg.RankTwo.g2CommRoot 7 = g2HighestRoot :=
    List.ofFn_injective (by decide +kernel)
  have h := CFSG.LieType.Steinberg.RankTwo.g2CommHolds_factors (K := F) (a := 0) (b := 3)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) c d
  have hf : CFSG.LieType.Steinberg.RankTwo.g2CommFactors 0 3 = [(1, 1, 7, 1)] := by
    decide +kernel
  rw [hf] at h
  rw [← hb, ← h3, ← h7]
  simpa using h

/-- **`G₂`: the bound `(q − 1) q` on the covers of `adjointGroup G₂ F` of order prime to `p`**
(plan §4, row `G₂`, configuration (HT)): the long pair `(b, 3a + b)` with commutator constant
`±1` in the pinned normalization of `CFSGCorollary.exists_steinbergSystem_adjointGroup_G2`, and
the torus `CFSGCorollary.weylTorusElement` of the long simple root `b`, which scales `X_{3a+2b}`
by `t ∈ F^×`. -/
theorem card_sub_one_mul_le_finrank_adjointGroup_G2_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {F : Type} [Field F] [Finite F] {p : ℕ} [CharP F p] {L : Type*}
    [Group L] [Finite L] {π : L →* ↥(adjointGroup .G2 F)} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) :
    (Nat.card F - 1) * Nat.card F ≤ finrank K W := by
  obtain ⟨S, hS⟩ := CFSGCorollary.exists_steinbergSystem_adjointGroup_G2 F
  have hc := isHeisenbergConfig_G2
  have hR := mem_roots_cartan_iff Tag.G2
  -- the pinned root elements of `S` against `xPar`
  have hSx : ∀ α (hα : IsRoot .G2 α) (c : F), S.rootElement α c =
      xPar (rootOperatorFamily .G2) α
        (((rootOperatorFamily .G2).pinnedFamilySign α : F) * c) := by
    intro α hα c
    apply Subtype.ext
    rw [hS, xPar_of_isRoot hα, CFSG.LieType.Chevalley.RootOperatorFamily.coe_eltElement,
      (rootOperatorFamily .G2).pinnedX_eq_eltUnit F hα]
  have hxS : ∀ α (hα : IsRoot .G2 α) (c : F), xPar (rootOperatorFamily .G2) α c =
      S.rootElement α (((rootOperatorFamily .G2).pinnedFamilySign α : F) * c) := by
    intro α hα c
    rw [hSx α hα, ← mul_assoc, (rootOperatorFamily .G2).pinnedFamilySign_mul_self, one_mul]
  have hsign : ∀ α, (((rootOperatorFamily .G2).pinnedFamilySign α : ℤ) : F) ≠ 0 := fun α =>
    left_ne_zero_of_mul_eq_one ((rootOperatorFamily .G2).pinnedFamilySign_mul_self F α)
  have hconst : ∀ i : Fin 1, ∃ c : F, c ≠ 0 ∧ ∀ s t : F,
      S.rootElement (g2HighestRoot - g2Half i) s * S.rootElement (g2Half i) t *
          (S.rootElement (g2HighestRoot - g2Half i) s)⁻¹ * (S.rootElement (g2Half i) t)⁻¹ =
        S.rootElement g2HighestRoot (c * s * t) := by
    intro i
    obtain rfl := Fin.fin_one_eq_zero i
    refine ⟨((rootOperatorFamily .G2).pinnedFamilySign g2HighestRoot : F) *
      ((rootOperatorFamily .G2).pinnedFamilySign (g2HighestRoot - g2Half 0) : F) *
      ((rootOperatorFamily .G2).pinnedFamilySign (g2Half 0) : F),
      mul_ne_zero (mul_ne_zero (hsign _) (hsign _)) (hsign _), fun s t => ?_⟩
    rw [hSx _ (hc.isRoot_partner 0), hSx _ (hc.isRoot_half 0), ← commutatorElement_def,
      commutatorElement_xPar_G2_long, hxS _ hc.isRoot_top]
    congr 1
    ring
  have e0 : ∑ j, Tag.G2.cartan g2Level j * g2HighestRoot j = 1 := by decide +kernel
  have hz₀ : S.rootElement g2HighestRoot 1 ≠ 1 := by
    rw [hSx _ hc.isRoot_top, mul_one]
    intro h
    exact hsign _ (xPar_injective hc.isRoot_top (h.trans (xPar_zero _).symm))
  have key := card_mul_pow_le_finrank_of_rootData_of_cover hπ ρ hρ S.rootElement_add
    S.rootElement_commute (Pi.evalAddMonoidHom (fun _ => ℤ) g2Level) ((hR _).2 hc.isRoot_top)
    hc.top_apply hc.level g2Half (fun i => (hR _).2 (hc.isRoot_half i))
    (fun i => (hR _).2 (hc.isRoot_partner i)) hc.half_apply hc.injective hc.add_ne hconst
    (fun l : Fˣ => CFSGCorollary.weylTorusElement S.rootElement g2Level l) (fun l => (l : F))
    (fun a b hab => Units.ext hab) (fun l => l.ne_zero)
    (fun l t => by
      have h := CFSGCorollary.SteinbergSystem.rootScaling_weylTorusElement S g2Level l
        g2HighestRoot ((hR _).2 hc.isRoot_top) t
      rw [e0, zpow_one] at h
      exact h)
    (fun l i a => ⟨_, CFSGCorollary.SteinbergSystem.rootScaling_weylTorusElement S g2Level l
      (g2Half i) ((hR _).2 (hc.isRoot_half i)) a⟩) hz₀
  rwa [Nat.card_units, pow_one] at key

end Bounds

end ShortestVectorLIP.Degree
