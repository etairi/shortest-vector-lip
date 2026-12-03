import ShortestVectorLIP.Groups.HM16.Defs

/-!
# [HM16] for solvable groups: the workstream interfaces (M5, workstream WS0)

The contracts between the workstreams of milestone M5 (`docs/notes/M5-plan.md`, §§3–4). Each
interface is a `Prop`, in the style of the cited results of `Cited/Structural.lean`: a
workstream proves its target from the interfaces it may assume, and the final file discharges
them. The assembly from these interfaces to `HalasiMaroti` is `Groups/HM16/Assembly.lean`.

All statements quantify over prime fields `ZMod p` and spaces `V : Type`.

## Interfaces, by workstream

* **WS1** (structure of maximal solvable primitive groups, [Ser96, Lemmas 2.2–2.3] after
  Suprunenko [Sup76, §§19–20] and Gluck–Manz [GM87, Prop. 4]): the data `SeressData p G` and
  `MaxPrimitiveStructure` (every maximal solvable primitive `G` carries such data, with the
  order bound `SeressData.CardCBound` and the fixed-point bounds `SeressData.FixedPoints`), and
  `PrimeOrdTransferAll` (for `e = 16`, `C/B` inherits the dichotomy of `Sp82Dichotomy`).
  `SeressData.fixedSpace_eq_bot_of_mem_A` ([Ser96, Lemma 2.3(a)]) is proved here from the fields.
* **WS2** (order bounds): `PalfyWolf` ([MW93, Thm 3.5(a)] with exponent `9/4`),
  `SolvableSpBound`, `Sp82Dichotomy`, and `SmallSpBounds` (the symplectic bounds used in
  [Ser96, Lemma 2.8] and the case `(p^a, e) = (3, 16)`).
* **WS3b** (the computer cases of [Ser96, §2]): `SeressCertificates`.
* **WS3a** (target: [Ser96, Theorem 2.1] for primitive groups): `SeressPrimitive P`.
* **WS4** (permutation part, imprimitive groups, [HM16, §3] for `q = 3`):
  `PrimitiveDistinguishing4`, `SeressDistinguishing5` ([Ser96, Theorem 1.2]),
  `SeressIrreducible P` ([Ser96, Theorem 1.1], linear form), `HM16Thm31Q3`
  ([HM16, Theorem 3.1(2)] for `q = 3`) and `HM16StrongBaseQ3` ([HM16, Corollary 3.3] for
  `q = 3`).
* **WS5** (pending a decision of the user): `HM16LargeP`, the clause `p ≥ 5` of `HalasiMaroti`.

## Targets (the signatures each workstream is to prove)

* WS1: `MaxPrimitiveStructure` and `PrimeOrdTransferAll`.
* WS2: `PalfyWolf` and `SmallSpBounds`, from `MaxPrimitiveStructure`.
* WS3b: `SeressCertificates`.
* WS3a: `SeressPrimitive (· ≤ 3)`, from `MaxPrimitiveStructure`, `PalfyWolf`, `SmallSpBounds`,
  `SeressCertificates`.
* WS4: `PrimitiveDistinguishing4` from `MaxPrimitiveStructure` and `PalfyWolf`;
  `SeressDistinguishing5` from `PrimitiveDistinguishing4`; `SeressIrreducible P` from
  `SeressPrimitive P` and `SeressDistinguishing5`; `HM16Thm31Q3` from `MaxPrimitiveStructure`;
  `HM16StrongBaseQ3` from `HM16Thm31Q3`.

## Deviations from the plan's drafts (`docs/notes/M5-plan.md`, §3)

* `PalfyWolf` assumes `Nontrivial W`: for `W = 0` the inequality `24⁴ |G|¹² ≤ |W|²⁷` reads
  `24⁴ ≤ 1`, which is false ([MW93] assumes `V ≠ 0` implicitly).
* `SeressData.CardCBound` asks the symplectic bound only at the primes `q ∣ e` and the dimension
  `2 v_q(e)`, with `N : ℕ → ℕ`; the plan's form (all `q`, `l`) follows by instantiation.
* `SeressData` has the extra fields `A_normal` and `A_max` (Seress: `A` is the unique maximal
  abelian normal subgroup; `A_max` added 2026-12-03 for `PrimeOrdTransferAll`).
* `SeressCertificates` also assumes `IsMaxSolvablePrimitive G` (weaker, so easier for WS3b; WS3a
  has it at hand).
* `SmallSpBounds` also contains `SolvableSpBound q 2 (q ^ 3 - q)` (`|Sp(2, q)| = q³ - q`): the
  plan's Lemma 2.8 uses the full orders of `Sp(2, q)` (finding 7), so WS3a needs them from
  somewhere.
* `SmallSpBounds.sp43` is `2304`, not the `1152` of [Ser96, Lemma 2.10] (decision of
  2026-12-03): `1152` needs the type of `B` in `GL(4, 3)`; the use at `(p^a, e) = (4, 9)` needs
  only `2304`.

## References

* [HM16] Z. Halasi and A. Maróti, arXiv:1310.5454v3 (Theorem 1.1, Theorem 3.1, Corollaries 3.2,
  3.3, §4).
* [Ser96] Á. Seress, J. London Math. Soc. (2) 53 (1996), 243–255 (Theorems 1.1, 1.2, 2.1,
  Lemmas 2.2–2.11, Theorem 3.1).
* [MW93] O. Manz and T. R. Wolf, *Representations of Solvable Groups*, LMS Lecture Note Series
  185, Cambridge University Press, 1993 (Theorem 3.5).
* [Sup76] D. A. Suprunenko, *Matrix Groups*, AMS Translations of Mathematical Monographs 45,
  1976 (§§19–21).
* [GM87] D. Gluck and O. Manz, *Prime factors of character degrees of solvable groups*, Bull.
  London Math. Soc. 19 (1987), 431–437 (Proposition 4).
-/

namespace ShortestVectorLIP.HM16

/-! ## WS2: order bounds -/

/-- **Symplectic bound.** For a prime `q`, every solvable completely reducible group of
isometries of a nondegenerate alternating form on an `m`-dimensional `𝔽_q`-space has order at
most `N`. (For `q` not prime the statement is vacuous.) -/
def SolvableSpBound (q m N : ℕ) : Prop :=
  ∀ [Fact q.Prime] (W : Type) [AddCommGroup W] [Module (ZMod q) W]
    [FiniteDimensional (ZMod q) W], Module.finrank (ZMod q) W = m →
    ∀ ω : LinearMap.BilinForm (ZMod q) W, ω.IsAlt → ω.Nondegenerate →
    ∀ G : Subgroup (W ≃ₗ[ZMod q] W), (∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) →
      Group.IsSolvable G → IsCompletelyReducibleLin G → Nat.card G ≤ N

/-- **The case `(p^a, e) = (3, 16)` of [Ser96, §2]**, from [Ser96, Lemma 2.11(b)]: a solvable
completely reducible subgroup of `Sp(8, 2)` has order at most `5184`, or (being isomorphic to a
subgroup of `S₃ ≀ S₄` or of `(3^{1+2} SL(2,3)) C₂ × S₃`) at most `939 + 944 = 1883` elements of
prime order. -/
def Sp82Dichotomy : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W],
    Module.finrank (ZMod 2) W = 8 →
    ∀ ω : LinearMap.BilinForm (ZMod 2) W, ω.IsAlt → ω.Nondegenerate →
    ∀ G : Subgroup (W ≃ₗ[ZMod 2] W), (∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) →
      Group.IsSolvable G → IsCompletelyReducibleLin G →
        Nat.card G ≤ 5184 ∨ Nat.card {g : G // (orderOf g).Prime} ≤ 1883

/-- **The symplectic bounds of [Ser96, §2]** for `p ∈ {2, 3}`: `|Sp(2, q)| = q³ - q`; solvable
subgroups of `Sp(4, 2) ≅ S₆` have order at most `72`; solvable subgroups of `Sp(4, 3)` have
order at most `2304` (weakened from the `1152` of [Ser96, Lemma 2.10]: the only use, the case
`(p^a, e) = (4, 9)` of [Ser96, Lemma 2.5], needs `|C/B| ≤ 3584`, and `2304` follows from
`MaxPrimitiveStructure` without identifying `B` in `GL(4, 3)`); and `Sp82Dichotomy`. -/
structure SmallSpBounds : Prop where
  sp2 : ∀ q : ℕ, SolvableSpBound q 2 (q ^ 3 - q)
  sp42 : SolvableSpBound 2 4 72
  sp43 : SolvableSpBound 3 4 2304
  sp82 : Sp82Dichotomy

/-- **Pálfy–Wolf** ([MW93, Theorem 3.5(a)]; [HM16, §1]: "a solvable irreducible subgroup `G` of
`GL(V)` has size at most `24^{-1/3} |V|^{d-1}`", `d - 1 = 2.243…`), with the exponent `9/4`:
`|G| ≤ 24^{-1/3} |W|^{9/4}`, raised to the twelfth power. For a solvable completely reducible
group on a nonzero space over a prime field. -/
def PalfyWolf : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (W : Type) [AddCommGroup W] [Module (ZMod q) W]
    [FiniteDimensional (ZMod q) W] [Nontrivial W] (G : Subgroup (W ≃ₗ[ZMod q] W)),
    Group.IsSolvable G → IsCompletelyReducibleLin G → 24 ^ 4 * Nat.card G ^ 12 ≤ Nat.card W ^ 27

/-! ## WS1: structure of maximal solvable primitive groups -/

/-- **[Ser96, Lemma 2.2] (a)–(i)**, for a maximal solvable primitive `G ≤ GL(V)` over `𝔽_p`:
the field `K = 𝔽_{p^a}` spanned by `A = K^×` (`mem_A`: `A` is the group of units of `K`),
`C = C_G(A)`, the normal subgroup `B` with `|B/A| = e²`, and the parameters `a`, `e` with
`dim V = a e`. The commutator pairing on `B/A` is nondegenerate (`center_B`) and `C/B` acts
faithfully on `B/A` (`faithful`). Items (j), (k) (extraspecial groups) are not recorded. -/
structure SeressData (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (G : Subgroup (V ≃ₗ[ZMod p] V)) where
  /-- The field `K = 𝔽_{p^a}` spanned by `A` ((b)). -/
  K : Subalgebra (ZMod p) (Module.End (ZMod p) V)
  isField : IsField K
  /-- `|K| = p^a`. -/
  a : ℕ
  /-- `dim V = a e` ((d)). -/
  e : ℕ
  card_K : Nat.card K = p ^ a
  /-- The maximal abelian normal subgroup `A = K^×` ((a), (b)). -/
  A : Subgroup (V ≃ₗ[ZMod p] V)
  /-- The normal subgroup `B` with `|B/A| = e²` ((g)). -/
  B : Subgroup (V ≃ₗ[ZMod p] V)
  /-- `C = C_G(A)`. -/
  C : Subgroup (V ≃ₗ[ZMod p] V)
  mem_A : ∀ g : V ≃ₗ[ZMod p] V, g ∈ A ↔ (g : Module.End (ZMod p) V) ∈ K
  A_le_B : A ≤ B
  B_le_C : B ≤ C
  C_le_G : C ≤ G
  A_normal : ∀ g ∈ G, ∀ x ∈ A, g * x * g⁻¹ ∈ A
  /-- `A` is maximal among the abelian subgroups of `G` normalized by `G` (Seress: `A` is the
  unique maximal abelian normal subgroup); used for the complete reducibility of `C/B` on
  `B/A`. -/
  A_max : ∀ X : Subgroup (V ≃ₗ[ZMod p] V), X ≤ G → (∀ g ∈ G, ∀ x ∈ X, g * x * g⁻¹ ∈ X) →
    (∀ x ∈ X, ∀ y ∈ X, x * y = y * x) → A ≤ X → X ≤ A
  B_normal : ∀ g ∈ G, ∀ x ∈ B, g * x * g⁻¹ ∈ B
  C_normal : ∀ g ∈ G, ∀ x ∈ C, g * x * g⁻¹ ∈ C
  C_eq : ∀ g, g ∈ C ↔ g ∈ G ∧ ∀ x ∈ A, g * x = x * g
  finrank_eq : Module.finrank (ZMod p) V = a * e
  card_B : Nat.card B = e ^ 2 * Nat.card A
  prime_dvd : ∀ q : ℕ, q.Prime → q ∣ e → q ∣ p ^ a - 1
  index_dvd : Nat.card G ∣ a * Nat.card C
  comm_mem_A : ∀ x ∈ B, ∀ y ∈ B, x * y * x⁻¹ * y⁻¹ ∈ A
  rad_pow_mem_A : ∀ x ∈ B, x ^ (∏ q ∈ e.primeFactors, q) ∈ A
  center_B : ∀ x ∈ B, (∀ y ∈ B, x * y = y * x) → x ∈ A
  faithful : ∀ g ∈ C, (∀ x ∈ B, g * x * g⁻¹ * x⁻¹ ∈ A) → g ∈ B

namespace SeressData

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  {G : Subgroup (V ≃ₗ[ZMod p] V)}

/-- **The bound on `|C/B|`** ([Ser96, Lemma 2.2(i)] with the radical argument, Sup76 Thm 20.15):
`|C| ≤ (∏_{q ∣ e} N q) |B|` whenever, for each prime `q ∣ e`, every solvable completely reducible
group of isometries of a nondegenerate symplectic `𝔽_q`-space of dimension `2 v_q(e)` has order
at most `N q`. -/
def CardCBound (D : SeressData p G) : Prop :=
  ∀ N : ℕ → ℕ, (∀ q ∈ D.e.primeFactors, SolvableSpBound q (2 * D.e.factorization q) (N q)) →
    Nat.card D.C ≤ (∏ q ∈ D.e.primeFactors, N q) * Nat.card D.B

/-- **Fixed points** ([Ser96, Lemma 2.3] (b)–(d), after [GM87, Proposition 4(1)]), and: the
fixed space of an element of `C` is a `K`-subspace, so its size is a power of `p^a`. Part (a)
is `fixedSpace_eq_bot_of_mem_A`. -/
def FixedPoints (D : SeressData p G) : Prop :=
  (∀ g ∈ D.B, g ∉ D.A → Nat.card (fixedSpace g) ^ 2 ≤ Nat.card V) ∧
  (∀ g ∈ D.C, g ∉ D.B → Nat.card (fixedSpace g) ^ 4 ≤ Nat.card V ^ 3) ∧
  (∀ g ∈ G, g ∉ D.C → Nat.card (fixedSpace g) ^ 2 ≤ Nat.card V) ∧
  (∀ g ∈ D.C, ∃ k : ℕ, Nat.card (fixedSpace g) = p ^ (D.a * k))

/-- **[Ser96, Lemma 2.3(a)]**: a nonidentity element of `A = K^×` fixes only `0`, since
`g - 1` is a nonzero element of the field `K`, hence invertible. -/
theorem fixedSpace_eq_bot_of_mem_A (D : SeressData p G) {g : V ≃ₗ[ZMod p] V} (hg : g ∈ D.A)
    (h1 : g ≠ 1) : fixedSpace g = ⊥ := by
  have hgK := (D.mem_A g).mp hg
  let y : D.K := ⟨(g : Module.End (ZMod p) V) - 1, D.K.sub_mem hgK D.K.one_mem⟩
  have hy0 : y ≠ 0 := by
    intro h
    apply h1
    refine LinearEquiv.ext fun x => ?_
    have hx := congrArg (fun f : D.K => (f : Module.End (ZMod p) V) x) h
    change ((g : Module.End (ZMod p) V) - 1) x = (0 : Module.End (ZMod p) V) x at hx
    rw [LinearMap.sub_apply, one_apply_eq_self, LinearMap.zero_apply, sub_eq_zero] at hx
    exact hx
  obtain ⟨z, hz⟩ := D.isField.mul_inv_cancel hy0
  have hz' : z * y = 1 := by rw [D.isField.mul_comm]; exact hz
  refine eq_bot_iff.mpr fun v hv => ?_
  rw [mem_fixedSpace] at hv
  have hv' := congrArg (fun f : D.K => (f : Module.End (ZMod p) V) v) hz'
  change (z : Module.End (ZMod p) V) (((g : Module.End (ZMod p) V) - 1) v) =
    (1 : Module.End (ZMod p) V) v at hv'
  rw [LinearMap.sub_apply, one_apply_eq_self] at hv'
  change (z : Module.End (ZMod p) V) (g v - v) = v at hv'
  rw [hv, sub_self, map_zero] at hv'
  exact (Submodule.mem_bot _).mpr hv'.symm

end SeressData

/-- **WS1 target** ([Ser96, Lemmas 2.2, 2.3]): every maximal solvable primitive subgroup of
`GL(V)` over `𝔽_p` carries `SeressData` with the order bound on `C/B` and the fixed-point
bounds. -/
def MaxPrimitiveStructure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (G : Subgroup (V ≃ₗ[ZMod p] V)),
    IsMaxSolvablePrimitive G → ∃ D : SeressData p G, D.CardCBound ∧ D.FixedPoints

namespace SeressData

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  {G : Subgroup (V ≃ₗ[ZMod p] V)}

/-- `B` is normal in `C` (from `B_normal` and `C ≤ G`), so `C/B` is a group. -/
instance normal_B_subgroupOf_C (D : SeressData p G) : (D.B.subgroupOf D.C).Normal where
  conj_mem x hx g := by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact D.B_normal g (D.C_le_G g.2) x hx

/-- **The transfer of `Sp82Dichotomy` to `C/B`** for `e = 16` (the case `(p^a, e) = (3, 16)` of
[Ser96, §2], after [Ser96, Lemma 2.9]: `C/B` is a solvable completely reducible subgroup of
`Sp(8, 2)`, so by [Ser96, Lemma 2.11(b)] `|C/B| ≤ 5184` or `C/B` has at most `1883` elements of
prime order). -/
def PrimeOrdTransfer (D : SeressData p G) : Prop :=
  D.e = 16 → Sp82Dichotomy → Nat.card D.C ≤ 5184 * Nat.card D.B ∨
    Nat.card {g : D.C ⧸ D.B.subgroupOf D.C // (orderOf g).Prime} ≤ 1883

end SeressData

/-- **WS1 target, the case `(3, 16)`** ([Ser96, Lemma 2.9] with [Ser96, Lemma 2.11(b)]):
`SeressData.PrimeOrdTransfer` for every `SeressData` of a maximal solvable primitive group. -/
def PrimeOrdTransferAll : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (G : Subgroup (V ≃ₗ[ZMod p] V)) (D : SeressData p G),
    IsMaxSolvablePrimitive G → D.PrimeOrdTransfer

/-! ## WS3: [Ser96, Theorem 2.1] -/

/-- **WS3b target: the computer cases of [Ser96, §2]** (`(p^a, e) = (4, 3)`: `N ≤ GL(6, 2)`;
`(3, 4)`: `D∘D` and `D∘Q` in `GL(4, 3)`; `(3, 8)`: `D∘D∘D` and `D∘D∘Q` in `GL(8, 3)`), where
Seress uses GAP. Including the five non-equivalent bases for `(4, 3)` and `(3, 4)`, which the
source does not verify (plan, finding 1). -/
def SeressCertificates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (G : Subgroup (V ≃ₗ[ZMod p] V)), IsMaxSolvablePrimitive G →
    ∀ D : SeressData p G,
      (p ^ D.a = 4 ∧ D.e = 3) ∨ (p ^ D.a = 3 ∧ D.e = 4) ∨ (p ^ D.a = 3 ∧ D.e = 8) →
        SeressConclusion G

/-- **WS3a target: [Ser96, Theorem 2.1]** for the primes satisfying `P` (`P = (· ≤ 3)` for the
approved statement and option (O2), every prime for option (O3)): a solvable primitive linear
group satisfies `SeressConclusion`. -/
def SeressPrimitive (P : ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], P p → ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (G : Subgroup (V ≃ₗ[ZMod p] V)),
    Group.IsSolvable G → IsPrimitiveLin G → SeressConclusion G

/-! ## WS4: permutation groups, imprimitive groups, [HM16, §3] for `q = 3` -/

/-- **Distinguishing 4-colourings of primitive solvable permutation groups** (Gluck, with the
exceptions checked in [Ser96, proof of Theorem 1.2]): some colouring with `4` colours is
preserved only by the identity. -/
def PrimitiveDistinguishing4 : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)), Group.IsSolvable G →
    MulAction.IsPreprimitive G X → ∃ c : X → Fin 4, ∀ g ∈ G, (∀ x, c (g • x) = c x) → g = 1

/-- **[Ser96, Theorem 1.2]**: "Let `G ≤ Sym(Ω)` be an arbitrary solvable permutation group.
Then there is a partition `P` of `Ω` into at most five parts such that only the identity element
of `G` fixes `P`." -/
def SeressDistinguishing5 : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)), Group.IsSolvable G →
    ∃ c : X → Fin 5, ∀ g ∈ G, (∀ x, c (g • x) = c x) → g = 1

/-- **[Ser96, Theorem 1.1]** in linear form, for the primes satisfying `P`: a solvable
irreducible subgroup of `GL(V)` over `𝔽_p` has a base of size at most `3`. -/
def SeressIrreducible (P : ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], P p → ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (G : Subgroup (V ≃ₗ[ZMod p] V)),
    Group.IsSolvable G → IsIrreducibleLin G → ∃ v : Fin 3 → V, IsBaseLin G v

/-- **[HM16, Theorem 3.1(2)] for `q = 3`** (proved without GAP, plan §3.6): for a solvable
`Z ≤ K ≤ GL(3, 3)`, (a) there is a basis `x, y, z` with `N_K(⟨x⟩) ∩ N_K(⟨y⟩) ⊆ N_K(⟨z⟩)`, or
(b) there is a basis `x, y, z` with `N_K(⟨y, z⟩) = K`. -/
def HM16Thm31Q3 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V],
    Module.finrank (ZMod 3) V = 3 → ∀ K : Subgroup (V ≃ₗ[ZMod 3] V), Group.IsSolvable K →
    scalarSubgroup (ZMod 3) V ≤ K →
    (∃ v : Fin 3 → V, LinearIndependent (ZMod 3) v ∧ ∀ g ∈ K,
      (∃ c : ZMod 3, g (v 0) = c • v 0) → (∃ c : ZMod 3, g (v 1) = c • v 1) →
        ∃ c : ZMod 3, g (v 2) = c • v 2) ∨
    (∃ v : Fin 3 → V, LinearIndependent (ZMod 3) v ∧
      IsInvariantLin K (Submodule.span (ZMod 3) {v 1, v 2}))

/-- **[HM16, Corollary 3.3] for `q = 3`**: "Let `Z ≤ G ≤ GL(V)` be `p`-solvable with
`b(G) ≤ t(q)`. Then `b*(G) ≤ t(q)`", for solvable `G` over `𝔽₃` (`t(3) = 3`). -/
def HM16StrongBaseQ3 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    (G : Subgroup (V ≃ₗ[ZMod 3] V)), Group.IsSolvable G → scalarSubgroup (ZMod 3) V ≤ G →
    (∃ v : Fin 3 → V, IsBaseLin G v) → ∃ v : Fin 3 → V, IsStrongBaseLin G v

/-! ## WS5: the clause `p ≥ 5` (pending a decision of the user) -/

/-- **The clause `p ≥ 5` of `HalasiMaroti`** ([HM16, Theorem 1.1] for `q = p ≥ 5`): a solvable
completely reducible subgroup of `GL(n, 𝔽_p)` has a strong base of size `2`. -/
def HM16LargeP : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p → ∀ (n : ℕ) (G : Subgroup (GL (Fin n) (ZMod p))),
    Group.IsSolvable G → IsCompletelyReducibleGL G →
      ∃ v : Fin 2 → Fin n → ZMod p, IsStrongBaseGL G v

end ShortestVectorLIP.HM16
