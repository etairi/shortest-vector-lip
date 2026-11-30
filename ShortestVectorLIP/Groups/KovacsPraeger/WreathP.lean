import ShortestVectorLIP.Groups.KovacsPraeger.Constituents

/-!
# Kovács–Praeger [KP89, (10)]: transitive `p`-groups of degree `p²`

This module proves statement (10) of [KP89, §2, p. 286]:

> The Sylow `p`-subgroup of the symmetric group of degree `p²` is sufficiently well known (the
> wreath product of two groups of order `p`):
>
> (10) in this, no transitive subgroup has an abelian quotient of order `p^p` except when
> `p = 2`, in which case `C₄`, `C₂ × C₂`, and `D₈` are the relevant examples.

KP89 cite (10) as well known. The proof here does not identify the Sylow subgroup with
`C_p ≀ C_p`. Let `T ≤ Sym(Ω)` be a transitive `p`-group with `|Ω| = p²`, and `α ∈ Ω`.

1. A subgroup `H ⊇ T_α` of index `p` exists (Sylow) and is normal. Its orbits have length
   `[H : T_ω] = p`, because every point stabilizer `T_ω` is conjugate to `T_α` and so lies in `H`.
2. On each `H`-orbit, `H` acts as a transitive `p`-group of degree `p`, of order `p`
   (`card_eq_prime_of_pretransitive`), hence abelian; so `H` is abelian.
3. Pick `g ∈ T ∖ H`. Then `T = ⟨g⟩H`, so every point is `g^k h α` with `h ∈ H`. The map
   `φ(h) = h⁻¹ g⁻¹ h g` is a homomorphism `H → H` (as `H` is abelian and normal) with values in
   `T′`, whose kernel `C_H(g)` embeds into the `H`-orbit of `α` (`h ↦ hα` is injective on
   `C_H(g)`: `h(g^k h' α) = g^k h' (hα)`). Hence `|H| ≤ p |T′|`
   (`card_le_mul_card_commutator`), and `|T/T′| = p |H|/|T′| ≤ p²`.

So `|T/T′| ≤ p² ≤ p^p`, with `p² < p^p` for `p ≥ 3`; for `p = 2` the transitive 2-subgroups of
`Sym(4)` have order 4 or 8 and are `C₄`, `C₂ × C₂` (regular) or `D₈` (Sylow).

## Main results

* `KP89.card_le_mul_card_commutator`: the counting lemma of step 3, for an abstract action.
* `KP89.card_abelianization_le_sq`: `|T/T′| ≤ p²` for a transitive `p`-group of degree `p²`.
* `KP89.kp89_ten`: (10), with the equality case: `|T/T′| ≤ p^p`, and `|T/T′| = p^p` only if
  `p = 2` and `T` is permutation isomorphic to `C₄`, `C₂ × C₂` or `D₈` (all three attain it,
  `card_abelianization_translations`, `card_abelianization_squareDihedral`).

## References

* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), no. 2, 283–292.
-/

namespace ShortestVectorLIP

namespace KP89

open Equiv MulAction Function

open scoped commutatorElement

section CommutatorCount

variable {T : Type*} [Group T] {Ω : Type*} [MulAction T Ω]

/-- **The counting step of (10).** Let `H ≤ T` be abelian and normalized by `g`, let `T` act
faithfully on `Ω`, and let every point be `g^k h α` with `h ∈ H`. If the `H`-orbit of `α` has at
most `p` points, then `|H| ≤ p |T′|`: `h ↦ h⁻¹ g⁻¹ h g` is a homomorphism `H → T′` whose kernel
`C_H(g)` embeds into the `H`-orbit of `α`. -/
theorem card_le_mul_card_commutator [Finite T] {p : ℕ} (H : Subgroup T)
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) (g : T) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H)
    (α : Ω) (hgen : ∀ ω : Ω, ∃ k : ℤ, ∃ h ∈ H, ω = (g ^ k * h) • α)
    (hfaith : ∀ t : T, (∀ ω : Ω, t • ω = ω) → t = 1) (horb : Nat.card (orbit H α) ≤ p) :
    Nat.card H ≤ p * Nat.card (commutator T) := by
  let φ : H →* H :=
    { toFun := fun h => h⁻¹ * ⟨g⁻¹ * h * g, hg h h.2⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun a b => by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        have e1 : ((a : T) * b)⁻¹ * (g⁻¹ * ((a : T) * b) * g) =
            (b : T)⁻¹ * ((a : T)⁻¹ * (g⁻¹ * a * g)) * (g⁻¹ * b * g) := by group
        rw [e1, hcomm _ (H.inv_mem b.2) _ (H.mul_mem (H.inv_mem a.2) (hg a a.2))]
        group }
  have hφ : ∀ h : H, ((φ h : H) : T) = (h : T)⁻¹ * (g⁻¹ * h * g) := fun h => rfl
  -- elements of the kernel commute with `g`
  have hker : ∀ k : φ.ker, Commute ((k : H) : T) g := by
    intro k
    have h1 : ((φ k : H) : T) = 1 := by rw [k.2]; rfl
    rw [hφ] at h1
    have h2 : ((k : H) : T) = g⁻¹ * ((k : H) : T) * g := inv_mul_eq_one.mp h1
    calc ((k : H) : T) * g = g * (g⁻¹ * ((k : H) : T) * g) := by group
      _ = g * ((k : H) : T) := by rw [← h2]
  -- the kernel embeds into the `H`-orbit of `α`
  have hinj : Injective (fun k : φ.ker =>
      (⟨((k : H) : T) • α, ⟨k, rfl⟩⟩ : orbit H α)) := by
    intro k₁ k₂ hk
    have hk' : ((k₁ : H) : T) • α = ((k₂ : H) : T) • α := congrArg Subtype.val hk
    have hcomm₁ : ∀ x ∈ H, ∀ m : ℤ, ((k₁ : H) : T) * (g ^ m * x) = (g ^ m * x) * (k₁ : H) := by
      intro x hx m
      rw [← mul_assoc, ((hker k₁).zpow_right m).eq, mul_assoc, hcomm _ (k₁ : H).2 x hx,
        mul_assoc]
    have hcomm₂ : ∀ x ∈ H, ∀ m : ℤ, ((k₂ : H) : T) * (g ^ m * x) = (g ^ m * x) * (k₂ : H) := by
      intro x hx m
      rw [← mul_assoc, ((hker k₂).zpow_right m).eq, mul_assoc, hcomm _ (k₂ : H).2 x hx,
        mul_assoc]
    have heq : ((k₁ : H) : T) = (k₂ : H) := by
      have key : ∀ ω : Ω, (((k₂ : H) : T)⁻¹ * (k₁ : H)) • ω = ω := by
        intro ω
        obtain ⟨m, x, hx, rfl⟩ := hgen ω
        have e1 : ((k₂ : H) : T)⁻¹ * (k₁ : H) * (g ^ m * x) =
            ((k₂ : H) : T)⁻¹ * (g ^ m * x) * (k₁ : H) := by
          rw [mul_assoc, hcomm₁ x hx m, ← mul_assoc]
        have e2 : ((k₂ : H) : T)⁻¹ * (g ^ m * x) * (k₂ : H) = g ^ m * x := by
          rw [mul_assoc, ← hcomm₂ x hx m, inv_mul_cancel_left]
        calc (((k₂ : H) : T)⁻¹ * (k₁ : H)) • ((g ^ m * x) • α)
            = (((k₂ : H) : T)⁻¹ * (g ^ m * x) * (k₁ : H)) • α := by rw [smul_smul, e1]
          _ = (((k₂ : H) : T)⁻¹ * (g ^ m * x)) • (((k₁ : H) : T) • α) := by rw [mul_smul]
          _ = (((k₂ : H) : T)⁻¹ * (g ^ m * x)) • (((k₂ : H) : T) • α) := by rw [hk']
          _ = (g ^ m * x) • α := by rw [← mul_smul, e2]
      have := hfaith _ key
      rw [inv_mul_eq_one] at this
      exact this.symm
    exact Subtype.ext (Subtype.ext heq)
  have : Finite (orbit H α) := (Set.finite_range fun h : H => h • α).to_subtype
  have hker_le : Nat.card φ.ker ≤ p := (Nat.card_le_card_of_injective _ hinj).trans horb
  -- the range lies in `T′`
  have hrange : Nat.card φ.range ≤ Nat.card (commutator T) := by
    refine Nat.card_le_card_of_injective (fun x : φ.range => (⟨((x : H) : T), ?_⟩ :
      commutator T)) ?_
    · obtain ⟨h, hh⟩ := x.2
      rw [← hh, hφ, commutator_def]
      have : (h : T)⁻¹ * (g⁻¹ * h * g) = ⁅(h : T)⁻¹, g⁻¹⁆ := by
        rw [commutatorElement_def]
        group
      rw [this]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · intro x y hxy
      have h := congrArg Subtype.val hxy
      simp only at h
      exact Subtype.ext (Subtype.ext h)
  have hcard : Nat.card H = Nat.card φ.ker * Nat.card φ.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  rw [hcard]
  exact Nat.mul_le_mul hker_le hrange

end CommutatorCount

section Ten

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Finite Ω]

/-- A `p`-group of permutations all of whose orbits have `p` points is abelian: on each orbit
it acts as a group of order `p`. -/
theorem commute_of_card_orbit_eq_prime (HH : Subgroup (Perm Ω)) (hH : IsPGroup p HH)
    (horb : ∀ ω : Ω, Nat.card (orbit HH ω) = p) (a b : HH) : a * b = b * a := by
  apply Subtype.ext
  apply Perm.ext
  intro ω
  let C := constituent HH ω
  have hC : IsPGroup p C :=
    hH.of_surjective _ (restr HH (orbit HH ω) (isInvariant_orbit HH ω)).rangeRestrict_surjective
  have hCcard : Nat.card C = p := card_eq_prime_of_pretransitive C hC (horb ω)
  have hcyc : IsCyclic C := isCyclic_of_prime_card hCcard
  have hab : ((restr HH (orbit HH ω) (isInvariant_orbit HH ω)).rangeRestrict a *
      (restr HH (orbit HH ω) (isInvariant_orbit HH ω)).rangeRestrict b : C) =
      (restr HH (orbit HH ω) (isInvariant_orbit HH ω)).rangeRestrict b *
      (restr HH (orbit HH ω) (isInvariant_orbit HH ω)).rangeRestrict a :=
    (IsCyclic.isMulCommutative (α := C)).is_comm.comm _ _
  have h1 : restr HH (orbit HH ω) (isInvariant_orbit HH ω) (a * b) =
      restr HH (orbit HH ω) (isInvariant_orbit HH ω) (b * a) := by
    have := congrArg Subtype.val hab
    simpa only [Subgroup.coe_mul, MonoidHom.coe_rangeRestrict, map_mul] using this
  have h2 := congrArg (fun u : Perm (orbit HH ω) =>
    ((u ⟨ω, mem_orbit_self ω⟩ : orbit HH ω) : Ω)) h1
  simp only [restr_apply] at h2
  exact h2

/-- **[KP89, (10)], the bound.** A transitive `p`-group `T` of degree `p²` has `|T/T′| ≤ p²`. -/
theorem card_abelianization_le_sq (T : Subgroup (Perm Ω)) (hT : IsPGroup p T)
    [IsPretransitive T Ω] (hΩ : Nat.card Ω = p ^ 2) :
    Nat.card (Group.Abelianization T) ≤ p ^ 2 := by
  have hpos : 0 < Nat.card Ω := by rw [hΩ]; exact pow_pos hp.out.pos 2
  obtain ⟨α⟩ := (Nat.card_pos_iff.mp hpos).1
  set S := stabilizer T α with hSdef
  have hSidx : S.index = p ^ 2 := by rw [hSdef, index_stabilizer_of_transitive, hΩ]
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hT.to_subgroup S)
  have hTcard : Nat.card T = p ^ (b + 2) := by
    rw [← S.card_mul_index, hb, hSidx, pow_add]
  obtain ⟨H, hHcard, hSH⟩ := Sylow.exists_subgroup_card_pow_succ (G := T) (n := b)
    (by rw [hTcard]; exact pow_dvd_pow p (by omega)) hb
  have hHidx : H.index = p := by
    have h1 := H.card_mul_index
    rw [hHcard, hTcard] at h1
    have h2 : p ^ (b + 1) * H.index = p ^ (b + 1) * p := by rw [h1, pow_succ]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h2
  have hHnormal : H.Normal := Subgroup.normal_of_index_eq_minFac_card
    (by rw [hHidx, hTcard, hp.out.pow_minFac (by omega)])
  obtain ⟨g, hgH⟩ : ∃ g : T, g ∉ H := by
    by_contra hall
    push Not at hall
    have htop : H = ⊤ := eq_top_iff.mpr fun x _ => hall x
    rw [htop, Subgroup.index_top] at hHidx
    exact hp.out.one_lt.ne hHidx
  have hdecomp : ∀ t : T, ∃ k : ℤ, ∃ h ∈ H, t = g ^ k * h := by
    intro t
    have hq : Nat.card (T ⧸ H) = p := hHidx
    have hg1 : (g : T ⧸ H) ≠ 1 := by rwa [Ne, QuotientGroup.eq_one_iff]
    have ht : (t : T ⧸ H) ∈ Subgroup.zpowers (g : T ⧸ H) :=
      (zpowers_eq_top_of_prime_card hq hg1) ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ht
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hk
    exact ⟨k, _, hk, (mul_inv_cancel_left _ _).symm⟩
  have hgen : ∀ ω : Ω, ∃ k : ℤ, ∃ h ∈ H, ω = (g ^ k * h) • α := by
    intro ω
    obtain ⟨t, ht⟩ := exists_smul_eq T α ω
    obtain ⟨k, h, hh, rfl⟩ := hdecomp t
    exact ⟨k, h, hh, ht.symm⟩
  have hfaith : ∀ t : T, (∀ ω : Ω, t • ω = ω) → t = 1 := fun t ht =>
    Subtype.ext (Perm.ext ht)
  have hgn : ∀ h ∈ H, g⁻¹ * h * g ∈ H := fun h hh => by
    have := hHnormal.conj_mem h hh g⁻¹
    rwa [inv_inv] at this
  -- every `H`-orbit has `p` points
  have horbH : ∀ ω : Ω, Nat.card (orbit H ω) = p := by
    intro ω
    obtain ⟨t, rfl⟩ := exists_smul_eq T α ω
    have hst : stabilizer T (t • α) ≤ H := by
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      rintro _ ⟨s, hs, rfl⟩
      exact hHnormal.conj_mem s (hSH hs) t
    have hstab : stabilizer H (t • α) = (stabilizer T (t • α)).subgroupOf H := by
      ext
      rfl
    have h1 := (stabilizer H (t • α)).card_mul_index
    rw [index_stabilizer, ← Nat.card_coe_set_eq, hstab,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hst).toEquiv, hHcard] at h1
    have h2 := (stabilizer T (t • α)).card_mul_index
    rw [index_stabilizer_of_transitive, hΩ, hTcard] at h2
    have hspos : 0 < Nat.card (stabilizer T (t • α)) := Nat.card_pos
    have h3 : Nat.card (stabilizer T (t • α)) * (Nat.card (orbit H (t • α)) * p) =
        Nat.card (stabilizer T (t • α)) * (p * p) := by
      rw [← mul_assoc, h1, ← pow_succ, ← pow_two, h2]
    have h4 := Nat.eq_of_mul_eq_mul_left hspos h3
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos h4
  -- `H` is abelian
  set HH : Subgroup (Perm Ω) := H.map T.subtype with hHHdef
  have horbeq : ∀ ω : Ω, orbit HH ω = orbit H ω := by
    intro ω
    ext x
    constructor
    · rintro ⟨⟨σ, hσ⟩, rfl⟩
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hσ
      exact ⟨⟨h, hh⟩, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨⟨((h : T) : Perm Ω), Subgroup.mem_map_of_mem _ h.2⟩, rfl⟩
  have hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
    intro a ha b hb
    have := commute_of_card_orbit_eq_prime HH ((hT.to_subgroup H).map T.subtype)
      (fun ω => by rw [horbeq]; exact horbH ω)
      ⟨(a : Perm Ω), Subgroup.mem_map_of_mem _ ha⟩ ⟨(b : Perm Ω), Subgroup.mem_map_of_mem _ hb⟩
    have h := congrArg Subtype.val this
    exact Subtype.ext h
  have hA := card_le_mul_card_commutator H hcomm g hgn α hgen hfaith (horbH α).le
  have h1 := (commutator T).card_mul_index
  have h2 := H.card_mul_index
  rw [hHidx] at h2
  have hcpos : 0 < Nat.card (commutator T) := Nat.card_pos
  change (commutator T).index ≤ p ^ 2
  refine Nat.le_of_mul_le_mul_left ?_ hcpos
  calc Nat.card (commutator T) * (commutator T).index = Nat.card H * p := by rw [h1, h2]
    _ ≤ p * Nat.card (commutator T) * p := Nat.mul_le_mul_right p hA
    _ = Nat.card (commutator T) * p ^ 2 := by ring

/-- **[KP89, (10)]** A transitive `p`-subgroup `T` of `Sym(Ω)`, `|Ω| = p²`, has
`|T/T′| ≤ p^p`, and `|T/T′| = p^p` only for `p = 2` and `T` permutation isomorphic to `C₄`,
`C₂ × C₂` (regular) or `D₈` (on the vertices of a square). -/
theorem kp89_ten (T : Subgroup (Perm Ω)) (hT : IsPGroup p T) [IsPretransitive T Ω]
    (hΩ : Nat.card Ω = p ^ 2) :
    Nat.card (Group.Abelianization T) ≤ p ^ p ∧
      (Nat.card (Group.Abelianization T) = p ^ p → p = 2 ∧
        (IsPermIso T (translations (ZMod 4)) ∨ IsPermIso T (translations (ZMod 2 × ZMod 2)) ∨
          IsPermIso T squareDihedral)) := by
  have hle := card_abelianization_le_sq T hT hΩ
  have hp2 := hp.out.two_le
  refine ⟨hle.trans (Nat.pow_le_pow_right hp.out.pos hp2), fun heq => ?_⟩
  have hpp : p ≤ 2 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (heq ▸ hle)
  have hp2' : p = 2 := le_antisymm hpp hp2
  subst hp2'
  refine ⟨rfl, ?_⟩
  have hΩ4 : Nat.card Ω = 4 := by rw [hΩ]; rfl
  rcases card_of_pretransitive_four T hT hΩ4 with h4 | h8
  · rcases isPermIso_of_card_four T h4 hΩ4 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (isPermIso_squareDihedral_of_card T hΩ4 h8))

end Ten

end KP89

end ShortestVectorLIP
