import ShortestVectorLIP.Algorithm.KL90.RadQuotFactors

/-!
# [KL90] stage F5: simple subnormal subgroups and their conjugates

The socle factors of a group `X` with trivial solvable radical are found from one simple subnormal
subgroup `T` of `X` (Scope-KL90-v2 §4.3, following E. M. Luks, *Computing the composition factors
of a permutation group in polynomial time*, Combinatorica 7 (1987), §6): the `X`-conjugates of `T`
are the simple factors of the minimal normal subgroup `⟨T^X⟩`. This file proves the group theory
behind that step, for subgroups of an arbitrary group.

## Main definitions

* `SubnChain X T`: a chain `X ▷ Y₁ ▷ ⋯ ▷ T` of subgroups, each normalized by the previous one
  (`T` is subnormal in `X`), written top first.

## Main results

* `SubnChain.trans`, `SubnChain.restrict` (a chain through a normal subgroup `H ⊇ T` of `X` gives a
  chain from `H`), `SubnChain.restrict_subn` (the same for a subnormal `H`), `SubnChain.map`.
* `eq_bot_or_eq_of_isSimpleGroup`: the subgroups of a simple subgroup `T` normalized by `T` are `⊥`
  and `T`; `commutator_self_of_isSimpleGroup`: a nonabelian simple subgroup is perfect.
* `le_or_commutator_eq_bot_of_normalizes` (**(A)**): a nonabelian simple subnormal subgroup `T` of
  `X` lies in, or commutes with, every normal subgroup of `X` (by induction on the chain and the
  three subgroups lemma); `le_or_commutator_eq_bot_of_subn` (**(A'')**): the same for every
  subnormal subgroup.
* `map_conj_eq_or_commutator_eq_bot` (**(B)**): an `X`-conjugate of `T` equals `T` or commutes with
  it elementwise.
* `nonabelian_of_subnChain`: in a permutation group with trivial solvable radical, a simple
  subnormal subgroup is nonabelian.

No result of the paper is proved here.
-/

namespace ShortestVectorLIP.Algorithm.KL90

open Equiv

/-! ### Subnormal chains -/

section Subnormal

variable {α : Type*} [Group α]

/-- **A subnormal chain from `X` down to `T`**, top first: `X ▷ Y₁ ▷ ⋯ ▷ T`, each term a subgroup
of the previous one normalized by it. -/
inductive SubnChain : Subgroup α → Subgroup α → Prop
  /-- The trivial chain. -/
  | refl (X : Subgroup α) : SubnChain X X
  /-- A normal subgroup `Y` of `X`, followed by a chain from `Y`. -/
  | step {X Y T : Subgroup α} : Y ≤ X → Normalizes X Y → SubnChain Y T → SubnChain X T

namespace SubnChain

/-- The bottom of a chain lies in its top. -/
theorem le {X T : Subgroup α} (h : SubnChain X T) : T ≤ X := by
  induction h with
  | refl X => exact le_rfl
  | step hYX _ _ ih => exact ih.trans hYX

/-- Chains compose. -/
theorem trans : ∀ {X Y T : Subgroup α}, SubnChain X Y → SubnChain Y T → SubnChain X T
  | _, _, _, refl _, h₂ => h₂
  | _, _, _, step hYX hYn h, h₂ => step hYX hYn (trans h h₂)

/-- A normal subgroup gives a chain of length one. -/
theorem of_normalizes {X Y : Subgroup α} (hYX : Y ≤ X) (hn : Normalizes X Y) : SubnChain X Y :=
  step hYX hn (refl Y)

/-- **Restriction to a normal subgroup**: a chain from `X` to `T ≤ H`, with `H` normalized by `X`,
gives a chain from `H` to `T` (intersect every term with `H`). -/
theorem restrict : ∀ {X T H : Subgroup α}, SubnChain X T → H ≤ X → Normalizes X H → T ≤ H →
    SubnChain H T
  | _, _, H, refl _, hHX, _, hTH => by
    rw [le_antisymm hHX hTH]
    exact refl _
  | X, T, H, @step _ _ _ Y _ hYX hYn h, hHX, hHn, hTH => by
    have hc : SubnChain (H ⊓ Y) T := restrict h inf_le_right
      (fun a ha b hb => Subgroup.mem_inf.2 ⟨hHn a (hYX ha) b (Subgroup.mem_inf.1 hb).1,
        Y.mul_mem (Y.mul_mem ha (Subgroup.mem_inf.1 hb).2) (Y.inv_mem ha)⟩)
      (le_inf hTH h.le)
    refine step inf_le_left (fun a ha b hb => Subgroup.mem_inf.2 ⟨?_, ?_⟩) hc
    · exact H.mul_mem (H.mul_mem ha (Subgroup.mem_inf.1 hb).1) (H.inv_mem ha)
    · exact hYn a (hHX ha) b (Subgroup.mem_inf.1 hb).2

/-- **Restriction to a subnormal subgroup**: chains from `X` to `T` and to `H ⊇ T` give a chain from
`H` to `T`. -/
theorem restrict_subn {X T H : Subgroup α} (hT : SubnChain X T) (hH : SubnChain X H)
    (hTH : T ≤ H) : SubnChain H T := by
  revert hT hTH
  induction hH with
  | refl X => exact fun hT _ => hT
  | step hYX hYn h ih => exact fun hT hTH => ih (hT.restrict hYX hYn (hTH.trans h.le)) hTH

/-- Images of normalizing subgroups under a homomorphism normalize. -/
theorem normalizes_map {X Y : Subgroup α} (hn : Normalizes X Y) (f : α →* α) :
    Normalizes (X.map f) (Y.map f) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨a * b * a⁻¹, hn a ha b hb, by rw [map_mul, map_mul, map_inv]⟩

/-- **Images of chains** under a homomorphism are chains. -/
theorem map : ∀ {X T : Subgroup α}, SubnChain X T → ∀ f : α →* α, SubnChain (X.map f) (T.map f)
  | _, _, refl _, _ => refl _
  | _, _, step hYX hYn h, f => step (Subgroup.map_mono hYX) (normalizes_map hYn f) (map h f)

end SubnChain

/-- Conjugation by an element of `X` maps `X` onto itself. -/
theorem map_conj_of_mem {X : Subgroup α} {g : α} (hg : g ∈ X) :
    X.map (MulAut.conj g).toMonoidHom = X := by
  ext z
  rw [mem_map_mulAutConj_iff]
  constructor
  · intro h
    have e : z = g * (g⁻¹ * z * g) * g⁻¹ := by group
    rw [e]
    exact X.mul_mem (X.mul_mem hg h) (X.inv_mem hg)
  · intro h
    exact X.mul_mem (X.mul_mem (X.inv_mem hg) h) hg

/-- The commutator subgroup of `A` and `B` is trivial iff `A` and `B` commute elementwise. -/
theorem commutator_eq_bot_iff_comm {A B : Subgroup α} :
    ⁅A, B⁆ = ⊥ ↔ ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  rw [← le_bot_iff, Subgroup.commutator_le]
  simp only [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]

/-! ### Simple subgroups -/

/-- **Normal subgroups of a simple subgroup**: a subgroup of `T` normalized by `T` is `⊥` or `T`. -/
theorem eq_bot_or_eq_of_isSimpleGroup {T N : Subgroup α} (hs : IsSimpleGroup ↥T) (hNT : N ≤ T)
    (hn : Normalizes T N) : N = ⊥ ∨ N = T := by
  have hnorm : (N.subgroupOf T).Normal := by
    refine ⟨fun a ha g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact hn g g.2 a ha
  rcases @IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ hs _ hnorm with h | h
  · left
    rw [← Subgroup.map_subgroupOf_eq_of_le hNT, h, Subgroup.map_bot]
  · right
    rw [← Subgroup.map_subgroupOf_eq_of_le hNT, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- A simple subgroup is nontrivial. -/
theorem ne_bot_of_isSimpleGroup {T : Subgroup α} (hs : IsSimpleGroup ↥T) : T ≠ ⊥ := by
  intro h
  obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (1 : T)
  rw [h, Subgroup.mem_bot] at hx
  exact hne (Subtype.ext hx)

/-- **A nonabelian simple subgroup is perfect**: `⁅T, T⁆ = T`. -/
theorem commutator_self_of_isSimpleGroup {T : Subgroup α} (hs : IsSimpleGroup ↥T)
    (hna : ∃ a ∈ T, ∃ b ∈ T, a * b ≠ b * a) : ⁅T, T⁆ = T := by
  have hle : ⁅T, T⁆ ≤ T := Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact T.mul_mem (T.mul_mem (T.mul_mem ha hb) (T.inv_mem ha)) (T.inv_mem hb)
  have hn : Normalizes T ⁅T, T⁆ := by
    intro g hg x hx
    have hmap : ⁅T, T⁆.map (MulAut.conj g).toMonoidHom = ⁅T, T⁆ := by
      rw [Subgroup.map_commutator, map_conj_of_mem hg]
    have hmem : (MulAut.conj g).toMonoidHom x ∈ ⁅T, T⁆.map (MulAut.conj g).toMonoidHom :=
      Subgroup.mem_map_of_mem _ hx
    rw [hmap] at hmem
    simpa [MulAut.conj_apply] using hmem
  rcases eq_bot_or_eq_of_isSimpleGroup hs hle hn with h | h
  · exfalso
    obtain ⟨a, ha, b, hb, hab⟩ := hna
    exact hab (commutator_eq_bot_iff_comm.1 h a ha b hb)
  · exact h

/-- Conjugates of simple subgroups are simple. -/
theorem isSimpleGroup_map_conj {T : Subgroup α} (hs : IsSimpleGroup ↥T) (g : α) :
    IsSimpleGroup ↥(T.map (MulAut.conj g).toMonoidHom) :=
  (Subgroup.equivMapOfInjective T (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).symm.isSimpleGroup

/-- Conjugates of nonabelian subgroups are nonabelian. -/
theorem nonabelian_map_conj {T : Subgroup α} (hna : ∃ a ∈ T, ∃ b ∈ T, a * b ≠ b * a) (g : α) :
    ∃ a ∈ T.map (MulAut.conj g).toMonoidHom, ∃ b ∈ T.map (MulAut.conj g).toMonoidHom,
      a * b ≠ b * a := by
  obtain ⟨a, ha, b, hb, hab⟩ := hna
  refine ⟨g * a * g⁻¹, ⟨a, ha, by simp [MulAut.conj_apply]⟩, g * b * g⁻¹,
    ⟨b, hb, by simp [MulAut.conj_apply]⟩, fun h => hab ?_⟩
  have e1 : g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
  have e2 : g * b * g⁻¹ * (g * a * g⁻¹) = g * (b * a) * g⁻¹ := by group
  rw [e1, e2] at h
  simpa using h

/-! ### Simple subnormal subgroups -/

/-- **(A)** A nonabelian simple subgroup `T` with a subnormal chain from `X` lies in, or commutes
with, every subgroup `N ≤ X` normalized by `X`. -/
theorem le_or_commutator_eq_bot_of_normalizes {X T : Subgroup α} (hch : SubnChain X T) :
    IsSimpleGroup ↥T → (∃ a ∈ T, ∃ b ∈ T, a * b ≠ b * a) →
      ∀ {N : Subgroup α}, N ≤ X → Normalizes X N → T ≤ N ∨ ⁅T, N⁆ = ⊥ := by
  induction hch with
  | refl X =>
    intro hs _ N hNX hn
    rcases eq_bot_or_eq_of_isSimpleGroup hs hNX hn with h | h
    · right
      rw [h, Subgroup.commutator_bot_right]
    · left
      rw [h]
  | @step X Y T hYX hYn h ih =>
    intro hs hna N hNX hn
    have hTY := h.le
    rcases ih hs hna (N := N ⊓ Y) inf_le_right (fun a ha b hb => Subgroup.mem_inf.2
        ⟨hn a (hYX ha) b (Subgroup.mem_inf.1 hb).1,
          Y.mul_mem (Y.mul_mem ha (Subgroup.mem_inf.1 hb).2) (Y.inv_mem ha)⟩) with h1 | h1
    · exact Or.inl (h1.trans inf_le_left)
    · right
      have hc : ⁅T, N⁆ ≤ N ⊓ Y := Subgroup.commutator_le.2 fun t ht m hm => by
        rw [commutatorElement_def]
        refine Subgroup.mem_inf.2 ⟨N.mul_mem (hn t (hYX (hTY ht)) m hm) (N.inv_mem hm), ?_⟩
        have e : t * m * t⁻¹ * m⁻¹ = t * (m * t⁻¹ * m⁻¹) := by group
        rw [e]
        exact Y.mul_mem (hTY ht) (hYn m (hNX hm) t⁻¹ (Y.inv_mem (hTY ht)))
      have h2 : ⁅⁅T, N⁆, T⁆ = ⊥ := le_bot_iff.1 ((Subgroup.commutator_mono hc le_rfl).trans
        (by rw [Subgroup.commutator_comm, h1]))
      have h3 : ⁅⁅N, T⁆, T⁆ = ⊥ := by rw [Subgroup.commutator_comm N T]; exact h2
      have h4 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := T) (H₂ := T) (H₃ := N) h2 h3
      rwa [commutator_self_of_isSimpleGroup hs hna] at h4

/-- **(A'')** A nonabelian simple subnormal subgroup `T` of `X` lies in, or commutes with, every
subnormal subgroup `H` of `X`. -/
theorem le_or_commutator_eq_bot_of_subn {X T H : Subgroup α} (hT : SubnChain X T)
    (hs : IsSimpleGroup ↥T) (hna : ∃ a ∈ T, ∃ b ∈ T, a * b ≠ b * a) (hH : SubnChain X H) :
    T ≤ H ∨ ⁅T, H⁆ = ⊥ := by
  revert hT
  induction hH with
  | refl X => exact fun hT => Or.inl hT.le
  | @step X Y H hYX hYn h ih =>
    intro hT
    rcases le_or_commutator_eq_bot_of_normalizes hT hs hna hYX hYn with h1 | h1
    · exact ih (hT.restrict hYX hYn h1)
    · exact Or.inr (le_bot_iff.1 ((Subgroup.commutator_mono le_rfl h.le).trans h1.le))

/-- **(B) Conjugates of a simple subnormal subgroup**: for `g ∈ X`, `T^g = T` or `T` and `T^g`
commute elementwise. -/
theorem map_conj_eq_or_commutator_eq_bot [Finite α] {X T : Subgroup α} (hT : SubnChain X T)
    (hs : IsSimpleGroup ↥T) (hna : ∃ a ∈ T, ∃ b ∈ T, a * b ≠ b * a) {g : α} (hg : g ∈ X) :
    T.map (MulAut.conj g).toMonoidHom = T ∨ ⁅T, T.map (MulAut.conj g).toMonoidHom⁆ = ⊥ := by
  have hH : SubnChain X (T.map (MulAut.conj g).toMonoidHom) := by
    have := hT.map (MulAut.conj g).toMonoidHom
    rwa [map_conj_of_mem hg] at this
  rcases le_or_commutator_eq_bot_of_subn hT hs hna hH with h | h
  · left
    exact (Subgroup.eq_of_le_of_card_ge h
      (Subgroup.card_map_of_injective (MulAut.conj g).injective).le).symm
  · exact Or.inr h

end Subnormal

/-! ### Trivial solvable radical -/

section Radical

variable {n : ℕ}

/-- A trivial solvable radical passes down a subnormal chain. -/
theorem isSolvableRadicalMod_bot_of_subnChain {X T : Subgroup (Perm (Fin n))}
    (h : SubnChain X T) : IsSolvableRadicalMod ⊥ X ⊥ → IsSolvableRadicalMod ⊥ T ⊥ := by
  induction h with
  | refl => exact id
  | step hYX hYn _ ih => exact fun hX => ih (isSolvableRadicalMod_bot_of_normalIn hX ⟨hYX, hYn⟩)

/-- **A simple subnormal subgroup of a group with trivial solvable radical is nonabelian.** -/
theorem nonabelian_of_subnChain {X T : Subgroup (Perm (Fin n))}
    (hrad : IsSolvableRadicalMod ⊥ X ⊥) (h : SubnChain X T) (hs : IsSimpleGroup ↥T) :
    ∃ a ∈ T, ∃ b ∈ T, a * b ≠ b * a := by
  by_contra hcon
  simp only [ne_eq, not_exists, not_and, not_not] at hcon
  have hT := isSolvableRadicalMod_bot_of_subnChain h hrad
  have hle : T ≤ ⊥ := hT.2.2.2 T bot_le
    ⟨le_rfl, fun a ha b hb => T.mul_mem (T.mul_mem ha hb) (T.inv_mem ha)⟩
    ⟨1, le_of_eq (commutator_eq_bot_iff_comm.2 hcon)⟩
  exact ne_bot_of_isSimpleGroup hs (le_bot_iff.1 hle)

end Radical

end ShortestVectorLIP.Algorithm.KL90
