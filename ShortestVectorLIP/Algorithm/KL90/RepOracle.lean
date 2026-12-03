import ShortestVectorLIP.Algorithm.KL90.RepSearch
import ShortestVectorLIP.Algorithm.KL90.NormalClosure

/-!
# [LST26, Thm. 2.11] at Level F (stage F6): the procedure and the oracle specification

The implementation of `SimpleQuotientRepOracle` (`Algorithm/CitedOracles.lean`), [LST26,
Thm. 2.11] ("Let `K ⊴ G ≤ Sym(n)` [...] If **G** `= G/K` is a non-abelian simple group, then we
can [...] construct an isomorphism `φ` from **G** to an isomorphic copy **G**`₁` of **G**.
Furthermore, `φ` is a minimal permutation representation of **G**."), with the minimality on the
restricted input class of the oracle (`G/K ≅ Alt(t)`, `t ≥ 5`).

`simpleQuotRun O gG gK` (all steps computable, on explicit fuel polynomial in `N` and `|gG|`):

0. the guard `repGuard O gG gK` (`K ≤ G`, the generators of `G` normalize `K`, `G ⊄ K`;
   `repGuard_iff`); if it fails, the fixed output `⟨0, []⟩`. Under the guard every coset
   enumeration below stays within its fuel (`length_actOrbit_le_of_ctSub`, `maxDeg_le`), so the
   running time is polynomial on every input;
1. the coset trick and the climb to a maximal subgroup `M ⊇ K` (`Algorithm/KL90/RepCoset.lean`);
2. the primitive action `maxImg O gG gK` of `G` on `G/M`, of degree `p ≤ N` and kernel `K`, with
   image `Sb = ⟨maxGens O gG gK⟩` (`Algorithm/KL90/RepSearch.lean`);
3. `finRep O (maxGens O gG gK)`: if the order test and the natural-action search (`altSub?`) find
   `t` and `H̄ ≤ Sb` of index `t`, the action of `Sb` on `Sb/H̄` (degree `≤ t`); otherwise the
   identity of `Sym(p)`;
4. the output: the degree from step 3 and the images of the generators under the composite.

## Main results

* `simpleQuotRun_rep`: the `rep` field, for every `K ⊴ G` with `G/K` simple (nonabelian or not):
  the images are those of a homomorphism on `G` with kernel `K`. The kernel of the action on
  `Sb/H̄` is the core of `H̄`, trivial because `Sb ≅ G/K` is simple.
* `simpleQuotRun_minimal`: the `minimal` field: if `G/K ≅ Alt(t)` with `t ≥ 5`, the degree is at
  most `t` (the search succeeds: `altSub?_complete`), and every homomorphism on `G` with kernel
  `K` has degree at least `t` (`le_of_ker_eq_of_isAltMod`: `t!/2 ≤ m!` forces `t ≤ m`).
* `simpleQuotRun_fst_le`: the degree is at most `N + 2` on every input.
* `kl90SimpleQuotientRepOracle`: **a `SimpleQuotientRepOracle` from any membership oracle `O`.**
-/

namespace ShortestVectorLIP.Algorithm.KL90

open Equiv

variable (O : MembershipOracle)

/-- **The last step** on `⟨T⟩ ≤ Sym(p)`: the action on the cosets of the subgroup found by the
natural-action search (fuel `t` for the coset enumeration), or the identity. -/
def finRep {p : ℕ} (T : List (Perm (Fin p))) : (m : ℕ) × (Perm (Fin p) → Perm (Fin m)) :=
  match altSub? O T with
  | none => ⟨p, id⟩
  | some (t, H) => ⟨(cosetPts O T H t).length, inducedPerm (cosetRel O H) (cosetPts O T H t)⟩

/-- **The guard**: `⟨gK⟩ ≤ ⟨gG⟩`, every generator of `G` conjugates every generator of `K` into
`⟨gK⟩`, and `⟨gG⟩ ⊄ ⟨gK⟩` (`|gK| + |gG| |gK| + |gG|` membership tests). -/
def repGuard {N : ℕ} (gG gK : List (Perm (Fin N))) : Bool :=
  subB O gK gG && (gG.all fun g => gK.all fun k => memB O gK (g * k * g⁻¹)) && !subB O gG gK

/-- **The procedure for [LST26, Thm. 2.11]**: under the guard, the degree and the images of the
generators of `G = ⟨gG⟩` under the composite of the primitive action on `G/M` and `finRep`;
otherwise `⟨0, []⟩`. -/
def simpleQuotRun {N : ℕ} (gG gK : List (Perm (Fin N))) : (m : ℕ) × List (Perm (Fin m)) :=
  if repGuard O gG gK then
    ⟨(finRep O (maxGens O gG gK)).1,
      gG.map fun g => (finRep O (maxGens O gG gK)).2 (maxImg O gG gK g)⟩
  else ⟨0, []⟩

variable {O}

/-- **The guard decides `K ⊴ G` and `K < G`.** -/
theorem repGuard_iff {N : ℕ} {gG gK : List (Perm (Fin N))} :
    repGuard O gG gK = true ↔
      NormalIn (closureList gK) (closureList gG) ∧ closureList gK < closureList gG := by
  unfold repGuard
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    subB_iff_closureList, subB_iff_closureList, List.all_eq_true]
  simp only [List.all_eq_true, memB_iff]
  constructor
  · rintro ⟨⟨hle, hgen⟩, hGK⟩
    refine ⟨⟨hle, normalizes_closure_of_gens fun x hx z hz => ?_⟩, lt_of_le_not_ge hle hGK⟩
    induction hz using Subgroup.closure_induction with
    | mem k hk => exact hgen x hx k hk
    | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
    | mul a b _ _ iha ihb =>
      have e : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
      rw [e]
      exact Subgroup.mul_mem _ iha ihb
    | inv a _ ih =>
      have e : x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
      rw [e]
      exact Subgroup.inv_mem _ ih
  · rintro ⟨hK, hlt⟩
    exact ⟨⟨hK.1, fun g hg k hk => hK.2 g (Subgroup.subset_closure hg) k
      (Subgroup.subset_closure hk)⟩, not_le_of_gt hlt⟩

/-- The procedure under the guard. -/
theorem simpleQuotRun_of_repGuard {N : ℕ} {gG gK : List (Perm (Fin N))}
    (h : repGuard O gG gK = true) :
    simpleQuotRun O gG gK = ⟨(finRep O (maxGens O gG gK)).1,
      gG.map fun g => (finRep O (maxGens O gG gK)).2 (maxImg O gG gK g)⟩ := by
  unfold simpleQuotRun
  rw [ite_eq_left h]

/-- **Degree of the primitive action** under `K ⊴ G`, `K < G`: at most `N`. -/
theorem maxDeg_le {N : ℕ} {gG gK : List (Perm (Fin N))}
    (hK : NormalIn (closureList gK) (closureList gG)) (hlt : closureList gK < closureList gG) :
    maxDeg O gG gK ≤ N := by
  have hfuel := (maxSub_spec (O := O) hK hlt).2.2.2.2
  unfold maxDeg maxPts cosetPts
  rw [length_orbitPts]
  exact hfuel

/-- **Specification of the last step.** For `⟨T⟩` simple, `finRep O T` is a homomorphism on `⟨T⟩`
with trivial kernel. -/
theorem finRep_spec {p : ℕ} {T : List (Perm (Fin p))} (hsimple : IsSimpleMod ⊥ (closureList T)) :
    IsHomOn (closureList T) (finRep O T).2 ∧
      ∀ u ∈ closureList T, (finRep O T).2 u = 1 ↔ u = 1 := by
  unfold finRep
  rcases h : altSub? O T with _ | ⟨t, H⟩
  · exact ⟨fun _ _ _ _ => rfl, fun _ _ => Iff.rfl⟩
  · obtain ⟨h5, -, hHT, hidx⟩ := altSub?_sound h
    have hfuel : (actOrbit (cosetRel O H) T [1] t).length ≤ t :=
      (length_cosetPts_le O T H t).trans hidx.le
    have hTH : ¬closureList T ≤ closureList H := fun hle => by
      rw [Subgroup.relIndex_eq_one.2 hle] at hidx
      omega
    have hcore : coreIn (closureList T) (closureList H) = ⊥ :=
      coreIn_eq_of_isSimpleMod ⟨bot_le, fun a _ b hb => by
        rw [Subgroup.mem_bot] at hb ⊢
        rw [hb, mul_one, mul_inv_cancel]⟩ hsimple bot_le hTH
    refine ⟨isHomOn_cosetPts hfuel, fun u hu => ?_⟩
    refine (inducedPerm_eq_one_iff hfuel hu).trans ?_
    rw [hcore, Subgroup.mem_bot]

/-- The degree of the last step is at most the degree found by the search. -/
theorem finRep_fst_le {p : ℕ} {T : List (Perm (Fin p))} {t : ℕ} {H : List (Perm (Fin p))}
    (h : altSub? O T = some (t, H)) : (finRep O T).1 ≤ t := by
  unfold finRep
  rw [h]
  exact (length_cosetPts_le_relIndex T H t).trans (altSub?_sound h).2.2.2.le

/-- The degree of the last step is at most `p + 2`. -/
theorem finRep_fst_le_add_two {p : ℕ} (T : List (Perm (Fin p))) : (finRep O T).1 ≤ p + 2 := by
  rcases h : altSub? O T with _ | ⟨t, H⟩
  · unfold finRep
    rw [h]
    exact Nat.le_add_right p 2
  · have hcard := (altSub?_sound h).2.1
    have hlt := lt_add_three_of_factorial_div_two_le (hcard ▸ card_closure_le_factorial T)
    have := finRep_fst_le h
    omega

/-- **Minimal degrees of alternating quotients.** If `G/K ≅ Alt(t)` with `t ≥ 5`, every
homomorphism on `G` with kernel `K` into `Sym(m)` has `t ≤ m` (Lagrange: `t!/2 ≤ m!`). -/
theorem le_of_ker_eq_of_isAltMod {N m t : ℕ} {gG gK : List (Perm (Fin N))} (ht : 5 ≤ t)
    (hA : AltFactors.IsAltMod (closureList gK) (closureList gG) t)
    (ψ : closureList gG →* Perm (Fin m))
    (hψ : ψ.ker = (closureList gK).subgroupOf (closureList gG)) : t ≤ m := by
  obtain ⟨φA, hsA, hkA⟩ := hA
  have h1 : ((closureList gK).subgroupOf (closureList gG)).index = t.factorial / 2 := by
    have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.2 (by omega)
    rw [← hkA, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsA, Subgroup.card_top,
      nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 : ((closureList gK).subgroupOf (closureList gG)).index ≤ m.factorial := by
    rw [← hψ, Subgroup.index_ker]
    have := Subgroup.card_le_card_group ψ.range
    rwa [Nat.card_eq_fintype_card (α := Perm (Fin m)), Fintype.card_perm, Fintype.card_fin] at this
  by_contra hlt
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hm : m.factorial ≤ s.factorial := Nat.factorial_le (by omega)
  have h5 : 5 * s.factorial ≤ (s + 1) * s.factorial := Nat.mul_le_mul_right _ (by omega)
  have hpos := Nat.factorial_pos s
  rw [Nat.factorial_succ] at h1
  omega

variable (O)

/-- **The `rep` field of `SimpleQuotientRepOracle`** ([LST26, Thm. 2.11]): for `K ⊴ G` with `G/K`
simple, the output lists the images of the generators under a homomorphism on `G` with kernel
`K`. -/
theorem simpleQuotRun_rep {N : ℕ} (gG gK : List (Perm (Fin N)))
    (hK : NormalIn (closureList gK) (closureList gG))
    (hS : IsSimpleMod (closureList gK) (closureList gG)) :
    ∃ φ : closureList gG →* Perm (Fin (simpleQuotRun O gG gK).1),
      φ.ker = (closureList gK).subgroupOf (closureList gG) ∧
        (simpleQuotRun O gG gK).2 = gG.attach.map fun x => φ ⟨x.1, Subgroup.subset_closure x.2⟩ := by
  rw [simpleQuotRun_of_repGuard (repGuard_iff.2 ⟨hK, hS.1⟩)]
  obtain ⟨hφ, hker, -, -⟩ := maxImg_spec (O := O) hK hS
  obtain ⟨hF₁, hF₂⟩ := finRep_spec (O := O) (T := maxGens O gG gK)
    (isSimpleMod_bot_closure_map hK hS hφ hker)
  have hF : IsHomOn (closureList gG) ((finRep O (maxGens O gG gK)).2 ∘ maxImg O gG gK) :=
    hφ.comp hF₁ fun g hg => hφ.mem_closure_map hg
  refine ⟨hF.toMonoidHom, ?_, ?_⟩
  · ext x
    change (finRep O (maxGens O gG gK)).2 (maxImg O gG gK x) = 1 ↔
      x ∈ (closureList gK).subgroupOf (closureList gG)
    rw [hF₂ _ (hφ.mem_closure_map x.2), Subgroup.mem_subgroupOf]
    exact hker x x.2
  · exact List.attach_map_val.symm

/-- **The `minimal` field of `SimpleQuotientRepOracle`** (restricted input class): if
`G/K ≅ Alt(t)` with `t ≥ 5`, the degree is at most that of every homomorphism on `G` with
kernel `K`. -/
theorem simpleQuotRun_minimal {N : ℕ} (gG gK : List (Perm (Fin N)))
    (hK : NormalIn (closureList gK) (closureList gG))
    (hS : IsSimpleMod (closureList gK) (closureList gG))
    (hA : ∃ t, 5 ≤ t ∧ AltFactors.IsAltMod (closureList gK) (closureList gG) t) (m : ℕ)
    (ψ : closureList gG →* Perm (Fin m))
    (hψ : ψ.ker = (closureList gK).subgroupOf (closureList gG)) :
    (simpleQuotRun O gG gK).1 ≤ m := by
  rw [simpleQuotRun_of_repGuard (repGuard_iff.2 ⟨hK, hS.1⟩)]
  obtain ⟨t, ht, hAlt⟩ := hA
  obtain ⟨hφ, hker, -, -⟩ := maxImg_spec (O := O) hK hS
  obtain ⟨ψ', hψ'inj, hψ'range⟩ := exists_alt_closure_map hφ hker hAlt
  have := isPreprimitive_maxGens (O := O) hK hS
  obtain ⟨H, hH⟩ := altSub?_complete (O := O) (T := maxGens O gG gK) ht ψ' hψ'inj hψ'range
  exact (finRep_fst_le hH).trans (le_of_ker_eq_of_isAltMod ht hAlt ψ hψ)

/-- **Degree bound**: on every input the degree is at most `N + 2`. -/
theorem simpleQuotRun_fst_le {N : ℕ} (gG gK : List (Perm (Fin N))) :
    (simpleQuotRun O gG gK).1 ≤ N + 2 := by
  by_cases h : repGuard O gG gK = true
  · rw [simpleQuotRun_of_repGuard h]
    obtain ⟨hK, hlt⟩ := repGuard_iff.1 h
    exact (finRep_fst_le_add_two (maxGens O gG gK)).trans
      (Nat.add_le_add_right (maxDeg_le hK hlt) 2)
  · unfold simpleQuotRun
    rw [ite_eq_right h]
    exact Nat.zero_le _

/-- **[LST26, Thm. 2.11] implemented**: a `SimpleQuotientRepOracle` from any membership oracle,
by the coset trick of Luk87 §6, a maximal subgroup, the order test and the natural-action search
of Kantor's Lemma 6.1 (alternating case). -/
def kl90SimpleQuotientRepOracle : SimpleQuotientRepOracle where
  run := fun gG gK => simpleQuotRun O gG gK
  rep := fun gG gK hK hS _ => simpleQuotRun_rep O gG gK hK hS
  minimal := fun gG gK hK hS _ hA m ψ hψ => simpleQuotRun_minimal O gG gK hK hS hA m ψ hψ

end ShortestVectorLIP.Algorithm.KL90
