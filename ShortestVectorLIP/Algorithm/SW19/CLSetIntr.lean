import ShortestVectorLIP.Algorithm.SW19.CLSetCore

/-!
# [SW19, Lemma 15] CL_Set: the intransitive cases (M9, F6a)

The cases of CL_Set (arXiv:1806.07466v2, pp. 19–20) where Condition (D) holds and the groups `Θᵢ`
are intransitive on the focus `A` (for one, hence by (D) for all `i`). For each `i`, `A_{i,1}` is
the canonical `Θᵢ`-orbit in `A` (`minOrbit`; [SW19] takes the orbit of minimal image, every proof
uses only canonicity, plan §6, E9).

* **All `A_{i,1}` equal** (`= A₁`; `eqStep`): bundle `L` by the restrictions
  `Λᵢ = Θᵢτᵢ|_{A₁∪C}` (`eqBundles`, `s` bundles), and
  - `s = t`: return `CL_Set(L, A₁, C, Δρ)`;
  - `s = 1`: return `CL_Set(L, A₂, A₁ ∪ C, Δρ)` with `A₂ = A ∖ A₁`;
  - `1 < s < t`: canonize the bundles, `Πᵢηᵢ = CL_Set(Lᵢ, A₂, A₁ ∪ C, Δρ)`, form
    `L^Set = {(Πᵢηᵢ, Γᵢ)}` with the lifted restrictions `Γᵢ = {γ | γ|_{A₁∪C} ∈ Λⱼ}`, order it by the
    canonical forms of the bundles, and return `CL_Set((L^Set_1, A₁, C), …, (L^Set_r, A₁, C); Δρ)`.
* **Some `A_{i,1}` differ** (`neStep`): bundle `L` by `A_{i,1}`, canonize the bundles
  (`Πᵢηᵢ = CL_Set(Lᵢ, A, C, Δρ)`), form `L^Hyper = {(Πᵢηᵢ, Sᵢ)}` with `Sᵢ = A_{j,1}`, order it by
  the canonical forms of the bundles, and return
  `CL_Hyper((L^Hyper_1, V), …, (L^Hyper_r, V); Δρ)` (Lemma 12).

## Main results

* `isCL_eqStep`, `isCL_neStep`: correctness, from canonical labelings of the smaller instances
  (`IsCL` of CL_Set on the instances of measure `< m`) and of CL_Hyper, by object replacement
  ([SW19, Lemma 9] relative to `Δρ`, plan §6, E5) and Condition (D) (plan §6, E6).
* Validity and progress of every recursive call: `eqInstT_valid`, `eqInstOne_valid`,
  `eqBundleInst_valid`, `eqClassInsts_valid`, `neInst_valid`, `neHyperInsts_valid` (and the
  measure decreases in each).
* The case distinctions are isomorphism invariant: `transTest_iff`, `allEq_iff`,
  `eqLenT_iff`, `eqLenOne_iff`.

## Notes on [SW19]

* The orbit sizes do not grow: the group of `Γᵢ` is `{σ | σ|_{A₁∪C} ∈ Θⱼ|_{A₁∪C}}`, whose orbits
  on `A₁` are the `Θⱼ`-orbits (`maxOrbit_eqGamma_le`); this is part of plan §6, E8.
* The ordering of `L^Set` (and `L^Hyper`) compares the canonical forms `(Lᵢ, A₂, A₁ ∪ C)^{ηᵢ}` of
  the bundle instances with their parameters (E6); for (CL1) the keys need to agree only on
  corresponding bundles, hence `isoBy_ordClasses_rel`.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLSet

/-! ### Definitions -/

section Defs

variable {N : ℕ}

/-- The canonical orbit `A₁ = A_{1,1}` of the first pair. -/
def eqA1 (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (x : SetInst N) :
    Finset (Fin N) :=
  minOrbit (setHd x).2 x.A

/-- The bundle key: the restriction `Λᵢ = Θᵢτᵢ|_{A₁∪C}`. -/
def eqKey (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) (p : LCoset N × LCoset N) : List ℕ :=
  restrKey ser liftRestr (eqA1 minOrbit x ∪ x.C) p.2

/-- The bundles of `L` by `Θᵢτᵢ|_{A₁∪C}`. -/
def eqBundles (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) : List (List (LCoset N × LCoset N)) :=
  bundles (eqKey minOrbit liftRestr ser x) x.L

/-- The instance `(L, A₁, C)` of the case `s = t`. -/
def eqInstT (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (x : SetInst N) :
    SetInst N :=
  ⟨x.L, eqA1 minOrbit x, x.C⟩

/-- The instance `(L, A₂, A₁ ∪ C)` of the case `s = 1`. -/
def eqInstOne (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (x : SetInst N) : SetInst N :=
  ⟨x.L, x.A \ eqA1 minOrbit x, eqA1 minOrbit x ∪ x.C⟩

/-- The bundle instance `(Lᵢ, A₂, A₁ ∪ C)` of the case `1 < s < t`. -/
def eqBundleInst (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (x : SetInst N) (b : List (LCoset N × LCoset N)) : SetInst N :=
  ⟨b, x.A \ eqA1 minOrbit x, eqA1 minOrbit x ∪ x.C⟩

/-- The lifted restriction `Γᵢ = {γ | γ|_{A₁∪C} ∈ Λⱼ}` of a bundle. -/
def eqGamma (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N) (x : SetInst N)
    (b : List (LCoset N × LCoset N)) : LCoset N :=
  liftRestr (firstPair b).2 (eqA1 minOrbit x ∪ x.C)

/-- The entry `(Πᵢηᵢ, Γᵢ)` of `L^Set` for a bundle. -/
def eqEntry (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N) (setF : SetFn N)
    (x : SetInst N) (D : LCoset N) (b : List (LCoset N × LCoset N)) : LCoset N × LCoset N :=
  (setF (eqBundleInst minOrbit x b) D, eqGamma minOrbit liftRestr x b)

/-- The canonical form `(Lᵢ, A₂, A₁ ∪ C)^{ηᵢ}` of a bundle, the key of the ordering of `L^Set`. -/
def eqFormKey (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (setF : SetFn N) (x : SetInst N) (D : LCoset N)
    (b : List (LCoset N × LCoset N)) : List ℕ :=
  cform ser (setEmb (eqBundleInst minOrbit x b)) (setF (eqBundleInst minOrbit x b) D)

/-- The instances `(L^Set_1, A₁, C), …, (L^Set_r, A₁, C)` of the case `1 < s < t`. -/
def eqClassInsts (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    List (SetInst N) :=
  (ordClasses (eqFormKey minOrbit ser setF x D) (eqBundles minOrbit liftRestr ser x)).map
    fun cl => ⟨cl.map (eqEntry minOrbit liftRestr setF x D), eqA1 minOrbit x, x.C⟩

/-- **Case "(D), intransitive, all `A_{i,1}` equal"** of CL_Set, with its three subcases. -/
def eqStep (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    LCoset N :=
  if (eqBundles minOrbit liftRestr ser x).length = x.L.length then setF (eqInstT minOrbit x) D
  else if (eqBundles minOrbit liftRestr ser x).length = 1 then setF (eqInstOne minOrbit x) D
  else iterCL setF (eqClassInsts minOrbit liftRestr ser setF x D) D

/-- The bundles of `L` by the canonical orbits `A_{i,1}`. -/
def neBundles (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (x : SetInst N) : List (List (LCoset N × LCoset N)) :=
  bundles (fun p => minOrbit p.2 x.A) x.L

/-- The bundle instance `(Lᵢ, A, C)` of the case "some `A_{i,1}` differ". -/
def neInst (x : SetInst N) (b : List (LCoset N × LCoset N)) : SetInst N :=
  ⟨b, x.A, x.C⟩

/-- The canonical form `(Lᵢ, A, C)^{ηᵢ}` of a bundle, the key of the ordering of `L^Hyper`. -/
def neFormKey (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (setF : SetFn N) (x : SetInst N)
    (D : LCoset N) (b : List (LCoset N × LCoset N)) : List ℕ :=
  cform ser (setEmb (neInst x b)) (setF (neInst x b) D)

/-- The hyperedge `(Πᵢηᵢ, Sᵢ)` of a bundle, `Sᵢ = A_{j,1}`. -/
def neEdge (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (setF : SetFn N)
    (x : SetInst N) (D : LCoset N) (b : List (LCoset N × LCoset N)) : LCoset N × Finset (Fin N) :=
  (setF (neInst x b) D, minOrbit (firstPair b).2 x.A)

/-- The hypergraph instances `(L^Hyper_1, V), …, (L^Hyper_r, V)`. -/
def neHyperInsts (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    List (HyperInst N) :=
  (ordClasses (neFormKey ser setF x D) (neBundles minOrbit x)).map
    fun cl => ⟨cl.map (neEdge minOrbit setF x D), Finset.univ⟩

/-- **Case "(D), intransitive, some `A_{i,1}` differ"** of CL_Set:
`CL_Hyper((L^Hyper_1, V), …, (L^Hyper_r, V); Δρ)`. -/
def neStep (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N) (setF : SetFn N) (x : SetInst N)
    (D : LCoset N) : LCoset N :=
  iterCL hyperF (neHyperInsts minOrbit ser setF x D) D

end Defs

/-! ### The intransitive situation -/

section Situation

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The hypotheses of the intransitive cases: a valid instance with `L ≠ ∅`, `|A| ≥ 2`,
Condition (D), and `Θ` intransitive on `A`. -/
structure IntrSit (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (x : SetInst N) (D : LCoset N) : Prop where
  valid : setValid x D
  ne : x.L ≠ []
  two : 2 ≤ x.A.card
  condD : CondD x
  intr : minOrbit (setHd x).2 x.A ≠ x.A

/-- All canonical orbits `A_{i,1}` agree (with `A₁ = A_{1,1}`). -/
def AllEq (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (x : SetInst N) :
    Prop :=
  ∀ p ∈ x.L, minOrbit p.2 x.A = eqA1 minOrbit x

variable {x : SetInst N} {D : LCoset N}

namespace IntrSit

theorem hd_mem (h : IntrSit minOrbit x D) : setHd x ∈ x.L :=
  firstPair_mem h.ne

theorem nonempty (h : IntrSit minOrbit x D) : x.A.Nonempty :=
  Finset.card_pos.1 (by have := h.two; omega)

theorem stab (h : IntrSit minOrbit x D) {p : LCoset N × LCoset N} (hp : p ∈ x.L) :
    Stabilizes p.2.group x.A ∧ Stabilizes p.2.group x.C :=
  setValid_stab h.valid hp

theorem a1_subset (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D) :
    eqA1 minOrbit x ⊆ x.A :=
  minOrbit_subset' hmo h.nonempty (h.stab h.hd_mem).1

theorem a1_nonempty (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D) :
    (eqA1 minOrbit x).Nonempty :=
  minOrbit_nonempty' hmo h.nonempty (h.stab h.hd_mem).1

theorem card_a1_lt (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D) :
    (eqA1 minOrbit x).card < x.A.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h.a1_subset hmo, h.intr⟩)

theorem card_a2_lt (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D) :
    (x.A \ eqA1 minOrbit x).card < x.A.card := by
  have h₁ := Finset.card_sdiff_add_card_eq_card (h.a1_subset hmo)
  have h₂ := Finset.card_pos.2 (h.a1_nonempty hmo)
  omega

theorem union_eq (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D) :
    (x.A \ eqA1 minOrbit x) ∪ (eqA1 minOrbit x ∪ x.C) = x.A ∪ x.C := by
  rw [← Finset.union_assoc, Finset.sdiff_union_of_subset (h.a1_subset hmo)]

theorem union_A (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D) :
    (x.A \ eqA1 minOrbit x) ∪ eqA1 minOrbit x = x.A :=
  Finset.sdiff_union_of_subset (h.a1_subset hmo)

/-- Under (D) intransitivity is uniform. -/
theorem minOrbit_ne (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D)
    {p : LCoset N × LCoset N} (hp : p ∈ x.L) : minOrbit p.2 x.A ≠ x.A := by
  intro hpA
  apply h.intr
  rw [minOrbit_eq_of_condD hmo h.condD h.valid h.nonempty hp h.hd_mem, hpA,
    h.condD.map_A hp h.hd_mem]

theorem stab_a1 (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D)
    (hall : AllEq minOrbit x) {p : LCoset N × LCoset N} (hp : p ∈ x.L) :
    Stabilizes p.2.group (eqA1 minOrbit x) := by
  rw [← hall p hp]
  exact stabilizes_minOrbit' hmo h.nonempty (h.stab hp).1

theorem stab_E (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D)
    (hall : AllEq minOrbit x) {p : LCoset N × LCoset N} (hp : p ∈ x.L) :
    Stabilizes p.2.group (eqA1 minOrbit x ∪ x.C) :=
  stabilizes_union (h.stab_a1 hmo hall hp) (h.stab hp).2

theorem stab_A2 (hmo : MinOrbitSpec minOrbit) (h : IntrSit minOrbit x D)
    (hall : AllEq minOrbit x) {p : LCoset N × LCoset N} (hp : p ∈ x.L) :
    Stabilizes p.2.group (x.A \ eqA1 minOrbit x) :=
  stabilizes_sdiff (h.stab hp).1 (h.stab_a1 hmo hall hp)

theorem eqKey_eq_iff (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x)
    {p q : LCoset N × LCoset N} (hp : p ∈ x.L) (hq : q ∈ x.L) :
    eqKey minOrbit liftRestr ser x p = eqKey minOrbit liftRestr ser x q ↔
      RestrEq p.2 q.2 (eqA1 minOrbit x ∪ x.C) :=
  restrKey_eq_iff hser hlr (h.stab_E hmo hall hp) (h.stab_E hmo hall hq)

end IntrSit

theorem allEq_iff_pairwise {x : SetInst N} (hne : x.L ≠ []) :
    AllEq minOrbit x ↔ ∀ p ∈ x.L, ∀ q ∈ x.L, minOrbit p.2 x.A = minOrbit q.2 x.A := by
  refine ⟨fun h p hp q hq => (h p hp).trans (h q hq).symm, fun h p hp => ?_⟩
  exact h p hp _ (firstPair_mem hne)

theorem allEq_iff_all {x : SetInst N} :
    AllEq minOrbit x ↔
      x.L.all (fun p => decide (minOrbit p.2 x.A = minOrbit (setHd x).2 x.A)) = true := by
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]
  rfl

end Situation

/-! ### Invariance of the case distinctions -/

section Invariance

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **The transitivity test is canonical** under (D). -/
theorem transTest_iff (hmo : MinOrbitSpec minOrbit) {x y : SetInst N} {D D' : LCoset N}
    {φ : Perm (Fin N)} (hx : setValid x D) (hy : setValid y D') (hxne : x.L ≠ [])
    (hyne : y.L ≠ []) (hA : x.A.Nonempty) (hDy : CondD y)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    minOrbit (setHd x).2 x.A = x.A ↔ minOrbit (setHd y).2 y.A = y.A := by
  obtain ⟨hL, hAy, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  obtain ⟨q, hq, -, hpq⟩ := (corr_of_isoBy_set hL).1 _ (firstPair_mem hxne)
  have hAy' : y.A.Nonempty := hAy ▸ hA.map
  have h₁ : minOrbit q.2 y.A = (minOrbit (setHd x).2 x.A).map φ.toEmbedding := by
    rw [← hAy]
    exact minOrbit_isoBy hmo hA (setValid_stab hx (firstPair_mem hxne)).1 hpq
  have h₂ : minOrbit (setHd y).2 y.A =
      (minOrbit q.2 y.A).map ((setHd y).2.1⁻¹ * q.2.1).toEmbedding :=
    minOrbit_eq_of_condD hmo hDy hy hAy' hq (firstPair_mem hyne)
  have h₃ : y.A.map ((setHd y).2.1⁻¹ * q.2.1).toEmbedding = y.A :=
    hDy.map_A hq (firstPair_mem hyne)
  constructor
  · intro e
    rw [h₂, h₁, e, hAy, h₃]
  · intro e
    rw [h₂, h₁] at e
    rw [← h₃, Finset.map_inj, ← hAy, Finset.map_inj] at e
    exact e

/-- **"All `A_{i,1}` equal" is canonical.** -/
theorem allEq_iff (hmo : MinOrbitSpec minOrbit) {x y : SetInst N} {D D' : LCoset N}
    {φ : Perm (Fin N)} (hx : setValid x D) (hxne : x.L ≠ []) (hyne : y.L ≠ [])
    (hA : x.A.Nonempty)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    AllEq minOrbit x ↔ AllEq minOrbit y := by
  obtain ⟨hL, hAy, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  obtain ⟨h₁, h₂⟩ := corr_of_isoBy_set hL
  have hmap : ∀ p ∈ x.L, ∀ q ∈ y.L, HFObj.IsoBy φ p.2.obj q.2.obj →
      minOrbit q.2 y.A = (minOrbit p.2 x.A).map φ.toEmbedding := fun p hp q _ hpq => by
    rw [← hAy]
    exact minOrbit_isoBy hmo hA (setValid_stab hx hp).1 hpq
  rw [allEq_iff_pairwise hxne, allEq_iff_pairwise hyne]
  constructor
  · intro hall q₁ hq₁ q₂ hq₂
    obtain ⟨p₁, hp₁, -, e₁⟩ := h₂ q₁ hq₁
    obtain ⟨p₂, hp₂, -, e₂⟩ := h₂ q₂ hq₂
    rw [hmap p₁ hp₁ q₁ hq₁ e₁, hmap p₂ hp₂ q₂ hq₂ e₂, hall p₁ hp₁ p₂ hp₂]
  · intro hall p₁ hp₁ p₂ hp₂
    obtain ⟨q₁, hq₁, -, e₁⟩ := h₁ p₁ hp₁
    obtain ⟨q₂, hq₂, -, e₂⟩ := h₁ p₂ hp₂
    have := hall q₁ hq₁ q₂ hq₂
    rw [hmap p₁ hp₁ q₁ hq₁ e₁, hmap p₂ hp₂ q₂ hq₂ e₂] at this
    exact Finset.map_inj.1 this

/-- Under the hypotheses of the case "all `A_{i,1}` equal", `A₁` is canonical. -/
theorem eqA1_isoBy (hmo : MinOrbitSpec minOrbit) {x y : SetInst N} {D D' : LCoset N}
    {φ : Perm (Fin N)} (hx : IntrSit minOrbit x D) (hally : AllEq minOrbit y)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    (eqA1 minOrbit x).map φ.toEmbedding = eqA1 minOrbit y := by
  obtain ⟨hL, hAy, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  obtain ⟨q, hq, -, hpq⟩ := (corr_of_isoBy_set hL).1 _ hx.hd_mem
  have h₁ := minOrbit_isoBy hmo hx.nonempty (hx.stab hx.hd_mem).1 hpq
  have e := hally q hq
  dsimp only at e
  rw [hAy, e] at h₁
  exact h₁.symm

/-- Distinct keys, semantically: equal restrictions only for equal cosets. -/
theorem nodup_key_iff {γ : Type*} {key : LCoset N × LCoset N → γ}
    {l : List (LCoset N × LCoset N)} {E F : Finset (Fin N)}
    (hl : l.Pairwise fun p q => ¬RestrEq p.2 q.2 F)
    (hkey : ∀ p ∈ l, ∀ q ∈ l, key p = key q ↔ RestrEq p.2 q.2 E) :
    (l.map key).Nodup ↔ ∀ p ∈ l, ∀ q ∈ l, RestrEq p.2 q.2 E → p.2.carrier = q.2.carrier := by
  constructor
  · intro hnd p hp q hq hr
    rw [List.inj_on_of_nodup_map hnd hp hq ((hkey p hp q hq).2 hr)]
  · intro h
    rw [List.Nodup, List.pairwise_map]
    exact hl.imp_of_mem fun {p q} hp hq hpq e =>
      hpq (restrEq_of_carrier_eq (h p hp q hq ((hkey p hp q hq).1 e)) F)

theorem carrier_eq_of_isoBy {P P' Q Q' : LCoset N} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ P.obj Q.obj) (h' : HFObj.IsoBy φ P'.obj Q'.obj) :
    P.carrier = P'.carrier ↔ Q.carrier = Q'.carrier := by
  constructor
  · intro e
    ext ℓ
    rw [mem_of_isoBy h, mem_of_isoBy h', e]
  · intro e
    ext ℓ
    have h₁ := mem_of_isoBy h (ℓ := ℓ * φ⁻¹)
    have h₂ := mem_of_isoBy h' (ℓ := ℓ * φ⁻¹)
    rw [inv_mul_cancel_right] at h₁ h₂
    rw [← h₁, ← h₂, e]

/-- The semantic form of "the keys are distinct" is invariant. -/
theorem semNodup_iff {l l' : List (LCoset N × LCoset N)} {E E' : Finset (Fin N)}
    {φ : Perm (Fin N)} (h : HFObj.IsoBy φ (.set (l.map setPair)) (.set (l'.map setPair)))
    (hE : E.map φ.toEmbedding = E') :
    (∀ p ∈ l, ∀ q ∈ l, RestrEq p.2 q.2 E → p.2.carrier = q.2.carrier) ↔
      ∀ p ∈ l', ∀ q ∈ l', RestrEq p.2 q.2 E' → p.2.carrier = q.2.carrier := by
  obtain ⟨h₁, h₂⟩ := corr_of_isoBy_set h
  constructor
  · intro hs q₁ hq₁ q₂ hq₂ hr
    obtain ⟨p₁, hp₁, -, e₁⟩ := h₂ q₁ hq₁
    obtain ⟨p₂, hp₂, -, e₂⟩ := h₂ q₂ hq₂
    rw [← hE, ← restrEq_isoBy e₁ e₂] at hr
    exact (carrier_eq_of_isoBy e₁ e₂).1 (hs p₁ hp₁ p₂ hp₂ hr)
  · intro hs p₁ hp₁ p₂ hp₂ hr
    obtain ⟨q₁, hq₁, -, e₁⟩ := h₁ p₁ hp₁
    obtain ⟨q₂, hq₂, -, e₂⟩ := h₁ p₂ hp₂
    rw [restrEq_isoBy e₁ e₂, hE] at hr
    exact (carrier_eq_of_isoBy e₁ e₂).2 (hs q₁ hq₁ q₂ hq₂ hr)

/-- "All restrictions equal" is invariant. -/
theorem allRestr_iff {l l' : List (LCoset N × LCoset N)} {E E' : Finset (Fin N)}
    {φ : Perm (Fin N)} (h : HFObj.IsoBy φ (.set (l.map setPair)) (.set (l'.map setPair)))
    (hE : E.map φ.toEmbedding = E') :
    (∀ p ∈ l, ∀ q ∈ l, RestrEq p.2 q.2 E) ↔ ∀ p ∈ l', ∀ q ∈ l', RestrEq p.2 q.2 E' := by
  obtain ⟨h₁, h₂⟩ := corr_of_isoBy_set h
  constructor
  · intro hs q₁ hq₁ q₂ hq₂
    obtain ⟨p₁, hp₁, -, e₁⟩ := h₂ q₁ hq₁
    obtain ⟨p₂, hp₂, -, e₂⟩ := h₂ q₂ hq₂
    rw [← hE]
    exact (restrEq_isoBy e₁ e₂).1 (hs p₁ hp₁ p₂ hp₂)
  · intro hs p₁ hp₁ p₂ hp₂
    obtain ⟨q₁, hq₁, -, e₁⟩ := h₁ p₁ hp₁
    obtain ⟨q₂, hq₂, -, e₂⟩ := h₁ p₂ hp₂
    rw [restrEq_isoBy e₁ e₂, hE]
    exact hs q₁ hq₁ q₂ hq₂

/-- The parameters of the case "all `A_{i,1}` equal" correspond. -/
theorem eqParams_isoBy (hmo : MinOrbitSpec minOrbit) {x y : SetInst N} {D D' : LCoset N}
    {φ : Perm (Fin N)} (hx : IntrSit minOrbit x D) (hally : AllEq minOrbit y)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    (eqA1 minOrbit x ∪ x.C).map φ.toEmbedding = eqA1 minOrbit y ∪ y.C ∧
      (x.A \ eqA1 minOrbit x).map φ.toEmbedding = y.A \ eqA1 minOrbit y := by
  obtain ⟨-, hAy, hCy, -⟩ := isoBy_pair_setEmb_iff.1 h
  rw [Finset.map_union, Finset.map_sdiff, eqA1_isoBy hmo hx hally h, hAy, hCy]
  exact ⟨rfl, rfl⟩

/-- The bundle keys of the case "all `A_{i,1}` equal" are equivariant. -/
theorem eqKey_rel (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {x y : SetInst N} {D D' : LCoset N} {φ : Perm (Fin N)}
    (hx : IntrSit minOrbit x D) (hallx : AllEq minOrbit x) (hy : IntrSit minOrbit y D')
    (hally : AllEq minOrbit y)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    ∀ p₁ ∈ x.L, ∀ p₂ ∈ x.L, ∀ q₁ ∈ y.L, ∀ q₂ ∈ y.L, HFObj.IsoBy φ (setPair p₁) (setPair q₁) →
      HFObj.IsoBy φ (setPair p₂) (setPair q₂) →
      (eqKey minOrbit liftRestr ser x p₁ = eqKey minOrbit liftRestr ser x p₂ ↔
        eqKey minOrbit liftRestr ser y q₁ = eqKey minOrbit liftRestr ser y q₂) :=
  fun _ hp₁ _ hp₂ _ hq₁ _ hq₂ e₁ e₂ =>
    restrKey_rel hser hlr (eqParams_isoBy hmo hx hally h).1 (hx.stab_E hmo hallx hp₁)
      (hx.stab_E hmo hallx hp₂) (hy.stab_E hmo hally hq₁) (hy.stab_E hmo hally hq₂) e₁ e₂

/-- **"`s = t`" is canonical.** -/
theorem eqLenT_iff (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {x y : SetInst N} {D D' : LCoset N} {φ : Perm (Fin N)}
    (hx : IntrSit minOrbit x D) (hallx : AllEq minOrbit x) (hy : IntrSit minOrbit y D')
    (hally : AllEq minOrbit y)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    (eqBundles minOrbit liftRestr ser x).length = x.L.length ↔
      (eqBundles minOrbit liftRestr ser y).length = y.L.length := by
  obtain ⟨hL, -, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  rw [eqBundles, eqBundles, length_bundles_eq_iff, length_bundles_eq_iff,
    nodup_key_iff (setValid_pairwise hx.valid) fun p hp q hq =>
      hx.eqKey_eq_iff hmo hser hlr hallx hp hq,
    nodup_key_iff (setValid_pairwise hy.valid) fun p hp q hq =>
      hy.eqKey_eq_iff hmo hser hlr hally hp hq]
  exact semNodup_iff hL (eqParams_isoBy hmo hx hally h).1

/-- **"`s = 1`" is canonical.** -/
theorem eqLenOne_iff (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {x y : SetInst N} {D D' : LCoset N} {φ : Perm (Fin N)}
    (hx : IntrSit minOrbit x D) (hallx : AllEq minOrbit x) (hy : IntrSit minOrbit y D')
    (hally : AllEq minOrbit y)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    (eqBundles minOrbit liftRestr ser x).length = 1 ↔
      (eqBundles minOrbit liftRestr ser y).length = 1 := by
  obtain ⟨hL, -, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  rw [eqBundles, eqBundles, length_bundles_eq_one_iff _ hx.ne, length_bundles_eq_one_iff _ hy.ne]
  have ex : (∀ p ∈ x.L, ∀ q ∈ x.L,
      eqKey minOrbit liftRestr ser x p = eqKey minOrbit liftRestr ser x q) ↔
      ∀ p ∈ x.L, ∀ q ∈ x.L, RestrEq p.2 q.2 (eqA1 minOrbit x ∪ x.C) :=
    forall₂_congr fun p hp => forall₂_congr fun q hq => hx.eqKey_eq_iff hmo hser hlr hallx hp hq
  have ey : (∀ p ∈ y.L, ∀ q ∈ y.L,
      eqKey minOrbit liftRestr ser y p = eqKey minOrbit liftRestr ser y q) ↔
      ∀ p ∈ y.L, ∀ q ∈ y.L, RestrEq p.2 q.2 (eqA1 minOrbit y ∪ y.C) :=
    forall₂_congr fun p hp => forall₂_congr fun q hq => hy.eqKey_eq_iff hmo hser hlr hally hp hq
  rw [ex, ey]
  exact allRestr_iff hL (eqParams_isoBy hmo hx hally h).1

end Invariance

/-! ### All `A_{i,1}` equal: validity and progress of the recursive calls -/

section EqCalls

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ} {x : SetInst N} {D : LCoset N}

/-- The case `s = t`: `(L, A₁, C)` is valid and smaller. -/
theorem eqInstT_valid (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x)
    (hT : (eqBundles minOrbit liftRestr ser x).length = x.L.length) (D' : LCoset N) :
    setValid (eqInstT minOrbit x) D' ∧
      clSetMeasure N (eqInstT minOrbit x) D' < clSetMeasure N x D := by
  refine ⟨?_, clSetMeasure_lt (orbMax_focus (h.a1_subset hmo)) (h.card_a1_lt hmo).le le_rfl
    (Or.inl (h.card_a1_lt hmo))⟩
  have hnd := (length_bundles_eq_iff _ _).1 hT
  rw [setValid_iff]
  refine ⟨fun p hp => ⟨h.stab_a1 hmo hall hp, (h.stab hp).2⟩,
    fun p hp q hq => setValid_condC h.valid hp hq, ?_⟩
  rw [List.Nodup, List.pairwise_map] at hnd
  exact hnd.imp_of_mem fun {p q} hp hq hne hr => hne ((h.eqKey_eq_iff hmo hser hlr hall hp hq).2 hr)

/-- The case `s = 1`: `(L, A₂, A₁ ∪ C)` is valid and smaller. -/
theorem eqInstOne_valid (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x)
    (h1 : (eqBundles minOrbit liftRestr ser x).length = 1) (D' : LCoset N) :
    setValid (eqInstOne minOrbit x) D' ∧
      clSetMeasure N (eqInstOne minOrbit x) D' < clSetMeasure N x D := by
  dsimp only [eqInstOne]
  refine ⟨?_, clSetMeasure_lt (orbMax_focus Finset.sdiff_subset) (h.card_a2_lt hmo).le le_rfl
    (Or.inl (h.card_a2_lt hmo))⟩
  have hk := (length_bundles_eq_one_iff _ h.ne).1 h1
  rw [setValid_iff]
  refine ⟨fun p hp => ⟨h.stab_A2 hmo hall hp, h.stab_E hmo hall hp⟩,
    fun p hp q hq => (h.eqKey_eq_iff hmo hser hlr hall hp hq).1 (hk p hp q hq), ?_⟩
  rw [h.union_eq hmo]
  exact setValid_pairwise h.valid

theorem ne_nil_of_mem_eqBundles {b : List (LCoset N × LCoset N)}
    (hb : b ∈ eqBundles minOrbit liftRestr ser x) : b ≠ [] :=
  ne_nil_of_mem_bundles hb

theorem firstPair_mem_L {b : List (LCoset N × LCoset N)}
    (hb : b ∈ eqBundles minOrbit liftRestr ser x) : firstPair b ∈ x.L :=
  mem_of_mem_bundles hb (firstPair_mem (ne_nil_of_mem_eqBundles hb))

/-- The bundle instances `(Lᵢ, A₂, A₁ ∪ C)` are valid and smaller. -/
theorem eqBundleInst_valid (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x)
    {b : List (LCoset N × LCoset N)} (hb : b ∈ eqBundles minOrbit liftRestr ser x)
    (D' : LCoset N) :
    setValid (eqBundleInst minOrbit x b) D' ∧
      clSetMeasure N (eqBundleInst minOrbit x b) D' < clSetMeasure N x D := by
  dsimp only [eqBundleInst]
  have hsub := sublist_of_mem_bundles hb
  refine ⟨?_, clSetMeasure_lt
    (orbMax_le fun p hp => (maxOrbit_mono Finset.sdiff_subset).trans
      (maxOrbit_le_orbMax (hsub.subset hp)))
    (h.card_a2_lt hmo).le hsub.length_le (Or.inl (h.card_a2_lt hmo))⟩
  rw [setValid_iff]
  refine ⟨fun p hp => ⟨h.stab_A2 hmo hall (hsub.subset hp), h.stab_E hmo hall (hsub.subset hp)⟩,
    fun p hp q hq => (h.eqKey_eq_iff hmo hser hlr hall (hsub.subset hp) (hsub.subset hq)).1
      (key_eq_of_mem_bundles hb hp hq), ?_⟩
  rw [h.union_eq hmo]
  exact (setValid_pairwise h.valid).sublist hsub

/-- `Γᵢ|_{A₁∪C} = Λⱼ`. -/
theorem restrEq_eqGamma (hmo : MinOrbitSpec minOrbit) (hlr : LiftRestrSpec liftRestr)
    (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x) {b : List (LCoset N × LCoset N)}
    (hb : b ∈ eqBundles minOrbit liftRestr ser x) :
    RestrEq (eqGamma minOrbit liftRestr x b) (firstPair b).2 (eqA1 minOrbit x ∪ x.C) :=
  restrEq_liftRestr hlr (h.stab_E hmo hall (firstPair_mem_L hb))

theorem mem_group_eqGamma (hmo : MinOrbitSpec minOrbit) (hlr : LiftRestrSpec liftRestr)
    (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x) {b : List (LCoset N × LCoset N)}
    (hb : b ∈ eqBundles minOrbit liftRestr ser x) {σ : Perm (Fin N)}
    (hσ : σ ∈ (eqGamma minOrbit liftRestr x b).group) :
    ∃ θ ∈ (firstPair b).2.group, ∀ e ∈ eqA1 minOrbit x ∪ x.C, σ e = θ e :=
  (mem_group_liftRestr hlr (h.stab_E hmo hall (firstPair_mem_L hb))).1 hσ

/-- **The orbits of `Γᵢ` on `A₁` are `Θⱼ`-orbits** (plan §6, E8: the largest orbit in the focus
does not grow). -/
theorem maxOrbit_eqGamma_le (hmo : MinOrbitSpec minOrbit) (hlr : LiftRestrSpec liftRestr)
    (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x) {b : List (LCoset N × LCoset N)}
    (hb : b ∈ eqBundles minOrbit liftRestr ser x) :
    maxOrbit (eqGamma minOrbit liftRestr x b).group (eqA1 minOrbit x) ≤ orbMax x := by
  refine maxOrbit_le fun v hv => ?_
  have hsub : orbitSet (eqGamma minOrbit liftRestr x b).group v ⊆
      orbitSet (firstPair b).2.group v := by
    intro w hw
    obtain ⟨σ, hσ, rfl⟩ := mem_orbitSet.1 hw
    obtain ⟨θ, hθ, e⟩ := mem_group_eqGamma hmo hlr h hall hb hσ
    exact mem_orbitSet.2 ⟨θ, hθ, (e v (Finset.mem_union_left _ hv)).symm⟩
  exact (Finset.card_le_card hsub).trans ((card_orbitSet_le_maxOrbit (h.a1_subset hmo hv)).trans
    (maxOrbit_le_orbMax (firstPair_mem_L hb)))

theorem stab_eqGamma (hmo : MinOrbitSpec minOrbit) (hlr : LiftRestrSpec liftRestr)
    (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x) {b : List (LCoset N × LCoset N)}
    (hb : b ∈ eqBundles minOrbit liftRestr ser x) :
    Stabilizes (eqGamma minOrbit liftRestr x b).group (eqA1 minOrbit x) ∧
      Stabilizes (eqGamma minOrbit liftRestr x b).group x.C := by
  have hp := firstPair_mem_L hb
  refine ⟨fun σ hσ v hv => ?_, fun σ hσ v hv => ?_⟩
  · obtain ⟨θ, hθ, e⟩ := mem_group_eqGamma hmo hlr h hall hb hσ
    rw [e v (Finset.mem_union_left _ hv)]
    exact h.stab_a1 hmo hall hp θ hθ v hv
  · obtain ⟨θ, hθ, e⟩ := mem_group_eqGamma hmo hlr h hall hb hσ
    rw [e v (Finset.mem_union_right _ hv)]
    exact (h.stab hp).2 θ hθ v hv

/-- Distinct bundles have distinct lifted restrictions on `A₁ ∪ C`. -/
theorem not_restrEq_eqGamma (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x) :
    (eqBundles minOrbit liftRestr ser x).Pairwise fun b b' =>
      ¬RestrEq (eqGamma minOrbit liftRestr x b) (eqGamma minOrbit liftRestr x b')
        (eqA1 minOrbit x ∪ x.C) := by
  refine (pairwise_bundles _ _).imp_of_mem fun {b b'} hb hb' hne hr => ?_
  have hp := firstPair_mem_L hb
  have hp' := firstPair_mem_L hb'
  refine hne (firstPair b) (firstPair_mem (ne_nil_of_mem_bundles hb)) (firstPair b')
    (firstPair_mem (ne_nil_of_mem_bundles hb')) ((h.eqKey_eq_iff hmo hser hlr hall hp hp').2 ?_)
  exact restrEq_trans (restrEq_symm (restrEq_eqGamma hmo hlr h hall hb))
    (restrEq_trans hr (restrEq_eqGamma hmo hlr h hall hb'))

theorem sublist_of_mem_eqClassInsts {setF : SetFn N} {y : SetInst N}
    (hy : y ∈ eqClassInsts minOrbit liftRestr ser setF x D) :
    ∃ cl ∈ ordClasses (eqFormKey minOrbit ser setF x D) (eqBundles minOrbit liftRestr ser x),
      y = ⟨cl.map (eqEntry minOrbit liftRestr setF x D), eqA1 minOrbit x, x.C⟩ := by
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hy
  exact ⟨cl, hcl, rfl⟩

/-- The instances `(L^Set_p, A₁, C)` of the case `1 < s < t` are valid and smaller. -/
theorem eqClassInsts_valid (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) (h : IntrSit minOrbit x D) (hall : AllEq minOrbit x)
    (hT : (eqBundles minOrbit liftRestr ser x).length ≠ x.L.length) {setF : SetFn N}
    {y : SetInst N} (hy : y ∈ eqClassInsts minOrbit liftRestr ser setF x D) (D' : LCoset N) :
    setValid y D' ∧ clSetMeasure N y D' < clSetMeasure N x D := by
  obtain ⟨cl, hcl, rfl⟩ := sublist_of_mem_eqClassInsts hy
  have hsub := sublist_of_mem_ordClasses hcl
  have hbs : ∀ b ∈ cl, b ∈ eqBundles minOrbit liftRestr ser x := fun b hb => hsub.subset hb
  have hlen : (eqBundles minOrbit liftRestr ser x).length < x.L.length :=
    lt_of_le_of_ne (length_bundles_le _ _) hT
  refine ⟨?_, clSetMeasure_lt ?_ (h.card_a1_lt hmo).le ?_ (Or.inl (h.card_a1_lt hmo))⟩
  · rw [setValid_iff]
    refine ⟨fun e he => ?_, fun e he e' he' => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
      exact stab_eqGamma hmo hlr h hall (hbs b hb)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 he'
      have hC : x.C ⊆ eqA1 minOrbit x ∪ x.C := Finset.subset_union_right
      exact restrEq_trans (restrEq_mono (restrEq_eqGamma hmo hlr h hall (hbs b hb)) hC)
        (restrEq_trans (setValid_condC h.valid (firstPair_mem_L (hbs b hb))
          (firstPair_mem_L (hbs b' hb')))
          (restrEq_symm (restrEq_mono (restrEq_eqGamma hmo hlr h hall (hbs b' hb')) hC)))
    · rw [List.pairwise_map]
      exact (not_restrEq_eqGamma hmo hser hlr h hall).sublist hsub
  · refine orbMax_le fun e he => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    exact maxOrbit_eqGamma_le hmo hlr h hall (hbs b hb)
  · rw [List.length_map]
    exact (hsub.length_le.trans hlen.le)

theorem length_lt_of_mem_eqClassInsts
    (hT : (eqBundles minOrbit liftRestr ser x).length ≠ x.L.length)
    {setF : SetFn N} {y : SetInst N} (hy : y ∈ eqClassInsts minOrbit liftRestr ser setF x D) :
    y.L.length < x.L.length := by
  obtain ⟨cl, hcl, rfl⟩ := sublist_of_mem_eqClassInsts hy
  rw [List.length_map]
  exact lt_of_le_of_lt (sublist_of_mem_ordClasses hcl).length_le
    (lt_of_le_of_ne (length_bundles_le _ _) hT)

end EqCalls

/-! ### All `A_{i,1}` equal: correctness -/

section EqCorrect

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The domain of the case "all `A_{i,1}` equal". -/
def EqDom (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (m : ℕ)
    (x : SetInst N) (D : LCoset N) : Prop :=
  IntrSit minOrbit x D ∧ clSetMeasure N x D ≤ m ∧ AllEq minOrbit x

/-- **Correctness of the case `s = t`.** -/
theorem isCL_eqT (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {setF : SetFn N} {m : ℕ}
    (hset : IsCL setEmb (fun x D => setValid x D ∧ clSetMeasure N x D < m) setF) :
    IsCL setEmb (fun x D => EqDom minOrbit m x D ∧
      (eqBundles minOrbit liftRestr ser x).length = x.L.length)
      (fun x D => setF (eqInstT minOrbit x) D) := by
  refine hset.transfer (fun x _ => eqInstT minOrbit x) (fun x D hx => ?_) ?_ ?_
  · obtain ⟨hv, hlt⟩ := eqInstT_valid hmo hser hlr hx.1.1 hx.1.2.2 hx.2 D
    exact ⟨hv, lt_of_lt_of_le hlt hx.1.2.1⟩
  · intro φ x y D D' hx hy h
    obtain ⟨hL, -, hC, hD⟩ := isoBy_pair_setEmb_iff.1 h
    exact isoBy_pair_setEmb_iff.2 ⟨hL, eqA1_isoBy hmo hx.1.1 hy.1.2.2 h, hC, hD⟩
  · intro x D hx σ hσ
    obtain ⟨hσL, -, hσC, hσD⟩ := mem_aut_pair_setEmb_iff.1 hσ
    have hσA : x.A.map σ.toEmbedding = x.A :=
      map_eq_of_mem_aut_setPairs hx.1.1.ne (fun p hp => (hx.1.1.stab hp).1)
        (fun p hp q hq => (hx.1.1.condD p hp q hq).1) hσL
    exact mem_aut_pair_setEmb_iff.2 ⟨hσL, hσA, hσC, hσD⟩

/-- **Correctness of the case `s = 1`.** -/
theorem isCL_eqOne (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {setF : SetFn N} {m : ℕ}
    (hset : IsCL setEmb (fun x D => setValid x D ∧ clSetMeasure N x D < m) setF) :
    IsCL setEmb (fun x D => EqDom minOrbit m x D ∧
      (eqBundles minOrbit liftRestr ser x).length = 1)
      (fun x D => setF (eqInstOne minOrbit x) D) := by
  refine hset.transfer (fun x _ => eqInstOne minOrbit x) (fun x D hx => ?_) ?_ ?_
  · obtain ⟨hv, hlt⟩ := eqInstOne_valid hmo hser hlr hx.1.1 hx.1.2.2 hx.2 D
    exact ⟨hv, lt_of_lt_of_le hlt hx.1.2.1⟩
  · intro φ x y D D' hx hy h
    obtain ⟨hL, -, -, hD⟩ := isoBy_pair_setEmb_iff.1 h
    obtain ⟨hE, hA2⟩ := eqParams_isoBy hmo hx.1.1 hy.1.2.2 h
    exact isoBy_pair_setEmb_iff.2 ⟨hL, hA2, hE, hD⟩
  · intro x D hx σ hσ
    obtain ⟨hσL, -, -, hσD⟩ := mem_aut_pair_setEmb_iff.1 hσ
    have hσA : x.A.map σ.toEmbedding = x.A :=
      map_eq_of_mem_aut_setPairs hx.1.1.ne (fun p hp => (hx.1.1.stab hp).1)
        (fun p hp q hq => (hx.1.1.condD p hp q hq).1) hσL
    have hσC : x.C.map σ.toEmbedding = x.C :=
      map_eq_of_mem_aut_setPairs hx.1.1.ne (fun p hp => (hx.1.1.stab hp).2)
        (fun p hp q hq => (hx.1.1.condD p hp q hq).2.1) hσL
    exact mem_aut_pair_setEmb_iff.2 ⟨hσL, hσA, hσC, hσD⟩

/-- The lifted restrictions of corresponding bundles correspond. -/
theorem eqGamma_isoBy (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {x y : SetInst N} {D D' : LCoset N} {φ : Perm (Fin N)}
    (hx : IntrSit minOrbit x D) (hallx : AllEq minOrbit x) (hy : IntrSit minOrbit y D')
    (hally : AllEq minOrbit y)
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2))
    {b b' : List (LCoset N × LCoset N)} (hb : b ∈ eqBundles minOrbit liftRestr ser x)
    (hb' : b' ∈ eqBundles minOrbit liftRestr ser y)
    (hbb' : HFObj.IsoBy φ (.set (b.map setPair)) (.set (b'.map setPair))) :
    HFObj.IsoBy φ (eqGamma minOrbit liftRestr x b).obj (eqGamma minOrbit liftRestr y b').obj := by
  obtain ⟨q, hq, hpq⟩ := (isoBy_set_map_iff.1 hbb').1 _ (firstPair_mem (ne_nil_of_mem_bundles hb))
  have hE := (eqParams_isoBy hmo hx hally h).1
  have h₁ := liftRestr_isoBy hlr (hx.stab_E hmo hallx (firstPair_mem_L hb))
    (isoBy_setPair_iff.1 hpq).2
  rw [hE] at h₁
  have hqL : q ∈ y.L := mem_of_mem_bundles hb' hq
  have hq₀ := firstPair_mem (ne_nil_of_mem_bundles hb')
  refine isoBy_obj_of_carrier_eq h₁ ?_
  exact (liftRestr_carrier_eq_iff hlr (hy.stab_E hmo hally hqL)
    (hy.stab_E hmo hally (firstPair_mem_L hb'))).2
    ((hy.eqKey_eq_iff hmo hser hlr hally hqL (firstPair_mem_L hb')).1
      (key_eq_of_mem_bundles hb' hq hq₀))

/-- **Correctness of the case `1 < s < t`.** -/
theorem isCL_eqMixed (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {setF : SetFn N} {m : ℕ}
    (hset : IsCL setEmb (fun x D => setValid x D ∧ clSetMeasure N x D < m) setF) :
    IsCL setEmb (fun x D => EqDom minOrbit m x D ∧
      (eqBundles minOrbit liftRestr ser x).length ≠ x.L.length)
      (fun x D => iterCL setF (eqClassInsts minOrbit liftRestr ser setF x D) D) := by
  have hit := isCL_iterCL hset fun _ D D' h _ => ⟨setValid_congr h.1, h.2⟩
  -- the bundle instances
  have hbv : ∀ x D, EqDom minOrbit m x D → ∀ b ∈ eqBundles minOrbit liftRestr ser x,
      setValid (eqBundleInst minOrbit x b) D ∧ clSetMeasure N (eqBundleInst minOrbit x b) D < m :=
    fun x D hx b hb => let h := eqBundleInst_valid hmo hser hlr hx.1 hx.2.2 hb D
      ⟨h.1, lt_of_lt_of_le h.2 hx.2.1⟩
  refine hit.transfer (fun x D => eqClassInsts minOrbit liftRestr ser setF x D) ?_ ?_ ?_
  · intro x D hx y hy
    obtain ⟨hv, hlt⟩ := eqClassInsts_valid hmo hser hlr hx.1.1 hx.1.2.2 hx.2 hy D
    exact ⟨hv, lt_of_lt_of_le hlt hx.1.2.1⟩
  · intro φ x y D D' hx hy h
    obtain ⟨hL, -, hC, hD⟩ := isoBy_pair_setEmb_iff.1 h
    obtain ⟨hE, hA2⟩ := eqParams_isoBy hmo hx.1.1 hy.1.2.2 h
    have hA1 := eqA1_isoBy hmo hx.1.1 hy.1.2.2 h
    obtain ⟨hb₁, hb₂⟩ := corr_bundles hL
      (eqKey_rel hmo hser hlr hx.1.1 hx.1.2.2 hy.1.1 hy.1.2.2 h)
    -- corresponding bundles
    let R : List (LCoset N × LCoset N) → List (LCoset N × LCoset N) → Prop := fun b b' =>
      HFObj.IsoBy φ (HFObj.pair (setEmb (eqBundleInst minOrbit x b)) D.1 D.2)
        (HFObj.pair (setEmb (eqBundleInst minOrbit y b')) D'.1 D'.2)
    have hR : ∀ b b', HFObj.IsoBy φ (.set (b.map setPair)) (.set (b'.map setPair)) → R b b' :=
      fun b b' e => isoBy_pair_setEmb_iff.2 ⟨e, hA2, hE, hD⟩
    have hcl := isoBy_ordClasses_rel (φ := φ)
      (e := fun b => setPair (eqEntry minOrbit liftRestr setF x D b))
      (e' := fun b => setPair (eqEntry minOrbit liftRestr setF y D' b))
      (key := eqFormKey minOrbit ser setF x D) (key' := eqFormKey minOrbit ser setF y D') R
      (fun b hb => let ⟨b', hb', e⟩ := hb₁ b hb; ⟨b', hb', hR b b' e⟩)
      (fun b' hb' => let ⟨b, hb, e⟩ := hb₂ b' hb'; ⟨b, hb, hR b b' e⟩)
      (fun b hb b' hb' hbb' => by
        refine isoBy_setPair_iff.2 ⟨?_, ?_⟩
        · exact hset.isoBy_coset_of_isoBy (hbv x D hx.1 b hb) (hbv y D' hy.1 b' hb')
            (isoBy_pair_iff.1 hbb').1 hD
        · exact eqGamma_isoBy hmo hser hlr hx.1.1 hx.1.2.2 hy.1.1 hy.1.2.2 h hb hb'
            (isoBy_setEmb_iff.1 (isoBy_pair_iff.1 hbb').1).1)
      (fun b hb b' hb' hbb' => hset.cform_eq_of_isoBy hser (hbv x D hx.1 b hb)
        (hbv y D' hy.1 b' hb') hbb')
    refine isoBy_pair_iff.2 ⟨?_, hD⟩
    rw [isoBy_tuple_map_iff (e := fun c : List (List (LCoset N × LCoset N)) =>
      HFObj.set (c.map fun b => setPair (eqEntry minOrbit liftRestr setF x D b)))
      (e' := fun c : List (List (LCoset N × LCoset N)) =>
      HFObj.set (c.map fun b => setPair (eqEntry minOrbit liftRestr setF y D' b)))] at hcl
    rw [isoBy_tuple_map_iff, eqClassInsts, eqClassInsts, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    refine hcl.imp fun cl cl' e => ?_
    refine (isoBy_setEmb_iff (x := ⟨cl.map (eqEntry minOrbit liftRestr setF x D),
      eqA1 minOrbit x, x.C⟩) (y := ⟨cl'.map (eqEntry minOrbit liftRestr setF y D'),
      eqA1 minOrbit y, y.C⟩)).2 ⟨?_, hA1, hC⟩
    simp only [List.map_map]
    exact e
  · intro x D hx σ hσ
    obtain ⟨hσ₁, hσD⟩ := mem_aut_pair_iff.1 hσ
    rw [isoBy_tuple_map_iff, List.forall₂_same] at hσ₁
    have hinst : ∀ cl ∈ ordClasses (eqFormKey minOrbit ser setF x D)
        (eqBundles minOrbit liftRestr ser x),
        HFObj.IsoBy σ (.set ((cl.map (eqEntry minOrbit liftRestr setF x D)).map setPair))
          (.set ((cl.map (eqEntry minOrbit liftRestr setF x D)).map setPair)) ∧
        (eqA1 minOrbit x).map σ.toEmbedding = eqA1 minOrbit x ∧ x.C.map σ.toEmbedding = x.C :=
      fun cl hcl => isoBy_setEmb_iff.1 (hσ₁ _ (List.mem_map_of_mem hcl))
    have hans := isoBy_insts_of_answers hser hset (inst := eqBundleInst minOrbit x)
      (fun b hb => hbv x D hx.1 b hb) fun cl hcl => by
        have e := (hinst cl hcl).1
        rw [List.map_map, isoBy_set_map_iff] at e
        exact ⟨fun b hb => let ⟨b', hb', e'⟩ := e.1 b hb;
            ⟨b', hb', (isoBy_setPair_iff.1 e').1⟩,
          fun b' hb' => let ⟨b, hb, e'⟩ := e.2 b' hb'; ⟨b, hb, (isoBy_setPair_iff.1 e').1⟩⟩
    have hσL : HFObj.IsoBy σ (.set (x.L.map setPair)) (.set (x.L.map setPair)) :=
      isoBy_set_of_bundles (fun b hb => let ⟨b', hb', e⟩ := hans.1 b hb;
          ⟨b', hb', (isoBy_setEmb_iff.1 e).1⟩)
        fun b' hb' => let ⟨b, hb, e⟩ := hans.2 b' hb'; ⟨b, hb, (isoBy_setEmb_iff.1 e).1⟩
    obtain ⟨b₀, hb₀, -⟩ := exists_mem_bundles (key := eqKey minOrbit liftRestr ser x)
      hx.1.1.hd_mem
    obtain ⟨cl₀, hcl₀, -⟩ := exists_mem_ordClasses (key := eqFormKey minOrbit ser setF x D) hb₀
    obtain ⟨b₁, -, e₀⟩ := hans.1 b₀ hb₀
    have hσA2 : (x.A \ eqA1 minOrbit x).map σ.toEmbedding = x.A \ eqA1 minOrbit x :=
      (isoBy_setEmb_iff.1 e₀).2.1
    have hσA1 := (hinst cl₀ hcl₀).2.1
    have hσA : x.A.map σ.toEmbedding = x.A := by
      rw [← hx.1.1.union_A hmo, Finset.map_union, hσA2, hσA1]
    exact mem_aut_pair_setEmb_iff.2 ⟨hσL, hσA, (hinst cl₀ hcl₀).2.2, hσD⟩

/-- **Correctness of the case "all `A_{i,1}` equal".** -/
theorem isCL_eqStep (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {setF : SetFn N} {m : ℕ}
    (hset : IsCL setEmb (fun x D => setValid x D ∧ clSetMeasure N x D < m) setF) :
    IsCL setEmb (EqDom minOrbit m) (eqStep minOrbit liftRestr ser setF) := by
  refine isCL_ite (fun x => (eqBundles minOrbit liftRestr ser x).length = x.L.length)
    (fun φ x y D D' hx hy h => eqLenT_iff hmo hser hlr hx.1 hx.2.2 hy.1 hy.2.2 h)
    (isCL_eqT hmo hser hlr hset) ?_
  refine isCL_ite (fun x => (eqBundles minOrbit liftRestr ser x).length = 1)
    (fun φ x y D D' hx hy h => eqLenOne_iff hmo hser hlr hx.1.1 hx.1.2.2 hy.1.1 hy.1.2.2 h)
    ((isCL_eqOne hmo hser hlr hset).mono fun x D h => ⟨h.1.1, h.2⟩)
    ((isCL_eqMixed hmo hser hlr hset).mono fun x D h => ⟨h.1.1, h.1.2⟩)

end EqCorrect

/-! ### Some `A_{i,1}` differ -/

section Ne

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ} {x : SetInst N} {D : LCoset N}

/-- The domain of the case "some `A_{i,1}` differ". -/
def NeDom (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (m : ℕ)
    (x : SetInst N) (D : LCoset N) : Prop :=
  IntrSit minOrbit x D ∧ clSetMeasure N x D ≤ m ∧ ¬AllEq minOrbit x

theorem two_le_length_neBundles (h : IntrSit minOrbit x D) (hne : ¬AllEq minOrbit x) :
    2 ≤ (neBundles minOrbit x).length := by
  have hpos : 0 < (neBundles minOrbit x).length := by
    obtain ⟨b, hb, -⟩ := exists_mem_bundles (key := fun p => minOrbit p.2 x.A) h.hd_mem
    exact List.length_pos_iff.2 (List.ne_nil_of_mem hb)
  by_contra hlt
  have h1 : (neBundles minOrbit x).length = 1 := by omega
  rw [neBundles, length_bundles_eq_one_iff _ h.ne] at h1
  exact hne fun p hp => h1 p hp _ h.hd_mem

theorem firstPair_mem_L_ne {b : List (LCoset N × LCoset N)} (hb : b ∈ neBundles minOrbit x) :
    firstPair b ∈ x.L :=
  mem_of_mem_bundles hb (firstPair_mem (ne_nil_of_mem_bundles hb))

/-- The bundle instances `(Lᵢ, A, C)` are valid and smaller. -/
theorem neInst_valid (h : IntrSit minOrbit x D) (hne : ¬AllEq minOrbit x)
    {b : List (LCoset N × LCoset N)} (hb : b ∈ neBundles minOrbit x) (D' : LCoset N) :
    setValid (neInst x b) D' ∧ clSetMeasure N (neInst x b) D' < clSetMeasure N x D := by
  have hsub := sublist_of_mem_bundles hb
  exact ⟨setValid_sublist h.valid hsub, clSetMeasure_lt (orbMax_sublist hsub) le_rfl
    hsub.length_le (Or.inr (length_lt_of_mem_bundles (two_le_length_neBundles h hne) hb))⟩

/-- Condition (A) of Lemma 12 in pairwise form. -/
theorem hyperA_of_pairwise {K : List (LCoset N × Finset (Fin N))} {A : Finset (Fin N)}
    (hK : K.Pairwise fun e e' => e.2 ∩ A ≠ e'.2 ∩ A) :
    ∀ i j : Fin K.length, i ≠ j → K[i].2 ∩ A ≠ K[j].2 ∩ A := by
  rw [List.pairwise_iff_getElem] at hK
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact hK i j i.2 j.2 hlt
  · exact fun e => hK j i j.2 i.2 hlt e.symm

/-- The hypergraph instances are valid inputs of CL_Hyper (Condition (A): distinct bundles have
distinct orbits `Sᵢ`). -/
theorem neHyperInsts_valid {setF : SetFn N} {z : HyperInst N}
    (hz : z ∈ neHyperInsts minOrbit ser setF x D) (D' : LCoset N) : hyperValid z D' := by
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hz
  refine ⟨stabilizes_univ _, hyperA_of_pairwise ?_⟩
  rw [List.pairwise_map]
  refine ((pairwise_bundles _ _).sublist (sublist_of_mem_ordClasses hcl)).imp_of_mem
    fun {b b'} hb hb' hne => ?_
  have hb₀ := ordClasses_sub hcl hb
  have hb₀' := ordClasses_sub hcl hb'
  simp only [neEdge, Finset.inter_univ]
  exact hne _ (firstPair_mem (ne_nil_of_mem_bundles hb₀)) _
    (firstPair_mem (ne_nil_of_mem_bundles hb₀'))
where
  ordClasses_sub {cl : List (List (LCoset N × LCoset N))} {b : List (LCoset N × LCoset N)}
      (hcl : cl ∈ ordClasses (neFormKey ser setF x D) (neBundles minOrbit x)) (hb : b ∈ cl) :
      b ∈ neBundles minOrbit x :=
    mem_of_mem_ordClasses hcl hb

theorem isoBy_hyperEdge_iff {φ : Perm (Fin N)} {e e' : LCoset N × Finset (Fin N)} :
    HFObj.IsoBy φ (hyperEdge e) (hyperEdge e') ↔
      HFObj.IsoBy φ e.1.obj e'.1.obj ∧ e.2.map φ.toEmbedding = e'.2 := by
  rw [hyperEdge, hyperEdge, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff, isoBy_vsetObj_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isoBy_tuple_nil φ⟩⟩

/-- **Correctness of the case "some `A_{i,1}` differ".** -/
theorem isCL_neStep (hmo : MinOrbitSpec minOrbit) (hser : SerSpec ser) {hyperF : HyperFn N}
    {setF : SetFn N} {m : ℕ} (hhyp : IsCL hyperEmb hyperValid hyperF)
    (hset : IsCL setEmb (fun x D => setValid x D ∧ clSetMeasure N x D < m) setF) :
    IsCL setEmb (NeDom minOrbit m) (neStep minOrbit ser hyperF setF) := by
  have hit := isCL_iterCL hhyp fun _ _ _ h hle => hyperValid_of_le h hle
  have hbv : ∀ x D, NeDom minOrbit m x D → ∀ b ∈ neBundles minOrbit x,
      setValid (neInst x b) D ∧ clSetMeasure N (neInst x b) D < m :=
    fun x D hx b hb => let h := neInst_valid hx.1 hx.2.2 hb D; ⟨h.1, lt_of_lt_of_le h.2 hx.2.1⟩
  refine hit.transfer (fun x D => neHyperInsts minOrbit ser setF x D)
    (fun x D _ z hz => neHyperInsts_valid hz D) ?_ ?_
  · intro φ x y D D' hx hy h
    obtain ⟨hL, hA, hC, hD⟩ := isoBy_pair_setEmb_iff.1 h
    have hmap : ∀ p ∈ x.L, ∀ q ∈ y.L, HFObj.IsoBy φ p.2.obj q.2.obj →
        minOrbit q.2 y.A = (minOrbit p.2 x.A).map φ.toEmbedding := fun p hp q _ hpq => by
      rw [← hA]
      exact minOrbit_isoBy hmo hx.1.nonempty (hx.1.stab hp).1 hpq
    obtain ⟨hb₁, hb₂⟩ := corr_bundles (key := fun p => minOrbit p.2 x.A)
      (key' := fun q => minOrbit q.2 y.A) hL fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ e₁ e₂ => by
        rw [hmap p₁ hp₁ q₁ hq₁ (isoBy_setPair_iff.1 e₁).2,
          hmap p₂ hp₂ q₂ hq₂ (isoBy_setPair_iff.1 e₂).2, Finset.map_inj]
    let R : List (LCoset N × LCoset N) → List (LCoset N × LCoset N) → Prop := fun b b' =>
      HFObj.IsoBy φ (HFObj.pair (setEmb (neInst x b)) D.1 D.2)
        (HFObj.pair (setEmb (neInst y b')) D'.1 D'.2)
    have hR : ∀ b b', HFObj.IsoBy φ (.set (b.map setPair)) (.set (b'.map setPair)) → R b b' :=
      fun b b' e => isoBy_pair_setEmb_iff.2 ⟨e, hA, hC, hD⟩
    have hcl := isoBy_ordClasses_rel (φ := φ)
      (e := fun b => hyperEdge (neEdge minOrbit setF x D b))
      (e' := fun b => hyperEdge (neEdge minOrbit setF y D' b))
      (key := neFormKey ser setF x D) (key' := neFormKey ser setF y D') R
      (fun b hb => let ⟨b', hb', e⟩ := hb₁ b hb; ⟨b', hb', hR b b' e⟩)
      (fun b' hb' => let ⟨b, hb, e⟩ := hb₂ b' hb'; ⟨b, hb, hR b b' e⟩)
      (fun b hb b' hb' hbb' => by
        refine isoBy_hyperEdge_iff.2 ⟨?_, ?_⟩
        · exact hset.isoBy_coset_of_isoBy (hbv x D hx b hb) (hbv y D' hy b' hb')
            (isoBy_pair_iff.1 hbb').1 hD
        · have hset' := (isoBy_setEmb_iff.1 (isoBy_pair_iff.1 hbb').1).1
          obtain ⟨q, hq, hpq⟩ := (isoBy_set_map_iff.1 hset').1 _
            (firstPair_mem (ne_nil_of_mem_bundles hb))
          have hqL : q ∈ y.L := mem_of_mem_bundles hb' hq
          dsimp only [neEdge]
          rw [← hmap _ (firstPair_mem_L_ne hb) q hqL (isoBy_setPair_iff.1 hpq).2]
          exact key_eq_of_mem_bundles hb' hq (firstPair_mem (ne_nil_of_mem_bundles hb')))
      (fun b hb b' hb' hbb' => hset.cform_eq_of_isoBy hser (hbv x D hx b hb)
        (hbv y D' hy b' hb') hbb')
    refine isoBy_pair_iff.2 ⟨?_, hD⟩
    rw [isoBy_tuple_map_iff (e := fun c : List (List (LCoset N × LCoset N)) =>
      HFObj.set (c.map fun b => hyperEdge (neEdge minOrbit setF x D b)))
      (e' := fun c : List (List (LCoset N × LCoset N)) =>
      HFObj.set (c.map fun b => hyperEdge (neEdge minOrbit setF y D' b)))] at hcl
    rw [isoBy_tuple_map_iff, neHyperInsts, neHyperInsts, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    refine hcl.imp fun cl cl' e => ?_
    rw [hyperEmb, hyperEmb, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff, isoBy_vsetObj_iff]
    refine ⟨?_, map_perm_univ φ, isoBy_tuple_nil φ⟩
    simp only [List.map_map]
    exact e
  · intro x D hx σ hσ
    obtain ⟨hσ₁, hσD⟩ := mem_aut_pair_iff.1 hσ
    rw [isoBy_tuple_map_iff, List.forall₂_same] at hσ₁
    have hinst : ∀ cl ∈ ordClasses (neFormKey ser setF x D) (neBundles minOrbit x),
        HFObj.IsoBy σ (.set ((cl.map (neEdge minOrbit setF x D)).map hyperEdge))
          (.set ((cl.map (neEdge minOrbit setF x D)).map hyperEdge)) := by
      intro cl hcl
      have e := hσ₁ _ (List.mem_map_of_mem hcl)
      dsimp only at e
      rw [hyperEmb, isoBy_tuple_cons_iff] at e
      exact e.1
    have hans := isoBy_insts_of_answers hser hset (inst := neInst x)
      (fun b hb => hbv x D hx b hb) fun cl hcl => by
        have e := hinst cl hcl
        rw [List.map_map, isoBy_set_map_iff] at e
        exact ⟨fun b hb => let ⟨b', hb', e'⟩ := e.1 b hb;
            ⟨b', hb', (isoBy_hyperEdge_iff.1 e').1⟩,
          fun b' hb' => let ⟨b, hb, e'⟩ := e.2 b' hb'; ⟨b, hb, (isoBy_hyperEdge_iff.1 e').1⟩⟩
    have hσL : HFObj.IsoBy σ (.set (x.L.map setPair)) (.set (x.L.map setPair)) :=
      isoBy_set_of_bundles (fun b hb => let ⟨b', hb', e⟩ := hans.1 b hb;
          ⟨b', hb', (isoBy_setEmb_iff.1 e).1⟩)
        fun b' hb' => let ⟨b, hb, e⟩ := hans.2 b' hb'; ⟨b, hb, (isoBy_setEmb_iff.1 e).1⟩
    obtain ⟨b₀, hb₀, -⟩ := exists_mem_bundles (key := fun p => minOrbit p.2 x.A) hx.1.hd_mem
    obtain ⟨b₁, -, e₀⟩ := hans.1 b₀ hb₀
    exact mem_aut_pair_setEmb_iff.2 ⟨hσL, (isoBy_setEmb_iff.1 e₀).2.1,
      (isoBy_setEmb_iff.1 e₀).2.2, hσD⟩

end Ne

end CLSet

end ShortestVectorLIP.Algorithm.SW19
