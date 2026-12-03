import ShortestVectorLIP.Groups.HM16.Defs

/-!
# Commutative subalgebras normalized by a primitive group are fields (M5, WS1)

[Sup76, Lemma 19.1] (finite case): if `G ≤ GL(V)` is primitive over a finite field `F` and `L` is
a commutative `F`-subalgebra of `End V` normalized by `G`, then `L` is a field. Suprunenko argues
with Clifford's theorem; we argue directly with `L`:

* nilpotent elements of `L` vanish: the common kernel of the nilpotent elements of `L` is a nonzero
  `G`-invariant subspace (`iInf_ker_ne_bot_of_isNilpotent`), hence `V`;
* the only idempotents of `L` are `0` and `1`: the images of the minimal nonzero idempotents of `L`
  form a system of imprimitivity permuted by `G`;
* in the finite ring `L` some power of each element is idempotent.

## Main results

* `iInf_ker_ne_bot_of_isNilpotent`: commuting nilpotent endomorphisms have a common nonzero kernel
  vector.
* `isField_of_commute_of_normalizes`: [Sup76, Lemma 19.1].
-/

namespace ShortestVectorLIP.HM16

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Finitely many commuting nilpotent endomorphisms of a nonzero finite-dimensional space have a
common nonzero kernel vector. -/
theorem iInf_ker_ne_bot_of_isNilpotent [Nontrivial V]
    (s : Finset (Module.End F V)) (hnil : ∀ x ∈ s, IsNilpotent x)
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) :
    ⨅ x ∈ s, LinearMap.ker x ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    have ih' := ih (fun x hx => hnil x (Finset.mem_insert_of_mem hx))
      (fun x hx z hz => hcomm x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz))
    set U := ⨅ x ∈ s, LinearMap.ker x with hU
    have hUy : ∀ v ∈ U, y v ∈ U := by
      intro v hv
      simp only [hU, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
      intro x hx
      have hxy : x * y = y * x :=
        hcomm x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_self y s)
      rw [← mul_apply_eq_comp, hxy, mul_apply_eq_comp, hv x hx, map_zero]
    have hUyn : ∀ j : ℕ, ∀ v ∈ U, (y ^ j) v ∈ U := by
      intro j
      induction j with
      | zero => intro v hv; simpa using hv
      | succ j ihj =>
        intro v hv
        rw [pow_succ', mul_apply_eq_comp]
        exact hUy _ (ihj v hv)
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ih'
    obtain ⟨k, hk⟩ := hnil y (Finset.mem_insert_self y s)
    have hex : ∃ m, (y ^ m) v = 0 := ⟨k, by rw [hk]; rfl⟩
    have hm0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h, pow_zero] at this
      exact hv0 this
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hw0 : (y ^ j) v ≠ 0 := Nat.find_min hex (by omega)
    have hyw : y ((y ^ j) v) = 0 := by
      have := Nat.find_spec hex
      rw [hj, pow_succ', mul_apply_eq_comp] at this
      exact this
    intro hbot
    apply hw0
    have hmem : (y ^ j) v ∈ ⨅ x ∈ insert y s, LinearMap.ker x := by
      rw [Finset.iInf_insert]
      exact ⟨LinearMap.mem_ker.mpr hyw, hUyn j v hvU⟩
    rw [hbot] at hmem
    exact (Submodule.mem_bot F).mp hmem

/-- In a finite monoid some positive power of every element is idempotent. -/
theorem exists_pow_mul_pow_eq_of_finite {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ N, 0 < N ∧ x ^ N * x ^ N = x ^ N := by
  obtain ⟨i, j, hij, hx⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => x ^ n
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hx.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set t := j - i with ht
  have hper : ∀ k n, i ≤ n → x ^ (n + t * k) = x ^ n := by
    intro k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      have h1 : n + t * (k + 1) = (n + t * k - i) + j := by
        rw [ht, Nat.mul_succ]
        have := Nat.le_mul_of_pos_right (j - i) (show 0 < k + 1 by omega)
        omega
      rw [h1, pow_add, ← hx, ← pow_add]
      have h2 : n + t * k - i + i = n + t * k := by omega
      rw [h2, ih n hn]
  refine ⟨t * (i + 1), Nat.mul_pos (by omega) (by omega), ?_⟩
  rw [← pow_add, hper (i + 1) _ (by nlinarith [show 1 ≤ t by omega])]

/-- **[Sup76, Lemma 19.1]**: a commutative subalgebra `L ⊆ End V` normalized by a primitive linear
group `G` over a finite field is a field. -/
theorem isField_of_commute_of_normalizes [Finite F] [FiniteDimensional F V]
    {G : Subgroup (V ≃ₗ[F] V)} (hG : IsPrimitiveLin G) (L : Subalgebra F (Module.End F V))
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x)
    (hnorm : ∀ g ∈ G, ∀ x ∈ L,
      ((g : V ≃ₗ[F] V) : Module.End F V) * x * ((g.symm : V ≃ₗ[F] V) : Module.End F V) ∈ L) :
    IsField L := by
  classical
  have hV : Nontrivial V := hG.1.1
  have hfinE : Finite (Module.End F V) := Module.finite_of_finite F
  -- conjugation by `g⁻¹` also preserves `L`
  have hnorm' : ∀ g ∈ G, ∀ x ∈ L,
      ((g.symm : V ≃ₗ[F] V) : Module.End F V) * x * ((g : V ≃ₗ[F] V) : Module.End F V) ∈ L := by
    intro g hg x hx
    have := hnorm g⁻¹ (G.inv_mem hg) x hx
    exact this
  -- basic identities for `g`, `g⁻¹` as endomorphisms
  have hgg : ∀ g : V ≃ₗ[F] V,
      ((g : Module.End F V)) * ((g.symm : V ≃ₗ[F] V) : Module.End F V) = 1 :=
    fun g => LinearMap.ext fun v => g.apply_symm_apply v
  have hgg' : ∀ g : V ≃ₗ[F] V, ((g.symm : V ≃ₗ[F] V) : Module.End F V) * (g : Module.End F V) = 1 :=
    fun g => LinearMap.ext fun v => g.symm_apply_apply v
  ------------------------------------------------------------------
  -- Step 1: nilpotent elements of `L` vanish
  have hnil : ∀ x ∈ L, IsNilpotent x → x = 0 := by
    intro x hxL hxn
    let N : Set (Module.End F V) := {y | y ∈ L ∧ IsNilpotent y}
    let s := (Set.toFinite N).toFinset
    have hs : ∀ y, y ∈ s ↔ y ∈ L ∧ IsNilpotent y := fun y => Set.Finite.mem_toFinset _
    set U := ⨅ y ∈ s, LinearMap.ker y with hU
    have hU0 : U ≠ ⊥ := iInf_ker_ne_bot_of_isNilpotent s (fun y hy => ((hs y).mp hy).2)
      fun y hy z hz => hcomm y ((hs y).mp hy).1 z ((hs z).mp hz).1
    have hUinv : IsInvariantLin G U := by
      intro g hg v hv
      simp only [hU, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
      intro y hy
      have hy' : ((g.symm : V ≃ₗ[F] V) : Module.End F V) * y * (g : Module.End F V) ∈ s := by
        rw [hs]
        refine ⟨hnorm' g hg y ((hs y).mp hy).1, ?_⟩
        obtain ⟨n, hn⟩ := ((hs y).mp hy).2
        refine ⟨n, ?_⟩
        have hconj : ∀ m : ℕ, (((g.symm : V ≃ₗ[F] V) : Module.End F V) * y *
            (g : Module.End F V)) ^ m =
            ((g.symm : V ≃ₗ[F] V) : Module.End F V) * y ^ m * (g : Module.End F V) := by
          intro m
          induction m with
          | zero => simp [hgg']
          | succ m ihm =>
            rw [pow_succ, ihm, pow_succ]
            simp only [mul_assoc]
            rw [← mul_assoc (g : Module.End F V) ((g.symm : V ≃ₗ[F] V) : Module.End F V), hgg,
              one_mul]
        rw [hconj, hn, mul_zero, zero_mul]
      have h3 : g.symm (y (g v)) = 0 := hv _ hy'
      rw [← g.apply_symm_apply (y (g v)), h3, map_zero]
    rcases hG.1.2 U hUinv with h0 | htop
    · exact absurd h0 hU0
    · have hxs : x ∈ s := (hs x).mpr ⟨hxL, hxn⟩
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ U := htop ▸ Submodule.mem_top
      simp only [hU, Submodule.mem_iInf, LinearMap.mem_ker] at hv
      exact hv x hxs
  ------------------------------------------------------------------
  -- Step 2: the only idempotents of `L` are `0` and `1`
  let Idem : Set (Module.End F V) := {e | e ∈ L ∧ e * e = e}
  let P : Set (Module.End F V) :=
    {e | e ∈ Idem ∧ e ≠ 0 ∧ ∀ f ∈ Idem, f ≠ 0 → f * e = f → f = e}
  have hP : ∀ e, e ∈ P ↔ (e ∈ L ∧ e * e = e) ∧ e ≠ 0 ∧
      ∀ f, (f ∈ L ∧ f * f = f) → f ≠ 0 → f * e = f → f = e := fun e => Iff.rfl
  -- (b1) every nonzero idempotent lies above a minimal one
  have hb1 : ∀ h, h ∈ L → h * h = h → h ≠ 0 → ∃ e ∈ P, e * h = e := by
    intro h hhL hhh hh0
    obtain ⟨f, ⟨⟨hfL, hff⟩, hf0, hfh⟩, hmin⟩ :=
      (measure fun f : Module.End F V => finrank F (LinearMap.range f)).wf.has_min
        {f | (f ∈ L ∧ f * f = f) ∧ f ≠ 0 ∧ f * h = f} ⟨h, ⟨hhL, hhh⟩, hh0, hhh⟩
    refine ⟨f, ⟨⟨hfL, hff⟩, hf0, fun f' ⟨hf'L, hf'f'⟩ hf'0 hf'f => ?_⟩, hfh⟩
    have hf'T : (f' ∈ L ∧ f' * f' = f') ∧ f' ≠ 0 ∧ f' * h = f' :=
      ⟨⟨hf'L, hf'f'⟩, hf'0, by rw [← hf'f, mul_assoc, hfh]⟩
    have hle : LinearMap.range f' ≤ LinearMap.range f := by
      rintro _ ⟨v, rfl⟩
      refine ⟨f' v, ?_⟩
      rw [← mul_apply_eq_comp, ← hcomm f' hf'L f hfL, hf'f]
    have hnlt := hmin f' hf'T
    have heq : LinearMap.range f' = LinearMap.range f := by
      refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
      exact not_lt.mp hnlt
    refine LinearMap.ext fun v => ?_
    have hfv : f v ∈ LinearMap.range f' := heq ▸ LinearMap.mem_range_self f v
    obtain ⟨w, hw⟩ := hfv
    have h1 : f' (f v) = f v := by
      rw [← hw, ← mul_apply_eq_comp, hf'f']
    have h2 : f' (f v) = f' v := by rw [← mul_apply_eq_comp, hf'f]
    rw [← h2, h1]
  -- (b2) distinct minimal idempotents are orthogonal
  have hb2 : ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → e * e' = 0 := by
    intro e he e' he' hne
    by_contra h0
    have hidem : e * e' ∈ L ∧ e * e' * (e * e') = e * e' := by
      refine ⟨L.mul_mem he.1.1 he'.1.1, ?_⟩
      rw [mul_assoc, ← mul_assoc e' e e', hcomm e' he'.1.1 e he.1.1, mul_assoc, he'.1.2,
        ← mul_assoc, he.1.2]
    have h1 : e * e' = e := he.2.2 _ hidem h0 (by
      rw [mul_assoc, hcomm e' he'.1.1 e he.1.1, ← mul_assoc, he.1.2])
    have h2 : e * e' = e' := he'.2.2 _ hidem h0 (by rw [mul_assoc, he'.1.2])
    exact hne (h1.symm.trans h2)
  -- `P` is finite
  have hPfin : P.Finite := Set.toFinite P
  set Pf := hPfin.toFinset with hPf
  have hmemPf : ∀ e, e ∈ Pf ↔ e ∈ P := fun e => Set.Finite.mem_toFinset _
  -- conjugation preserves `P`
  have hconjP : ∀ g ∈ G, ∀ e ∈ P,
      ((g : V ≃ₗ[F] V) : Module.End F V) * e * ((g.symm : V ≃ₗ[F] V) : Module.End F V) ∈ P := by
    intro g hg e he
    set ge := ((g : V ≃ₗ[F] V) : Module.End F V) * e * ((g.symm : V ≃ₗ[F] V) : Module.End F V)
    have hgeL : ge ∈ L := hnorm g hg e he.1.1
    have hgeI : ge * ge = ge := by
      simp only [ge, mul_assoc]
      rw [← mul_assoc ((g.symm : V ≃ₗ[F] V) : Module.End F V) (g : Module.End F V), hgg', one_mul,
        ← mul_assoc e e, he.1.2]
    refine ⟨⟨hgeL, hgeI⟩, ?_, fun f ⟨hfL, hff⟩ hf0 hfge => ?_⟩
    · intro h0
      apply he.2.1
      have : ((g.symm : V ≃ₗ[F] V) : Module.End F V) * ge * (g : Module.End F V) = e := by
        simp only [ge, ← mul_assoc]
        rw [hgg', one_mul, mul_assoc, hgg', mul_one]
      rw [← this, h0, mul_zero, zero_mul]
    · set f' := ((g.symm : V ≃ₗ[F] V) : Module.End F V) * f * (g : Module.End F V)
      have hf'L : f' ∈ L := hnorm' g hg f hfL
      have hf'I : f' * f' = f' := by
        simp only [f', mul_assoc]
        rw [← mul_assoc (g : Module.End F V) ((g.symm : V ≃ₗ[F] V) : Module.End F V), hgg,
          one_mul, ← mul_assoc f f, hff]
      have hf'0 : f' ≠ 0 := by
        intro h0
        apply hf0
        have : (g : Module.End F V) * f' * ((g.symm : V ≃ₗ[F] V) : Module.End F V) = f := by
          simp only [f', ← mul_assoc]
          rw [hgg, one_mul, mul_assoc, hgg, mul_one]
        rw [← this, h0, mul_zero, zero_mul]
      have hf'e : f' * e = f' := by
        have : f * ge = f := hfge
        simp only [f', ge] at this ⊢
        calc ((g.symm : V ≃ₗ[F] V) : Module.End F V) * f * (g : Module.End F V) * e
            = ((g.symm : V ≃ₗ[F] V) : Module.End F V) *
              (f * ((g : Module.End F V) * e * ((g.symm : V ≃ₗ[F] V) : Module.End F V))) *
              (g : Module.End F V) := by
              simp only [mul_assoc]
              rw [hgg', mul_one]
          _ = _ := by rw [this]
      have := he.2.2 f' ⟨hf'L, hf'I⟩ hf'0 hf'e
      calc f = (g : Module.End F V) * f' * ((g.symm : V ≃ₗ[F] V) : Module.End F V) := by
            simp only [f', ← mul_assoc]
            rw [hgg, one_mul, mul_assoc, hgg, mul_one]
        _ = ge := by rw [this]
  -- (b4) the minimal idempotents sum to `1`
  have hb4 : ∑ e ∈ Pf, e = 1 := by
    set s := ∑ e ∈ Pf, e with hs
    have hes : ∀ e ∈ P, e * s = e := by
      intro e he
      rw [hs, Finset.mul_sum, Finset.sum_eq_single e]
      · exact he.1.2
      · intro e' he' hne
        exact hb2 e he e' ((hmemPf e').mp he') (Ne.symm hne)
      · intro h
        exact absurd ((hmemPf e).mpr he) h
    have hsL : s ∈ L := Subalgebra.sum_mem _ fun e he => ((hmemPf e).mp he).1.1
    have hss : s * s = s := by
      conv_lhs => rw [hs, Finset.sum_mul]
      rw [hs]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← hs]
      exact hes e ((hmemPf e).mp he)
    by_contra hne
    have hh0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨e, he, heh⟩ := hb1 (1 - s) (L.sub_mem L.one_mem hsL)
      (by rw [sub_mul, one_mul, mul_sub, mul_one, hss, sub_self, sub_zero]) hh0
    rw [mul_sub, mul_one, hes e he, sub_self] at heh
    exact he.2.1 heh.symm
  -- (b5)+(b6): no idempotents other than `0`, `1`
  have hidem : ∀ f ∈ L, f * f = f → f = 0 ∨ f = 1 := by
    intro f hfL hff
    by_contra hne
    push Not at hne
    obtain ⟨e₁, he₁, he₁f⟩ := hb1 f hfL hff hne.1
    obtain ⟨e₂, he₂, he₂f⟩ := hb1 (1 - f) (L.sub_mem L.one_mem hfL)
      (by rw [sub_mul, one_mul, mul_sub, mul_one, hff, sub_self, sub_zero])
      (sub_ne_zero.mpr (Ne.symm hne.2))
    have hne12 : e₁ ≠ e₂ := by
      intro h
      rw [← h, mul_sub, mul_one, he₁f, sub_self] at he₂f
      exact he₁.2.1 he₂f.symm
    have hcard : 2 ≤ Pf.card := by
      have : ({e₁, e₂} : Finset (Module.End F V)) ⊆ Pf := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (hmemPf _).mpr he₁
        · rw [Finset.mem_singleton.mp hx]
          exact (hmemPf _).mpr he₂
      have := Finset.card_le_card this
      rwa [Finset.card_pair hne12] at this
    set k := Pf.card
    let eqv := Pf.equivFin
    let W : Fin k → Submodule F V := fun i => LinearMap.range ((eqv.symm i : Module.End F V))
    have hWP : ∀ i, (eqv.symm i : Module.End F V) ∈ P := fun i =>
      (hmemPf _).mp (eqv.symm i).2
    refine hG.2 k W ⟨hcard, fun i => ?_, ?_, ?_, ?_⟩
    · intro h0
      apply (hWP i).2.1
      exact LinearMap.range_eq_bot.mp h0
    · rw [iSupIndep_def]
      intro i
      set e := (eqv.symm i : Module.End F V)
      have hle : (⨆ (j : Fin k) (_ : j ≠ i), W j) ≤ LinearMap.ker e := by
        refine iSup₂_le fun j hj => ?_
        rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp]
        rw [hb2 e (hWP i) _ (hWP j) (fun h => hj (eqv.symm.injective (Subtype.ext h.symm)))]
        rfl
      refine Disjoint.mono_right hle (Submodule.disjoint_def.mpr fun x hx hx0 => ?_)
      obtain ⟨v, rfl⟩ := hx
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, (hWP i).1.2] at hx0
      exact hx0
    · refine eq_top_iff.mpr fun v _ => ?_
      have hv : v = ∑ e ∈ Pf, e v := by
        rw [← LinearMap.sum_apply, hb4, one_apply_eq_self]
      rw [hv]
      refine Submodule.sum_mem _ fun e he => ?_
      have : e = (eqv.symm (eqv ⟨e, he⟩) : Module.End F V) := by simp
      rw [this]
      exact Submodule.mem_iSup_of_mem (eqv ⟨e, he⟩) (LinearMap.mem_range_self _ v)
    · intro g hg i
      set e := (eqv.symm i : Module.End F V)
      have hge := hconjP g hg e (hWP i)
      refine ⟨eqv ⟨_, (hmemPf _).mpr hge⟩, ?_⟩
      simp only [W, Equiv.symm_apply_apply]
      apply le_antisymm
      · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨g v, ?_⟩
        change (g : V →ₗ[F] V) (e (g.symm (g v))) = _
        rw [LinearEquiv.symm_apply_apply]
      · rintro _ ⟨v, rfl⟩
        exact ⟨e (g.symm v), LinearMap.mem_range_self e _, rfl⟩
  ------------------------------------------------------------------
  -- Step 3: `L` is a field
  have hL1 : (1 : Module.End F V) ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa using LinearMap.congr_fun h v)
  refine ⟨⟨0, 1, fun h => hL1 (congrArg Subtype.val h).symm⟩,
    fun x y => Subtype.ext (hcomm x x.2 y y.2), fun {x} hx => ?_⟩
  have hfinL : Finite L := Subtype.finite
  obtain ⟨N, hN, hNI⟩ := exists_pow_mul_pow_eq_of_finite x
  rcases hidem (x ^ N : L) (x ^ N).2 (congrArg Subtype.val hNI) with h0 | h1
  · exact absurd (Subtype.ext (hnil x x.2 ⟨N, by
      have : ((x ^ N : L) : Module.End F V) = (x : Module.End F V) ^ N := by simp
      rw [← this, h0]⟩)) hx
  · refine ⟨x ^ (N - 1), Subtype.ext ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel hN]
    exact h1

end ShortestVectorLIP.HM16
