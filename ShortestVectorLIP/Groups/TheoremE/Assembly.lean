import ShortestVectorLIP.Groups.TheoremE.Interfaces

/-!
# Theorem E: assembly from the interfaces (M10, workstream WS0)

The skeleton of milestone M10 (`docs/notes/M10-study.md`, §§5.2, 5.5): Theorem E from the case
interfaces of `Groups/TheoremE/Interfaces.lean`, and from it the two targets that are to replace
the cited `RobinsonBound` and `CollinsTheoremA` of `Cited/Structural.lean` (decisions of the
user, 2026-12-04).

## Theorem E

`theoremE`: for an isomorphism-invariant property `P` and an admissible bound `β`, the inputs
`TheoremEInputs` (the eight cases of §5.2, (A1), (A2)) and (CF_{Q,β}) give, for every `n`,

* (A) `FittingBound P n (β n ^ (n - 1))`, and
* (B) `PermBound P n (β n ^ (n - 1))`.

The proof is the induction of §5.2: at stage `n`, first (B) for degree `n` (`permBound_step`,
using (A) in dimension `n - 1` and (B) below `n`), then (A) for dimension `n`
(`fittingBound_step`, using (B) up to `n` and (A) below `n`). Degrees and dimensions at most one
and nilpotent groups are treated directly; every other group falls into exactly one case of
§5.2, decided by `by_cases`, and the arithmetic of the bounds (`IsAdmissibleBound.*`) closes each
case. The matrix forms are `theoremE_statementA` and `theoremE_statementB`.

## The targets

* `RobinsonBoundDeg6`: `RobinsonBound` with "no alternating composition factor of degree greater
  than `6`" (instead of `151`), bound `60^{n−1}`. `robinsonBoundDeg6_of`: from
  `TheoremEInputs` and `CFQ6` (Theorem E with `β ≡ 60`). `RobinsonBoundDeg6.of_int` checks that
  the narrowed statement still gives `RobinsonBound.of_int`'s conclusion (Lemma 10's use).
* `CollinsUniformBound C₀`: every finite `G ≤ GL(n, ℂ)` has an abelian normal subgroup of index
  at most `(2n)^{C₀ n}`. `collinsUniformBound_of`: `CollinsUniformBound 42` from
  `TheoremEInputs`, `CFQ6`, `AlternatingStep`, `MonomialStep` and `ChermakDelgadoStep` (§5.5:
  Theorem E with `β(n) = (2n)^{20}` for all groups gives `[G : N] ≤ (2n)^{20(n−1)}` for a
  nilpotent normal `N`; `N` has an abelian subgroup of index `≤ n!`, so `G` has one of index
  `≤ (2n)^{21n}`, and Chermak–Delgado squares this). `cfInput_anyGroup_of` gives
  (CF_{all,(2n)^{20}}) from `CFQ6` and `AlternatingStep`.
  `CollinsUniformBound.collins_uniform_of` checks that `CollinsUniformBound C₀` with
  `C₀ ≤ 72` gives the conclusion of `collins_uniform_of` (`Cited/Structural.lean`), so that
  `collins_uniform_of` and everything downstream can stay unchanged when `CollinsTheoremA` is
  restated.

## References

* `docs/notes/M10-study.md`, §§5.2 (the induction), 5.4 (`β ≡ 60`), 5.5 (the uniform bound).
* [CD89] A. Chermak and A. Delgado, *A measuring argument for finite groups*, Proc. Amer. Math.
  Soc. 107 (1989), no. 4, 907–914.
-/

open Matrix

namespace ShortestVectorLIP.TheoremE

/-! ## Arithmetic of the bounds -/

section Arithmetic

/-- `∑ dᵢ ≤ ∏ dᵢ` when every `dᵢ ≥ 2`. -/
theorem sum_le_prod_of_two_le : ∀ {t : ℕ} (d : Fin t → ℕ), (∀ i, 2 ≤ d i) →
    ∑ i, d i ≤ ∏ i, d i
  | 0, _, _ => by simp
  | t + 1, d, hd => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have ih := sum_le_prod_of_two_le (fun i => d i.succ) fun i => hd i.succ
    have h0 := hd 0
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have h2 : 2 ≤ ∏ i : Fin t, d i.succ :=
        le_trans (hd (Fin.succ ⟨0, ht⟩))
          (Finset.single_le_prod (f := fun i : Fin t => d i.succ)
            (fun i _ => by have := hd i.succ; omega) (Finset.mem_univ (⟨0, ht⟩ : Fin t)))
      nlinarith

namespace IsAdmissibleBound

variable {β : ℕ → ℕ}

/-- Two pieces of sizes `a + b = n` (the intransitive and reducible cases). -/
theorem mul_pow_le_of_add (hβ : IsAdmissibleBound β) {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = n) : β a ^ (a - 1) * β b ^ (b - 1) ≤ β n ^ (n - 1) :=
  calc β a ^ (a - 1) * β b ^ (b - 1) ≤ β n ^ (a - 1) * β n ^ (b - 1) :=
        Nat.mul_le_mul (hβ.pow_le_pow (by omega) (by omega) le_rfl)
          (hβ.pow_le_pow (by omega) (by omega) le_rfl)
    _ = β n ^ (a - 1 + (b - 1)) := (pow_add _ _ _).symm
    _ ≤ β n ^ (n - 1) := Nat.pow_le_pow_right (hβ.pos (by omega)) (by omega)

/-- `b` blocks of size `a`, `a * b = n` (the imprimitive cases):
`β(b)^{b−1} (β(a)^{a−1})^b ≤ β(n)^{n−1}`. -/
theorem mul_pow_pow_le_of_mul (hβ : IsAdmissibleBound β) {a b n : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : a * b = n) : β b ^ (b - 1) * (β a ^ (a - 1)) ^ b ≤ β n ^ (n - 1) := by
  have hbn : b ≤ n := hab ▸ Nat.le_mul_of_pos_left b ha
  have han : a ≤ n := hab ▸ Nat.le_mul_of_pos_right a hb
  have hexp : b - 1 + (a - 1) * b ≤ n - 1 := by
    rw [Nat.sub_one_mul, hab]
    omega
  calc β b ^ (b - 1) * (β a ^ (a - 1)) ^ b = β b ^ (b - 1) * β a ^ ((a - 1) * b) := by
        rw [← pow_mul]
    _ ≤ β n ^ (b - 1) * β n ^ ((a - 1) * b) :=
        Nat.mul_le_mul (hβ.pow_le_pow hbn (by omega) le_rfl) (hβ.pow_le_pow han (by omega) le_rfl)
    _ = β n ^ (b - 1 + (a - 1) * b) := (pow_add _ _ _).symm
    _ ≤ β n ^ (n - 1) := Nat.pow_le_pow_right (hβ.pos (by omega)) hexp

/-- The primitive case with `F(G) > Z(G)`: with (A2), `|GL_{2m}(q)| β(f)^{f−1} ≤ β(n)^{n−1}`
when `q^m f ≤ n`, since `(q^m − 1) + (f − 1) ≤ q^m f − 1`. -/
theorem gl_mul_pow_le (hβ : IsAdmissibleBound β) (hA2 : ArithA2) {q m f n : ℕ} (hq : q.Prime)
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hn : q ^ m * f ≤ n) :
    Nat.card (GL (Fin (2 * m)) (ZMod q)) * β f ^ (f - 1) ≤ β n ^ (n - 1) := by
  have hQ : 2 ≤ q ^ m := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have hfn : f ≤ n := le_trans (Nat.le_mul_of_pos_left f (by omega)) hn
  have hn1 : 1 ≤ n := by omega
  have hkey : q ^ m + f ≤ q ^ m * f + 1 := by nlinarith
  calc Nat.card (GL (Fin (2 * m)) (ZMod q)) * β f ^ (f - 1)
      ≤ 60 ^ (q ^ m - 1) * β n ^ (f - 1) :=
        Nat.mul_le_mul (hA2 q m hq hm) (hβ.pow_le_pow hfn hn1 le_rfl)
    _ ≤ β n ^ (q ^ m - 1) * β n ^ (f - 1) := Nat.mul_le_mul_right _ (hβ.sixty_pow_le hn1 _)
    _ = β n ^ (q ^ m - 1 + (f - 1)) := (pow_add _ _ _).symm
    _ ≤ β n ^ (n - 1) := Nat.pow_le_pow_right (hβ.pos hn1) (by omega)

/-- The primitive case with `F(G) = Z(G)`: `β(t)^{t−1} ∏ β(dᵢ)^{dᵢ−1} β(e)^{e−1} ≤ β(n)^{n−1}`
when `dᵢ ≥ 2` and `e ∏ dᵢ ≤ n`, since `(t − 1) + ∑ (dᵢ − 1) + (e − 1) ≤ e ∏ dᵢ − 1`. -/
theorem component_bound_le (hβ : IsAdmissibleBound β) {t e n : ℕ} (d : Fin t → ℕ)
    (ht : 1 ≤ t) (hd : ∀ i, 2 ≤ d i) (he : 1 ≤ e) (hn : e * ∏ i, d i ≤ n) :
    β t ^ (t - 1) * (∏ i, β (d i) ^ (d i - 1)) * β e ^ (e - 1) ≤ β n ^ (n - 1) := by
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin t)), 1 ≤ d i := fun i _ => by
    have := hd i
    omega
  have hD2 : 2 ^ t ≤ ∏ i, d i := by
    simpa using Finset.pow_card_le_prod Finset.univ d 2 fun i _ => hd i
  have hdD : ∀ i, d i ≤ ∏ i, d i := fun i => Finset.single_le_prod hpos (Finset.mem_univ i)
  have hSD : ∑ i, d i ≤ ∏ i, d i := sum_le_prod_of_two_le d hd
  have hS : ∑ i, (d i - 1) + t = ∑ i, d i := by
    have h1 : ∑ i : Fin t, (d i - 1 + 1) = ∑ i, d i :=
      Finset.sum_congr rfl fun i _ => by
        have := hd i
        omega
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
  set D := ∏ i, d i with hD
  have htD : t < D := lt_of_lt_of_le Nat.lt_two_pow_self hD2
  have hD1 : 1 ≤ D := by omega
  have hDn : D ≤ n := le_trans (Nat.le_mul_of_pos_left D he) hn
  have hen : e ≤ n := le_trans (Nat.le_mul_of_pos_right e hD1) hn
  have hn1 : 1 ≤ n := by omega
  have hkey : D + e ≤ e * D + 1 := by nlinarith
  calc β t ^ (t - 1) * (∏ i, β (d i) ^ (d i - 1)) * β e ^ (e - 1)
      ≤ β n ^ (t - 1) * (∏ i, β n ^ (d i - 1)) * β n ^ (e - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (hβ.pow_le_pow (by omega) hn1 le_rfl)
          (Finset.prod_le_prod fun i _ => hβ.pow_le_pow ((hdD i).trans hDn) hn1 le_rfl))
          (hβ.pow_le_pow hen hn1 le_rfl)
    _ = β n ^ (t - 1 + ∑ i, (d i - 1) + (e - 1)) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add]
    _ ≤ β n ^ (n - 1) := Nat.pow_le_pow_right (hβ.pos hn1) (by omega)

end IsAdmissibleBound

end Arithmetic

/-! ## The induction -/

section Induction

variable {P : ∀ (Q : Type) [Group Q], Prop} {β : ℕ → ℕ}

/-- **Stage `n` of the induction, statement (B)** (§5.2): (B) in degree `n` from (A) in
dimension `n - 1` and (B) below `n`. -/
theorem permBound_step (hP : IsIsoInvariant P) (hβ : IsAdmissibleBound β)
    (hin : TheoremEInputs) {n : ℕ} (ihA : ∀ k < n, FittingBound P k (β k ^ (k - 1)))
    (ihB : ∀ k < n, PermBound P k (β k ^ (k - 1))) : PermBound P n (β n ^ (n - 1)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact (permBound_of_le_one (by omega)).mono (hβ.one_le_pow n)
  refine permBound_of_subgroup hP fun X _ hX H hH => ?_
  by_cases htr : MulAction.IsPretransitive H X
  · by_cases hpr : MulAction.IsPreprimitive H X
    · by_cases hab : ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N
      · -- Primitive affine: `|H| ≤ q^m |GL_m(q)| ≤ 60^{q^m − 1}` by (A1).
        obtain ⟨q, m, hq, hm, hqm, hcard⟩ := hin.permAffine n hn X hX H hpr hab
        refine hcard.trans ((hin.arithA1 q m hq hm).trans ?_)
        rw [hqm]
        exact hβ.sixty_pow_le (by omega) _
      · -- Primitive non-affine: (A) in dimension `n - 1`.
        refine (hin.permNonAffine P hP n _ hn (ihA (n - 1) (by omega)) X hX H hH hpr
          fun N hN hc => ?_).trans (hβ.pow_le_pow (by omega) (by omega) (by omega))
        by_contra hne
        exact hab ⟨N, hN, hne, hc⟩
    · -- Transitive imprimitive: `b` blocks of size `a`.
      obtain ⟨a, b, ha, hb, hab, hcard⟩ :=
        hin.permImprimitive P hP n (fun k => β k ^ (k - 1)) hn ihB X hX H hH htr hpr
      exact hcard.trans (hβ.mul_pow_pow_le_of_mul (by omega) (by omega) hab)
  · -- Intransitive: two invariant parts.
    obtain ⟨t₁, t₂, h₁, h₂, hsum, hcard⟩ :=
      hin.permIntransitive P hP n (fun k => β k ^ (k - 1)) hn ihB X hX H hH htr
    exact hcard.trans (hβ.mul_pow_le_of_add h₁ h₂ hsum)

/-- **Stage `n` of the induction, statement (A)** (§5.2): (A) in dimension `n` from (A) below
`n`, (B) up to `n` and (CF_{Q,β}). -/
theorem fittingBound_step (hP : IsIsoInvariant P) (hβ : IsAdmissibleBound β)
    (hin : TheoremEInputs) (hCF : CFInput P fun d => β d ^ (d - 1)) {n : ℕ}
    (ihA : ∀ k < n, FittingBound P k (β k ^ (k - 1)))
    (ihB : ∀ k ≤ n, PermBound P k (β k ^ (k - 1))) : FittingBound P n (β n ^ (n - 1)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact (fittingBound_of_le_one (by omega)).mono (hβ.one_le_pow n)
  refine fittingBound_of_subgroup hP fun V _ _ _ hV G _ hG => ?_
  by_cases hnil : Group.IsNilpotent G
  · exact hasNilpotentNormalOfIndexLE_of_isNilpotent (hβ.one_le_pow n)
  by_cases hirr : HM16.IsIrreducibleLin G
  · by_cases hprim : HM16.IsPrimitiveLin G
    · by_cases hF : ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ ¬ N ≤ Subgroup.center G
      · -- Primitive, `F(G) > Z(G)`: (A2).
        obtain ⟨q, m, f, hq, hm, hf, hqmf, hN⟩ :=
          hin.linearPrimitiveNilpotent P hP n (fun k => β k ^ (k - 1)) hn ihA V hV G hG hprim hF
        exact hN.mono (hβ.gl_mul_pow_le hin.arithA2 hq hm hf hqmf)
      · -- Primitive, `F(G) = Z(G) < G`: components and (CF).
        obtain ⟨t, d, e, ht, hd, he, hden, hN⟩ :=
          hin.linearPrimitiveComponent P hP n (fun k => β k ^ (k - 1))
            (fun k => β k ^ (k - 1)) (fun k => β k ^ (k - 1)) hn ihA ihB hCF V hV G hG hprim
            hnil fun N hN hNn => by_contra fun h => hF ⟨N, hN, hNn, h⟩
        exact hN.mono (hβ.component_bound_le d ht hd he hden)
    · -- Irreducible imprimitive: `t` blocks of dimension `a`.
      obtain ⟨a, t, ha, ht, hat, hN⟩ :=
        hin.linearImprimitive P hP n (fun k => β k ^ (k - 1)) (fun k => β k ^ (k - 1)) hn ihA
          ihB V hV G hG hirr hprim
      exact hN.mono (hβ.mul_pow_pow_le_of_mul ha (by omega) hat)
  · -- Reducible: `V = V₁ ⊕ V₂`.
    obtain ⟨n₁, n₂, h₁, h₂, hsum, hN⟩ :=
      hin.linearReducible P hP n (fun k => β k ^ (k - 1)) hn ihA V hV G hG hirr
    exact hN.mono (hβ.mul_pow_le_of_add h₁ h₂ hsum)

/-- **Theorem E** (`docs/notes/M10-study.md`, §5.1). Let `P` be an isomorphism-invariant property
of groups and `β` admissible (monotone, `β k ≥ 60` for `k ≥ 1`). From the classification-free
inputs `TheoremEInputs` and (CF_{Q,β}), for every `n`:

* (A) every finite group in the class `CompositionFactorsSatisfy · P` with a faithful
  `n`-dimensional complex representation has a nilpotent normal subgroup of index at most
  `β(n)^{n−1}`;
* (B) every group in the class acting faithfully on `n` points has order at most `β(n)^{n−1}`.

By strong induction on `n`: (B) at `n` first (`permBound_step`), then (A) at `n`
(`fittingBound_step`). -/
theorem theoremE (hP : IsIsoInvariant P) (hβ : IsAdmissibleBound β) (hin : TheoremEInputs)
    (hCF : CFInput P fun d => β d ^ (d - 1)) (n : ℕ) :
    FittingBound P n (β n ^ (n - 1)) ∧ PermBound P n (β n ^ (n - 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hB : PermBound P n (β n ^ (n - 1)) :=
      permBound_step hP hβ hin (fun k hk => (ih k hk).1) fun k hk => (ih k hk).2
    refine ⟨fittingBound_step hP hβ hin hCF (fun k hk => (ih k hk).1) fun k hk => ?_, hB⟩
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact (ih k hk).2
    · exact hB

/-- **Theorem E (A)** in the matrix form of `RobinsonBound`: every finite `G ≤ GL(n, ℂ)` in the
class has a nilpotent normal subgroup of index at most `β(n)^{n−1}`. -/
theorem theoremE_statementA (hP : IsIsoInvariant P) (hβ : IsAdmissibleBound β)
    (hin : TheoremEInputs) (hCF : CFInput P fun d => β d ^ (d - 1)) (n : ℕ) :
    StatementA P n (β n ^ (n - 1)) :=
  (theoremE hP hβ hin hCF n).1.statementA

/-- **Theorem E (B)** in matrix form: every `H ≤ Sym(t)` in the class has `|H| ≤ β(t)^{t−1}`. -/
theorem theoremE_statementB (hP : IsIsoInvariant P) (hβ : IsAdmissibleBound β)
    (hin : TheoremEInputs) (hCF : CFInput P fun d => β d ^ (d - 1)) (t : ℕ) :
    StatementB P t (β t ^ (t - 1)) :=
  (theoremE hP hβ hin hCF t).2.statementB

end Induction

/-! ## The target replacing `RobinsonBound` -/

section Robinson

/-- **The narrowed `RobinsonBound`** (decision of the user, 2026-12-04): `RobinsonBound` of
`Cited/Structural.lean` with "no alternating composition factor of degree greater than `6`" in
place of "greater than `151`", keeping the bound `60^{n−1}`: a finite `H ≤ GL(n, ℂ)`, `n ≥ 1`,
none of whose composition factors is `Alt_m` with `m > 6`, has a nilpotent normal subgroup of
index at most `60^{n−1}`. This is the paper's hypothesis in Lemma 10 ("none is alternating of
degree greater than six"); `RobinsonBoundDeg6.of_int` is the form used there. -/
def RobinsonBoundDeg6 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ H : Subgroup (GL (Fin n) ℂ), Finite H →
    CompositionFactorsSatisfy H (NotAlternatingAbove 6) →
      ∃ N : Subgroup H, N.Normal ∧ Group.IsNilpotent N ∧ N.index ≤ 60 ^ (n - 1)

/-- **`RobinsonBoundDeg6` from Theorem E** with `β ≡ 60` and the class `Q₆`: from the
classification-free inputs and (CF_{Q₆,60}). -/
theorem robinsonBoundDeg6_of (hin : TheoremEInputs) (hCF : CFQ6) : RobinsonBoundDeg6 :=
  fun n _ H _ hH => ((theoremE (isIsoInvariant_notAlternatingAbove 6) isAdmissibleBound_sixty
    hin hCF n).1.exists_of_gl H hH)

/-- `RobinsonBoundDeg6` for a finite group with a faithful `n`-dimensional complex
representation (as `RobinsonBound.of_injective`). -/
theorem RobinsonBoundDeg6.of_injective (hR : RobinsonBoundDeg6) {n : ℕ} (hn : 0 < n)
    {H : Type*} [Group H] [Finite H] (ρ : H →* GL (Fin n) ℂ) (hρ : Function.Injective ρ)
    (hH : CompositionFactorsSatisfy H (NotAlternatingAbove 6)) :
    ∃ N : Subgroup H, N.Normal ∧ Group.IsNilpotent N ∧ N.index ≤ 60 ^ (n - 1) := by
  have : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  have hcf : CompositionFactorsSatisfy ρ.range (NotAlternatingAbove 6) := by
    refine hH.of_mulEquiv ?_ (MonoidHom.ofInjective hρ)
    intro Q Q' _ _ e hQ
    exact hQ.of_mulEquiv e
  exact exists_isNilpotent_normal_index_le_of_mulEquiv (MonoidHom.ofInjective hρ)
    (hR n hn ρ.range inferInstance hcf)

/-- **Lemma 10, Robinson's step, from the narrowed statement**: the conclusion of
`RobinsonBound.of_int` (a finite group of invertible integral `n × n` matrices with no
alternating composition factor of degree greater than six has a nilpotent normal subgroup of
index at most `60^{n−1}`) follows from `RobinsonBoundDeg6`. So the narrowing keeps the paper's
use. -/
theorem RobinsonBoundDeg6.of_int (hR : RobinsonBoundDeg6) {n : ℕ} (hn : 0 < n)
    (E : Subgroup (GL (Fin n) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) :
    ∃ N : Subgroup E, N.Normal ∧ Group.IsNilpotent N ∧ N.index ≤ 60 ^ (n - 1) := by
  refine hR.of_injective hn
    ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℂ)).comp E.subtype) ?_ hE
  intro a b hab
  apply Subtype.ext
  apply Units.ext
  ext i j
  have := congrArg (fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) i j) hab
  simpa [Matrix.GeneralLinearGroup.map_apply] using this

end Robinson

/-! ## The target replacing `CollinsTheoremA` -/

section Collins

/-- **The uniform Jordan bound** (decision of the user, 2026-12-04, on `CollinsTheoremA`): every
finite `G ≤ GL(n, ℂ)` has an abelian normal subgroup of index at most `(2n)^{C₀ n}`. With an
explicit `C₀ ≤ 72` it is to replace `CollinsTheoremA`; it implies the restatement for `n ≥ 71`,
and `collins_uniform_of` keeps its statement (`CollinsUniformBound.collins_uniform_of`). Theorem
E gives `C₀ = 42` (`collinsUniformBound_of`). -/
def CollinsUniformBound (C₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)), Finite G →
    HasAbelianNormalOfIndexLE G ((2 * n) ^ (C₀ * n))

/-- **(CF) for all quasisimple groups** with `β(d) = (2d)^{20}` (§5.5): from (CF_{Q₆,60}), since
`60 ≤ (2d)^{20}` for `d ≥ 1`, and the alternating step for `Alt_m`, `m ≥ 7`. -/
theorem cfInput_anyGroup_of (hCF : CFQ6) (halt : AlternatingStep) :
    CFInput AnyGroup fun d => ((2 * d) ^ 20) ^ (d - 1) := by
  intro L _ _ hL _ d ρ hρ hirr
  rcases notAlternatingAbove_or_isAlternatingAbove 6 (L ⧸ Subgroup.center L) with hX | hX
  · refine (hCF L hL hX d ρ hρ hirr).trans ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact Nat.pow_le_pow_left (isAdmissibleBound_two_mul_pow.sixty_le d hd) _
  · exact halt L hL hX d ρ hρ hirr

/-- An abelian subgroup of index at most `k` transports along an isomorphism. -/
theorem exists_isMulCommutative_index_le_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {k : ℕ} (h : ∃ A : Subgroup H, IsMulCommutative A ∧ A.index ≤ k) :
    ∃ A : Subgroup G, IsMulCommutative A ∧ A.index ≤ k := by
  obtain ⟨A, hA, hk⟩ := h
  refine ⟨A.comap (e : G →* H), ?_, ?_⟩
  · rw [isMulCommutative_iff] at hA ⊢
    intro a b
    apply Subtype.ext
    apply e.injective
    have := congrArg Subtype.val (hA ⟨e a, a.2⟩ ⟨e b, b.2⟩)
    simpa [map_mul] using this
  · rwa [Subgroup.index_comap_of_surjective A (f := (e : G →* H)) e.surjective]

/-- **The uniform Jordan bound with `C₀ = 42`** (§5.5). Theorem E for all groups with
`β(n) = (2n)^{20}` gives a nilpotent normal `N ≤ G` with `[G : N] ≤ (2n)^{20(n−1)}`; by the
monomial step `N` has an abelian subgroup `A` with `[N : A] ≤ n! ≤ (2n)^n`, so
`[G : A] ≤ (2n)^{21n}`; by the Chermak–Delgado step `G` has an abelian normal subgroup of index
at most `[G : A]² ≤ (2n)^{42n}`. -/
theorem collinsUniformBound_of (hin : TheoremEInputs) (hCF : CFQ6) (halt : AlternatingStep)
    (hmon : MonomialStep) (hCD : ChermakDelgadoStep) : CollinsUniformBound 42 := by
  intro n G hG
  obtain ⟨N, -, hNnil, hNk⟩ :=
    (theoremE isIsoInvariant_anyGroup isAdmissibleBound_two_mul_pow hin
      (cfInput_anyGroup_of hCF halt) n).1.exists_of_gl G (compositionFactorsSatisfy_anyGroup G)
  -- The monomial step for `N`, through the linear group it induces on `ℂⁿ`.
  obtain ⟨A, hAc, hAk⟩ : ∃ A : Subgroup N, IsMulCommutative A ∧ A.index ≤ n.factorial := by
    let ι : N →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
      (HM16.glEquiv (Fin n) ℂ).toMonoidHom.comp (G.subtype.comp N.subtype)
    have hι : Function.Injective ι :=
      (HM16.glEquiv (Fin n) ℂ).injective.comp (G.subtype_injective.comp N.subtype_injective)
    let e : N ≃* ι.range := MonoidHom.ofInjective hι
    have : Finite ι.range := Finite.of_surjective _ ι.rangeRestrict_surjective
    have : Group.IsNilpotent N := hNnil
    have hnil : Group.IsNilpotent ι.range := Group.nilpotent_of_mulEquiv e
    have h := hmon (Fin n → ℂ) ι.range hnil
    rw [Module.finrank_fin_fun] at h
    exact exists_isMulCommutative_index_le_of_mulEquiv e h
  -- `A` as an abelian subgroup of `G`, of index `[N : A] [G : N]`.
  have hA' : IsMulCommutative (A.map N.subtype) := by
    rw [isMulCommutative_iff] at hAc ⊢
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    have := congrArg Subtype.val (hAc ⟨a, ha⟩ ⟨b, hb⟩)
    simp only [Subgroup.coe_mul] at this ⊢
    rw [← map_mul, ← map_mul, this]
  refine (hCD G (A.map N.subtype) hA').mono ?_
  rw [Subgroup.index_map_subtype]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hN1 : N.index ≤ 1 := by simpa using hNk
    have hA1 : A.index ≤ 1 := by simpa using hAk
    calc (A.index * N.index) ^ 2 ≤ (1 * 1) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul hA1 hN1) 2
      _ = (2 * 0) ^ (42 * 0) := by norm_num
  · have hfact : n.factorial ≤ (2 * n) ^ n :=
      (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
    have hNk' : N.index ≤ (2 * n) ^ (20 * (n - 1)) := by
      rw [pow_mul]
      exact hNk
    calc (A.index * N.index) ^ 2 ≤ ((2 * n) ^ n * (2 * n) ^ (20 * (n - 1))) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul (hAk.trans hfact) hNk') 2
      _ = ((2 * n) ^ (n + 20 * (n - 1))) ^ 2 := by rw [pow_add]
      _ ≤ ((2 * n) ^ (21 * n)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by omega)) 2
      _ = (2 * n) ^ (42 * n) := by
          rw [← pow_mul]
          ring_nf

/-- **`collins_uniform_of` survives the restatement.** If `CollinsUniformBound C₀` holds with
`C₀ ≤ 72`, then the conclusion of `collins_uniform_of` (`Cited/Structural.lean`) holds for every
`f` satisfying its hypothesis: that hypothesis, applied to the trivial subgroup, forces
`f i ≥ 1` for `1 ≤ i ≤ 70`, so `∑_{i<71} f i + 2 ≥ 72 ≥ C₀` (`docs/notes/M10-study.md`, §1.2). -/
theorem CollinsUniformBound.collins_uniform_of {C₀ : ℕ} (hA : CollinsUniformBound C₀)
    (hC₀ : C₀ ≤ 72) {f : ℕ → ℕ}
    (hf : ∀ n : ℕ, 0 < n → ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G (f n))
    (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) (hG : Finite G) :
    HasAbelianNormalOfIndexLE G ((2 * n) ^ (((∑ i ∈ Finset.range 71, f i) + 2) * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hA 0 G hG
  have hf1 : ∀ i, 0 < i → 1 ≤ f i := by
    intro i hi
    obtain ⟨A, -, -, hAi⟩ := hf i hi ⊥ inferInstance
    exact le_trans (Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite) hAi
  have hsum : 70 ≤ ∑ i ∈ Finset.range 71, f i := by
    rw [Finset.sum_range_succ']
    calc 70 = ∑ _i ∈ Finset.range 70, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range 70, f (i + 1) :=
          Finset.sum_le_sum fun i _ => hf1 (i + 1) (Nat.succ_pos i)
      _ ≤ ∑ i ∈ Finset.range 70, f (i + 1) + f 0 := Nat.le_add_right _ _
  exact (hA n G hG).mono (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n (by omega)))

end Collins

end ShortestVectorLIP.TheoremE
