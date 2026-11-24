import SingleExponentialLIP.Algorithm.CitedOracles
import SingleExponentialLIP.Algorithm.MatrixGroups
import SingleExponentialLIP.Algorithm.PermGroups
import SingleExponentialLIP.Algorithm.SocleFiltration
import SingleExponentialLIP.Groups.RadicalBase
import SingleExponentialLIP.Cited.Structural

/-!
# Removing the solvable radical (Lemma 9)

Lemma 9 of the paper (*Removing the solvable radical*): "Let `R` be the solvable radical of `G`. In
deterministic `2^{O(d)} poly(b)` time one can compute `H ≤ G` and a left transversal for `G/H` such
that `H ∩ R = 1`, `[G : H] ≤ 3^{3d} 2^{3d}`." This module is the Level-F algorithm with its
correctness. Group elements are `GL (Fin d) ℤ`; the input is a list `S` of `Q`-isometries of a
positive definite `Q` (`IsQIsometry Q`, `Q.PosDef`), and `G = ⟨S⟩`. The cited algorithms are
oracle arguments: [KL90, P16(i)] (`QuotientSolvableRadicalOracle`) and constructive membership
(`MembershipOracle`); their specifications are fields of the oracle structures. [HM16, Thm. 1.1]
(`HalasiMaroti`) is a hypothesis of the theorems that need it. All definitions are computable;
proofs are classical. Running time is not treated here.

## The algorithm (`removeRadical`)

1. **The radical** (`radicalGens`): [KL90, P16(i)] on the permutation images `permOf3 S` of `G` on
   `M/3M`, with trivial `K` (`radicalPerms`); each output permutation is converted to a matrix by
   constructive membership and evaluation of the program on `S`.
2. **The actions**: the action `permOf2` on `M/2M = (ℤ/2)^d` (numbered by `res2`); the graded action
   `gradedPerm Rg` on `D = ⊕_{i<s} W_{i+1}/W_i`, for the socle filtration `W_i` of `W = M/3M` under
   `R = ⟨Rg⟩` (`Algorithm/SocleFiltration.lean`; the reductions modulo 3 of the generators of `R`),
   in the coordinates of the adapted basis (`gradedOf`, `gradedVecPerm`); and the combined action
   `combPerm Rg` of `GL_d(ℤ)` on `M/3M ⊔ (D ⊔ M/2M) = Fin (3^d + (3^d + 2^d))`, which is
   `combinedPermFun` of `Algorithm/MatrixGroups.lean` with the auxiliary action `auxPerm` on
   `D ⊔ M/2M`. The points of `D` and `M/2M` are `dPt a` and `mPt b`.
3. **The search** (`radicalPoint?`): the first `z = (x₁, x₂, x₃, y₁, y₂, y₃)` in `searchSpace d`
   (all of `D³ × (M/2M)³` by numbers, `3^{3d} 2^{3d}` elements, `length_searchSpace`) that passes
   `stabTest`: `pstab` of the six points `zPoints z` in the combined image of `R` returns no
   generator.
4. **The output**: generators of `H = G_z` (`stabGensAt`: `pstab` of the six points on the combined
   images of `S`, programs evaluated on `S`), and a left transversal of `G/H` (`cosetReps`: the
   products `t₁ ⋯ t₆` of the successive orbit transversals of `z₁` under `G`, `z₂` under `G_{z₁}`,
   …, as programs over `S` (`cosetProgs`), evaluated on `S`).

## Main results

* `isSolvableRadicalMod_radicalGens`: `⟨radicalGens O P16 S⟩` is the solvable radical of `G`, the
  largest solvable normal subgroup, stated in `GL_d(ℤ)` as `IsSolvableRadicalMod ⊥` (transported
  from the permutation image through `permOf3`, `isSolvableRadicalMod_bot_of_map`, using
  `map_permOf3_radicalGens`: the conversion to matrices is exact by Lemma 8). Consequences:
  `le_normalizer_radicalGens` (`G` normalizes `R`), `isSolvable_radicalGens`.
* The actions: `gradedPerm_mul` (a homomorphism on the normalizer of `R`, hence on `G`),
  `permOf2_apply_res2`, `combPerm_mul` and `combPerm_radicalGens_mul` (the combined action is
  multiplicative on `G`), `combPerm_injOn` (faithful on `Q`-isometries through the first block),
  `combPerm_dPt`, `combPerm_mPt`, `combPerm_mem_dBlock`, `combPerm_mem_mBlock`.
* The test: `pstab_eq_nil_iff` (the pruned output of `pstab` is empty iff the pointwise stabilizer
  is trivial) and `stabTest_iff` (the test passes iff `1` is the only element of `R` fixing the
  points in the combined action).
* Existence, assuming `HalasiMaroti`: `exists_stabTest_eq_true` and `isSome_radicalPoint?` for any
  solvable group `⟨Rg⟩` of `Q`-isometries, from `exists_trivial_stabilizer_int` of
  `Groups/RadicalBase.lean`. The computed filtration is the socle series of that file
  (`isSocleOver_socleFiltration`), and fixing the graded coordinates (`gradedCoords`) of
  representatives `x_j ∈ W_{j+1}` gives its stabilizer condition `g x_j - x_j ∈ W_j`
  (`sub_mem_socleFiltration_of_gradedMat`). Hence `isSome_removeRadical`.
* Generic chain facts, for an action `f` of `G = ⟨S⟩` on `Fin N` multiplicative on `G`:
  `mem_closureList_stabGensAt_iff` (`⟨stabGensAt⟩ = G_{pts}`, `f` injective on `G`),
  `exists_mem_cosetReps` (every `g ∈ G` is `t h` with `t` a representative and `h ∈ G_{pts}`),
  `eq_of_mem_cosetReps` (distinct representatives lie in distinct cosets),
  `length_cosetProgs_le` (orbit lengths multiply), `relIndex_le_length`.
* **Lemma 9**: `removeRadical_spec` (for any returned `(H, T)`: `⟨H⟩ ≤ G`, `⟨H⟩ ∩ R = 1`, `T ⊆ G`,
  `T` covers the left cosets of `⟨H⟩` in `G`, its elements lie in distinct cosets, and
  `|T| ≤ 3^{3d} 2^{3d}`), `inf_eq_bot_of_removeRadical_eq_some` (`⟨H⟩ ⊓ R = ⊥` for the solvable
  radical `R` in the sense of `IsSolvableRadicalMod`), `relIndex_le_of_removeRadical_eq_some`
  (`[G : ⟨H⟩] ≤ 3^{3d} 2^{3d}`), and the summary `exists_removeRadical_eq_some` (assuming
  `HalasiMaroti`).

## Notes

* The combined domain is right-nested, `Fin (3^d + (3^d + 2^d))`, so that `combinedPermFun` and its
  lemmas apply with the auxiliary block `D ⊔ M/2M = Fin (3^d + 2^d)`.
* `gradedVecPerm Rg g` is defined for every `g`; it is the identity when the graded matrices of `g`
  and `g⁻¹` are not inverse to each other, which does not happen for `g` normalizing `R`
  (`gradedVecPerm_apply`).
* The bound `|T| ≤ 3^{3d} 2^{3d}` holds for every `z` and needs no hypothesis
  (`length_cosetReps_zPoints_le`): the combined action maps `D` and `M/2M` into themselves, so the
  orbits of the points of `D` have at most `3^d` points and those of `M/2M` at most `2^d`.
* "Zero entries may pad a shorter tuple" is handled inside `exists_trivial_stabilizer_int`.

## Findings

The correctness part of Lemma 9 (`H ≤ G`, `H ∩ R = 1`, a left transversal,
`[G : H] ≤ 3^{3d} 2^{3d}`) is proved here from the cited results ([KL90, P16(i)], constructive
membership, [HM16, Thm. 1.1]); no error was found in the paper's argument. Its running time
(`2^{O(d)} poly(b)`) is not treated in this file. Two steps are implicit in the paper and are
proved here: the graded action of `G` on `D` is well defined and multiplicative because `G`
normalizes `R` (`gradedPerm_mul`, through
`Socle.mulVec_mem_socleFiltration_of_mem_normalizer`), and the products of the successive orbit
representatives lie in distinct cosets (`eq_of_mem_cosetReps`), so that they form a left
transversal and `[G : H] ≤ 3^{3d} 2^{3d}` (`relIndex_le_of_removeRadical_eq_some`).

## References

* [KL90] W. M. Kantor and E. M. Luks, *Computing in quotient groups*, 22nd ACM STOC (1990),
  524–534.
* [HM16] Z. Halasi and A. Maróti, *The minimal base size for a p-solvable linear group*, Proc.
  Amer. Math. Soc. 144 (2016), 3231–3242.
-/

namespace SingleExponentialLIP.Algorithm.RadicalRemoval

open Matrix

/-! ### Quotient notions through maps that are injective on a subgroup -/

section Transport

variable {A B : Type*} [Group A] [Group B]

/-- The derived series commutes with images. -/
theorem derivedIn_map (φ : A →* B) (M : Subgroup A) (n : ℕ) :
    derivedIn (M.map φ) n = (derivedIn M n).map φ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivedIn, derivedIn, ih, Subgroup.map_commutator]

/-- Every term of the derived series of `M` lies in `M`. -/
theorem derivedIn_le (M : Subgroup A) (n : ℕ) : derivedIn M n ≤ M := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [derivedIn, Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def]
    exact M.mul_mem (M.mul_mem (M.mul_mem (ih ha) (ih hb)) (M.inv_mem (ih ha)))
      (M.inv_mem (ih hb))

/-- `NormalIn` is preserved by images. -/
theorem normalIn_map {M G : Subgroup A} (h : NormalIn M G) (φ : A →* B) :
    NormalIn (M.map φ) (G.map φ) := by
  refine ⟨Subgroup.map_mono h.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨a * b * a⁻¹, h.2 a ha b hb, by rw [map_mul, map_mul, map_inv]⟩

/-- Solvability is preserved by images. -/
theorem isSolvableMod_bot_map {M : Subgroup A} (h : IsSolvableMod ⊥ M) (φ : A →* B) :
    IsSolvableMod ⊥ (M.map φ) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [derivedIn_map, ← Subgroup.map_bot φ]
  exact Subgroup.map_mono hn

/-- **Transport of the solvable radical.** Let `φ` be injective on `G` and `R ≤ G`. If `φ(R)` is
the solvable radical of `φ(G)`, then `R` is the solvable radical of `G`. -/
theorem isSolvableRadicalMod_bot_of_map {φ : A →* B} {G R : Subgroup A}
    (hφ : Set.InjOn φ G) (hRG : R ≤ G) (h : IsSolvableRadicalMod ⊥ (G.map φ) (R.map φ)) :
    IsSolvableRadicalMod ⊥ G R := by
  obtain ⟨-, ⟨-, hnorm⟩, ⟨n, hn⟩, hmax⟩ := h
  have hmem : ∀ {x : A} {M : Subgroup A}, x ∈ G → M ≤ G → φ x ∈ M.map φ → x ∈ M := by
    intro x M hx hM hφx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hφx
    rwa [← hφ (hM hy) hx hyx]
  refine ⟨bot_le, ⟨hRG, fun a ha b hb => ?_⟩, ⟨n, ?_⟩, fun M _ hM hMs => ?_⟩
  · have hab : a * b * a⁻¹ ∈ G := G.mul_mem (G.mul_mem ha (hRG hb)) (G.inv_mem ha)
    refine hmem hab hRG ?_
    rw [map_mul, map_mul, map_inv]
    exact hnorm _ (Subgroup.mem_map_of_mem φ ha) _ (Subgroup.mem_map_of_mem φ hb)
  · intro x hx
    rw [Subgroup.mem_bot]
    have hxG : x ∈ G := hRG (derivedIn_le R n hx)
    have h1 : φ x ∈ derivedIn (R.map φ) n := by
      rw [derivedIn_map]
      exact Subgroup.mem_map_of_mem φ hx
    have h2 : φ x = φ 1 := by
      rw [map_one]
      exact Subgroup.mem_bot.1 (hn h1)
    exact hφ hxG G.one_mem h2
  · intro x hx
    have hle := hmax (M.map φ) bot_le (normalIn_map hM φ) (isSolvableMod_bot_map hMs φ)
    exact hmem (hM.1 hx) hRG (hle (Subgroup.mem_map_of_mem φ hx))

/-- The image of the subgroup generated by a list is generated by the images. -/
theorem map_closureList (φ : A →* B) (L : List A) :
    (closureList L).map φ = closureList (L.map φ) := by
  rw [closureList, closureList, MonoidHom.map_closure, setOf_mem_map]

/-- The empty list generates the trivial subgroup. -/
theorem closureList_nil : closureList ([] : List A) = ⊥ := by
  have h : {x : A | x ∈ ([] : List A)} = ∅ := by
    ext x
    simp
  rw [closureList, h, Subgroup.closure_empty]

/-- The trivial subgroup is normal in every subgroup. -/
theorem normalIn_bot (G : Subgroup A) : NormalIn ⊥ G := by
  refine ⟨bot_le, fun a _ b hb => ?_⟩
  rw [Subgroup.mem_bot] at hb ⊢
  rw [hb, mul_one, mul_inv_cancel]

/-- A normal subgroup of `G` is normalized by every element of `G`. -/
theorem le_normalizer_of_normalIn {M G : Subgroup A} (h : NormalIn M G) :
    G ≤ Subgroup.normalizer (M : Set A) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => h.2 g hg x hx, fun hx => ?_⟩
  have h' := h.2 g⁻¹ (G.inv_mem hg) _ hx
  have e : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
  rwa [e] at h'

end Transport

/-! ### Functions that are multiplicative on a subgroup -/

section MulOn

variable {Γ P : Type*} [Group Γ] [Group P] {K : Subgroup Γ} {f : Γ → P}

/-- A function multiplicative on a subgroup sends `1` to `1`. -/
theorem map_one_of_mulOn (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y) : f 1 = 1 := by
  have h := hf 1 K.one_mem 1 K.one_mem
  rw [mul_one] at h
  exact mul_left_cancel (a := f 1) (by rw [mul_one]; exact h.symm)

/-- A function multiplicative on a subgroup commutes with inverses there. -/
theorem map_inv_of_mulOn (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y) {x : Γ} (hx : x ∈ K) :
    f x⁻¹ = (f x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hf _ (K.inv_mem hx) _ hx, inv_mul_cancel,
    map_one_of_mulOn hf])

/-- For `f` multiplicative on `K ⊇ ⟨L⟩`, the group generated by `f(L)` is the image of `⟨L⟩`. -/
theorem mem_closureList_map_iff (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y) {L : List Γ}
    (hL : closureList L ≤ K) {σ : P} :
    σ ∈ closureList (L.map f) ↔ ∃ x ∈ closureList L, f x = σ := by
  constructor
  · intro hσ
    induction hσ using Subgroup.closure_induction with
    | mem π hπ =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hπ
      exact ⟨x, Subgroup.subset_closure hx, rfl⟩
    | one => exact ⟨1, Subgroup.one_mem _, map_one_of_mulOn hf⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact ⟨x * y, Subgroup.mul_mem _ hx hy, hf x (hL hx) y (hL hy)⟩
    | inv a _ ha =>
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨x⁻¹, Subgroup.inv_mem _ hx, map_inv_of_mulOn hf (hL hx)⟩
  · rintro ⟨x, hx, rfl⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact Subgroup.subset_closure (List.mem_map_of_mem hy)
    | one => rw [map_one_of_mulOn hf]; exact Subgroup.one_mem _
    | mul a b ha hb iha ihb => rw [hf a (hL ha) b (hL hb)]; exact Subgroup.mul_mem _ iha ihb
    | inv a ha iha => rw [map_inv_of_mulOn hf (hL ha)]; exact Subgroup.inv_mem _ iha

end MulOn

/-! ### Lists -/

/-- The length of a `flatMap` whose pieces have a common length. -/
theorem length_flatMap_const {α β : Type*} {l : List α} {f : α → List β} {c : ℕ}
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  rw [List.length_flatMap, List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul]

/-- A filtered list maps back onto the original list when every entry is recovered. -/
theorem map_filterMap_eq_self {α β : Type*} (f : α → Option β) (g : β → α) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, f a = some b ∧ g b = a) → (l.filterMap f).map g = l
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb, hgb⟩ := h a List.mem_cons_self
    rw [List.filterMap_cons_some hb, List.map_cons, hgb,
      map_filterMap_eq_self f g l fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-! ### The solvable radical (Lemma 9, first step) -/

section Radical

variable {d : ℕ}

/-- **The solvable radical as permutations of `M/3M`**: [KL90, P16(i)]
(`QuotientSolvableRadicalOracle`) applied to the permutation images of `S` with trivial `K`. -/
def radicalPerms (P16 : QuotientSolvableRadicalOracle) (S : List (GL (Fin d) ℤ)) :
    List (Equiv.Perm (Fin (3 ^ d))) :=
  P16.run (S.map permOf3) []

/-- **The solvable radical as matrices** (Lemma 9: "Compute `R` by problem P16(i) of [KL90]"):
each permutation returned by [KL90, P16(i)] is converted to a matrix by constructive membership
in `⟨S⟩` acting on `M/3M` and evaluation of the program on the matrix generators `S`. -/
def radicalGens (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) : List (GL (Fin d) ℤ) :=
  (radicalPerms P16 S).filterMap fun π => (O.run (S.map permOf3) π).map (SLP.eval S)

/-- The oracle output generates the solvable radical of the permutation image of `⟨S⟩`. -/
theorem isSolvableRadicalMod_radicalPerms (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) :
    IsSolvableRadicalMod ⊥ (closureList (S.map permOf3)) (closureList (radicalPerms P16 S)) := by
  have h := P16.spec (S.map permOf3) [] (by rw [closureList_nil]; exact normalIn_bot _)
  rwa [preimageClosure, closureList_nil, sup_bot_eq] at h

/-- Every computed generator of the radical lies in `⟨S⟩`. -/
theorem mem_closureList_of_mem_radicalGens {O : MembershipOracle}
    {P16 : QuotientSolvableRadicalOracle} {S : List (GL (Fin d) ℤ)} {r : GL (Fin d) ℤ}
    (hr : r ∈ radicalGens O P16 S) : r ∈ closureList S := by
  obtain ⟨π, -, hπ⟩ := List.mem_filterMap.1 hr
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 hπ
  exact SLP.eval_mem_closure S p

/-- The computed radical lies in `⟨S⟩`. -/
theorem closureList_radicalGens_le (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) : closureList (radicalGens O P16 S) ≤ closureList S :=
  (Subgroup.closure_le _).2 fun _ hr => mem_closureList_of_mem_radicalGens hr

/-- The computed generators of the radical are `Q`-isometries. -/
theorem isQIsometry_of_mem_radicalGens {O : MembershipOracle}
    {P16 : QuotientSolvableRadicalOracle} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) {r : GL (Fin d) ℤ}
    (hr : r ∈ radicalGens O P16 S) : IsQIsometry Q r :=
  closure_le_aut hS (mem_closureList_of_mem_radicalGens hr)

/-- **The conversion is exact**: the permutation images of the computed matrices are the oracle's
permutations. -/
theorem map_permOf3_radicalGens (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) : (radicalGens O P16 S).map permOf3 = radicalPerms P16 S := by
  have hle := (isSolvableRadicalMod_radicalPerms P16 S).2.1.1
  refine map_filterMap_eq_self _ _ _ fun π hπ => ?_
  have hmem : π ∈ closureList (S.map permOf3) := hle (Subgroup.subset_closure hπ)
  cases hrun : O.run (S.map permOf3) π with
  | none => exact absurd ((O.run_eq_none _ _).1 hrun) (not_not.2 hmem)
  | some p => exact ⟨SLP.eval S p, rfl, permOf3_eval_eq (O.eval_run _ _ p hrun)⟩

/-- **Lemma 9, the radical**: `radicalGens O P16 S` generates the solvable radical of `⟨S⟩`, the
largest solvable normal subgroup, for `Q`-isometries `S` of a positive definite `Q`. -/
theorem isSolvableRadicalMod_radicalGens (O : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    IsSolvableRadicalMod ⊥ (closureList S) (closureList (radicalGens O P16 S)) := by
  refine isSolvableRadicalMod_bot_of_map (φ := permOf3)
    ((permOf3_injOn hQ).mono fun g hg => closure_le_aut hS hg)
    (closureList_radicalGens_le O P16 S) ?_
  rw [map_closureList, map_closureList, map_permOf3_radicalGens]
  exact isSolvableRadicalMod_radicalPerms P16 S

/-- The radical is normalized by `⟨S⟩`. -/
theorem le_normalizer_radicalGens (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) :
    closureList S ≤ Subgroup.normalizer (closureList (radicalGens O P16 S) : Set (GL (Fin d) ℤ)) :=
  le_normalizer_of_normalIn (isSolvableRadicalMod_radicalGens O P16 hQ hS).2.1

/-- The radical is solvable (Mathlib's notion). -/
theorem isSolvable_radicalGens (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) : Group.IsSolvable (closureList (radicalGens O P16 S)) :=
  (isSolvableMod_bot_iff _).1 (isSolvableRadicalMod_radicalGens O P16 hQ hS).2.2.1

end Radical

/-! ### The action on `M/2M` -/

section ModTwo

variable {d : ℕ}

/-- The residue vectors `M/2M = (ℤ/2)^d`, numbered by their binary digits. -/
def res2 (d : ℕ) : (Fin d → ZMod 2) ≃ Fin (2 ^ d) :=
  finFunctionFinEquiv

/-- The reductions modulo 2 of `g` and `g⁻¹` are inverse matrices. -/
theorem map_two_mul_inv (g : GL (Fin d) ℤ) :
    g.1.map (Int.castRingHom (ZMod 2)) * g⁻¹.1.map (Int.castRingHom (ZMod 2)) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The reductions modulo 2 of `g⁻¹` and `g` are inverse matrices. -/
theorem map_two_inv_mul (g : GL (Fin d) ℤ) :
    g⁻¹.1.map (Int.castRingHom (ZMod 2)) * g.1.map (Int.castRingHom (ZMod 2)) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The action of `GL_d(ℤ)` on `M/2M = (ℤ/2)^d` by reduction modulo 2. -/
def vecPerm2 : GL (Fin d) ℤ →* Equiv.Perm (Fin d → ZMod 2) where
  toFun g :=
    { toFun := fun v => g.1.map (Int.castRingHom (ZMod 2)) *ᵥ v
      invFun := fun v => g⁻¹.1.map (Int.castRingHom (ZMod 2)) *ᵥ v
      left_inv := fun v => by simp only [mulVec_mulVec, map_two_inv_mul, one_mulVec]
      right_inv := fun v => by simp only [mulVec_mulVec, map_two_mul_inv, one_mulVec] }
  map_one' := Equiv.ext fun v => by
    show (1 : GL (Fin d) ℤ).1.map (Int.castRingHom (ZMod 2)) *ᵥ v = v
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  map_mul' g h := Equiv.ext fun v => by
    show (g * h).1.map (Int.castRingHom (ZMod 2)) *ᵥ v =
      g.1.map (Int.castRingHom (ZMod 2)) *ᵥ (h.1.map (Int.castRingHom (ZMod 2)) *ᵥ v)
    rw [Units.val_mul, Matrix.map_mul, mulVec_mulVec]

/-- **The action on `M/2M`** (Lemma 9): `g` permutes the `2^d` residue vectors modulo 2, numbered
by `res2`. -/
def permOf2 : GL (Fin d) ℤ →* Equiv.Perm (Fin (2 ^ d)) :=
  (res2 d).permCongrHom.toMonoidHom.comp vecPerm2

/-- `permOf2 g` on the number of `v` is the number of `ḡ v`. -/
theorem permOf2_apply_res2 (g : GL (Fin d) ℤ) (v : Fin d → ZMod 2) :
    permOf2 g (res2 d v) = res2 d (g.1.map (Int.castRingHom (ZMod 2)) *ᵥ v) := by
  show res2 d (vecPerm2 g ((res2 d).symm (res2 d v))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end ModTwo

/-! ### The graded action on `D` -/

section Graded

variable {d : ℕ}

/-- The matrix of the action of `g` on `D = ⊕ W_{i+1}/W_i` (Lemma 9), for the socle filtration of
`W = M/3M` under the group generated by `Rg`: the block-diagonal part of the reduction of `g`
modulo 3 in the adapted basis (`Socle.gradedMat`). -/
def gradedOf (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) (ZMod 3) :=
  Socle.gradedMat (Socle.mod3List Rg) (mod3Mat g.1)

/-- The permutation of `D` (in coordinates of the adapted basis) induced by `g`. It is defined for
every `g`, and is the identity when the graded matrices of `g` and `g⁻¹` are not inverse to each
other, which does not happen for `g` normalizing `⟨Rg⟩` (`gradedVecPerm_apply`). -/
def gradedVecPerm (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) : Equiv.Perm (Fin d → ZMod 3) :=
  if h : gradedOf Rg g * gradedOf Rg g⁻¹ = 1 ∧ gradedOf Rg g⁻¹ * gradedOf Rg g = 1 then
    { toFun := fun v => gradedOf Rg g *ᵥ v
      invFun := fun v => gradedOf Rg g⁻¹ *ᵥ v
      left_inv := fun v => by simp only [mulVec_mulVec, h.2, one_mulVec]
      right_inv := fun v => by simp only [mulVec_mulVec, h.1, one_mulVec] }
  else 1

/-- **The graded action on `D`** (Lemma 9: "the graded action of `G` on `D`"), numbered by
`res3Equiv`. -/
def gradedPerm (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) : Equiv.Perm (Fin (3 ^ d)) :=
  (res3Equiv d).permCongr (gradedVecPerm Rg g)

/-- An element normalizing `⟨Rg⟩` preserves the socle filtration ("Normality of `R` gives
`gW_i = W_i`"). -/
theorem preservesFiltration_of_mem_normalizer {Rg : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ))) :
    Socle.PreservesFiltration {A | A ∈ Socle.mod3List Rg} (mod3Mat g.1) :=
  fun i _ hv => Socle.mulVec_mem_socleFiltration_of_mem_normalizer Rg hg i hv

/-- `gradedOf` of the identity. -/
theorem gradedOf_one (Rg : List (GL (Fin d) ℤ)) : gradedOf Rg 1 = 1 := by
  rw [gradedOf, Units.val_one, mod3Mat_one, Socle.gradedMat_one]

/-- `gradedOf` is multiplicative on the normalizer of `⟨Rg⟩`. -/
theorem gradedOf_mul {Rg : List (GL (Fin d) ℤ)} {g h : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ)))
    (hh : h ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ))) :
    gradedOf Rg (g * h) = gradedOf Rg g * gradedOf Rg h := by
  rw [gradedOf, Units.val_mul, mod3Mat_mul, Socle.gradedMat_mul
    (preservesFiltration_of_mem_normalizer hg) (preservesFiltration_of_mem_normalizer hh)]
  rfl

/-- On the normalizer of `⟨Rg⟩`, `gradedVecPerm` is multiplication by the graded matrix. -/
theorem gradedVecPerm_apply {Rg : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ))) (v : Fin d → ZMod 3) :
    gradedVecPerm Rg g v = gradedOf Rg g *ᵥ v := by
  have hinv := Subgroup.inv_mem _ hg
  have h : gradedOf Rg g * gradedOf Rg g⁻¹ = 1 ∧ gradedOf Rg g⁻¹ * gradedOf Rg g = 1 := by
    rw [← gradedOf_mul hg hinv, ← gradedOf_mul hinv hg, mul_inv_cancel, inv_mul_cancel,
      gradedOf_one]
    exact ⟨rfl, rfl⟩
  rw [gradedVecPerm, dite_eq_left h]
  rfl

/-- `gradedPerm` on the number of `v`, for `g` normalizing `⟨Rg⟩`. -/
theorem gradedPerm_res3Equiv {Rg : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ))) (v : Fin d → ZMod 3) :
    gradedPerm Rg g (res3Equiv d v) = res3Equiv d (gradedOf Rg g *ᵥ v) := by
  rw [gradedPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, gradedVecPerm_apply hg]

/-- **The graded action is a homomorphism** on the normalizer of `⟨Rg⟩`. -/
theorem gradedPerm_mul {Rg : List (GL (Fin d) ℤ)} {g h : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ)))
    (hh : h ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ))) :
    gradedPerm Rg (g * h) = gradedPerm Rg g * gradedPerm Rg h := by
  ext a
  obtain ⟨v, rfl⟩ := (res3Equiv d).surjective a
  rw [Equiv.Perm.mul_apply, gradedPerm_res3Equiv (Subgroup.mul_mem _ hg hh),
    gradedPerm_res3Equiv hh, gradedPerm_res3Equiv hg, gradedOf_mul hg hh, mulVec_mulVec]

end Graded

/-! ### The combined action on `M/3M ⊔ (D ⊔ M/2M)` -/

section Combined

variable {d : ℕ}

/-- The auxiliary action of `g` on `D ⊔ M/2M = Fin (3^d + 2^d)`: the graded action on `D` and the
action on `M/2M`. -/
def auxPerm (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) : Equiv.Perm (Fin (3 ^ d + 2 ^ d)) :=
  sumPerm (gradedPerm Rg g) (permOf2 g)

/-- **The combined action** of Lemma 9 on `M/3M ⊔ (D ⊔ M/2M) = Fin (3^d + (3^d + 2^d))`: `permOf3`
on the first block, the graded action on `D` and the action on `M/2M` (`combinedPermFun` with the
auxiliary action `auxPerm`). -/
def combPerm (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) :
    Equiv.Perm (Fin (3 ^ d + (3 ^ d + 2 ^ d))) :=
  combinedPermFun (auxPerm Rg) g

/-- The point of `D` with number `a` in the combined domain. -/
def dPt (a : Fin (3 ^ d)) : Fin (3 ^ d + (3 ^ d + 2 ^ d)) :=
  Fin.natAdd (3 ^ d) (Fin.castAdd (2 ^ d) a)

/-- The point of `M/2M` with number `b` in the combined domain. -/
def mPt (b : Fin (2 ^ d)) : Fin (3 ^ d + (3 ^ d + 2 ^ d)) :=
  Fin.natAdd (3 ^ d) (Fin.natAdd (3 ^ d) b)

/-- The points of `D` are distinct. -/
theorem dPt_injective : Function.Injective (dPt (d := d)) := fun a b h => by
  simpa only [dPt, Fin.natAdd_inj, Fin.castAdd_inj] using h

/-- The points of `M/2M` are distinct. -/
theorem mPt_injective : Function.Injective (mPt (d := d)) := fun a b h => by
  simpa only [mPt, Fin.natAdd_inj] using h

/-- The combined action on the points of `D` is the graded action. -/
theorem combPerm_dPt (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) (a : Fin (3 ^ d)) :
    combPerm Rg g (dPt a) = dPt (gradedPerm Rg g a) := by
  rw [combPerm, combinedPermFun, dPt, dPt, sumPerm_natAdd, auxPerm, sumPerm_castAdd]

/-- The combined action on the points of `M/2M` is the action modulo 2. -/
theorem combPerm_mPt (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) (b : Fin (2 ^ d)) :
    combPerm Rg g (mPt b) = mPt (permOf2 g b) := by
  rw [combPerm, combinedPermFun, mPt, mPt, sumPerm_natAdd, auxPerm, sumPerm_natAdd]

/-- The auxiliary action is multiplicative on the normalizer of `⟨Rg⟩`. -/
theorem auxPerm_mul {Rg : List (GL (Fin d) ℤ)} {g h : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ)))
    (hh : h ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ))) :
    auxPerm Rg (g * h) = auxPerm Rg g * auxPerm Rg h := by
  rw [auxPerm, auxPerm, auxPerm, gradedPerm_mul hg hh, map_mul, sumPerm_mul]

/-- **The combined action is multiplicative** on the normalizer of `⟨Rg⟩`. -/
theorem combPerm_mul {Rg : List (GL (Fin d) ℤ)} {g h : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ)))
    (hh : h ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ))) :
    combPerm Rg (g * h) = combPerm Rg g * combPerm Rg h :=
  combinedPermFun_mul (fun _ hg' _ hh' => auxPerm_mul hg' hh') hg hh

/-- **The combined action is faithful** on the `Q`-isometries of a positive definite `Q`, through
its first block (Lemma 8). -/
theorem combPerm_injOn {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (Rg : List (GL (Fin d) ℤ)) :
    Set.InjOn (combPerm Rg) {g | IsQIsometry Q g} :=
  combinedPermFun_injOn hQ _

/-- **The combined action of `G = ⟨S⟩` is a homomorphism** on `G`, for `R` the computed solvable
radical (`G` normalizes `R`). -/
theorem combPerm_radicalGens_mul (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) {g h : GL (Fin d) ℤ} (hg : g ∈ closureList S)
    (hh : h ∈ closureList S) :
    combPerm (radicalGens O P16 S) (g * h) =
      combPerm (radicalGens O P16 S) g * combPerm (radicalGens O P16 S) h :=
  combPerm_mul (le_normalizer_radicalGens O P16 hQ hS hg) (le_normalizer_radicalGens O P16 hQ hS hh)

/-- The points of `D` in the combined domain. -/
def dBlock (d : ℕ) : Finset (Fin (3 ^ d + (3 ^ d + 2 ^ d))) :=
  Finset.univ.map ⟨dPt, dPt_injective⟩

/-- The points of `M/2M` in the combined domain. -/
def mBlock (d : ℕ) : Finset (Fin (3 ^ d + (3 ^ d + 2 ^ d))) :=
  Finset.univ.map ⟨mPt, mPt_injective⟩

/-- The points of `D` lie in `dBlock`. -/
theorem mem_dBlock (a : Fin (3 ^ d)) : dPt a ∈ dBlock d :=
  Finset.mem_map_of_mem _ (Finset.mem_univ a)

/-- The points of `M/2M` lie in `mBlock`. -/
theorem mem_mBlock (b : Fin (2 ^ d)) : mPt b ∈ mBlock d :=
  Finset.mem_map_of_mem _ (Finset.mem_univ b)

/-- `D` has `3^d` points. -/
theorem card_dBlock (d : ℕ) : (dBlock d).card = 3 ^ d := by
  rw [dBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `M/2M` has `2^d` points. -/
theorem card_mBlock (d : ℕ) : (mBlock d).card = 2 ^ d := by
  rw [mBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every combined permutation maps `D` to itself. -/
theorem combPerm_mem_dBlock (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ)
    {q : Fin (3 ^ d + (3 ^ d + 2 ^ d))} (hq : q ∈ dBlock d) : combPerm Rg g q ∈ dBlock d := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hq
  show combPerm Rg g (dPt a) ∈ dBlock d
  rw [combPerm_dPt]
  exact mem_dBlock _

/-- Every combined permutation maps `M/2M` to itself. -/
theorem combPerm_mem_mBlock (Rg : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ)
    {q : Fin (3 ^ d + (3 ^ d + 2 ^ d))} (hq : q ∈ mBlock d) : combPerm Rg g q ∈ mBlock d := by
  obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
  show combPerm Rg g (mPt b) ∈ mBlock d
  rw [combPerm_mPt]
  exact mem_mBlock _

end Combined

/-! ### The stabilizer test and the search -/

section Search

variable {d : ℕ}

/-- `pstab` returns no generator exactly when the pointwise stabilizer is trivial (its output is
pruned). -/
theorem pstab_eq_nil_iff (O : MembershipOracle) {N : ℕ} (L : List (Equiv.Perm (Fin N)))
    (βs : List (Fin N)) :
    PermGroup.pstab O L βs = [] ↔
      Subgroup.closure {x | x ∈ L} ⊓ ⨅ β ∈ βs, MulAction.stabilizer (Equiv.Perm (Fin N)) β = ⊥ := by
  constructor
  · intro h
    rw [← PermGroup.closure_pstab, h, List.map_nil]
    exact closureList_nil
  · intro h
    have hlen := PermGroup.length_pstab_le O L βs
    rw [h, Subgroup.card_bot, Nat.log_one_right] at hlen
    exact List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)

/-- **The stabilizer test** `R_z = 1` of Lemma 9, for the points `pts` of the combined domain:
the pointwise stabilizer of `pts` in the combined image of `R = ⟨Rg⟩`, computed by `pstab`, has no
generator. -/
def stabTest (O : MembershipOracle) (Rg : List (GL (Fin d) ℤ))
    (pts : List (Fin (3 ^ d + (3 ^ d + 2 ^ d)))) : Bool :=
  (PermGroup.pstab O (Rg.map (combPerm Rg)) pts).isEmpty

/-- **Correctness of the stabilizer test**: it passes exactly when the only element of `R = ⟨Rg⟩`
fixing every point of `pts` in the combined action is `1`. -/
theorem stabTest_iff (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {Rg : List (GL (Fin d) ℤ)} (hR : ∀ r ∈ Rg, IsQIsometry Q r)
    (pts : List (Fin (3 ^ d + (3 ^ d + 2 ^ d)))) :
    stabTest O Rg pts = true ↔
      ∀ r ∈ closureList Rg, (∀ p ∈ pts, combPerm Rg r p = p) → r = 1 := by
  have hf : ∀ x ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ)),
      ∀ y ∈ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ)),
        combPerm Rg (x * y) = combPerm Rg x * combPerm Rg y :=
    fun _ hx _ hy => combPerm_mul hx hy
  have hle : closureList Rg ≤ Subgroup.normalizer (closureList Rg : Set (GL (Fin d) ℤ)) :=
    Subgroup.le_normalizer
  have hinj : Set.InjOn (combPerm Rg) (closureList Rg) :=
    (combPerm_injOn hQ Rg).mono fun g hg => closure_le_aut hR hg
  rw [stabTest, List.isEmpty_iff, pstab_eq_nil_iff]
  constructor
  · intro h r hr hfix
    have hmem : combPerm Rg r ∈ Subgroup.closure {x | x ∈ Rg.map (combPerm Rg)} ⊓
        ⨅ β ∈ pts, MulAction.stabilizer (Equiv.Perm (Fin (3 ^ d + (3 ^ d + 2 ^ d)))) β :=
      Subgroup.mem_inf.2 ⟨(mem_closureList_map_iff hf hle).2 ⟨r, hr, rfl⟩,
        PermGroup.mem_iInf_stabilizer.2 hfix⟩
    rw [h, Subgroup.mem_bot, ← map_one_of_mulOn hf] at hmem
    exact hinj hr (Subgroup.one_mem _) hmem
  · intro h
    rw [eq_bot_iff]
    intro σ hσ
    obtain ⟨hσ1, hσ2⟩ := Subgroup.mem_inf.1 hσ
    obtain ⟨r, hr, rfl⟩ := (mem_closureList_map_iff hf hle).1 hσ1
    rw [Subgroup.mem_bot, h r hr (PermGroup.mem_iInf_stabilizer.1 hσ2), map_one_of_mulOn hf]

/-- All maps `Fin 3 → Fin n`, as a list. -/
def triples (n : ℕ) : List (Fin 3 → Fin n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    (List.finRange n).map fun c => ![a, b, c]

/-- Every map `Fin 3 → Fin n` is listed. -/
theorem mem_triples {n : ℕ} (f : Fin 3 → Fin n) : f ∈ triples n := by
  simp only [triples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨f 0, f 1, f 2, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- **The search space** `D³ × (M/2M)³` of Lemma 9, by the numbers of the points. -/
def searchSpace (d : ℕ) : List ((Fin 3 → Fin (3 ^ d)) × (Fin 3 → Fin (2 ^ d))) :=
  (triples (3 ^ d)).flatMap fun x => (triples (2 ^ d)).map fun y => (x, y)

/-- Every `z ∈ D³ × (M/2M)³` is listed. -/
theorem mem_searchSpace (z : (Fin 3 → Fin (3 ^ d)) × (Fin 3 → Fin (2 ^ d))) :
    z ∈ searchSpace d := by
  simp only [searchSpace, List.mem_flatMap, List.mem_map]
  exact ⟨z.1, mem_triples z.1, z.2, mem_triples z.2, rfl⟩

/-- There are `n³` maps `Fin 3 → Fin n`. -/
theorem length_triples (n : ℕ) : (triples n).length = n ^ 3 := by
  have h1 : ∀ a ∈ List.finRange n, ((List.finRange n).flatMap fun b =>
      (List.finRange n).map fun c => ![a, b, c]).length = n * n := fun a _ => by
    rw [length_flatMap_const (c := n) fun b _ => by rw [List.length_map, List.length_finRange],
      List.length_finRange]
  rw [triples, length_flatMap_const h1, List.length_finRange]
  ring

/-- **The search space has `3^{3d} 2^{3d}` elements.** -/
theorem length_searchSpace (d : ℕ) : (searchSpace d).length = 3 ^ (3 * d) * 2 ^ (3 * d) := by
  rw [searchSpace,
    length_flatMap_const (c := (triples (2 ^ d)).length) fun x _ => List.length_map _,
    length_triples, length_triples]
  ring

/-- The six points `x₁, x₂, x₃ ∈ D` and `y₁, y₂, y₃ ∈ M/2M` of `z` in the combined domain. -/
def zPoints (z : (Fin 3 → Fin (3 ^ d)) × (Fin 3 → Fin (2 ^ d))) :
    List (Fin (3 ^ d + (3 ^ d + 2 ^ d))) :=
  [dPt (z.1 0), dPt (z.1 1), dPt (z.1 2), mPt (z.2 0), mPt (z.2 1), mPt (z.2 2)]

/-- **The search** of Lemma 9 ("Search the `3^{3d} 2^{3d}` elements `z ∈ D³ × (M/2M)³` by stabilizer
tests until `R_z = 1`"): the first `z` passing `stabTest`, if any. -/
def radicalPoint? (O : MembershipOracle) (Rg : List (GL (Fin d) ℤ)) :
    Option ((Fin 3 → Fin (3 ^ d)) × (Fin 3 → Fin (2 ^ d))) :=
  (searchSpace d).find? fun z => stabTest O Rg (zPoints z)

/-- A returned point passes the stabilizer test. -/
theorem stabTest_of_radicalPoint?_eq_some {O : MembershipOracle} {Rg : List (GL (Fin d) ℤ)}
    {z : (Fin 3 → Fin (3 ^ d)) × (Fin 3 → Fin (2 ^ d))} (h : radicalPoint? O Rg = some z) :
    stabTest O Rg (zPoints z) = true :=
  List.find?_some (p := fun z => stabTest O Rg (zPoints z)) (l := searchSpace d) h

end Search

/-! ### Existence of a passing point (from [HM16]) -/

section Existence

variable {d : ℕ}

/-- Invariance under the reductions of the generators `Rg` is invariance under the representation
of `R = ⟨Rg⟩` on `(ℤ/3)^d` used in `Groups/RadicalBase.lean`. -/
theorem isInvariant_iff_forall_le_comap (Rg : List (GL (Fin d) ℤ))
    (X : Submodule (ZMod 3) (Fin d → ZMod 3)) :
    Socle.IsInvariant {A | A ∈ Socle.mod3List Rg} X ↔
      ∀ g : closureList Rg, X ≤ X.comap (glRep (reductionGL (closureList Rg) 3) g) := by
  constructor
  · intro hX g v hv
    rw [Submodule.mem_comap, glRep_apply, reductionGL_val]
    exact Socle.preservesInvariants_mod3_of_mem_closure Rg g.2 X hX v hv
  · intro h A hA v hv
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hA
    have h' := h ⟨s, Subgroup.subset_closure hs⟩ hv
    rwa [Submodule.mem_comap, glRep_apply, reductionGL_val] at h'

/-- The simple layers of `SocleFiltration.lean` are the minimal invariant subspaces of
`Groups/RadicalBase.lean`. -/
theorem isMinimalInvariantOver_iff_isSimpleOver (Rg : List (GL (Fin d) ℤ))
    (B U : Submodule (ZMod 3) (Fin d → ZMod 3)) :
    IsMinimalInvariantOver (glRep (reductionGL (closureList Rg) 3)) B U ↔
      Socle.IsSimpleOver {A | A ∈ Socle.mod3List Rg} B U := by
  unfold IsMinimalInvariantOver Socle.IsSimpleOver
  rw [isInvariant_iff_forall_le_comap]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun X => ?_
  rw [isInvariant_iff_forall_le_comap]

/-- **The computed filtration is the socle series**: each step of `Socle.socleFiltration` is the
socle over the previous one in the sense of `IsSocleOver`. -/
theorem isSocleOver_socleFiltration (Rg : List (GL (Fin d) ℤ)) (j : ℕ) :
    IsSocleOver (glRep (reductionGL (closureList Rg) 3))
      (Socle.socleFiltration {A | A ∈ Socle.mod3List Rg} j)
      (Socle.socleFiltration {A | A ∈ Socle.mod3List Rg} (j + 1)) := by
  rw [IsSocleOver, Socle.socleFiltration_succ, Socle.socleOver]
  congr 1
  apply le_antisymm
  · exact sSup_le fun U hU =>
      le_iSup_of_le ⟨U, (isMinimalInvariantOver_iff_isSimpleOver Rg _ U).2 hU⟩ le_rfl
  · exact iSup_le fun U => le_sSup ((isMinimalInvariantOver_iff_isSimpleOver Rg _ U.1).1 U.2)

/-- The coordinates in `D` (adapted basis, block by block) of representatives `x j ∈ W_{j+1}` of
classes in `W_{j+1}/W_j`: coordinate `k` is the `k`-th adapted coordinate of `x (block k)`. -/
def gradedCoords (gens : List (Matrix (Fin d) (Fin d) (ZMod 3))) (x : Fin d → Fin d → ZMod 3) :
    Fin d → ZMod 3 :=
  fun k => (Socle.basisInv gens *ᵥ x ⟨Socle.blockIdx gens k, Socle.blockIdx_lt k⟩) k

/-- **The graded action computes the action on the graded pieces**: if a filtration-preserving `g`
fixes the graded coordinates of representatives `x j ∈ W_{j+1}`, then `g x_j - x_j ∈ W_j` for
every `j`. -/
theorem sub_mem_socleFiltration_of_gradedMat {gens : List (Matrix (Fin d) (Fin d) (ZMod 3))}
    {g : Matrix (Fin d) (Fin d) (ZMod 3)} (hg : Socle.PreservesFiltration {A | A ∈ gens} g)
    {x : Fin d → Fin d → ZMod 3}
    (hx : ∀ j : Fin d, x j ∈ Socle.socleFiltration {A | A ∈ gens} ((j : ℕ) + 1))
    (h : Socle.gradedMat gens g *ᵥ gradedCoords gens x = gradedCoords gens x) (j : Fin d) :
    g *ᵥ x j - x j ∈ Socle.socleFiltration {A | A ∈ gens} j := by
  rw [Socle.mem_socleFiltration_iff]
  intro k hk
  have hT := (Socle.preservesFiltration_iff g).1 hg
  have hc : ∀ l, (j : ℕ) + 1 ≤ Socle.blockIdx gens l → (Socle.basisInv gens *ᵥ x j) l = 0 :=
    (Socle.mem_socleFiltration_iff _ _).1 (hx j)
  rw [mulVec_sub, Socle.basisInv_mulVec_mulVec, Pi.sub_apply, sub_eq_zero]
  set c := Socle.basisInv gens *ᵥ x j
  set T := Socle.inBasis gens g
  rcases Nat.lt_or_ge (j : ℕ) (Socle.blockIdx gens k) with hjk | hjk
  · rw [hc k hjk]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (j : ℕ) + 1 ≤ Socle.blockIdx gens l
    · rw [hc l hl, mul_zero]
    · rw [hT k l (by omega), zero_mul]
  · have hkj : Socle.blockIdx gens k = j := le_antisymm hjk hk
    have hgc : ∀ l, Socle.blockIdx gens l = Socle.blockIdx gens k →
        gradedCoords gens x l = c l := by
      intro l hl
      have hxl : x ⟨Socle.blockIdx gens l, Socle.blockIdx_lt l⟩ = x j :=
        congrArg x (Fin.ext (hl.trans hkj))
      simp only [gradedCoords]
      rw [hxl]
    have hk' := congrFun h k
    rw [← hgc k rfl, ← hk']
    simp only [mulVec, dotProduct, Socle.gradedMat, Socle.blockDiag, Matrix.of_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : Socle.blockIdx gens k = Socle.blockIdx gens l
    · rw [ite_eq_left hl, hgc l hl.symm]
    · rw [ite_eq_right hl, zero_mul]
      rcases Nat.lt_or_gt_of_ne hl with hlt | hgt
      · rw [hc l (by omega), mul_zero]
      · rw [hT k l hgt, zero_mul]

/-- **Lemma 9, existence of `z`** (from [HM16, Thm. 1.1], `HalasiMaroti`): for a solvable group
`R = ⟨Rg⟩` of `Q`-isometries, some `z ∈ D³ × (M/2M)³` passes the stabilizer test, i.e. `R_z = 1`
in the combined action. -/
theorem exists_stabTest_eq_true (hHM : HalasiMaroti) (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {Rg : List (GL (Fin d) ℤ)}
    (hRQ : ∀ r ∈ Rg, IsQIsometry Q r) [Group.IsSolvable (closureList Rg)] :
    ∃ z ∈ searchSpace d, stabTest O Rg (zPoints z) = true := by
  have hRaut : closureList Rg ≤ aut Q := closure_le_aut hRQ
  have : Finite (aut Q) := finite_aut hQ
  have : Finite (closureList Rg) :=
    Finite.of_injective _ (Subgroup.inclusion_injective hRaut)
  obtain ⟨x, y, hx, hxy⟩ := exists_trivial_stabilizer_int hHM (closureList Rg)
    (Socle.socleFiltration {A | A ∈ Socle.mod3List Rg}) Socle.socleFiltration_zero
    (isSocleOver_socleFiltration Rg)
  refine ⟨(fun i => res3Equiv d (gradedCoords (Socle.mod3List Rg) (x i)), fun i => res2 d (y i)),
    mem_searchSpace _, (stabTest_iff O hQ hRQ _).2 fun r hr hfix =>
      hxy r hr (fun i j => ?_) fun i => ?_⟩
  · have hpt := hfix (dPt (res3Equiv d (gradedCoords (Socle.mod3List Rg) (x i))))
      (by fin_cases i <;> simp [zPoints])
    rw [combPerm_dPt, dPt_injective.eq_iff, gradedPerm_res3Equiv (Subgroup.le_normalizer hr),
      (res3Equiv d).injective.eq_iff] at hpt
    exact sub_mem_socleFiltration_of_gradedMat
      (Socle.preservesFiltration_mod3_of_mem_closure Rg hr) (hx i) hpt j
  · have hpt := hfix (mPt (res2 d (y i))) (by fin_cases i <;> simp [zPoints])
    rw [combPerm_mPt, mPt_injective.eq_iff, permOf2_apply_res2, (res2 d).injective.eq_iff] at hpt
    exact hpt

/-- **Lemma 9, the search succeeds** (from [HM16, Thm. 1.1]): for a solvable group `⟨Rg⟩` of
`Q`-isometries, `radicalPoint?` returns a point. -/
theorem isSome_radicalPoint? (hHM : HalasiMaroti) (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {Rg : List (GL (Fin d) ℤ)}
    (hRQ : ∀ r ∈ Rg, IsQIsometry Q r) [Group.IsSolvable (closureList Rg)] :
    (radicalPoint? O Rg).isSome = true :=
  List.find?_isSome.2 (exists_stabTest_eq_true hHM O hQ hRQ)

end Existence

/-! ### The subgroup `H = G_z` and the transversal -/

section Transversal

variable {Γ : Type*} [Group Γ] {N : ℕ}

/-- **Generators of the pointwise stabilizer `G_{pts}`** for an action `f` of `G = ⟨S⟩` on `Fin N`:
`pstab` on the images of `S`, with the programs evaluated on `S`. -/
def stabGensAt (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) : List Γ :=
  (PermGroup.pstab O (S.map f) pts).map fun x => SLP.eval S x.2

/-- **Correctness of `stabGensAt`**: for `f` multiplicative and injective on `⟨S⟩`, the computed
generators generate `{g ∈ ⟨S⟩ | f g fixes every point of pts}`. -/
theorem mem_closureList_stabGensAt_iff (O : MembershipOracle) (S : List Γ)
    (f : Γ → Equiv.Perm (Fin N))
    (hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S, f (x * y) = f x * f y)
    (hinj : Set.InjOn f (closureList S)) (pts : List (Fin N)) (g : Γ) :
    g ∈ closureList (stabGensAt O S f pts) ↔ g ∈ closureList S ∧ ∀ p ∈ pts, f g p = p := by
  have hT : Subgroup.closure {π | π ∈ ((PermGroup.pstab O (S.map f) pts).map Prod.snd).map
        (SLP.eval (S.map f))} =
      Subgroup.closure {π | π ∈ S.map f} ⊓
        ⨅ β ∈ pts, MulAction.stabilizer (Equiv.Perm (Fin N)) β := by
    have e : ((PermGroup.pstab O (S.map f) pts).map Prod.snd).map (SLP.eval (S.map f)) =
        (PermGroup.pstab O (S.map f) pts).map Prod.fst := by
      rw [List.map_map]
      exact List.map_congr_left fun z hz => PermGroup.eval_pstab O _ _ z hz
    rw [e, PermGroup.closure_pstab]
  have hmap : stabGensAt O S f pts =
      ((PermGroup.pstab O (S.map f) pts).map Prod.snd).map (SLP.eval S) := by
    rw [stabGensAt, List.map_map]
    rfl
  rw [hmap, mem_closure_lift_iff_of_map_mul f S hf hinj _ _ hT g, PermGroup.mem_iInf_stabilizer]

/-- **Coset representatives along a stabilizer chain**, as programs over `Sc`: for the points
already fixed (`done`) and the remaining points `p :: rest`, the products `t · t'` with `t` from the
orbit transversal of `p` under the pointwise stabilizer of `done` and `t'` a representative for the
remaining points (the empty program when no point remains). -/
def cosetProgs (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin N))) :
    List (Fin N) → List (Fin N) → List SLP
  | _, [] => [[]]
  | done, p :: rest =>
    let K := PermGroup.pstab O Sc done
    let tail := cosetProgs O Sc (done ++ [p]) rest
    (PermGroup.orbitTransversal (K.map Prod.fst) p).flatMap fun x =>
      tail.map fun q => SLP.mul (SLP.subst (K.map Prod.snd) x.2) q

/-- **The left transversal** of `G_{pts}` in `G = ⟨S⟩` (Lemma 9: "the representatives from the
orbit traversal"): the programs of `cosetProgs` evaluated on `S`. -/
def cosetReps (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (pts : List (Fin N)) : List Γ :=
  (cosetProgs O (S.map f) [] pts).map (SLP.eval S)

/-- `f` of the value on `S` of a program substituted at the chain level for `done` is the value of
the program on the generators of the pointwise stabilizer of `done`. -/
theorem map_eval_subst_pstab (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S, f (x * y) = f x * f y)
    (done : List (Fin N)) (q : SLP) :
    f (SLP.eval S (SLP.subst ((PermGroup.pstab O (S.map f) done).map Prod.snd) q)) =
      SLP.eval ((PermGroup.pstab O (S.map f) done).map Prod.fst) q := by
  rw [← SLP.eval_map_of_map_mul (closureList S) f hf S (fun s hs => Subgroup.subset_closure hs),
    SLP.eval_subst, List.map_map]
  congr 1
  exact List.map_congr_left fun y hy => PermGroup.eval_pstab O _ _ y hy

/-- Elements of the group generated by the output of `pstab` fix the given points. -/
theorem apply_eq_of_mem_closure_pstab (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin N)))
    (done : List (Fin N)) {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ Subgroup.closure {x | x ∈ (PermGroup.pstab O Sc done).map Prod.fst}) :
    ∀ q ∈ done, σ q = q := by
  rw [PermGroup.closure_pstab] at hσ
  exact PermGroup.mem_iInf_stabilizer.1 (Subgroup.mem_inf.1 hσ).2

/-- An orbit representative at the chain level for `done`, evaluated on `S`, fixes `done` and maps
`p` to its orbit point. -/
theorem map_eval_subst_orbit (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S, f (x * y) = f x * f y)
    (done : List (Fin N)) (p : Fin N) {x : Fin N × SLP}
    (hx : x ∈ PermGroup.orbitTransversal ((PermGroup.pstab O (S.map f) done).map Prod.fst) p) :
    (∀ q ∈ done,
      f (SLP.eval S (SLP.subst ((PermGroup.pstab O (S.map f) done).map Prod.snd) x.2)) q = q) ∧
      f (SLP.eval S (SLP.subst ((PermGroup.pstab O (S.map f) done).map Prod.snd) x.2)) p =
        x.1 := by
  rw [map_eval_subst_pstab O S f hf]
  exact ⟨apply_eq_of_mem_closure_pstab O _ done (SLP.eval_mem_closure _ _),
    PermGroup.eval_orbitTransversal _ _ x hx⟩

/-- **Every element is a representative times a stabilizer element.** For `f` multiplicative on
`G = ⟨S⟩` and `g ∈ G` fixing the points `done`, some program `t` of `cosetProgs` gives
`g = t · h` with `h ∈ G` fixing `done ++ rest`. -/
theorem exists_mem_cosetProgs (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S, f (x * y) = f x * f y) :
    ∀ (rest done : List (Fin N)) (g : Γ), g ∈ closureList S → (∀ q ∈ done, f g q = q) →
      ∃ t ∈ cosetProgs O (S.map f) done rest, ∃ h ∈ closureList S,
        (∀ q ∈ done ++ rest, f h q = q) ∧ g = SLP.eval S t * h := by
  intro rest
  induction rest with
  | nil =>
    intro done g hg hdone
    refine ⟨[], by simp [cosetProgs], g, hg, by simpa using hdone, by simp⟩
  | cons p rest ih =>
    intro done g hg hdone
    have hfg : f g ∈
        Subgroup.closure {x | x ∈ (PermGroup.pstab O (S.map f) done).map Prod.fst} := by
      rw [PermGroup.closure_pstab]
      exact Subgroup.mem_inf.2 ⟨(mem_closureList_map_iff hf le_rfl).2 ⟨g, hg, rfl⟩,
        PermGroup.mem_iInf_stabilizer.2 hdone⟩
    have horb : f g p ∈ (PermGroup.orbitTransversal
        ((PermGroup.pstab O (S.map f) done).map Prod.fst) p).map Prod.fst := by
      rw [PermGroup.mem_orbitTransversal_iff]
      exact MulAction.mem_orbit_iff.2 ⟨⟨f g, hfg⟩, rfl⟩
    obtain ⟨x, hx, hxp⟩ := List.mem_map.1 horb
    obtain ⟨htdone, htp⟩ := map_eval_subst_orbit O S f hf done p hx
    set tm := SLP.eval S (SLP.subst ((PermGroup.pstab O (S.map f) done).map Prod.snd) x.2)
      with htmdef
    have htm : tm ∈ closureList S := SLP.eval_mem_closure S _
    have hg' : tm⁻¹ * g ∈ closureList S := Subgroup.mul_mem _ (Subgroup.inv_mem _ htm) hg
    have hfg' : f (tm⁻¹ * g) = (f tm)⁻¹ * f g := by
      rw [hf _ (Subgroup.inv_mem _ htm) _ hg, map_inv_of_mulOn hf htm]
    have hdone' : ∀ q ∈ done ++ [p], f (tm⁻¹ * g) q = q := by
      intro q hq
      rw [hfg', Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
      rcases List.mem_append.1 hq with hq | hq
      · rw [hdone q hq, htdone q hq]
      · rw [List.mem_singleton.1 hq, htp, hxp]
    obtain ⟨t', ht', h, hh, hhfix, heq⟩ := ih (done ++ [p]) (tm⁻¹ * g) hg' hdone'
    refine ⟨SLP.mul (SLP.subst ((PermGroup.pstab O (S.map f) done).map Prod.snd) x.2) t', ?_, h,
      hh, ?_, ?_⟩
    · simp only [cosetProgs, List.mem_flatMap, List.mem_map]
      exact ⟨x, hx, t', ht', rfl⟩
    · rwa [List.append_assoc, List.singleton_append] at hhfix
    · rw [SLP.eval_mul, ← htmdef, mul_assoc, ← heq, mul_inv_cancel_left]

/-- Every representative at the chain level for `done` fixes the points of `done`. -/
theorem apply_eval_eq_of_mem_cosetProgs (O : MembershipOracle) (S : List Γ)
    (f : Γ → Equiv.Perm (Fin N))
    (hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S, f (x * y) = f x * f y) :
    ∀ (rest done : List (Fin N)) (t : SLP), t ∈ cosetProgs O (S.map f) done rest →
      ∀ q ∈ done, f (SLP.eval S t) q = q := by
  intro rest
  induction rest with
  | nil =>
    intro done t ht q _
    simp only [cosetProgs, List.mem_singleton] at ht
    rw [ht, SLP.eval_nil, map_one_of_mulOn hf, Equiv.Perm.one_apply]
  | cons p rest ih =>
    intro done t ht q hq
    simp only [cosetProgs, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x, hx, s, hs, rfl⟩ := ht
    rw [SLP.eval_mul, hf _ (SLP.eval_mem_closure _ _) _ (SLP.eval_mem_closure _ _),
      Equiv.Perm.mul_apply, ih (done ++ [p]) s hs q (List.mem_append_left _ hq)]
    exact (map_eval_subst_orbit O S f hf done p hx).1 q hq

/-- **The representatives lie in distinct cosets**: if `t⁻¹ t'` fixes the remaining points for two
programs `t, t'` of `cosetProgs`, then `t = t'`. -/
theorem eq_of_mem_cosetProgs (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S, f (x * y) = f x * f y) :
    ∀ (rest done : List (Fin N)) (t t' : SLP), t ∈ cosetProgs O (S.map f) done rest →
      t' ∈ cosetProgs O (S.map f) done rest →
      (∀ q ∈ rest, f ((SLP.eval S t)⁻¹ * SLP.eval S t') q = q) → t = t' := by
  intro rest
  induction rest with
  | nil =>
    intro done t t' ht ht' _
    simp only [cosetProgs, List.mem_singleton] at ht ht'
    rw [ht, ht']
  | cons p rest ih =>
    intro done t t' ht ht' hfix
    simp only [cosetProgs, List.mem_flatMap, List.mem_map] at ht ht'
    obtain ⟨x, hx, s, hs, rfl⟩ := ht
    obtain ⟨x', hx', s', hs', rfl⟩ := ht'
    have hmem : ∀ u : SLP, SLP.eval S u ∈ closureList S := fun u => SLP.eval_mem_closure S u
    have hval : ∀ (y : Fin N × SLP) (u : SLP), f (SLP.eval S u) p = p →
        f (SLP.eval S (SLP.mul
          (SLP.subst ((PermGroup.pstab O (S.map f) done).map Prod.snd) y.2) u)) p =
        f (SLP.eval S (SLP.subst ((PermGroup.pstab O (S.map f) done).map Prod.snd) y.2)) p := by
      intro y u hu
      rw [SLP.eval_mul, hf _ (hmem _) _ (hmem _), Equiv.Perm.mul_apply, hu]
    have hsp := apply_eval_eq_of_mem_cosetProgs O S f hf rest (done ++ [p]) s hs p (by simp)
    have hsp' := apply_eval_eq_of_mem_cosetProgs O S f hf rest (done ++ [p]) s' hs' p (by simp)
    have hp := hfix p List.mem_cons_self
    rw [hf _ (Subgroup.inv_mem _ (hmem _)) _ (hmem _), map_inv_of_mulOn hf (hmem _),
      Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hval x' s' hsp', hval x s hsp,
      (map_eval_subst_orbit O S f hf done p hx).2,
      (map_eval_subst_orbit O S f hf done p hx').2] at hp
    have hxx : x = x' :=
      List.inj_on_of_nodup_map (PermGroup.nodup_orbitTransversal _ p) hx hx' hp.symm
    subst hxx
    have hss : s = s' := by
      refine ih (done ++ [p]) s s' hs hs' fun q hq => ?_
      have h1 := hfix q (List.mem_cons_of_mem _ hq)
      rwa [SLP.eval_mul, SLP.eval_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h1
    rw [hss]

/-- **Every element is a representative times a stabilizer element**, for `cosetReps`. -/
theorem exists_mem_cosetReps (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S, f (x * y) = f x * f y)
    (pts : List (Fin N)) {g : Γ} (hg : g ∈ closureList S) :
    ∃ t ∈ cosetReps O S f pts, ∃ h ∈ closureList S, (∀ q ∈ pts, f h q = q) ∧ g = t * h := by
  obtain ⟨t, ht, h, hh, hfix, rfl⟩ :=
    exists_mem_cosetProgs O S f hf pts [] g hg (by simp)
  exact ⟨SLP.eval S t, List.mem_map_of_mem ht, h, hh, by simpa using hfix, rfl⟩

/-- **The representatives lie in distinct cosets**, for `cosetReps`: if `t⁻¹ t'` fixes the points,
then `t = t'`. -/
theorem eq_of_mem_cosetReps (O : MembershipOracle) (S : List Γ) (f : Γ → Equiv.Perm (Fin N))
    (hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S, f (x * y) = f x * f y)
    (pts : List (Fin N)) {t t' : Γ} (ht : t ∈ cosetReps O S f pts)
    (ht' : t' ∈ cosetReps O S f pts) (hfix : ∀ q ∈ pts, f (t⁻¹ * t') q = q) : t = t' := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht'
  rw [eq_of_mem_cosetProgs O S f hf pts [] u u' hu hu' hfix]

/-- The representatives lie in `G = ⟨S⟩`. -/
theorem mem_closureList_of_mem_cosetReps (O : MembershipOracle) (S : List Γ)
    (f : Γ → Equiv.Perm (Fin N)) (pts : List (Fin N)) {t : Γ} (ht : t ∈ cosetReps O S f pts) :
    t ∈ closureList S := by
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
  exact SLP.eval_mem_closure S u

/-- **A list covering the left cosets bounds the index**: if every `g ∈ G` is `t h` with `t` from
`T ⊆ G` and `h ∈ H`, then `[G : G ∩ H] ≤ |T|`. -/
theorem relIndex_le_length {G H : Subgroup Γ} (T : List Γ) (hT : ∀ t ∈ T, t ∈ G)
    (hcov : ∀ g ∈ G, ∃ t ∈ T, ∃ h ∈ H, g = t * h) : H.relIndex G ≤ T.length := by
  rw [Subgroup.relIndex, Subgroup.index]
  let e : Fin T.length → G ⧸ H.subgroupOf G := fun i =>
    QuotientGroup.mk ⟨T[i], hT _ (List.getElem_mem i.2)⟩
  have he : Function.Surjective e := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨t, ht, h, hh, hgth⟩ := hcov g g.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    refine ⟨⟨i, hi⟩, ?_⟩
    show (QuotientGroup.mk _ : G ⧸ H.subgroupOf G) = QuotientGroup.mk g
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, hgth]
    show (T[i])⁻¹ * (T[i] * h) ∈ H
    rw [inv_mul_cancel_left]
    exact hh
  calc Nat.card (G ⧸ H.subgroupOf G) ≤ Nat.card (Fin T.length) :=
        Nat.card_le_card_of_surjective e he
    _ = T.length := Nat.card_fin _

/-- **Orbits stay in invariant blocks**: if `⟨L⟩ ≤ ⟨Sc⟩` and the generators `Sc` map a set `B` of
points into itself, the orbit transversal of a point of `B` under `⟨L⟩` has at most `|B|`
entries. -/
theorem length_orbitTransversal_le_card {L Sc : List (Equiv.Perm (Fin N))}
    (hL : Subgroup.closure {x | x ∈ L} ≤ Subgroup.closure {x | x ∈ Sc}) {B : Finset (Fin N)}
    (hB : ∀ s ∈ Sc, ∀ q ∈ B, s q ∈ B) {p : Fin N} (hp : p ∈ B) :
    (PermGroup.orbitTransversal L p).length ≤ B.card := by
  have hsub : ((PermGroup.orbitTransversal L p).map Prod.fst).toFinset ⊆ B := by
    intro q hq
    rw [List.mem_toFinset, PermGroup.mem_orbitTransversal_iff] at hq
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.1 hq
    exact PermGroup.mem_of_closed (X := (B : Set (Fin N))) hB (hL σ.2) p hp
  calc (PermGroup.orbitTransversal L p).length
      = ((PermGroup.orbitTransversal L p).map Prod.fst).toFinset.card := by
        rw [List.toFinset_card_of_nodup (PermGroup.nodup_orbitTransversal L p), List.length_map]
    _ ≤ B.card := Finset.card_le_card hsub

/-- **The orbit sizes multiply**: if each point `pᵢ` lies in a set `Bᵢ` of at most `cᵢ` points
mapped into itself by the generators `Sc`, then `cosetProgs` has at most `∏ cᵢ` entries. -/
theorem length_cosetProgs_le (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin N)))
    (pts : List (Fin N)) (cs : List ℕ)
    (h : List.Forall₂ (fun p c => ∃ B : Finset (Fin N), p ∈ B ∧ B.card ≤ c ∧
      ∀ s ∈ Sc, ∀ q ∈ B, s q ∈ B) pts cs) :
    ∀ done, (cosetProgs O Sc done pts).length ≤ cs.prod := by
  induction h with
  | nil => intro done; simp [cosetProgs]
  | cons hpc _ ih =>
    intro done
    obtain ⟨B, hpB, hBc, hB⟩ := hpc
    simp only [cosetProgs, List.prod_cons]
    rw [length_flatMap_const fun x _ => List.length_map _]
    have hL : Subgroup.closure {x | x ∈ (PermGroup.pstab O Sc done).map Prod.fst} ≤
        Subgroup.closure {x | x ∈ Sc} := by
      rw [PermGroup.closure_pstab]
      exact inf_le_left
    exact Nat.mul_le_mul ((length_orbitTransversal_le_card hL hB hpB).trans hBc) (ih _)

end Transversal

/-! ### Lemma 9 -/

section Main

variable {d : ℕ}

/-- **The transversal bound** (Lemma 9: "`[G : H] = |Gz| ≤ 3^{3d} 2^{3d}`"): for any point `z`, the
representatives along the chain through the six points of `z` number at most `3^{3d} 2^{3d}`
(orbits of points of `D` have at most `3^d` points, those of points of `M/2M` at most `2^d`). -/
theorem length_cosetReps_zPoints_le (O : MembershipOracle) (S Rg : List (GL (Fin d) ℤ))
    (z : (Fin 3 → Fin (3 ^ d)) × (Fin 3 → Fin (2 ^ d))) :
    (cosetReps O S (combPerm Rg) (zPoints z)).length ≤ 3 ^ (3 * d) * 2 ^ (3 * d) := by
  rw [cosetReps, List.length_map]
  have hD : ∀ a : Fin (3 ^ d), ∃ B : Finset (Fin (3 ^ d + (3 ^ d + 2 ^ d))), dPt a ∈ B ∧
      B.card ≤ 3 ^ d ∧ ∀ s ∈ S.map (combPerm Rg), ∀ q ∈ B, s q ∈ B := fun a =>
    ⟨dBlock d, mem_dBlock a, (card_dBlock d).le, fun s hs q hq => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hs
      exact combPerm_mem_dBlock Rg g hq⟩
  have hM : ∀ b : Fin (2 ^ d), ∃ B : Finset (Fin (3 ^ d + (3 ^ d + 2 ^ d))), mPt b ∈ B ∧
      B.card ≤ 2 ^ d ∧ ∀ s ∈ S.map (combPerm Rg), ∀ q ∈ B, s q ∈ B := fun b =>
    ⟨mBlock d, mem_mBlock b, (card_mBlock d).le, fun s hs q hq => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hs
      exact combPerm_mem_mBlock Rg g hq⟩
  have h := length_cosetProgs_le O (S.map (combPerm Rg)) (zPoints z)
    [3 ^ d, 3 ^ d, 3 ^ d, 2 ^ d, 2 ^ d, 2 ^ d]
    (.cons (hD _) (.cons (hD _) (.cons (hD _) (.cons (hM _) (.cons (hM _) (.cons (hM _) .nil))))))
    []
  calc _ ≤ _ := h
    _ = 3 ^ (3 * d) * 2 ^ (3 * d) := by
      simp only [List.prod_cons, List.prod_nil]
      ring

/-- **Lemma 9** (*Removing the solvable radical*). From generators `S` of `G`: the solvable radical
`R` (`radicalGens`), the first `z ∈ D³ × (M/2M)³` with `R_z = 1` (`radicalPoint?`), and then
generators of `H = G_z` and a left transversal of `G/H` (products of the successive orbit
transversals). The result is `none` only if no `z` passes, which [HM16] excludes
(`isSome_removeRadical`). -/
def removeRadical (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (S : List (GL (Fin d) ℤ)) : Option (List (GL (Fin d) ℤ) × List (GL (Fin d) ℤ)) :=
  let Rg := radicalGens O P16 S
  (radicalPoint? O Rg).map fun z =>
    (stabGensAt O S (combPerm Rg) (zPoints z), cosetReps O S (combPerm Rg) (zPoints z))

/-- **Lemma 9, the search succeeds** (assuming [HM16, Thm. 1.1]): `removeRadical` returns a
result. -/
theorem isSome_removeRadical (hHM : HalasiMaroti) (O : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    (removeRadical O P16 S).isSome = true := by
  have := isSolvable_radicalGens O P16 hQ hS
  rw [removeRadical, Option.isSome_map]
  exact isSome_radicalPoint? hHM O hQ fun r hr => isQIsometry_of_mem_radicalGens hS hr

/-- **Lemma 9** (*Removing the solvable radical*), the output. If `removeRadical O P16 S` returns
`(H, T)` for `Q`-isometries `S` of a positive definite `Q`, then, with `G = ⟨S⟩` and `R` the
computed solvable radical (`isSolvableRadicalMod_radicalGens`): `⟨H⟩ ≤ G`; `⟨H⟩ ∩ R = 1`; `T ⊆ G`;
every `g ∈ G` is `t h` with `t ∈ T` and `h ∈ ⟨H⟩`; distinct cosets: `t⁻¹ t' ∈ ⟨H⟩` for `t, t' ∈ T`
forces `t = t'` (so `T` is a left transversal of `G/⟨H⟩`); and `|T| ≤ 3^{3d} 2^{3d}`. -/
theorem removeRadical_spec (O : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) {Hg T : List (GL (Fin d) ℤ)}
    (h : removeRadical O P16 S = some (Hg, T)) :
    closureList Hg ≤ closureList S ∧
      (∀ g ∈ closureList Hg, g ∈ closureList (radicalGens O P16 S) → g = 1) ∧
      (∀ t ∈ T, t ∈ closureList S) ∧
      (∀ g ∈ closureList S, ∃ t ∈ T, ∃ h ∈ closureList Hg, g = t * h) ∧
      (∀ t ∈ T, ∀ t' ∈ T, t⁻¹ * t' ∈ closureList Hg → t = t') ∧
      T.length ≤ 3 ^ (3 * d) * 2 ^ (3 * d) := by
  rw [removeRadical] at h
  obtain ⟨z, hz, hHT⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hHT
  obtain ⟨rfl, rfl⟩ := hHT
  have hf : ∀ x ∈ closureList S, ∀ y ∈ closureList S,
      combPerm (radicalGens O P16 S) (x * y) =
        combPerm (radicalGens O P16 S) x * combPerm (radicalGens O P16 S) y :=
    fun _ hx _ hy => combPerm_radicalGens_mul O P16 hQ hS hx hy
  have hinj : Set.InjOn (combPerm (radicalGens O P16 S)) (closureList S) :=
    (combPerm_injOn hQ _).mono fun g hg => closure_le_aut hS hg
  have hmem := mem_closureList_stabGensAt_iff O S _ hf hinj (zPoints z)
  refine ⟨fun g hg => ((hmem g).1 hg).1, fun g hg hgR => ?_,
    fun t ht => mem_closureList_of_mem_cosetReps O S _ _ ht, fun g hg => ?_,
    fun t ht t' ht' htt' => eq_of_mem_cosetReps O S _ hf _ ht ht' ((hmem _).1 htt').2,
    length_cosetReps_zPoints_le O S _ z⟩
  · exact (stabTest_iff O hQ (fun r hr => isQIsometry_of_mem_radicalGens hS hr) _).1
      (stabTest_of_radicalPoint?_eq_some hz) g hgR ((hmem g).1 hg).2
  · obtain ⟨t, ht, h, hh, hfix, rfl⟩ := exists_mem_cosetReps O S _ hf (zPoints z) hg
    exact ⟨t, ht, h, (hmem h).2 ⟨hh, hfix⟩, rfl⟩

/-- **Lemma 9, `H ∩ R = 1`** for the solvable radical `R` of `G = ⟨S⟩` (any subgroup with
`IsSolvableRadicalMod ⊥ G R`; it is unique). -/
theorem inf_eq_bot_of_removeRadical_eq_some (O : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) {Hg T : List (GL (Fin d) ℤ)}
    (h : removeRadical O P16 S = some (Hg, T)) {R : Subgroup (GL (Fin d) ℤ)}
    (hR : IsSolvableRadicalMod ⊥ (closureList S) R) : closureList Hg ⊓ R = ⊥ := by
  rw [IsSolvableRadicalMod.unique hR (isSolvableRadicalMod_radicalGens O P16 hQ hS), eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  exact (removeRadical_spec O P16 hQ hS h).2.1 g (Subgroup.mem_inf.1 hg).1
    (Subgroup.mem_inf.1 hg).2

/-- **Lemma 9, `[G : H] ≤ 3^{3d} 2^{3d}`**: the index of `⟨H⟩` in `G = ⟨S⟩` (`relIndex`, the index
of `⟨H⟩ ∩ G = ⟨H⟩` in `G`). -/
theorem relIndex_le_of_removeRadical_eq_some (O : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) {Hg T : List (GL (Fin d) ℤ)}
    (h : removeRadical O P16 S = some (Hg, T)) :
    (closureList Hg).relIndex (closureList S) ≤ 3 ^ (3 * d) * 2 ^ (3 * d) := by
  obtain ⟨-, -, hT, hcov, -, hlen⟩ := removeRadical_spec O P16 hQ hS h
  exact (relIndex_le_length T hT hcov).trans hlen

/-- **Lemma 9** (*Removing the solvable radical*), assuming [HM16, Thm. 1.1] (`HalasiMaroti`).
For `Q`-isometries `S` of a positive definite `Q`, with `G = ⟨S⟩` and `R` the solvable radical of
`G` computed by `radicalGens` (`isSolvableRadicalMod_radicalGens`), `removeRadical` returns
generators `H` and a list `T` with: `⟨H⟩ ≤ G`, `⟨H⟩ ∩ R = 1`, `T` a left transversal of `G/⟨H⟩`
(`T ⊆ G`, every `g ∈ G` is `t h` with `t ∈ T`, `h ∈ ⟨H⟩`, and distinct elements of `T` lie in
distinct cosets), `|T| ≤ 3^{3d} 2^{3d}` and `[G : ⟨H⟩] ≤ 3^{3d} 2^{3d}`. -/
theorem exists_removeRadical_eq_some (hHM : HalasiMaroti) (O : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    ∃ Hg T : List (GL (Fin d) ℤ), removeRadical O P16 S = some (Hg, T) ∧
      closureList Hg ≤ closureList S ∧
      closureList Hg ⊓ closureList (radicalGens O P16 S) = ⊥ ∧
      (∀ t ∈ T, t ∈ closureList S) ∧
      (∀ g ∈ closureList S, ∃ t ∈ T, ∃ h ∈ closureList Hg, g = t * h) ∧
      (∀ t ∈ T, ∀ t' ∈ T, t⁻¹ * t' ∈ closureList Hg → t = t') ∧
      T.length ≤ 3 ^ (3 * d) * 2 ^ (3 * d) ∧
      (closureList Hg).relIndex (closureList S) ≤ 3 ^ (3 * d) * 2 ^ (3 * d) := by
  obtain ⟨⟨Hg, T⟩, hHT⟩ := Option.isSome_iff_exists.1 (isSome_removeRadical hHM O P16 hQ hS)
  obtain ⟨hle, -, hT, hcov, huniq, hlen⟩ := removeRadical_spec O P16 hQ hS hHT
  exact ⟨Hg, T, hHT, hle,
    inf_eq_bot_of_removeRadical_eq_some O P16 hQ hS hHT
      (isSolvableRadicalMod_radicalGens O P16 hQ hS),
    hT, hcov, huniq, hlen, relIndex_le_of_removeRadical_eq_some O P16 hQ hS hHT⟩

end Main

end SingleExponentialLIP.Algorithm.RadicalRemoval
