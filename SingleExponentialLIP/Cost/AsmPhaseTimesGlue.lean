import SingleExponentialLIP.WordRAM.CostMono4
import SingleExponentialLIP.Cost.PolyB.Step5
import SingleExponentialLIP.Final

/-!
# Lemma 18 on the word RAM: the gluing of arbitrary bounded pieces (Level F)

The leaf phase of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2; `AsmPhaseW.CandW`) glues, for
every label map of an instance with label dimension at most one, the pieces of the instance by
Lemma 5 (`glueF`, on the word RAM `GlueW.GlueFoldW`). The phase bound `AsmPhaseTimeLe.leaf` is
stated for every instance meeting the bound predicates `AsmTabB`, so the pieces need not be correct
(`Step5Heights.PieceOK` fails in general) and the heights of the gluings cannot be derived from
Lemma 5's correctness as in `Cost/Step5Heights.lean`. This file proves the hypothesis
`Step5Bounds.GlueHts` of the gluing bound `Step5Bounds.glueFold_le` for ARBITRARY pieces of
bounded size and height, with the point filter `h.PF` of the final theorem (the guarded
Corollary 1). No numbered statement of the paper is proved here.

## The representative images

A gluing step (`glue2F`, `descendF`) sets the representative images of the glued coset to
`Σₖ glueCoords(B j)ₖ • a'(r k)` with `r = (extProd A c).image v`: a rational matrix of bounded
height (the coordinates of the integral basis `B` in the concatenated reference bases, and an
integral isometry `v`, both independent of the earlier steps) times the representative images of
the prefix `A` and of the piece `c`. The generic bound on the height of a sum of `d` rationals
(`ht_sum_le_of_le`) multiplies the height by `d` in every step, so it bounds the heights after the
`a` steps of a gluing of `a` pieces only by `(poly n)^a`, i.e. `2^{Θ(2^n)}` for `a = blockA n`,
which the paper does not allow. The actual growth is linear in `a`: this file tracks a common
denominator and a numerator bound of the whole family of representative entries (`GlueDN`); each
step multiplies the common denominator by the bounded denominators of the piece and of the
coordinates, and the numerators by bounded factors (`glueDN_append`, `glueDN_intComb`,
`glueDN_ratComb`), so both have `O(i)` bits after `i` steps (`glueRepStep`).

## Main definitions (namespace `WordRAM.AsmPhaseTimes`)

* `GlueDN R δ ν`: the entries of the family `R` have a common denominator of at most `2^δ` and
  numerators of absolute value at most `2^ν`.
* `GluePre`: the invariant of the prefix gluings (rank, reference basis, generators, `GlueDN` of
  the representative images).
* The bound functions `glueSrcHt`, `glueIsoHt`, `glueCoordHt`, `glueDescImgHt`, `glueDescHt`,
  `glueRepStep`, and the parameters of `GlueHts`: `glueRk n d = n + d`,
  `glueGensB n d m = m + 2 (n + d)²`, `glueHtB n n' a H d`, `glueMPB n d = 2 (n + d)²`,
  `glueBPB n n' a H d`; each monotone (`@[gcongr]`) and polynomial (`PolyB`, `@[fun_prop]`) in
  all its arguments.

## Main results

* `gluePF_run_some`, `gluePF_length_le`: an output of `h.PF` exists only under the guard
  (`pfGuard`); it is `(C.image v, gs)` for an integral isometry `v` and a strictly enlarging list
  `gs` of integral isometries of the positive definite `C.gram G`, of length at most `2 d²`
  (`coordFilterF_spec`).
* `glue_out_facts`, `glue_ht_descGen_le`: the point filter's outputs and the descended
  generators in one gluing step (Lemma 8's (20), Cramer).
* `gluePre_step`, `gluePre_prefix`: one gluing step, and the prefix gluings, by induction.
* **`glueHts_of_bounded`**: `GlueHts h.PF h.MO h.O G G' P P' C (glueRk n d) (glueGensB n d m)
  (glueHtB n n' a H d) (glueMPB n d) (glueBPB n n' a H d)` for at most `a` pieces of at most `a`
  points of height at most `H`, a positive definite metric of height at most `H`, and piece cosets
  with `CosetBd d m H`. The target points, the target metric and its definiteness play no role.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm

/-! ### Common denominators -/

/-- **A family of rational vectors with a common denominator**: `D ≤ 2^δ` divides every entry
(`R i j = z / D`), and the numerators have absolute value at most `2^ν`. -/
def GlueDN {d m : ℕ} (R : Fin d → Vec m) (δ ν : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ δ ∧ ∀ i j, ∃ z : ℤ, R i j = (z : ℚ) / D ∧ z.natAbs ≤ 2 ^ ν

/-- `GlueDN` is monotone in its bounds. -/
theorem GlueDN.mono {d m : ℕ} {R : Fin d → Vec m} {δ ν δ' ν' : ℕ} (h : GlueDN R δ ν)
    (hδ : δ ≤ δ') (hν : ν ≤ ν') : GlueDN R δ' ν' := by
  obtain ⟨D, hD, hDδ, hz⟩ := h
  refine ⟨D, hD, hDδ.trans (Nat.pow_le_pow_right (by norm_num) hδ), fun i j => ?_⟩
  obtain ⟨z, hzR, hzν⟩ := hz i j
  exact ⟨z, hzR, hzν.trans (Nat.pow_le_pow_right (by norm_num) hν)⟩

/-- **Heights from a common denominator**: every entry has height at most `max δ ν + 2`. -/
theorem GlueDN.ht_le {d m : ℕ} {R : Fin d → Vec m} {δ ν : ℕ} (h : GlueDN R δ ν) (i : Fin d)
    (j : Fin m) : ht (R i j) ≤ max δ ν + 2 := by
  obtain ⟨D, hD, hDδ, hz⟩ := h
  obtain ⟨z, hzR, hzν⟩ := hz i j
  rw [hzR]
  exact ht_intCast_div_natCast_le
    (hzν.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))) hD
    (hDδ.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))

/-- The empty family has the common denominator `1`. -/
theorem glueDN_zero {m : ℕ} (R : Fin 0 → Vec m) : GlueDN R 0 0 :=
  ⟨1, Nat.one_pos, le_rfl, fun i => i.elim0⟩

/-- **A common denominator from heights** (Lemma 1, `famDen`, `famRows`): a family of `d`
vectors of length `m` with entries of height at most `H` has a common denominator of at most
`d m H` bits and numerators of at most `(d m + 1) H` bits. -/
theorem glueDN_of_ht {d m : ℕ} {R : Fin d → Vec m} {H : ℕ} (hR : ∀ i j, ht (R i j) ≤ H) :
    GlueDN R (d * m * H) ((d * m + 1) * H) := by
  refine ⟨famDen R, famDen_pos R, famDen_le_two_pow hR, fun i j => ⟨famRows R i j, ?_,
    natAbs_famRows_le hR i j⟩⟩
  have hD : ((famDen R : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (famDen_pos R).ne'
  rw [famRows_cast, mul_div_cancel_left₀ _ hD]

/-- **Two families together** (`Fin.append`): the product of the common denominators. -/
theorem glueDN_append {d₁ d₂ m : ℕ} {R₁ : Fin d₁ → Vec m} {R₂ : Fin d₂ → Vec m}
    {δ₁ ν₁ δ₂ ν₂ : ℕ} (h₁ : GlueDN R₁ δ₁ ν₁) (h₂ : GlueDN R₂ δ₂ ν₂) :
    GlueDN (Fin.append R₁ R₂) (δ₁ + δ₂) (max (ν₁ + δ₂) (ν₂ + δ₁)) := by
  obtain ⟨D₁, hD₁, hD₁δ, hz₁⟩ := h₁
  obtain ⟨D₂, hD₂, hD₂δ, hz₂⟩ := h₂
  refine ⟨D₁ * D₂, Nat.mul_pos hD₁ hD₂, ?_, fun i j => ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul hD₁δ hD₂δ
  have hq₁ : ((D₁ : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD₁.ne'
  have hq₂ : ((D₂ : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD₂.ne'
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨z, hzR, hzν⟩ := hz₁ i j
    refine ⟨z * D₂, ?_, ?_⟩
    · rw [Fin.append_left, hzR]
      push_cast
      field_simp
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc z.natAbs * D₂ ≤ 2 ^ ν₁ * 2 ^ δ₂ := Nat.mul_le_mul hzν hD₂δ
        _ = 2 ^ (ν₁ + δ₂) := (pow_add _ _ _).symm
        _ ≤ 2 ^ max (ν₁ + δ₂) (ν₂ + δ₁) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  | right i =>
    obtain ⟨z, hzR, hzν⟩ := hz₂ i j
    refine ⟨z * D₁, ?_, ?_⟩
    · rw [Fin.append_right, hzR]
      push_cast
      field_simp
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc z.natAbs * D₁ ≤ 2 ^ ν₂ * 2 ^ δ₁ := Nat.mul_le_mul hzν hD₁δ
        _ = 2 ^ (ν₂ + δ₁) := (pow_add _ _ _).symm
        _ ≤ 2 ^ max (ν₁ + δ₂) (ν₂ + δ₁) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

/-- A sum of at most `D` integers each of absolute value at most `2^c` has absolute value at most
`2^{c + D}`. -/
private theorem natAbs_sum_le {ι : Type*} [Fintype ι] (f : ι → ℤ) {c D : ℕ}
    (hc : ∀ i, (f i).natAbs ≤ 2 ^ c) (hD : Fintype.card ι ≤ D) :
    (∑ i, f i).natAbs ≤ 2 ^ (c + D) := by
  calc (∑ i, f i).natAbs ≤ ∑ i, (f i).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i : ι, 2 ^ c := Finset.sum_le_sum fun i _ => hc i
    _ = Fintype.card ι * 2 ^ c := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 2 ^ D * 2 ^ c := Nat.mul_le_mul_right _ (hD.trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (c + D) := by rw [← pow_add, Nat.add_comm]

/-- **Integral combinations** of at most `D` vectors with coefficients of absolute value at most
`2^β`: the same common denominator, numerators of at most `ν + β + D` bits. -/
theorem glueDN_intComb {d d' m : ℕ} {R : Fin d → Vec m} {δ ν : ℕ} (hR : GlueDN R δ ν)
    {v : Matrix (Fin d) (Fin d') ℤ} {β : ℕ} (hv : ∀ l k, (v l k).natAbs ≤ 2 ^ β) {D : ℕ}
    (hd : d ≤ D) :
    GlueDN (fun k => ∑ l, (v l k : ℚ) • R l) δ (ν + β + D) := by
  obtain ⟨D₀, hD₀, hD₀δ, hz⟩ := hR
  choose Z hZR hZν using hz
  refine ⟨D₀, hD₀, hD₀δ, fun k j => ⟨∑ l, v l k * Z l j, ?_, ?_⟩⟩
  · show (∑ l, (v l k : ℚ) • R l) j = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hZR]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  · refine natAbs_sum_le _ (fun l => ?_) (by simpa using hd)
    rw [Int.natAbs_mul]
    calc (v l k).natAbs * (Z l j).natAbs ≤ 2 ^ β * 2 ^ ν := Nat.mul_le_mul (hv l k) (hZν l j)
      _ = 2 ^ (ν + β) := by rw [← pow_add, Nat.add_comm]

/-- **Rational combinations** (`J ≤ Jb` combinations of `d ≤ Db` vectors) with coefficients of
height at most `h`: the common denominator times that of the coefficients (`famDen`, at most
`Jb Db h` bits), numerators of at most `ν + (Jb Db + 1) h + Db` bits. -/
theorem glueDN_ratComb {J d m : ℕ} {c : Fin J → Fin d → ℚ} {h : ℕ}
    (hc : ∀ j k, ht (c j k) ≤ h) {R : Fin d → Vec m} {δ ν : ℕ} (hR : GlueDN R δ ν) {Jb Db : ℕ}
    (hJ : J ≤ Jb) (hd : d ≤ Db) :
    GlueDN (fun j => ∑ k, c j k • R k) (δ + Jb * Db * h) (ν + (Jb * Db + 1) * h + Db) := by
  obtain ⟨D₀, hD₀, hD₀δ, hz⟩ := hR
  choose Z hZR hZν using hz
  have hJd : J * d ≤ Jb * Db := Nat.mul_le_mul hJ hd
  refine ⟨famDen c * D₀, Nat.mul_pos (famDen_pos c) hD₀, ?_,
    fun j i => ⟨∑ k, famRows c j k * Z k i, ?_, ?_⟩⟩
  · calc famDen c * D₀ ≤ 2 ^ (Jb * Db * h) * 2 ^ δ :=
          Nat.mul_le_mul ((famDen_le_two_pow hc).trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hJd))) hD₀δ
      _ = 2 ^ (δ + Jb * Db * h) := by rw [← pow_add, Nat.add_comm]
  · have hDc : ((famDen c : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (famDen_pos c).ne'
    have hD : ((D₀ : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hD₀.ne'
    show (∑ k, c j k • R k) i = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hZR]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e := famRows_cast c j k
    have e' : c j k = (famRows c j k : ℚ) / famDen c := by
      rw [e, mul_div_cancel_left₀ _ hDc]
    rw [e']
    field_simp
  · refine natAbs_sum_le _ (fun k => ?_) (by simpa using hd)
    rw [Int.natAbs_mul]
    have h₁ := natAbs_famRows_le hc j k
    have h₂ := hZν k i
    calc (famRows c j k).natAbs * (Z k i).natAbs ≤ 2 ^ ((J * d + 1) * h) * 2 ^ ν :=
          Nat.mul_le_mul h₁ h₂
      _ ≤ 2 ^ ((Jb * Db + 1) * h) * 2 ^ ν :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_right _ (by omega)))
      _ = 2 ^ (ν + (Jb * Db + 1) * h) := by rw [← pow_add, Nat.add_comm]

/-! ### The outputs of the guarded point filter -/

/-- **The outputs of the point filter of the final theorem** (`h.PF`, the guarded Corollary 1):
an output `p` on a coset `C` exists only under the guard, so the Gram matrix `C.gram G` is positive
definite and the generators are integral isometries of it; then `p.1 = C.image v` for an integral
isometry `v` (an element of the group generated by the generators, `coordFilterF_spec`) and the
returned generators are integral isometries forming a strictly enlarging list. -/
theorem gluePF_run_some (h : CitedResults) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef) {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {p : (Fin C.d → Vec n') × List (GL (Fin C.d) ℤ)}
    (hp : h.PF.run G G' C X Y = some p) :
    (C.gram G).PosDef ∧ (∀ g ∈ C.gens, IsQIsometry (C.gram G) g) ∧
      (∃ v : GL (Fin C.d) ℤ, IsQIsometry (C.gram G) v ∧ p.1 = C.image v) ∧
      (∀ g ∈ p.2, IsQIsometry (C.gram G) g) ∧ IsStrictEnlargement p.2 := by
  have hg : pfGuard G C := by
    by_contra hng
    have e : h.PF.run G G' C X Y = none := guardedPF_run_of_not_guard _ hng
    rw [e] at hp
    exact absurd hp (by simp)
  have hQ := posDef_gram_of_pfGuard hG hg
  have hS := hg.2
  have hrun : h.PF.run G G' C X Y =
      pointFilterF h.CL h.MO h.P16 h.O15 h.O11 h.O6 h.OL G G' C X Y :=
    guardedPF_run_of_guard _ hg
  rw [hrun] at hp
  simp only [pointFilterF] at hp
  obtain ⟨X₀, -, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨Y₀, -, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨⟨v, gs⟩, hsome, hvg⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨hv, hgs, -, -, hse⟩ := (PointFilterF.coordFilterF_spec h.halasiMaroti h.guralnickKantor
    h.robinson h.CL h.MO h.P16 h.O15 h.O11 h.O6 h.OL hQ hS X₀ Y₀).2 v gs hsome
  subst hvg
  exact ⟨hQ, hS, ⟨v, closure_le_aut hS hv, rfl⟩, fun g hg' => closure_le_aut hS (hgs g hg'), hse⟩

/-- **The number of generators returned by the point filter of the final theorem**: at most
`2 d²` for a coset of rank `d` (a strictly enlarging list of integral isometries of a positive
definite form: `length_le_log_card_closure`, `card_le_three_pow`). -/
theorem gluePF_length_le (h : CitedResults) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef) {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {p : (Fin C.d → Vec n') × List (GL (Fin C.d) ℤ)}
    (hp : h.PF.run G G' C X Y = some p) : p.2.length ≤ 2 * (C.d * C.d) := by
  obtain ⟨hQ, -, -, hgsQ, hse⟩ := gluePF_run_some h hG hp
  have h₁ := length_le_log_card_closure hQ hgsQ hse
  have h₂ := card_le_three_pow hQ (closure_le_aut hgsQ)
  have h₃ := Nat.log_mono_right (b := 2) h₂
  have h₄ := answerHt_log_three_pow_le (C.d * C.d)
  omega

/-! ### One gluing step -/

section Step

variable {n n' : ℕ}

/-- Pruning keeps only elements of its inputs. -/
theorem glue_mem_matPrune {O : MembershipOracle} {d : ℕ} :
    ∀ (xs kept : List (GL (Fin d) ℤ)) (x : GL (Fin d) ℤ), x ∈ matPrune O kept xs →
      x ∈ kept ∨ x ∈ xs
  | [], _, _, hx => Or.inl hx
  | y :: ys, kept, x, hx => by
    simp only [matPrune] at hx
    rcases glue_mem_matPrune ys _ x hx with h | h
    · split_ifs at h with hm
      · exact Or.inl h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.1 h ▸ List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Pruning returns at most as many elements as its inputs. -/
theorem glue_length_matPrune {O : MembershipOracle} {d : ℕ} :
    ∀ (xs kept : List (GL (Fin d) ℤ)), (matPrune O kept xs).length ≤ kept.length + xs.length
  | [], _ => by simp [matPrune]
  | y :: ys, kept => by
    simp only [matPrune]
    refine (glue_length_matPrune ys _).trans ?_
    split_ifs
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- The entries of the integral relating matrix returned by `relGL B Y` are coordinates of the
`Y i` in `B` (Cramer, `AsmBounds.ht_coordsIn_le`). -/
theorem glue_ht_relGL_le {d m : ℕ} {B Y : Fin d → Vec m} {g : GL (Fin d) ℤ}
    (hg : relGL B Y = some g) {b : ℕ} (hB : ∀ k l, ht (B k l) ≤ b) (hY : ∀ k l, ht (Y k l) ≤ b)
    (i j : Fin d) : ht ((g.1 i j : ℤ) : ℚ) ≤ AsmBounds.asmCoordHt d b := by
  unfold relGL at hg
  split at hg
  · rename_i A A' hA _
    split_ifs at hg with hAA
    cases hg
    obtain ⟨M, hM, hMA⟩ := Option.bind_eq_some_iff.1 hA
    rw [glOfInv_val]
    have e := intMat?_eq_some_iff.1 hMA
    unfold relMatQ at hM
    split_ifs at hM with hs
    cases hM
    have e' : ((A i j : ℤ) : ℚ) = (coordsIn B (Y j)).get (hs j) i := by
      have := congrFun (congrFun e i) j
      simpa [ratMat] using this
    rw [e']
    exact AsmBounds.ht_coordsIn_le hB (hY j) (Option.some_get (hs j)).symm i
  · cases hg

/-- The entries of the concatenated reference bases. -/
theorem glue_ht_append_le {A c : CosetF n n'} {b : ℕ} (hA : ∀ i k, ht (A.src i k) ≤ b)
    (hc : ∀ i k, ht (c.src i k) ≤ b) (i : Fin (A.d + c.d)) (k : Fin n) :
    ht (Fin.append A.src c.src i k) ≤ b := by
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hA i k
  | right i => rw [Fin.append_right]; exact hc i k

/-- **The coordinates of the descent** (`glueCoords`, Cramer on the concatenated reference bases):
height at most `asmCoordHt nd b`. -/
theorem glue_ht_glueCoords_le {A c : CosetF n n'} {y : Vec n} {nd b : ℕ} (hd : A.d + c.d ≤ nd)
    (hA : ∀ i k, ht (A.src i k) ≤ b) (hc : ∀ i k, ht (c.src i k) ≤ b) (hy : ∀ k, ht (y k) ≤ b)
    (k : Fin (A.d + c.d)) : ht (glueCoords A c y k) ≤ AsmBounds.asmCoordHt nd b := by
  unfold glueCoords
  rcases hco : coordsIn (Fin.append A.src c.src) y with _ | cv
  · simp only [Option.getD_none, Pi.zero_apply, ht_zero]
    unfold AsmBounds.asmCoordHt
    omega
  · rw [Option.getD_some]
    refine (AsmBounds.ht_coordsIn_le (glue_ht_append_le hA hc) hy hco k).trans ?_
    unfold AsmBounds.asmCoordHt
    gcongr

/-- The addition map on the images of the external product under an integral matrix `g`: the
combinations of the two representatives. -/
theorem glue_extAdd_image (A c : CosetF n n') (g : GL (Fin (A.d + c.d)) ℤ)
    (k : Fin (A.d + c.d)) :
    extAdd ((extProd A c).image g k) = ∑ l, (g.1 l k : ℚ) • Fin.append A.rep c.rep l := by
  show extAdd (∑ l, (g.1 l k : ℚ) • (extProd A c).rep l) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul]
  congr 1
  induction l using Fin.addCases with
  | left i => rw [extProd_rep_castAdd, extAdd_inl, Fin.append_left]
  | right i => rw [extProd_rep_natAdd, extAdd_inr, Fin.append_right]

/-- The addition map on the source images of the external product under an integral matrix. -/
theorem glue_extAdd_srcImage (A c : CosetF n n') (g : GL (Fin (A.d + c.d)) ℤ)
    (k : Fin (A.d + c.d)) :
    extAdd ((extProd A c).srcImage g k) = ∑ l, (g.1 l k : ℚ) • Fin.append A.src c.src l := by
  show extAdd (∑ l, (g.1 l k : ℚ) • (extProd A c).src l) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.map_smul]
  congr 1
  induction l using Fin.addCases with
  | left i => rw [extProd_src_castAdd, extAdd_inl, Fin.append_left]
  | right i => rw [extProd_src_natAdd, extAdd_inr, Fin.append_right]


/-! ### The bounds of one gluing step -/

/-- The height bound of the integral isometries of the external product of rank at most `nd`
whose reference bases and metric have entries of height at most `hS` (Lemma 8's (20),
`Step5Heights.ht_entry_le_of_isQIsometry`; the Gram entries by
`Step5Heights.ht_gram_extProd_le`). -/
def glueIsoHt (n nd hS : ℕ) : ℕ := answerGenHt nd (answerFormHt n hS)

/-- The height bound of the coordinates of the descent (`glueCoords`, Cramer in rank at most
`nd`). -/
def glueCoordHt (nd hS : ℕ) : ℕ := AsmBounds.asmCoordHt nd hS

/-- The height bound of the descended source images `descSrcF` (the coordinates of the descent
times the source images of an integral isometry). -/
def glueDescImgHt (n nd hS : ℕ) : ℕ :=
  nd * (glueCoordHt nd hS + (nd * (glueIsoHt n nd hS + hS + 1) + 2) + 1) + 2

/-- The height bound of the descended generators (`relGL` of the integral basis and the
descended source images, Cramer in rank at most `n`). -/
def glueDescHt (n nd hS : ℕ) : ℕ := AsmBounds.asmCoordHt n (hS + glueDescImgHt n nd hS)

/-- **The growth of the representative images in one gluing step** (bits of the common
denominator and of the numerators), for pieces of rank at most `d` whose representative images
have entries of height at most `H` (dimension `n'`). -/
def glueRepStep (n n' nd d H hS : ℕ) : ℕ :=
  (d * n' + 1) * H + glueIsoHt n nd hS + 2 * nd + (n * nd + 1) * glueCoordHt nd hS

/-- **The invariant of the prefix gluings**: rank at most `n`, reference basis of height at most
`hS`, at most `2 nd²` generators of height at most `hD`, and representative images with a common
denominator of at most `δ` bits and numerators of at most `δ` bits (`GlueDN`). -/
structure GluePre (n nd hS hD : ℕ) (A : CosetF n n') (δ : ℕ) : Prop where
  /-- The rank. -/
  d_le : A.d ≤ n
  /-- The reference basis. -/
  src : ∀ i k, ht (A.src i k) ≤ hS
  /-- The number of generators. -/
  gens_len : A.gens.length ≤ 2 * (nd * nd)
  /-- The generators. -/
  gens : ∀ g ∈ A.gens, ∀ i j, ht ((g.1 i j : ℤ) : ℚ) ≤ hD
  /-- The representative images. -/
  rep : GlueDN A.rep δ δ

/-- The zero-space map meets the invariant at `δ = 0`. -/
theorem gluePre_zero (nd hS hD : ℕ) : GluePre n nd hS hD (zeroCosetF n n') 0 where
  d_le := Nat.zero_le _
  src i := i.elim0
  gens_len := Nat.zero_le _
  gens _ hg := absurd hg List.not_mem_nil
  rep := glueDN_zero _

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **A descended generator** (`relGL B (descSrcF A c B k₀)` for an integral matrix `k₀` of height
at most `glueIsoHt n nd hS`, a basis `B` of at most `n` vectors and reference bases of height at
most `hS`): height at most `glueDescHt n nd hS`. -/
theorem glue_ht_descGen_le {A c : CosetF n n'} {B : List (Vec n)} {nd hS : ℕ}
    (hd : A.d + c.d ≤ nd) (hBlen : B.length ≤ n) (hB : ∀ x ∈ B, ∀ k, ht (x k) ≤ hS)
    (hAs : ∀ i k, ht (A.src i k) ≤ hS) (hcs : ∀ i k, ht (c.src i k) ≤ hS)
    {k₀ : GL (Fin (A.d + c.d)) ℤ} (hk₀H : ∀ i j, ht ((k₀.1 i j : ℤ) : ℚ) ≤ glueIsoHt n nd hS)
    {g : GL (Fin B.length) ℤ} (hg : relGL B.get (descSrcF A c B k₀) = some g)
    (i j : Fin B.length) : ht ((g.1 i j : ℤ) : ℚ) ≤ glueDescHt n nd hS := by
  have hBget : ∀ a l, ht (B.get a l) ≤ hS := fun a l => hB _ (List.get_mem B a) l
  -- the source images of the external product under `k₀`
  have hsi : ∀ m l, ht (extAdd ((extProd A c).srcImage k₀ m) l) ≤
      nd * (glueIsoHt n nd hS + hS + 1) + 2 := by
    intro m l
    rw [glue_extAdd_srcImage]
    have e : (∑ l', ((k₀.1 l' m : ℤ) : ℚ) • Fin.append A.src c.src l') l =
        ∑ l', ((k₀.1 l' m : ℤ) : ℚ) * Fin.append A.src c.src l' l := by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin (A.d + c.d))))
      (f := fun l' => ((k₀.1 l' m : ℤ) : ℚ) * Fin.append A.src c.src l' l)
      (h := glueIsoHt n nd hS + hS) fun l' _ => by
        have := ht_mul_le ((k₀.1 l' m : ℤ) : ℚ) (Fin.append A.src c.src l' l)
        have := hk₀H l' m
        have := glue_ht_append_le hAs hcs l' l
        omega
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    have := Nat.mul_le_mul_right (glueIsoHt n nd hS + hS + 1) hd
    omega
  -- the descended source images
  have hY : ∀ a l, ht (descSrcF A c B k₀ a l) ≤ glueDescImgHt n nd hS := by
    intro a l
    have e : descSrcF A c B k₀ a l =
        ∑ m, glueCoords A c (B.get a) m * extAdd ((extProd A c).srcImage k₀ m) l := by
      show (∑ m, glueCoords A c (B.get a) m • extAdd ((extProd A c).srcImage k₀ m)) l = _
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin (A.d + c.d))))
      (f := fun m => glueCoords A c (B.get a) m * extAdd ((extProd A c).srcImage k₀ m) l)
      (h := glueCoordHt nd hS + (nd * (glueIsoHt n nd hS + hS + 1) + 2)) fun m _ => by
        have := ht_mul_le (glueCoords A c (B.get a) m) (extAdd ((extProd A c).srcImage k₀ m) l)
        have := glue_ht_glueCoords_le hd hAs hcs (hBget a) m
        have := hsi m l
        unfold glueCoordHt
        omega
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    have := Nat.mul_le_mul_right
      (glueCoordHt nd hS + (nd * (glueIsoHt n nd hS + hS + 1) + 2) + 1) hd
    unfold glueDescImgHt
    omega
  have h₁ := glue_ht_relGL_le hg (b := hS + glueDescImgHt n nd hS)
    (fun a l => (hBget a l).trans (Nat.le_add_right _ _))
    (fun a l => (hY a l).trans (Nat.le_add_left _ _)) i j
  refine h₁.trans ?_
  unfold glueDescHt
  exact AsmBounds.asmCoordHt_mono hBlen le_rfl

/-- **The point filter's outputs in a gluing step and the descended generators**, for a prefix
`A` of rank at most `n` and a piece `c` of rank at most `d` (`nd ≥ n + d`), reference bases and
metric of height at most `hS`, and integral basis `spanBasis (P₁ ++ P₂)` of height at most `hS`:
at most `2 nd²` returned generators, all integral isometries of height at most `glueIsoHt`;
representative images `(extProd A c).image v` for an integral isometry `v` of that height;
descended generators of height at most `glueDescHt`. -/
theorem glue_out_facts (h : CitedResults) (hG : G.PosDef) {P₁ P₂ : List (Vec n)}
    {P₁' P₂' : List (Vec n')} {A c : CosetF n n'} {nd hS d : ℕ} (hAd : A.d ≤ n) (hcd : c.d ≤ d)
    (hnd : n + d ≤ nd) (hGH : ∀ i j, ht (G i j) ≤ hS) (hAs : ∀ i k, ht (A.src i k) ≤ hS)
    (hcs : ∀ i k, ht (c.src i k) ≤ hS)
    (hB : ∀ x ∈ spanBasis (LatticeCoW.hermiteOf h.O) (P₁ ++ P₂), ∀ k, ht (x k) ≤ hS)
    {p : (Fin (A.d + c.d) → Vec (n' + n')) × List (GL (Fin (A.d + c.d)) ℤ)}
    (hp : h.PF.run (extGram G) (extGram G') (extProd A c)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') = some p) :
    p.2.length ≤ 2 * (nd * nd) ∧
      (∀ g ∈ p.2, ∀ i j, ht ((g.1 i j : ℤ) : ℚ) ≤ glueIsoHt n nd hS) ∧
      (∃ v : GL (Fin (A.d + c.d)) ℤ, (∀ i j, ht ((v.1 i j : ℤ) : ℚ) ≤ glueIsoHt n nd hS) ∧
        p.1 = (extProd A c).image v) ∧
      ∀ g ∈ GlueW.Glue2W.descGens h.O P₁ P₂ A c p.2, ∀ i j,
        ht ((g.1 i j : ℤ) : ℚ) ≤ glueDescHt n nd hS := by
  have hEG := GlueW.posDef_extGram hG
  obtain ⟨hQ, -, ⟨v, hvQ, hv⟩, hgsQ, -⟩ := gluePF_run_some h hEG hp
  have hlen := gluePF_length_le h hEG hp
  have hd : A.d + c.d ≤ nd := by omega
  have hQH := Step5Heights.ht_gram_extProd_le hGH hAs hcs
  have hent : ∀ {g : GL (Fin (A.d + c.d)) ℤ}, IsQIsometry ((extProd A c).gram (extGram G)) g →
      ∀ i j, ht ((g.1 i j : ℤ) : ℚ) ≤ glueIsoHt n nd hS := fun hg i j =>
    (Step5Heights.ht_entry_le_of_isQIsometry hQ hQH hg i j).trans
      (Step5Heights.answerGenHt_mono hd le_rfl)
  have hdd : (extProd A c).d * (extProd A c).d ≤ nd * nd := Nat.mul_le_mul hd hd
  refine ⟨hlen.trans (by omega), fun g hg => hent (hgsQ g hg), ⟨v, hent hvQ, hv⟩, ?_⟩
  intro g hg i j
  obtain ⟨k₀, hk₀, hk₀g⟩ := List.mem_filterMap.1 hg
  exact glue_ht_descGen_le hd (Step5Bounds.step5_length_spanBasis_le _ _) hB hAs hcs
    (hent (hgsQ k₀ hk₀)) hk₀g i j

/-- An integer of height at most `h` has absolute value at most `2^h`. -/
theorem glue_natAbs_le_of_ht {z : ℤ} {h : ℕ} (hz : ht (z : ℚ) ≤ h) : z.natAbs ≤ 2 ^ h := by
  have := natAbs_num_le_two_pow_ht (z : ℚ)
  rw [Rat.num_intCast] at this
  exact this.trans (Nat.pow_le_pow_right (by norm_num) hz)

/-- **One gluing step preserves the invariant** (Lemma 5's descent `descendF`): for a prefix `A`
meeting `GluePre … δ` and a piece `c` of rank at most `d` and height at most `H ≤ hS`, a glued
coset meets `GluePre … (δ + glueRepStep n n' nd d H hS)`: the integral basis of the points
(`spanBasis`, rank at most `n`, height at most `hS`), the pruned descended generators, and the
representative images `Σₖ glueCoords(B j)ₖ • a'(r k)` with `r = (extProd A c).image v`: the
common denominator grows by the bits of the piece's and of the coordinates' denominators, the
numerators by those of the integral isometry `v` and of the coordinates (`glueDN_append`,
`glueDN_intComb`, `glueDN_ratComb`). -/
theorem gluePre_step (h : CitedResults) (hG : G.PosDef) {P₁ P₂ : List (Vec n)}
    {P₁' P₂' : List (Vec n')} {A c A' : CosetF n n'} {nd hS d H δ : ℕ}
    (hA : GluePre n nd hS (glueDescHt n nd hS) A δ) (hcd : c.d ≤ d) (hnd : n + d ≤ nd)
    (hcH : htCoset c ≤ H) (hHS : H ≤ hS) (hGH : ∀ i j, ht (G i j) ≤ hS)
    (hB : ∀ x ∈ spanBasis (LatticeCoW.hermiteOf h.O) (P₁ ++ P₂), ∀ k, ht (x k) ≤ hS)
    (hA' : glue2F h.PF h.MO (LatticeCoW.hermiteOf h.O) G G' P₁ P₂ P₁' P₂' A c = some A') :
    GluePre n nd hS (glueDescHt n nd hS) A' (δ + glueRepStep n n' nd d H hS) := by
  obtain ⟨r, gs, hp, rfl⟩ := glue2F_eq_some_iff.1 hA'
  obtain ⟨hcs, hcr, -⟩ := htCoset_le_iff.1 hcH
  have hcs' : ∀ i k, ht (c.src i k) ≤ hS := fun i k => (hcs i k).trans hHS
  obtain ⟨hlen, -, ⟨v, hvH, hv⟩, hdesc⟩ :=
    glue_out_facts h hG hA.d_le hcd hnd hGH hA.src hcs' hB hp
  have hr : r = (extProd A c).image v := hv
  have hd : A.d + c.d ≤ nd := by have := hA.d_le; omega
  have hBlen : (spanBasis (LatticeCoW.hermiteOf h.O) (P₁ ++ P₂)).length ≤ n :=
    Step5Bounds.step5_length_spanBasis_le _ _
  refine ⟨hBlen, fun i k => hB _ (List.get_mem _ i) k, ?_, ?_, ?_⟩
  · show (matPrune h.MO [] _).length ≤ _
    refine (glue_length_matPrune _ []).trans ?_
    rw [List.length_nil, Nat.zero_add]
    exact (List.length_filterMap_le _ _).trans hlen
  · intro g hg i j
    rcases glue_mem_matPrune _ [] g hg with h' | h'
    · exact absurd h' List.not_mem_nil
    · exact hdesc g h' i j
  · -- the representative images
    have hRc : GlueDN c.rep (d * n' * H) ((d * n' + 1) * H) :=
      (glueDN_of_ht hcr).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcd))
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcd) 1))
    have hR := glueDN_append hA.rep hRc
    have hw := glueDN_intComb hR (v := v.1) (β := glueIsoHt n nd hS)
      (fun l k => glue_natAbs_le_of_ht (hvH l k)) hd
    have hco : ∀ (j : Fin (spanBasis (LatticeCoW.hermiteOf h.O) (P₁ ++ P₂)).length)
        (k : Fin (A.d + c.d)), ht (glueCoords A c
          ((spanBasis (LatticeCoW.hermiteOf h.O) (P₁ ++ P₂)).get j) k) ≤ glueCoordHt nd hS :=
      fun j k => glue_ht_glueCoords_le hd hA.src hcs' (hB _ (List.get_mem _ j)) k
    have hrep := glueDN_ratComb hco hw hBlen hd
    have e : (descendF h.MO A c (spanBasis (LatticeCoW.hermiteOf h.O) (P₁ ++ P₂)) r gs).rep =
        fun j => ∑ k, glueCoords A c ((spanBasis (LatticeCoW.hermiteOf h.O) (P₁ ++ P₂)).get j) k •
          ∑ l, ((v.1 l k : ℤ) : ℚ) • Fin.append A.rep c.rep l := by
      funext j
      show glueApply A c (fun k => extAdd (r k)) _ = _
      unfold glueApply
      rw [hr]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (glue_extAdd_image A c v k)
    rw [e]
    have e₁ : (d * n' + 1) * H = d * n' * H + H := by ring
    have e₂ : (n * nd + 1) * glueCoordHt nd hS =
        n * nd * glueCoordHt nd hS + glueCoordHt nd hS := by ring
    refine hrep.mono ?_ ?_
    · unfold glueRepStep
      omega
    · unfold glueRepStep
      have : max (δ + d * n' * H) ((d * n' + 1) * H + δ) ≤ δ + (d * n' + 1) * H := by omega
      omega

end Step

/-! ### The bound functions -/

/-- **The height bound of the reference bases** of the gluing of at most `a` pieces of at most `a`
points of height at most `H` (the integral basis of at most `a²` points, `Step5Bounds.gbHt`), and
of the metric. -/
def glueSrcHt (n a H : ℕ) : ℕ := Step5Bounds.gbHt n (a * a) H + H

/-- **The rank bound** of `GlueHts` for pieces of rank at most `d`: `n + d` (a prefix gluing has
rank at most `n`, a piece at most `d`). -/
def glueRk (n d : ℕ) : ℕ := n + d

/-- **The generator bound** of `GlueHts` for pieces with at most `m` generators: a prefix gluing
has at most `2 (n + d)²` (the pruned point-filter outputs on an external product of rank at most
`n + d`). -/
def glueGensB (n d m : ℕ) : ℕ := m + 2 * ((n + d) * (n + d))

/-- **The bound on the generators returned by the point filter** in a gluing step:
`2 (n + d)²`. -/
def glueMPB (n d : ℕ) : ℕ := 2 * ((n + d) * (n + d))

/-- **The height bound** of `GlueHts`: reference bases (`glueSrcHt`), descended generators
(`glueDescHt`) and representative images (`a` gluing steps of growth `glueRepStep`, plus `2`)
of the prefix gluings, and the pieces (`H ≤ glueSrcHt`). Linear in the number `a` of steps. -/
def glueHtB (n n' a H d : ℕ) : ℕ :=
  glueSrcHt n a H + glueDescHt n (n + d) (glueSrcHt n a H) +
    (a * glueRepStep n n' (n + d) d H (glueSrcHt n a H) + 2)

/-- **The bit bound** of `GlueHts` on the outputs of the point filter: the representative images
`(extProd A c).image v`, the returned generators (integral isometries, `glueIsoHt`) and the
descended generators (`glueDescHt`). -/
def glueBPB (n n' a H d : ℕ) : ℕ :=
  2 * ((n + d) * (glueIsoHt n (n + d) (glueSrcHt n a H) + glueHtB n n' a H d + 1) + 2) +
    2 * glueIsoHt n (n + d) (glueSrcHt n a H) + 2 * glueDescHt n (n + d) (glueSrcHt n a H)

/-! ### The prefix gluings -/

section Fold

variable {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The prefix gluings of arbitrary bounded pieces meet the invariant** (Lemma 5's fold, by
induction over the prefixes with `gluePre_step`): for at most `a` pieces of at most `a` points of
height at most `H` and piece cosets with `CosetBd d m H`, the gluing of the first `i` pieces meets
`GluePre` with representative images of at most `i · glueRepStep …` bits. -/
theorem gluePre_prefix (h : CitedResults) (hG : G.PosDef) {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')} {a H d m : ℕ} (hk : k ≤ a)
    (hP : ∀ i, (P i).length ≤ a) (hPH : ∀ i, ∀ x ∈ P i, ∀ j, ht (x j) ≤ H)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hC : ∀ i c, C i = some c → Step5Bounds.CosetBd d m H c) :
    ∀ (i : ℕ) (hi : i ≤ k) (A : CosetF n n'),
      glueF h.PF h.MO (LatticeCoW.hermiteOf h.O) G G' i (GlueW.restrF P i hi)
        (GlueW.restrF P' i hi) (GlueW.restrF C i hi) = some A →
      GluePre n (n + d) (glueSrcHt n a H) (glueDescHt n (n + d) (glueSrcHt n a H)) A
        (i * glueRepStep n n' (n + d) d H (glueSrcHt n a H))
  | 0, _, A, hA => by
    rw [Step5Heights.glueF_zero_eq hA, Nat.zero_mul]
    exact gluePre_zero _ _ _
  | i + 1, hi, A, hA => by
    rw [GlueW.glueF_restrF_succ] at hA
    obtain ⟨A₀, hA₀, hA⟩ := Option.bind_eq_some_iff.1 hA
    obtain ⟨c, hc, hA⟩ := Option.bind_eq_some_iff.1 hA
    have ih := gluePre_prefix h hG hk hP hPH hGH hC i (by omega) A₀ hA₀
    have hcb := hC _ c hc
    have hHS : H ≤ glueSrcHt n a H := Nat.le_add_left _ _
    have hlen : (piecePts (GlueW.restrF P i (by omega)) ++ P ⟨i, by omega⟩).length ≤ a * a := by
      rw [List.length_append]
      have h₁ := Step5Bounds.step5_length_piecePts_restrF_le hP i (by omega)
      have h₂ := hP ⟨i, by omega⟩
      have h₃ : i * a + a ≤ a * a := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hpts : ∀ x ∈ piecePts (GlueW.restrF P i (by omega)) ++ P ⟨i, by omega⟩, ∀ j,
        ht (x j) ≤ H := by
      intro x hx j
      rcases List.mem_append.1 hx with hx | hx
      · exact Step5Bounds.step5_ht_piecePts_restrF hPH i (by omega) x hx j
      · exact hPH _ x hx j
    have hB : ∀ x ∈ spanBasis (LatticeCoW.hermiteOf h.O)
        (piecePts (GlueW.restrF P i (by omega)) ++ P ⟨i, by omega⟩), ∀ j,
        ht (x j) ≤ glueSrcHt n a H := fun x hx j =>
      (Step5Bounds.step5_ht_spanBasis_le h.O hlen hpts x hx j).trans (Nat.le_add_right _ _)
    have hstep := gluePre_step h hG ih hcb.d_le le_rfl hcb.ht_le hHS
      (fun i j => (hGH i j).trans hHS) hB hA
    rwa [Nat.succ_mul]

end Fold

/-! ### `GlueHts` -/

/-- **`GlueHts` for the gluing of arbitrary bounded pieces** (Lemma 5's fold with the point filter
`h.PF` of the final theorem, the guarded Corollary 1; no correctness of the pieces is assumed): for
at most `a` pieces of at most `a` points of height at most `H` in dimension `n`, a positive definite
metric `G` with entries of height at most `H` and piece cosets of rank at most `d`, with at most `m`
generators and of height at most `H`, the gluing meets `GlueHts` with the rank bound `n + d`, the
generator bound `m + 2 (n + d)²`, the height bound `glueHtB n n' a H d` (polynomial in all
arguments, linear in the number `a` of gluing steps through the representative images, whose common
denominator and numerators grow by a bounded number of bits per step: `GlueDN`), at most
`2 (n + d)²` generators per point-filter output and the bit bound `glueBPB n n' a H d`. -/
theorem glueHts_of_bounded (h : CitedResults) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef) {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')} {a H d m : ℕ} (hk : k ≤ a)
    (hP : ∀ i, (P i).length ≤ a) (hPH : ∀ i, ∀ x ∈ P i, ∀ j, ht (x j) ≤ H)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hC : ∀ i c, C i = some c → Step5Bounds.CosetBd d m H c) :
    Step5Bounds.GlueHts h.PF h.MO h.O G G' P P' C (glueRk n d) (glueGensB n d m)
      (glueHtB n n' a H d) (glueMPB n d) (glueBPB n n' a H d) := by
  have hpre := gluePre_prefix (G' := G') (P' := P') h hG hk hP hPH hGH hC
  have hHS : H ≤ glueSrcHt n a H := Nat.le_add_left _ _
  have hHt : glueSrcHt n a H + glueDescHt n (n + d) (glueSrcHt n a H) +
      (a * glueRepStep n n' (n + d) d H (glueSrcHt n a H) + 2) = glueHtB n n' a H d := rfl
  have hBP : 2 * ((n + d) * (glueIsoHt n (n + d) (glueSrcHt n a H) + glueHtB n n' a H d + 1) +
      2) + 2 * glueIsoHt n (n + d) (glueSrcHt n a H) +
      2 * glueDescHt n (n + d) (glueSrcHt n a H) = glueBPB n n' a H d := rfl
  -- the representative images of a prefix
  have hrepB : ∀ (i : ℕ) (hi : i ≤ k) (A : CosetF n n'),
      glueF h.PF h.MO (LatticeCoW.hermiteOf h.O) G G' i (GlueW.restrF P i hi)
        (GlueW.restrF P' i hi) (GlueW.restrF C i hi) = some A →
      ∀ j l, ht (A.rep j l) ≤ glueHtB n n' a H d := by
    intro i hi A hA j l
    have h₁ := (hpre i hi A hA).rep.ht_le j l
    rw [max_self] at h₁
    have h₂ : i * glueRepStep n n' (n + d) d H (glueSrcHt n a H) ≤
        a * glueRepStep n n' (n + d) d H (glueSrcHt n a H) :=
      Nat.mul_le_mul_right _ (hi.trans hk)
    omega
  refine ⟨fun i hi A hA => ?_, fun i hi c hc => ?_, fun i hi A c p hA hc hp => ?_⟩
  · -- the prefix gluings
    have hinv := hpre i hi A hA
    refine ⟨?_, ?_, ?_⟩
    · show A.d ≤ n + d
      have := hinv.d_le
      omega
    · show A.gens.length ≤ m + 2 * ((n + d) * (n + d))
      have := hinv.gens_len
      omega
    · refine htCoset_le_iff.2 ⟨fun j l => ?_, fun j l => hrepB i hi A hA j l, fun g hg j l => ?_⟩
      · have := hinv.src j l
        omega
      · have := hinv.gens g hg j l
        omega
  · -- the pieces
    have hcb := hC _ c hc
    refine ⟨?_, ?_, ?_⟩
    · show c.d ≤ n + d
      have := hcb.d_le
      omega
    · show c.gens.length ≤ m + 2 * ((n + d) * (n + d))
      have := hcb.gens_le
      omega
    · have := hcb.ht_le
      omega
  · -- the outputs of the point filter
    have hinv := hpre i hi.le A hA
    have hcb := hC _ c hc
    obtain ⟨hcs, hcr, -⟩ := htCoset_le_iff.1 hcb.ht_le
    have hlen : (piecePts (GlueW.restrF P i hi.le) ++ P ⟨i, hi⟩).length ≤ a * a := by
      rw [List.length_append]
      have h₁ := Step5Bounds.step5_length_piecePts_restrF_le hP i hi.le
      have h₂ := hP ⟨i, hi⟩
      have h₃ : i * a + a ≤ a * a := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hpts : ∀ x ∈ piecePts (GlueW.restrF P i hi.le) ++ P ⟨i, hi⟩, ∀ j, ht (x j) ≤ H := by
      intro x hx j
      rcases List.mem_append.1 hx with hx | hx
      · exact Step5Bounds.step5_ht_piecePts_restrF hPH i hi.le x hx j
      · exact hPH _ x hx j
    have hB : ∀ x ∈ spanBasis (LatticeCoW.hermiteOf h.O)
        (piecePts (GlueW.restrF P i hi.le) ++ P ⟨i, hi⟩), ∀ j, ht (x j) ≤ glueSrcHt n a H :=
      fun x hx j =>
        (Step5Bounds.step5_ht_spanBasis_le h.O hlen hpts x hx j).trans (Nat.le_add_right _ _)
    obtain ⟨hl, hgs, ⟨v, hvH, hv⟩, hdesc⟩ := glue_out_facts h hG hinv.d_le hcb.d_le le_rfl
      (fun i j => (hGH i j).trans hHS) hinv.src (fun i k => (hcs i k).trans hHS) hB hp
    refine ⟨hl, ?_, Step5Heights.bitsGLs_le fun g hg i j => ?_,
      Step5Heights.bitsGLs_le fun g hg i j => ?_⟩
    · -- the representative images of the output
      have hRA := hrepB i hi.le A hA
      have hRc : ∀ j l, ht (c.rep j l) ≤ glueHtB n n' a H d := fun j l => by
        have := hcr j l
        omega
      have h2 : 2 ≤ glueHtB n n' a H d := by omega
      have hd : (extProd A c).d ≤ n + d := by
        show A.d + c.d ≤ n + d
        have := hinv.d_le
        have := hcb.d_le
        omega
      rw [hv]
      refine Step5Bounds.step5_bitsVecs_le fun j l => (Step5Bounds.step5_ratBits_le
        (Step5Heights.ht_image_apply_le (extProd A c) hvH
          (fun j l => Step5Heights.ht_rep_extProd_le hRA hRc j l) j l)).trans ?_
      rw [max_eq_left h2]
      have := Nat.mul_le_mul_right
        (glueIsoHt n (n + d) (glueSrcHt n a H) + glueHtB n n' a H d + 1) hd
      omega
    · have := Step5Bounds.step5_ratBits_le (hgs g hg i j)
      omega
    · have := Step5Bounds.step5_ratBits_le (hdesc g hg i j)
      omega

/-! ### Monotonicity and growth of the bounds -/

section Growth

/-- `glueIsoHt` is monotone. -/
@[gcongr] theorem glueIsoHt_mono {n n₂ nd nd₂ hS hS₂ : ℕ} (hn : n ≤ n₂) (hnd : nd ≤ nd₂)
    (hh : hS ≤ hS₂) : glueIsoHt n nd hS ≤ glueIsoHt n₂ nd₂ hS₂ := by
  unfold glueIsoHt; gcongr

/-- `glueCoordHt` is monotone. -/
@[gcongr] theorem glueCoordHt_mono {nd nd₂ hS hS₂ : ℕ} (hnd : nd ≤ nd₂) (hh : hS ≤ hS₂) :
    glueCoordHt nd hS ≤ glueCoordHt nd₂ hS₂ := by
  unfold glueCoordHt; gcongr

/-- `glueDescImgHt` is monotone. -/
@[gcongr] theorem glueDescImgHt_mono {n n₂ nd nd₂ hS hS₂ : ℕ} (hn : n ≤ n₂) (hnd : nd ≤ nd₂)
    (hh : hS ≤ hS₂) : glueDescImgHt n nd hS ≤ glueDescImgHt n₂ nd₂ hS₂ := by
  unfold glueDescImgHt; gcongr

/-- `glueDescHt` is monotone. -/
@[gcongr] theorem glueDescHt_mono {n n₂ nd nd₂ hS hS₂ : ℕ} (hn : n ≤ n₂) (hnd : nd ≤ nd₂)
    (hh : hS ≤ hS₂) : glueDescHt n nd hS ≤ glueDescHt n₂ nd₂ hS₂ := by
  unfold glueDescHt; gcongr

/-- `glueRepStep` is monotone. -/
@[gcongr] theorem glueRepStep_mono {n n₂ n' n'₂ nd nd₂ d d₂ H H₂ hS hS₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hnd : nd ≤ nd₂) (hd : d ≤ d₂) (hH : H ≤ H₂) (hh : hS ≤ hS₂) :
    glueRepStep n n' nd d H hS ≤ glueRepStep n₂ n'₂ nd₂ d₂ H₂ hS₂ := by
  unfold glueRepStep; gcongr

/-- `glueSrcHt` is monotone. -/
@[gcongr] theorem glueSrcHt_mono {n n₂ a a₂ H H₂ : ℕ} (hn : n ≤ n₂) (ha : a ≤ a₂) (hH : H ≤ H₂) :
    glueSrcHt n a H ≤ glueSrcHt n₂ a₂ H₂ := by
  unfold glueSrcHt; gcongr

/-- `glueRk` is monotone. -/
@[gcongr] theorem glueRk_mono {n n₂ d d₂ : ℕ} (hn : n ≤ n₂) (hd : d ≤ d₂) :
    glueRk n d ≤ glueRk n₂ d₂ := by
  unfold glueRk; gcongr

/-- `glueGensB` is monotone. -/
@[gcongr] theorem glueGensB_mono {n n₂ d d₂ m m₂ : ℕ} (hn : n ≤ n₂) (hd : d ≤ d₂) (hm : m ≤ m₂) :
    glueGensB n d m ≤ glueGensB n₂ d₂ m₂ := by
  unfold glueGensB; gcongr

/-- `glueMPB` is monotone. -/
@[gcongr] theorem glueMPB_mono {n n₂ d d₂ : ℕ} (hn : n ≤ n₂) (hd : d ≤ d₂) :
    glueMPB n d ≤ glueMPB n₂ d₂ := by
  unfold glueMPB; gcongr

/-- `glueHtB` is monotone. -/
@[gcongr] theorem glueHtB_mono {n n₂ n' n'₂ a a₂ H H₂ d d₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (ha : a ≤ a₂) (hH : H ≤ H₂) (hd : d ≤ d₂) :
    glueHtB n n' a H d ≤ glueHtB n₂ n'₂ a₂ H₂ d₂ := by
  unfold glueHtB; gcongr

/-- `glueBPB` is monotone. -/
@[gcongr] theorem glueBPB_mono {n n₂ n' n'₂ a a₂ H H₂ d d₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (ha : a ≤ a₂) (hH : H ≤ H₂) (hd : d ≤ d₂) :
    glueBPB n n' a H d ≤ glueBPB n₂ n'₂ a₂ H₂ d₂ := by
  unfold glueBPB; gcongr

variable {α : Type*} {sz : SizeFun α}

/-- `glueIsoHt` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueIsoHt_polyB {n nd hS : α → ℕ} (hn : PolyB sz n) (hnd : PolyB sz nd)
    (hh : PolyB sz hS) : PolyB sz (fun x => glueIsoHt (n x) (nd x) (hS x)) := by
  unfold glueIsoHt answerGenHt answerFormHt; fun_prop

/-- `glueCoordHt` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueCoordHt_polyB {nd hS : α → ℕ} (hnd : PolyB sz nd) (hh : PolyB sz hS) :
    PolyB sz (fun x => glueCoordHt (nd x) (hS x)) := by
  unfold glueCoordHt AsmBounds.asmCoordHt; fun_prop

/-- `glueDescImgHt` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueDescImgHt_polyB {n nd hS : α → ℕ} (hn : PolyB sz n) (hnd : PolyB sz nd)
    (hh : PolyB sz hS) : PolyB sz (fun x => glueDescImgHt (n x) (nd x) (hS x)) := by
  unfold glueDescImgHt; fun_prop

/-- `glueDescHt` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueDescHt_polyB {n nd hS : α → ℕ} (hn : PolyB sz n) (hnd : PolyB sz nd)
    (hh : PolyB sz hS) : PolyB sz (fun x => glueDescHt (n x) (nd x) (hS x)) := by
  unfold glueDescHt AsmBounds.asmCoordHt; fun_prop

/-- `glueRepStep` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueRepStep_polyB {n n' nd d H hS : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hnd : PolyB sz nd) (hd : PolyB sz d) (hH : PolyB sz H) (hh : PolyB sz hS) :
    PolyB sz (fun x => glueRepStep (n x) (n' x) (nd x) (d x) (H x) (hS x)) := by
  unfold glueRepStep; fun_prop

/-- `glueSrcHt` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueSrcHt_polyB {n a H : α → ℕ} (hn : PolyB sz n) (ha : PolyB sz a) (hH : PolyB sz H) :
    PolyB sz (fun x => glueSrcHt (n x) (a x) (H x)) := by
  unfold glueSrcHt; fun_prop

/-- `glueRk` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueRk_polyB {n d : α → ℕ} (hn : PolyB sz n) (hd : PolyB sz d) :
    PolyB sz (fun x => glueRk (n x) (d x)) := by
  unfold glueRk; fun_prop

/-- `glueGensB` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueGensB_polyB {n d m : α → ℕ} (hn : PolyB sz n) (hd : PolyB sz d) (hm : PolyB sz m) :
    PolyB sz (fun x => glueGensB (n x) (d x) (m x)) := by
  unfold glueGensB; fun_prop

/-- `glueMPB` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueMPB_polyB {n d : α → ℕ} (hn : PolyB sz n) (hd : PolyB sz d) :
    PolyB sz (fun x => glueMPB (n x) (d x)) := by
  unfold glueMPB; fun_prop

/-- `glueHtB` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueHtB_polyB {n n' a H d : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (ha : PolyB sz a) (hH : PolyB sz H) (hd : PolyB sz d) :
    PolyB sz (fun x => glueHtB (n x) (n' x) (a x) (H x) (d x)) := by
  unfold glueHtB; fun_prop

/-- `glueBPB` is polynomial (`PolyB`) for `PolyB` arguments. -/
@[fun_prop]
theorem glueBPB_polyB {n n' a H d : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (ha : PolyB sz a) (hH : PolyB sz H) (hd : PolyB sz d) :
    PolyB sz (fun x => glueBPB (n x) (n' x) (a x) (H x) (d x)) := by
  unfold glueBPB; fun_prop

end Growth


end SingleExponentialLIP.WordRAM.AsmPhaseTimes
