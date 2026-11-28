import SingleExponentialLIP.Cost.PointFilterClosed

/-!
# Sizes of the intermediate values of the point filter (Corollary 1)

Size bounds for the data at which the tail of the point filter's time bound (`tailCost`,
`WordRAM/Groups/PointFilter3.lean`) evaluates its costs: the output of Lemma 10 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* on the generators of
the coset (`Lemma10.lemma10F`), the entries of the group elements, and the coordinate records. The
bounds are those the paper's Corollary 1 needs: the canonization's ground set is Lemma 10's `Ω`
with `|Ω| ≤ 17 d`, the transversal has at most `2^{24 d}` elements, the generators of `J` number at
most `3^d · 3^d`, and the record counts and arities are unchanged by passing to coordinates.

## Main results

* Lemma 10's output (under `lemma10F_spec`'s hypotheses: [HM16], [GK00], [Rob24], `Q` positive
  definite, isometric generators): `lemma10F_m_le` (`m ≤ 17 d`), `lemma10F_T_length_le`
  (`|T| ≤ 2^{24 d}`), `lemma10F_T_mem_aut`, `lemma10F_T_inv_mem_aut`, `lemma10F_gens_mem_aut`
  (the transversal, its inverses and the generators of `J` are isometries of `Q`).
* **Unconditionally**: `length_lemma10F_gens_le` (`|gens| ≤ 3^d · 3^d`: the generators of `J` are a
  pruned list of permutations of `Fin (3^d)`, `PermGroup.length_pruneBy_le`,
  `PermGroup.log_card_le`) and `length_lemma10F_perms` (`|perms| = |gens|`).
* Entries of isometries: `natAbs_entry_le_of_mem_aut` (`|g i j| ≤ 2^{isoBits d (matBits Q)}`,
  Lemma 8, Eq. (20), through `IntBoundW.natAbs_entry_le_of_isQIsometry`) and
  `intMatBits_le_of_mem_aut` (`intMatBits g ≤ isoBits d (matBits Q) + 2`).
* Under the guard of the point filter (`pfGuard G C`, `G` positive definite): all of the above for
  `Q = C.gram G` and `S = C.gens` (`guard_lemma10F_bounds`).
* The coordinate records: `ratBits_coordRecords_le` (the entries have at most `2 relK m d b` bits
  for entries of the basis and of the records within `2^b`), `length_coordRecords`,
  `tupMax_coordRecords` (counts and arities are preserved).
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm Algorithm.PointFilterF PointFilterW PointFilterW.Heights

/-! ### Lemma 10's output -/

section Lemma10Sizes

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {d : ℕ}

/-- **The generators of `J` number at most `3^d · 3^d`**, for every input: they are the values of a
pruned list of permutations of `Fin (3^d)` (`PairStabilizer.pairStabGens`), and a pruned list has
at most `log₂` of the order of the group it generates, at most `(3^d)²` in `Sym(3^d)`. -/
theorem length_lemma10F_gens_le (S : List (GL (Fin d) ℤ)) :
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens.length ≤ 3 ^ d * 3 ^ d := by
  rw [Lemma10W.lemma10F_gens]
  unfold Lemma10W.GF
  rw [List.length_map]
  unfold Lemma10W.PSF PairStabilizer.pairStabGens
  exact (PermGroup.length_pruneBy_le _ _ _).trans (PermGroup.log_card_le _)

/-- The permutation images of the generators of `J` are as many as the generators. -/
theorem length_lemma10F_perms (S : List (GL (Fin d) ℤ)) :
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length =
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens.length :=
  List.length_map _

variable (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
  {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
  (hS : ∀ s ∈ S, IsQIsometry Q s)
include hHM hGK hRob hQ hS

/-- **`|Ω| ≤ 17 d`** (Lemma 10): the ground set of the canonization. -/
theorem lemma10F_m_le : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ≤ 17 * d :=
  (Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS).m_le

/-- **`|T| ≤ 2^{24 d}`** (Lemma 10): the transversal of `G/J`. -/
theorem lemma10F_T_length_le : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T.length ≤ 2 ^ (24 * d) :=
  (Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS).T_length

/-- The elements of the transversal are isometries of `Q`. -/
theorem lemma10F_T_mem_aut : ∀ t ∈ (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T, t ∈ aut Q :=
  fun t ht => closure_le_aut hS
    ((Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS).T_mem t ht)

/-- The inverses of the elements of the transversal are isometries of `Q`. -/
theorem lemma10F_T_inv_mem_aut : ∀ t ∈ (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T, t⁻¹ ∈ aut Q :=
  fun t ht => (aut Q).inv_mem (lemma10F_T_mem_aut hHM hGK hRob hQ hS t ht)

/-- The generators of `J` are isometries of `Q`. -/
theorem lemma10F_gens_mem_aut :
    ∀ g ∈ (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens, g ∈ aut Q :=
  fun g hg => closure_le_aut hS
    ((Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS).gens_mem g hg)

end Lemma10Sizes

/-! ### Entries of isometries -/

section Entries

variable {d : ℕ}

/-- **Entries of isometries** (Lemma 8, Eq. (20)): for a positive definite `Q`, every element of
`aut Q` has entries of absolute value at most `2^{isoBits d (matBits Q)}`. -/
theorem natAbs_entry_le_of_mem_aut {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {g : GL (Fin d) ℤ} (hg : g ∈ aut Q) (i j : Fin d) :
    (g.1 i j).natAbs ≤ 2 ^ IntBoundW.isoBits d (matBits Q) :=
  IntBoundW.natAbs_entry_le_of_isQIsometry hQ (le_matBits Q) hg i j

/-- The bits of an integer with absolute value at most `2^b`: at most `b + 2`. -/
theorem ratBits_intCast_le_of_natAbs_le {z : ℤ} {b : ℕ} (hz : z.natAbs ≤ 2 ^ b) :
    ratBits (z : ℚ) ≤ b + 2 := by
  unfold ratBits
  rw [Rat.num_intCast, Rat.den_intCast, Nat.log_one_right]
  have h : Nat.log 2 z.natAbs ≤ Nat.log 2 (2 ^ b) := Nat.log_mono_right hz
  rw [Nat.log_pow (by norm_num)] at h
  omega

/-- **The bits of the entries of an isometry**: `intMatBits g ≤ isoBits d (matBits Q) + 2`. -/
theorem intMatBits_le_of_mem_aut {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {g : GL (Fin d) ℤ} (hg : g ∈ aut Q) :
    intMatBits g.1 ≤ IntBoundW.isoBits d (matBits Q) + 2 :=
  Finset.sup_le fun i _ => Finset.sup_le fun j _ =>
    ratBits_intCast_le_of_natAbs_le (natAbs_entry_le_of_mem_aut hQ hg i j)

end Entries

/-! ### Under the guard of the point filter -/

section Guard

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {n n' : ℕ}

/-- **Lemma 10's output at a coset passing the guard**: for positive definite `G` and a coset `C`
with `pfGuard G C`, Lemma 10 on `C.gens` (with `Q = C.gram G`) has `|Ω| ≤ 17 C.d`, a transversal of
at most `2^{24 C.d}` elements whose elements and inverses have entries of at most
`isoBits C.d (matBits Q) + 2` bits, and at most `3^{C.d} · 3^{C.d}` generators of `J`, each with
entries of at most `isoBits C.d (matBits Q) + 2` bits. -/
theorem guard_lemma10F_bounds (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {C : CosetF n n'}
    (hg : pfGuard G C) :
    (Lemma10.lemma10F M P16 O15 O11 O6 OL C.gens).m ≤ 17 * C.d ∧
      (Lemma10.lemma10F M P16 O15 O11 O6 OL C.gens).T.length ≤ 2 ^ (24 * C.d) ∧
      (∀ t ∈ (Lemma10.lemma10F M P16 O15 O11 O6 OL C.gens).T,
        intMatBits t.1 ≤ IntBoundW.isoBits C.d (matBits (C.gram G)) + 2 ∧
        intMatBits t⁻¹.1 ≤ IntBoundW.isoBits C.d (matBits (C.gram G)) + 2) ∧
      (Lemma10.lemma10F M P16 O15 O11 O6 OL C.gens).gens.length ≤ 3 ^ C.d * 3 ^ C.d ∧
      (∀ g ∈ (Lemma10.lemma10F M P16 O15 O11 O6 OL C.gens).gens,
        intMatBits g.1 ≤ IntBoundW.isoBits C.d (matBits (C.gram G)) + 2) := by
  have hQ := posDef_gram_of_pfGuard hG hg
  have hS : ∀ s ∈ C.gens, IsQIsometry (C.gram G) s := hg.2
  refine ⟨lemma10F_m_le hHM hGK hRob hQ hS, lemma10F_T_length_le hHM hGK hRob hQ hS,
    fun t ht => ⟨intMatBits_le_of_mem_aut hQ (lemma10F_T_mem_aut hHM hGK hRob hQ hS t ht),
      intMatBits_le_of_mem_aut hQ (lemma10F_T_inv_mem_aut hHM hGK hRob hQ hS t ht)⟩,
    length_lemma10F_gens_le _,
    fun g hg' => intMatBits_le_of_mem_aut hQ (lemma10F_gens_mem_aut hHM hGK hRob hQ hS g hg')⟩

end Guard

/-! ### The coordinate records -/

section Coordinates

variable {m d : ℕ}

/-- The coordinate records preserve the number of records. -/
theorem length_coordRecords {B : Fin d → Vec m} {X : List (Record m)} {X₀ : List (Record d)}
    (h : coordRecords B X = some X₀) : X₀.length = X.length := by
  rw [CoordRecsF.coordRecords_eq] at h
  split_ifs at h
  rw [← Option.some.inj h, List.length_map]

/-- The coordinate records are the records mapped by `coordRec`. -/
theorem eq_map_of_coordRecords {B : Fin d → Vec m} {X : List (Record m)} {X₀ : List (Record d)}
    (h : coordRecords B X = some X₀) : X₀ = X.map (CoordRecsF.coordRec B) := by
  rw [CoordRecsF.coordRecords_eq] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- The coordinate records preserve the arities. -/
theorem tupMax_coordRecords {B : Fin d → Vec m} {X : List (Record m)} {X₀ : List (Record d)}
    (h : coordRecords B X = some X₀) : tupMax X₀ = tupMax X := by
  rw [eq_map_of_coordRecords h]
  unfold tupMax
  rw [List.map_map]
  congr 2
  funext r
  simp [CoordRecsF.coordRec]

/-- **The bits of the coordinate records** (`CosetOps.ratBits_sol_le`, the Bareiss solver's bounds):
if the entries of the basis `B` and of the records of `X` have numerators and denominators at most
`2^b`, every entry of the coordinate records has at most `2 relK m d b` bits. -/
theorem ratBits_coordRecords_le {B : Fin d → Vec m} {X : List (Record m)}
    {X₀ : List (Record d)} {b : ℕ} (hBb : ∀ k l, (B k l).num.natAbs ≤ 2 ^ b ∧ (B k l).den ≤ 2 ^ b)
    (hXb : ∀ r ∈ X, ∀ v ∈ r.2, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b)
    (h : coordRecords B X = some X₀) :
    ∀ r ∈ X₀, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ 2 * relK m d b := by
  have hall : ∀ r ∈ X, ∀ x ∈ r.2, (coordsIn B x).isSome := by
    rw [CoordRecsF.coordRecords_eq] at h
    split_ifs at h with hc
    exact hc
  rw [eq_map_of_coordRecords h]
  intro r hr v hv k
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hall r' hr' x hx)
  have hc' := hc
  rw [coordsIn_eq_map_solution] at hc'
  obtain ⟨s, hs, hsc⟩ := Option.map_eq_some_iff.1 hc'
  have e : CoordRecsF.coordsOf B x k = s.getD k 0 := by
    unfold CoordRecsF.coordsOf
    rw [hc, Option.getD_some, ← hsc]
  rw [e]
  exact CosetOps.ratBits_sol_le hBb (hXb r' hr' x hx) hs k

end Coordinates

end SingleExponentialLIP.WordRAM.PointFilterClosed
