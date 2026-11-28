import SingleExponentialLIP.Cost.PointFilterClosedTailLemma10

/-!
# The transversal loop and the union step of the point filter in closed form

The tail of the point filter of Corollary 1 of *Lattice Isomorphism in Single-Exponential Time via
the Geometry of Shortest Vectors* charges, besides Lemma 10, the transversal loop (`HitsW`: for each
`t` of Lemma 10's transversal `T`, the records `t⁻¹ Y₀` and the inner step `JTransW`, with the
[SW19] canonization on Lemma 10's ground set `Ω`) and the union step (`AsmW`: products, pruning
with the membership code, images). This file bounds both at uniform arguments, for isometries of a
positive definite form (the inputs under the point filter's guard), and puts the bounds in closed
form.

## Main results

* Bits of records mapped by an integral matrix: `ratBits_mulVec_le`, `recBits_map_recAct_le`
  (`mapB d bT cB = 2 (d (bT + cB + 5) + 2)` for entries of the matrix within `2^{bT}` and of the
  vectors within `cB` bits); `tupMax_map_recAct`, `tupMax_append_le`, `recBits_append_le`.
* **The [SW19] output** (`CanonLabelingCode.run_size`): `length_hits_snd_le` (the generators of
  `J_X` of every pair of the transversal loop are at most
  `clBound CLC d m |gens| |perms| (|X| + |Y|)`).
* **`hitsTime_le`**, **`hitsAlloc_le`**: the transversal loop at uniform arguments, with `|T| ≤
  2^{24 d}`, `m = |Ω| ≤ 17 d`, `|gens| = |perms| ≤ 3^d · 3^d` (Lemma 10), bit bounds `bQ` of `Q`
  and `cB` of the coordinate records, record counts `R` and arities `K`.
* **`asmCost_le`**: the union step at uniform arguments.
* `hitsBound_polyB`, `asmBound_polyB`: the uniform bounds are polynomial in
  `2^d (d + n' + bQ + cB + β + R + K + 1)` (`d`, and `m ≤ 17 d` in the [SW19] bound `2^{c m}`,
  occur in exponents; the record counts and arities only polynomially).
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm Algorithm.PointFilterF PointFilterW PointFilterW.Heights

/-! ### Bits of mapped records -/

section Mapped

variable {d : ℕ}

/-- The bit bound of the entries of `g x` for entries of `g` within `2^{bT}` and of `x` within `cB`
bits: `2 (d (bT + cB + 5) + 2)` (`ht_sum_le_of_le`, `ht_mul_le`). -/
def mapB (d bT cB : ℕ) : ℕ := 2 * (d * (bT + 2 + (cB + 2) + 1) + 2)

/-- **The bits of `g x`**. -/
theorem ratBits_mulVec_le {g : GL (Fin d) ℤ} {x : Fin d → ℚ} {bT cB : ℕ}
    (hg : ∀ i j, (g.1 i j).natAbs ≤ 2 ^ bT) (hx : ∀ k, ratBits (x k) ≤ cB) (i : Fin d) :
    ratBits ((ratMat g.1).mulVec x i) ≤ mapB d bT cB := by
  refine (GramRealizeW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2 ?_)
  have e : (ratMat g.1).mulVec x i = ∑ j, (g.1 i j : ℚ) * x j := rfl
  rw [e]
  have h := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => (g.1 i j : ℚ) * x j) (h := bT + 2 + (cB + 2)) fun j _ => by
      refine (ht_mul_le _ _).trans (Nat.add_le_add (ht_intCast_le_of_natAbs_le (hg i j)) ?_)
      have h' := num_den_le_of_ratBits_le (hx j)
      exact ht_le_of_le_two_pow h'.1 h'.2
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- **The bits of records mapped by `g`**. -/
theorem recBits_map_recAct_le {g : GL (Fin d) ℤ} {Y : List (Record d)} {bT cB : ℕ}
    (hg : ∀ i j, (g.1 i j).natAbs ≤ 2 ^ bT) (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ cB) :
    recBits (Y.map (CanonTransporter.recAct g)) ≤ mapB d bT cB := by
  refine recBits_le_of fun r hr v hv i => ?_
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  exact ratBits_mulVec_le hg (hY r' hr' x hx) i

/-- Mapping records keeps their arities. -/
theorem tupMax_map_recAct (g : GL (Fin d) ℤ) (Y : List (Record d)) :
    tupMax (Y.map (CanonTransporter.recAct g)) = tupMax Y := by
  unfold tupMax
  rw [List.map_map]
  congr 2
  funext r
  simp [CanonTransporter.recAct, CanonTransporter.tupAct]

/-- `recBits` of an append. -/
theorem recBits_append_le {X Y : List (Record d)} {b : ℕ} (hX : recBits X ≤ b)
    (hY : recBits Y ≤ b) : recBits (X ++ Y) ≤ b :=
  recBits_le_of fun r hr v hv i => by
    rcases List.mem_append.1 hr with hr | hr
    · exact (ratBits_le_recBits hr hv i).trans hX
    · exact (ratBits_le_recBits hr hv i).trans hY

/-- `tupMax` of an append. -/
theorem tupMax_append_le {X Y : List (Record d)} {K : ℕ} (hX : tupMax X ≤ K)
    (hY : tupMax Y ≤ K) : tupMax (X ++ Y) ≤ K :=
  tupMax_le_of fun r hr => by
    rcases List.mem_append.1 hr with hr | hr
    · exact (length_le_tupMax hr).trans hX
    · exact (length_le_tupMax hr).trans hY

end Mapped

/-! ### The generators of `J_X` ([SW19]) -/

section SW19

variable {CL : CanonLabelingOracle} {M : MembershipOracle} {d m : ℕ}

/-- **The generators of `J_X` of every pair of the transversal loop**: at most the [SW19] bound
`clBound CLC d m |gens| |perms| (|X| + |Y|)` (`CanonLabelingCode.run_size`,
`JTransW.cl_le_clBound`). -/
theorem length_hits_snd_le (CLC : CanonLabelingCode CL) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (T : List (GL (Fin d) ℤ))
    (X Y : List (Record d)) :
    ∀ p ∈ hitsF CL M Q gens perms T X Y,
      p.2.length ≤ JTransW.clBound CLC d m gens.length perms.length (X.length + Y.length) := by
  intro p hp
  obtain ⟨t, -, hq⟩ := List.mem_filterMap.1 hp
  obtain ⟨⟨h, H⟩, hj, rfl⟩ := Option.map_eq_some_iff.1 hq
  unfold jTransporterF at hj
  dsimp only at hj
  split_ifs at hj
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
  show (List.map _ _).length ≤ _
  rw [List.length_map]
  have h1 := CLC.run_size (CanonTransporter.encodeIn M Q gens perms
    (X ++ Y.map (CanonTransporter.recAct t⁻¹)) X) 1 (CanonTransporter.symGens m)
  have h2 := JTransW.cl_le_clBound CLC M Q gens perms
    (R := X ++ Y.map (CanonTransporter.recAct t⁻¹)) (X := X) (by simp)
  rw [List.length_append, List.length_map] at h2
  exact h1.trans h2

end SW19

/-! ### The transversal loop at uniform arguments -/

section Hits

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The bit bound of the entries of the isometries of a form with entries of `bQ` bits:
`isoBits d bQ + 2`. -/
abbrev isoBB (d bQ : ℕ) : ℕ := IntBoundW.isoBits d bQ + 2

/-- The bit bound of the records handed to the inner step: those of `X₀`, of `Y₀` mapped by an
isometry, and of `Q`. -/
abbrev hitsBits (d bQ cB : ℕ) : ℕ := max bQ (max cB (mapB d (IntBoundW.isoBits d bQ) cB))

/-- **The cost of one element of the transversal at uniform arguments** (`HitsW.iterCost`): the
columns of `t⁻¹`, the records `t⁻¹ Y₀` (`RecMapW`), the inner step `JTransW` (degree
`m ≤ 17 d`, at most `3^d · 3^d` generators of `J`, `R` records on each side of arity `K`), and the
product `t h_t` (`GLMulW`). -/
def hitsIterB (MC : MembershipCode M) (CLC : CanonLabelingCode CL) (d bQ cB R K : ℕ) : ℕ :=
  ColsOfIntW.time d + ColsOfIntW.alloc d +
    RecMapW.time d (max (isoBB d bQ) cB) R K + RecMapW.alloc d (max (isoBB d bQ) cB) R K +
    JTransW.time MC CLC d (hitsBits d bQ cB) K (17 * d) (3 ^ d * 3 ^ d) (3 ^ d * 3 ^ d) R R +
    JTransW.alloc MC CLC d (hitsBits d bQ cB) K (17 * d) (3 ^ d * 3 ^ d) (3 ^ d * 3 ^ d) R R +
    GLMulW.time d (VecTransporterW.isoL d bQ) + GLMulW.alloc d (VecTransporterW.isoL d bQ) + 100

variable (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
  (MC : MembershipCode M) (CLC : CanonLabelingCode CL) {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
  (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
  {X₀ Y₀ : List (Record d)} {bQ cB R K : ℕ} (hbQ : matBits Q ≤ bQ)
  (hX : ∀ r ∈ X₀, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ cB)
  (hY : ∀ r ∈ Y₀, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ cB) (hXR : X₀.length ≤ R)
  (hYR : Y₀.length ≤ R) (hXK : tupMax X₀ ≤ K) (hYK : tupMax Y₀ ≤ K)
include hHM hGK hRob hQ hS hbQ hX hY hXR hYR hXK hYK

/-- **One element of the transversal at uniform arguments.** -/
theorem iterCost_le :
    ∀ t ∈ (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T,
      HitsW.iterCost MC CLC (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens.length
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length Q X₀ Y₀ t ≤
        hitsIterB MC CLC d bQ cB R K := by
  intro t ht
  have hinv := lemma10F_T_inv_mem_aut hHM hGK hRob hQ hS t ht
  have hiso : IntBoundW.isoBits d (matBits Q) ≤ IntBoundW.isoBits d bQ :=
    IntBoundW.isoBits_mono le_rfl hbQ
  have hent : ∀ i j, (t⁻¹.1 i j).natAbs ≤ 2 ^ IntBoundW.isoBits d bQ := fun i j =>
    (natAbs_entry_le_of_mem_aut hQ hinv i j).trans (Nat.pow_le_pow_right (by norm_num) hiso)
  have hβ : HitsW.βT Y₀ t ≤ max (isoBB d bQ) cB := by
    have h1 := intMatBits_le_of_mem_aut hQ hinv
    have h2 : intMatBits t⁻¹.1 ≤ isoBB d bQ := by
      show intMatBits t⁻¹.1 ≤ IntBoundW.isoBits d bQ + 2
      omega
    exact max_le_max h2 (recBits_le_of hY)
  have hYm := recBits_map_recAct_le (Y := Y₀) hent hY
  have hb : HitsW.bT Q X₀ Y₀ t ≤ hitsBits d bQ cB :=
    max_le_max hbQ (recBits_append_le ((recBits_le_of hX).trans (le_max_left _ _))
      (hYm.trans (le_max_right _ _)))
  have hk : HitsW.kT X₀ Y₀ t ≤ K :=
    tupMax_append_le hXK (by rw [tupMax_map_recAct]; exact hYK)
  have hm := lemma10F_m_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL)
    hHM hGK hRob hQ hS
  have hs := length_lemma10F_gens_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) S
  have hnp : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length ≤ 3 ^ d * 3 ^ d := by
    rw [length_lemma10F_perms]; exact hs
  have hYl : (Y₀.map (CanonTransporter.recAct t⁻¹)).length ≤ R := by
    rw [List.length_map]; exact hYR
  have hD : HitsW.isoD Q ≤ VecTransporterW.isoL d bQ := VecTransporterW.isoL_mono le_rfl hbQ
  have hRY : RecMapW.time d (HitsW.βT Y₀ t) Y₀.length (tupMax Y₀) ≤
      RecMapW.time d (max (isoBB d bQ) cB) R K := by gcongr
  have hRY' : RecMapW.alloc d (HitsW.βT Y₀ t) Y₀.length (tupMax Y₀) ≤
      RecMapW.alloc d (max (isoBB d bQ) cB) R K := by gcongr
  have hJ := JTransW.time_mono (C := MC) (CL := CLC) (d := d) (d' := d) le_rfl hb hk hm hs hnp
    hXR hYl
  have hJ' := JTransW.alloc_mono (C := MC) (CL := CLC) (d := d) (d' := d) le_rfl hb hk hm hs hnp
    hXR hYl
  have hG : GLMulW.time d (HitsW.isoD Q) ≤ GLMulW.time d (VecTransporterW.isoL d bQ) := by gcongr
  have hG' : GLMulW.alloc d (HitsW.isoD Q) ≤ GLMulW.alloc d (VecTransporterW.isoL d bQ) := by
    gcongr
  unfold HitsW.iterCost hitsIterB
  omega

/-- **The transversal loop at uniform arguments**: at most `2^{24 d}` elements, each within
`hitsIterB`. -/
theorem hitsTime_le :
    HitsW.time MC CLC (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens.length
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length Q
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T X₀ Y₀ ≤
      2 ^ (24 * d) * (hitsIterB MC CLC d bQ cB R K + 2) + 10 := by
  have hT := lemma10F_T_length_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) hHM hGK hRob hQ hS
  have hmax : HitsW.iterMax MC CLC (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens.length
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length Q
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T X₀ Y₀ ≤ hitsIterB MC CLC d bQ cB R K := by
    unfold HitsW.iterMax
    refine lmax_le_of fun a ha => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact iterCost_le hHM hGK hRob MC CLC hQ hS hbQ hX hY hXR hYR hXK hYK t ht
  unfold HitsW.time
  have := Nat.mul_le_mul hT (Nat.add_le_add_right hmax 2)
  omega

/-- **The cells of the transversal loop at uniform arguments.** -/
theorem hitsAlloc_le :
    HitsW.alloc MC CLC (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens.length
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length Q
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T X₀ Y₀ ≤
      2 ^ (24 * d) * hitsIterB MC CLC d bQ cB R K := by
  have hT := lemma10F_T_length_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) hHM hGK hRob hQ hS
  have hmax : HitsW.iterMax MC CLC (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens.length
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length Q
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T X₀ Y₀ ≤ hitsIterB MC CLC d bQ cB R K := by
    unfold HitsW.iterMax
    refine lmax_le_of fun a ha => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact iterCost_le hHM hGK hRob MC CLC hQ hS hbQ hX hY hXR hYR hXK hYK t ht
  unfold HitsW.alloc
  exact Nat.mul_le_mul hT hmax

end Hits

/-! ### The union step at uniform arguments -/

section Asm

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- `AsmW.someCost` with the rank `d` and the target dimension `n'` as arguments. -/
def asmSomeB (MC : MembershipCode M) (d n' L β nHv nhv : ℕ) : ℕ :=
  nHv * 10 + nhv * 4 + 30 + (nhv * (MatMulW.time d L L + 22) + 2) + 4 +
    (MatPruneW.time MC (nHv + nhv) d L + ImageW.time d n' β + 30) +
    (1 + nHv + nhv + nhv * MatMulW.alloc d L L + MatPruneW.alloc MC (nHv + nhv) d +
      ImageW.alloc d n' β + 3)

/-- `someCost` is `asmSomeB` at `C.d` and `n'`. -/
theorem someCost_eq (MC : MembershipCode M) {n n' : ℕ} (C : CosetF n n') (L β nHv nhv : ℕ) :
    AsmW.someCost MC C L β nHv nhv = asmSomeB MC C.d n' L β nHv nhv :=
  rfl

/-- **The union step at uniform arguments**: for the pairs of the transversal loop at Lemma 10's
output on isometries `S` of a positive definite `Q` (rank `d = C.d`), with `famBits C.rep ≤ β`,
`matBits Q ≤ bQ` and at most `R` records on each side, the union step costs at most
`asmSomeB MC d n' (isoL d bQ) (max β (isoBB d bQ)) (clBound …) 2^{24 d} + 20`. -/
theorem asmCost_le (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (MC : MembershipCode M) (CLC : CanonLabelingCode CL) {n n' : ℕ} (C : CosetF n n')
    {Q : Matrix (Fin C.d) (Fin C.d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin C.d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) {X₀ Y₀ : List (Record C.d)} {bQ R β : ℕ}
    (hbQ : matBits Q ≤ bQ) (hXR : X₀.length ≤ R) (hYR : Y₀.length ≤ R)
    (hβ : famBits C.rep ≤ β) :
    AsmW.cost MC C Q (hitsF CL M Q (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        X₀ Y₀) ≤
      asmSomeB MC C.d n' (VecTransporterW.isoL C.d bQ) (max β (isoBB C.d bQ))
        (JTransW.clBound CLC C.d (17 * C.d) (3 ^ C.d * 3 ^ C.d) (3 ^ C.d * 3 ^ C.d) (R + R))
        (2 ^ (24 * C.d)) + 20 := by
  have hspec := Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS
  have hρ : CanonTransporter.IsFaithfulRep (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms (Lemma10.rhoF M P16 O15 O11 O6 OL S) :=
    ⟨hspec.map_mul, hspec.injOn, hspec.perms_eq⟩
  have hgQ : ∀ g ∈ (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens, IsQIsometry Q g :=
    fun g hg => closure_le_aut hS (hspec.gens_mem g hg)
  have hTQ : ∀ t ∈ (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T, IsQIsometry Q t :=
    fun t ht => closure_le_aut hS (hspec.T_mem t ht)
  have haut := HitsF.mem_aut_of_mem_hitsF CL M hQ hgQ hρ hTQ X₀ Y₀
  have hH := length_hits_snd_le (M := M) CLC Q (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T X₀ Y₀
  have hlen : (hitsF CL M Q (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
      X₀ Y₀).length ≤ 2 ^ (24 * C.d) :=
    (List.length_filterMap_le _ _).trans (hspec.T_length)
  have hm := hspec.m_le
  have hs := length_lemma10F_gens_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) S
  have hnp : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length ≤ 3 ^ C.d * 3 ^ C.d := by
    rw [length_lemma10F_perms]; exact hs
  have hcl : JTransW.clBound CLC C.d (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens.length
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms.length (X₀.length + Y₀.length) ≤
      JTransW.clBound CLC C.d (17 * C.d) (3 ^ C.d * 3 ^ C.d) (3 ^ C.d * 3 ^ C.d) (R + R) :=
    JTransW.clBound_mono le_rfl hm hs hnp (by omega)
  have hD : HitsW.isoD Q ≤ VecTransporterW.isoL C.d bQ := VecTransporterW.isoL_mono le_rfl hbQ
  generalize hhits : hitsF CL M Q (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
      (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
      X₀ Y₀ = L at haut hH hlen
  cases L with
  | nil =>
    show 20 ≤ _
    omega
  | cons p rest =>
    obtain ⟨v, H⟩ := p
    show AsmW.someCost MC C (HitsW.isoD Q) (AsmW.imgB C v) H.length (rest.length + 1) + 20 ≤ _
    have hv : v ∈ aut Q := (haut (v, H) List.mem_cons_self).1
    have hHl : H.length ≤
        JTransW.clBound CLC C.d (17 * C.d) (3 ^ C.d * 3 ^ C.d) (3 ^ C.d * 3 ^ C.d) (R + R) :=
      (hH (v, H) List.mem_cons_self).trans hcl
    have himg : AsmW.imgB C v ≤ max β (isoBB C.d bQ) := by
      have h1 := intMatBits_le_of_mem_aut hQ hv
      have h2 : IntBoundW.isoBits C.d (matBits Q) ≤ IntBoundW.isoBits C.d bQ :=
        IntBoundW.isoBits_mono le_rfl hbQ
      have h3 : intMatBits v.1 ≤ isoBB C.d bQ := by
        show intMatBits v.1 ≤ IntBoundW.isoBits C.d bQ + 2
        omega
      exact max_le_max hβ h3
    have hrest : rest.length + 1 ≤ 2 ^ (24 * C.d) := by
      have := hlen
      simp only [List.length_cons] at this
      exact this
    rw [← someCost_eq]
    exact Nat.add_le_add_right (AsmW.someCost_mono hD himg hHl hrest) 20

end Asm

/-! ### Closed forms -/

section Closed

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The transversal loop (instructions and cells) at uniform arguments. -/
def hitsB (MC : MembershipCode M) (CLC : CanonLabelingCode CL) (d bQ cB R K : ℕ) : ℕ :=
  2 ^ (24 * d) * (hitsIterB MC CLC d bQ cB R K + 2) + 10 +
    2 ^ (24 * d) * hitsIterB MC CLC d bQ cB R K

/-- The size of the domain `(d, bQ, cB, R, K)`: `2^d (d + bQ + cB + R + K + 1)`. -/
def hitsSz (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ x.1 * (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1)

set_option maxHeartbeats 1000000 in
/-- **The transversal loop at uniform arguments is polynomial** in `2^d (d + bQ + cB + R + K + 1)`:
`d` occurs in exponents (`2^{24 d}`, `3^d`, and the [SW19] bound `2^{c · 17 d}`), the bit bounds,
the record counts and the arities polynomially. -/
theorem hitsB_polyB (MC : MembershipCode M) (CLC : CanonLabelingCode CL) :
    PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      hitsB MC CLC x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hd : LogB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1) :=
    LogB.of_two_pow_le fun x => by
      unfold hitsSz
      exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) :=
    PolyB.of_le_size fun x => by
      unfold hitsSz
      exact (by omega : x.2.1 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1).trans
        (le_two_pow_mul _ _)
  have h3 : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
    PolyB.of_le_size fun x => by
      unfold hitsSz
      exact (by omega : x.2.2.1 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1).trans
        (le_two_pow_mul _ _)
  have h4 : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) :=
    PolyB.of_le_size fun x => by
      unfold hitsSz
      exact (by omega : x.2.2.2.1 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1).trans
        (le_two_pow_mul _ _)
  have h5 : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2) :=
    PolyB.of_le_size fun x => by
      unfold hitsSz
      exact (by omega : x.2.2.2.2 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1).trans
        (le_two_pow_mul _ _)
  have hI : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      hitsIterB MC CLC x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
    unfold hitsIterB hitsBits isoBB mapB
    fun_prop
  unfold hitsB
  fun_prop

/-- The union step at uniform arguments. -/
def asmB (MC : MembershipCode M) (CLC : CanonLabelingCode CL) (d n' bQ β R : ℕ) : ℕ :=
  asmSomeB MC d n' (VecTransporterW.isoL d bQ) (max β (isoBB d bQ))
    (JTransW.clBound CLC d (17 * d) (3 ^ d * 3 ^ d) (3 ^ d * 3 ^ d) (R + R)) (2 ^ (24 * d)) + 20

set_option maxHeartbeats 1000000 in
/-- **The union step at uniform arguments is polynomial** in `2^d (d + n' + bQ + β + R + 1)`. -/
theorem asmB_polyB (MC : MembershipCode M) (CLC : CanonLabelingCode CL) :
    PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      asmB MC CLC x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hd : LogB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1) :=
    LogB.of_two_pow_le fun x => by
      unfold hitsSz
      exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) :=
    PolyB.of_le_size fun x => by
      unfold hitsSz
      exact (by omega : x.2.1 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1).trans
        (le_two_pow_mul _ _)
  have h3 : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
    PolyB.of_le_size fun x => by
      unfold hitsSz
      exact (by omega : x.2.2.1 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1).trans
        (le_two_pow_mul _ _)
  have h4 : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) :=
    PolyB.of_le_size fun x => by
      unfold hitsSz
      exact (by omega : x.2.2.2.1 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1).trans
        (le_two_pow_mul _ _)
  have h5 : PolyB hitsSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2) :=
    PolyB.of_le_size fun x => by
      unfold hitsSz
      exact (by omega : x.2.2.2.2 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 + 1).trans
        (le_two_pow_mul _ _)
  unfold asmB asmSomeB isoBB
  fun_prop

end Closed

end SingleExponentialLIP.WordRAM.PointFilterClosed
