import SingleExponentialLIP.Cost.PointFilterClosedSizes
import SingleExponentialLIP.Cost.PointFilterClosedOuter

/-!
# Sizes of the data-dependent counts of Lemma 10's word-RAM cost

The instruction bound of Lemma 10's word-RAM code (`Lemma10W.time`, `WordRAM/Groups/Lemma10.lean`)
of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* is a sum of
stage bounds evaluated at Level-F intermediate values of `lemma10F`. This file bounds the counts in
them that the existing bounds (`Lemma10W.length_gRF_le`, `length_TsF_le`, `length_hT_snd_le`,
`length_PTF_le`, `time3_le`, `time6a_le`, …) leave open, so that the stage bounds can be evaluated
at uniform arguments.

## Main results

* **The generators of `H`** (Lemma 9's stabilizer of the radical point): `length_hT_fst_le`,
  `|H| ≤ (3^d + (3^d + 2^d))²`, for every input (a pointwise stabilizer computed by `pstab` is a
  pruned list, `PermGroup.length_pstab_le`, `PermGroup.log_card_le`).
* **The generator lists of the socle factors**: `length_le_of_mem_socleFactorsF` (every factor
  list has at most `c₁₁ (N + B + 2 |gR|)` generators, with `B` the output bound of [KL90] P15(i)
  and P6(i): the strengthened P6(i) contract keeps the products along the iteration uniformly
  bounded), hence `facL_le`: `facL ≤ facB K d |S|`.
* `length_IBF_le`, `length_PSF_le` (`|I_B|`, `|gens of J| ≤ 3^d · 3^d`).
* **The program lengths of the orbit searches** (Level F, any action): every program of an orbit
  list `actOrbit` has at most `2 |L|` instructions (`progLe_actOrbit`); hence `progL_PTF_le`
  (`progL (PTF …) ≤ 2 |PTF|`) and `progL_PSF_le` (`progL (PSF …) ≤ 4 |PTF| + 4`, the Schreier
  generators `t⁻¹ s t'` of the orbit, pruned).
* **The generating pairs** (`AssignW`): `factorTime_le`, `assignTime_le` (the cost of the
  assignment at uniform bounds on the factor lists, the [LST26] degree and image count, and the
  order `M` of each factor), with `run_lst_le` ([LST26] `run_size`) and, under the hypotheses of
  `lemma10F_spec`, `length_eltProgs_le` (`M = [S̃ᵢ : R] ≤ |S_B| ≤ 240^d`, [Rob24]).
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm

/-! ### The generators of `H` (Lemma 9) -/

section HGens

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle} {d : ℕ}

/-- **The generators of `H` number at most `(3^d + (3^d + 2^d))²`**, for every input: they are the
values of the pruned pointwise stabilizer `pstab` in `Sym(3^d + (3^d + 2^d))`, or the empty list
if the search of Lemma 9 fails. -/
theorem length_hT_fst_le (S : List (GL (Fin d) ℤ)) :
    (Lemma10W.hT M P16 S).1.length ≤
      (3 ^ d + (3 ^ d + 2 ^ d)) * (3 ^ d + (3 ^ d + 2 ^ d)) := by
  unfold Lemma10W.hT
  rcases hrr : RadicalRemoval.removeRadical M P16 S with _ | ⟨Hg, T₁⟩
  · simp
  · simp only [Option.getD_some]
    simp only [RadicalRemoval.removeRadical] at hrr
    obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.1 hrr
    simp only [Prod.mk.injEq] at hz
    obtain ⟨rfl, -⟩ := hz
    unfold RadicalRemoval.stabGensAt
    rw [List.length_map]
    exact (PermGroup.length_pstab_le _ _ _).trans (PermGroup.log_card_le _)

end HGens

/-! ### The socle factors -/

section Socle

variable {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle}
  {O6 : QuotientCentralizerOracle} {N : ℕ}

/-- Every factor list produced by the iteration from a product of at most `B` generators has at
most `c₁₁ (N + B + 2 |gR|)` generators, if every output of [KL90] P6(i) has at most `B`. -/
theorem length_le_of_mem_socleFactorsLoop (C11 : QuotientChiefSeriesCode O11)
    {gG gR : List (Equiv.Perm (Fin N))} {B : ℕ}
    (hB : ∀ gA gB : List (Equiv.Perm (Fin N)), (O6.run gG gR gA gB).length ≤ B) :
    ∀ (fuel : ℕ) (gP : List (Equiv.Perm (Fin N))), gP.length ≤ B →
      ∀ gT ∈ socleFactorsLoop O11 O6 gG gR fuel gP,
        gT.length ≤ citedPolyBound C11.c (N + B + 2 * gR.length)
  | 0, _, _ => by simp [socleFactorsLoop]
  | fuel + 1, gP, hP => by
    intro gT hgT
    unfold socleFactorsLoop at hgT
    split at hgT
    · simp at hgT
    · rename_i gT' hh
      rcases List.mem_cons.1 hgT with rfl | hmem
      · exact (SocleFactorsW.length_le_of_head?_eq_some C11 hh).trans
          (citedPolyBound_le_of_le _ (by omega))
      · exact length_le_of_mem_socleFactorsLoop C11 hB fuel _ (hB _ _) gT hmem

/-- **The generator lists of the socle factors**: every list of `socleFactorsF` has at most
`c₁₁ (N + B + 2 |gR|)` generators, `B = max (c₁₅-bound) (c₆-bound)` at `permListsSize [gG, gR]`
(the strengthened [KL90] P6(i) contract, `QuotientCentralizerCode.run_size`). -/
theorem length_le_of_mem_socleFactorsF (C15 : QuotientSocleCode O15)
    (C11 : QuotientChiefSeriesCode O11) (C6 : QuotientCentralizerCode O6)
    {gG gR : List (Equiv.Perm (Fin N))} :
    ∀ gT ∈ socleFactorsF O15 O11 O6 gG gR,
      gT.length ≤ citedPolyBound C11.c (N + max (citedPolyBound C15.c (permListsSize [gG, gR]))
        (citedPolyBound C6.c (permListsSize [gG, gR])) + 2 * gR.length) :=
  length_le_of_mem_socleFactorsLoop C11
    (fun gA gB => le_max_of_le_right (C6.run_size gG gR gA gB)) _ _
    (le_max_of_le_left (C15.run_size gG gR))

/-- `permListsSize` of two lists. -/
theorem permListsSize_two (gG gR : List (Equiv.Perm (Fin N))) :
    permListsSize [gG, gR] = N + (gG.length + gR.length) := by
  simp [permListsSize]

end Socle

section Lemma10Counts

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {d : ℕ}

/-- The bound of [KL90] P16(i) on the radical generators (`Lemma10W.rB`). -/
abbrev rBd (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (d s : ℕ) : ℕ :=
  citedPolyBound K.CP.c (3 ^ d + s)

/-- **The uniform bound on the factor lists** (`facL`) of Lemma 10, for dimension `d` and `s`
generators. -/
def facB (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (d s : ℕ) : ℕ :=
  citedPolyBound K.C11.c (3 ^ d + max (citedPolyBound K.C15.c (3 ^ d + (s + rBd K d s)))
    (citedPolyBound K.C6.c (3 ^ d + (s + rBd K d s))) + 2 * rBd K d s) + rBd K d s

/-- **`facL ≤ facB`**: the largest generator list of a socle factor, plus the radical generators. -/
theorem facL_le (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (S : List (GL (Fin d) ℤ)) :
    Lemma10W.facL (Lemma10W.TsF P16 O15 O11 O6 S) (Lemma10W.gRF P16 S) ≤ facB K d S.length := by
  have hR : (RadicalRemoval.radicalPerms P16 S).length ≤ rBd K d S.length :=
    Lemma10W.length_gRF_le K S
  have hsz : permListsSize [S.map permOf3, RadicalRemoval.radicalPerms P16 S] ≤
      3 ^ d + (S.length + rBd K d S.length) := by
    rw [permListsSize_two, List.length_map]
    omega
  have hmax : max (citedPolyBound K.C15.c
        (permListsSize [S.map permOf3, RadicalRemoval.radicalPerms P16 S]))
      (citedPolyBound K.C6.c (permListsSize [S.map permOf3, RadicalRemoval.radicalPerms P16 S])) ≤
      max (citedPolyBound K.C15.c (3 ^ d + (S.length + rBd K d S.length)))
        (citedPolyBound K.C6.c (3 ^ d + (S.length + rBd K d S.length))) :=
    max_le_max (citedPolyBound_le_of_le _ hsz) (citedPolyBound_le_of_le _ hsz)
  have hT : ∀ gT ∈ socleFactorsF O15 O11 O6 (S.map permOf3) (RadicalRemoval.radicalPerms P16 S),
      gT.length ≤ citedPolyBound K.C11.c (3 ^ d + max (citedPolyBound K.C15.c
        (3 ^ d + (S.length + rBd K d S.length)))
        (citedPolyBound K.C6.c (3 ^ d + (S.length + rBd K d S.length))) +
          2 * rBd K d S.length) := by
    intro gT hgT
    refine (length_le_of_mem_socleFactorsF K.C15 K.C11 K.C6 gT hgT).trans
      (citedPolyBound_le_of_le _ ?_)
    omega
  have hfold : ((socleFactorsF O15 O11 O6 (S.map permOf3)
      (RadicalRemoval.radicalPerms P16 S)).map List.length).foldr max 0 ≤
      citedPolyBound K.C11.c (3 ^ d + max (citedPolyBound K.C15.c
        (3 ^ d + (S.length + rBd K d S.length)))
        (citedPolyBound K.C6.c (3 ^ d + (S.length + rBd K d S.length))) +
          2 * rBd K d S.length) :=
    lmax_le_of fun a ha => by
      obtain ⟨gT, hgT, rfl⟩ := List.mem_map.1 ha
      exact hT gT hgT
  show ((socleFactorsF O15 O11 O6 (S.map permOf3)
      (RadicalRemoval.radicalPerms P16 S)).map List.length).foldr max 0 +
      (RadicalRemoval.radicalPerms P16 S).length ≤ facB K d S.length
  unfold facB
  omega

/-- `|I_B| ≤ 3^d · 3^d`. -/
theorem length_IBF_le (S : List (GL (Fin d) ℤ)) :
    (Lemma10W.IBF M P16 O15 O11 O6 OL S).length ≤ 3 ^ d * 3 ^ d :=
  (Lemma10.ibGens_sublist (M := M) (OL := OL)).length_le.trans (Lemma10W.length_TsF_le S)

/-- `|ibIdx| ≤ 3^d · 3^d`. -/
theorem length_ibIdx_le (S : List (GL (Fin d) ℤ)) :
    (Lemma10.ibIdx M OL (Lemma10W.TsF P16 O15 O11 O6 S) (Lemma10W.gRF P16 S)).length ≤
      3 ^ d * 3 ^ d :=
  (Lemma10W.length_ibIdx_le_TsF S).trans (Lemma10W.length_TsF_le S)

/-- **The generators of `J` with programs number at most `3^d · 3^d`** (a pruned list). -/
theorem length_PSF_le (S : List (GL (Fin d) ℤ)) :
    (Lemma10W.PSF M P16 O15 O11 O6 OL S).length ≤ 3 ^ d * 3 ^ d := by
  unfold Lemma10W.PSF PairStabilizer.pairStabGens
  exact (PermGroup.length_pruneBy_le _ _ _).trans (PermGroup.log_card_le _)

end Lemma10Counts

/-! ### Program lengths of the orbit searches (Level F) -/

section Programs

open PairStabilizer

variable {Γ X : Type*} [Group Γ] (act : Γ → X → X) (r : X → X → Bool) (S : List Γ)

/-- Every program of a list has at most `2 |L|` instructions. -/
def ProgLe (L : List (X × SLP)) : Prop := ∀ z ∈ L, z.2.length ≤ 2 * L.length

/-- One search step keeps `ProgLe` (the new program `gen i · p` has two more instructions than the
program `p` of a listed entry). -/
theorem progLe_actStep {acc : List (X × SLP)} (h : ProgLe acc) {t : (X × SLP) × ℕ}
    (ht : t.1 ∈ acc) : ProgLe (actStep act r S acc t) := by
  unfold actStep
  split_ifs
  · exact h
  · intro z hz
    rw [List.length_append, List.length_singleton]
    rcases List.mem_append.1 hz with hz | hz
    · exact (h z hz).trans (by omega)
    · rw [List.mem_singleton] at hz
      subst hz
      have := h t.1 ht
      simp only [SLP.length_mul, SLP.length_gen]
      omega

/-- One search step only appends. -/
theorem subset_actStep (acc : List (X × SLP)) (t : (X × SLP) × ℕ) :
    acc ⊆ actStep act r S acc t := by
  unfold actStep
  split_ifs
  · exact List.Subset.refl _
  · exact List.subset_append_left _ _

/-- A fold of search steps over tasks from `L ⊆ acc` keeps `ProgLe` and `L ⊆ acc`. -/
theorem progLe_foldl_actStep {L : List (X × SLP)} :
    ∀ (ts : List ((X × SLP) × ℕ)) (acc : List (X × SLP)), (∀ t ∈ ts, t.1 ∈ L) → L ⊆ acc →
      ProgLe acc → ProgLe (ts.foldl (actStep act r S) acc) ∧ L ⊆ ts.foldl (actStep act r S) acc
  | [], _, _, hL, h => ⟨h, hL⟩
  | t :: ts, acc, hts, hL, h => by
    rw [List.foldl_cons]
    exact progLe_foldl_actStep ts _ (fun t' ht' => hts t' (List.mem_cons_of_mem t ht'))
      (List.Subset.trans hL (subset_actStep act r S acc t))
      (progLe_actStep act r S h (hL (hts t List.mem_cons_self)))

/-- One round keeps `ProgLe`. -/
theorem progLe_actRound {L : List (X × SLP)} (h : ProgLe L) : ProgLe (actRound act r S L) := by
  unfold actRound
  refine (progLe_foldl_actStep act r S (L := L) _ L (fun t ht => ?_) (List.Subset.refl _) h).1
  unfold actTasks at ht
  obtain ⟨x, hx, ht'⟩ := List.mem_flatMap.1 ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht'
  exact hx

/-- The iterated rounds keep `ProgLe`. -/
theorem progLe_actIter : ∀ (n : ℕ) {L : List (X × SLP)}, ProgLe L → ProgLe (actIter act r S n L)
  | 0, _, h => h
  | n + 1, L, h => by
    unfold actIter
    split_ifs
    · exact h
    · exact progLe_actIter n (progLe_actRound act r S h)

/-- **Every program of an orbit list has at most `2 |L|` instructions.** -/
theorem progLe_actOrbit (x₀ : X) (fuel : ℕ) : ProgLe (actOrbit act r S x₀ fuel) := by
  unfold actOrbit
  refine progLe_actIter act r S fuel ?_
  intro z hz
  rw [List.mem_singleton] at hz
  subst hz
  simp

/-- The program of the listed representative is a listed program (or empty). -/
theorem length_actRep_le {L : List (X × SLP)} (h : ProgLe L) (y : X) :
    (actRep r L y).length ≤ 2 * L.length := by
  unfold actRep
  cases hf : actFind r L y with
  | none => simp
  | some z =>
    simp only [Option.map_some, Option.getD_some]
    unfold actFind at hf
    exact h z (List.mem_of_find?_eq_some hf)

/-- **The programs of the Schreier generators** of a list with `ProgLe` have at most `4 |L| + 4`
instructions. -/
theorem length_actSchreierProg_le {L : List (X × SLP)} (h : ProgLe L) {e : X × SLP}
    (he : e ∈ L) (i : ℕ) : (actSchreierProg act r S L e i).length ≤ 4 * L.length + 4 := by
  unfold actSchreierProg
  have h1 := length_actRep_le r h (act (S.getD i 1) e.1)
  have h2 := h e he
  simp only [SLP.length_mul, SLP.length_inv, SLP.length_gen]
  omega

end Programs

section ProgL

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {d : ℕ}

/-- A bound on the program lengths bounds `progL`. -/
theorem progL_le_of {N : ℕ} {Ls : List (Equiv.Perm (Fin N) × SLP)} {B : ℕ}
    (h : ∀ z ∈ Ls, z.2.length ≤ B) : Lemma10W.progL Ls ≤ B :=
  lmax_le_of fun a ha => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact h z hz

/-- **The programs of the transversal of `H/J`** have at most `2 |PTF|` instructions. -/
theorem progL_PTF_le (S : List (GL (Fin d) ℤ)) :
    Lemma10W.progL (Lemma10W.PTF M P16 O15 O11 O6 OL S) ≤
      2 * (Lemma10W.PTF M P16 O15 O11 O6 OL S).length := by
  refine progL_le_of fun z hz => ?_
  unfold Lemma10W.PTF PairStabilizer.pairTransversal at hz ⊢
  rw [List.length_map]
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  exact progLe_actOrbit _ _ _ _ _ e he

/-- **The programs of the generators of `J`** have at most `4 |PTF| + 4` instructions (pruned
Schreier generators of the orbit of the assignment). -/
theorem progL_PSF_le (S : List (GL (Fin d) ℤ)) :
    Lemma10W.progL (Lemma10W.PSF M P16 O15 O11 O6 OL S) ≤
      4 * (Lemma10W.PTF M P16 O15 O11 O6 OL S).length + 4 := by
  refine progL_le_of fun z hz => ?_
  unfold Lemma10W.PSF PairStabilizer.pairStabGens at hz
  have hz' := (PermGroup.sublist_pruneBy _ _ _).subset hz
  unfold PairStabilizer.actSchreier at hz'
  obtain ⟨e, he, i, -, rfl⟩ := (PairStabilizer.mem_actSchreierOf).1 hz'
  have hlen : (Lemma10W.PTF M P16 O15 O11 O6 OL S).length =
      (PairStabilizer.actOrbit PairStabilizer.conjPairs
        (PairStabilizer.pairSetEqvB M (Lemma10W.gRF P16 S)) (Lemma10W.gHF M P16 S)
        (PairStabilizer.assignment M OL (Lemma10W.gRF P16 S) (Lemma10W.IBF M P16 O15 O11 O6 OL S))
        (3 ^ d).factorial).length := by
    unfold Lemma10W.PTF PairStabilizer.pairTransversal PairStabilizer.assignOrbit
    rw [List.length_map]
  rw [hlen]
  exact length_actSchreierProg_le _ _ _ (progLe_actOrbit _ _ _ _ _) he i

end ProgL

/-! ### The generating pairs (`AssignW`) -/

section Assign

variable {O : MembershipOracle} {OL : SimpleQuotientRepOracle}

/-- **The cost of the assignment at uniform bounds**: with at most `nb` factors, factor lists of at
most `F` generators, [LST26] degree and image count at most `q`, and image groups of at most `Mb`
elements, `AssignW.time ≤ 10 nb + nb (GenPairW.time … N F |gR| q q Mb + 30) + 40`. -/
theorem assignTime_le (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {N : ℕ}
    (gR : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) {nb F q Mb : ℕ}
    (hIB : IB.length ≤ nb) (hF : ∀ gT ∈ IB, gT.length ≤ F)
    (hq : ∀ gT ∈ IB, (OL.run (gT ++ gR) gR).1 ≤ q ∧ (OL.run (gT ++ gR) gR).2.length ≤ q)
    (hM : ∀ gT ∈ IB, (PairStabilizer.eltProgs O (OL.run (gT ++ gR) gR).2).length ≤ Mb) :
    PairStabW.AssignW.time C CQ (OL := OL) gR IB ≤
      10 * nb + nb * (PairStabW.GenPairW.time C CQ N F gR.length q q Mb + 30) + 40 := by
  have hmax : PairStabW.AssignW.maxTime C CQ (OL := OL) gR IB ≤
      PairStabW.GenPairW.time C CQ N F gR.length q q Mb := by
    unfold PairStabW.AssignW.maxTime
    refine lmax_le_of fun a ha => ?_
    obtain ⟨gT, hgT, rfl⟩ := List.mem_map.1 ha
    unfold PairStabW.AssignW.factorTime
    exact PairStabW.GenPairW.time_mono le_rfl (hF gT hgT) le_rfl (hq gT hgT).1 (hq gT hgT).2
      (hM gT hgT)
  unfold PairStabW.AssignW.time
  have h1 : IB.length * (PairStabW.AssignW.maxTime C CQ (OL := OL) gR IB + 30) ≤
      nb * (PairStabW.GenPairW.time C CQ N F gR.length q q Mb + 30) :=
    Nat.mul_le_mul hIB (by omega)
  omega

/-- **The cells of the assignment at uniform bounds** (as `assignTime_le`). -/
theorem assignAlloc_le (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {N : ℕ}
    (gR : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) {nb F q Mb : ℕ}
    (hIB : IB.length ≤ nb) (hF : ∀ gT ∈ IB, gT.length ≤ F)
    (hq : ∀ gT ∈ IB, (OL.run (gT ++ gR) gR).1 ≤ q ∧ (OL.run (gT ++ gR) gR).2.length ≤ q)
    (hM : ∀ gT ∈ IB, (PairStabilizer.eltProgs O (OL.run (gT ++ gR) gR).2).length ≤ Mb) :
    PairStabW.AssignW.alloc C CQ (OL := OL) gR IB ≤
      1 + 2 * nb + nb * PairStabW.GenPairW.alloc C CQ N F gR.length q q Mb := by
  have hmax : PairStabW.AssignW.maxAlloc C CQ (OL := OL) gR IB ≤
      PairStabW.GenPairW.alloc C CQ N F gR.length q q Mb := by
    unfold PairStabW.AssignW.maxAlloc
    refine lmax_le_of fun a ha => ?_
    obtain ⟨gT, hgT, rfl⟩ := List.mem_map.1 ha
    unfold PairStabW.AssignW.factorAlloc
    exact PairStabW.GenPairW.alloc_mono le_rfl (hF gT hgT) le_rfl (hq gT hgT).1 (hq gT hgT).2
      (hM gT hgT)
  unfold PairStabW.AssignW.alloc
  have h1 : IB.length * PairStabW.AssignW.maxAlloc C CQ (OL := OL) gR IB ≤
      nb * PairStabW.GenPairW.alloc C CQ N F gR.length q q Mb := Nat.mul_le_mul hIB hmax
  omega

/-- **The [LST26] output at a factor** (`SimpleQuotientRepCode.run_size`): the degree and the
number of images are at most `c (N + |gT| + 2 |gR| + 1)^c`. -/
theorem run_lst_le (CQ : SimpleQuotientRepCode OL) {N : ℕ} (gT gR : List (Equiv.Perm (Fin N))) :
    (OL.run (gT ++ gR) gR).1 ≤ citedPolyBound CQ.c (N + (gT.length + gR.length + gR.length)) ∧
      (OL.run (gT ++ gR) gR).2.length ≤
        citedPolyBound CQ.c (N + (gT.length + gR.length + gR.length)) := by
  have h := CQ.run_size (gT ++ gR) gR
  rw [permListsSize_two, List.length_append] at h
  omega

end Assign

section Orders

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {d : ℕ}

/-- Relative indices in a permutation group are positive. -/
theorem relIndex_pos_perm {N : ℕ} (H K : Subgroup (Equiv.Perm (Fin N))) : 0 < H.relIndex K := by
  have : (H.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  exact Nat.pos_of_ne_zero this

/-- **The orders of the factors of `I_B`** (the number `M` of elements enumerated by the pair
search of `GenPairW`): `|⟨imgs⟩| = [S̃ᵢ : R] ≤ |S_B| ≤ 240^d`, assuming [Rob24], for isometries of
a positive definite form (`GenPairF.length_eltProgs_eq_relIndex`,
`Lemma10.prod_relIndex_ibGens_le`). -/
theorem length_eltProgs_le (hRob : RobinsonBound) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) :
    ∀ gT ∈ Lemma10W.IBF M P16 O15 O11 O6 OL S,
      (PairStabilizer.eltProgs M (OL.run (gT ++ Lemma10W.gRF P16 S) (Lemma10W.gRF P16 S)).2).length
        ≤ 240 ^ d := by
  intro gT hgT
  have hs := Lemma10.setup_factorsF P16 O15 O11 O6 S
  have hTs := hs.factors
  have hIB := Lemma10.ibGens_sublist (M := M) (OL := OL) (Ts := Lemma10.factorsF P16 O15 O11 O6 S)
    (gR := RadicalRemoval.radicalPerms P16 S)
  have hT := List.mem_map_of_mem
    (f := fun gT => preimageClosure gT (RadicalRemoval.radicalPerms P16 S)) (hIB.subset hgT)
  have hR : NormalIn (closureList (RadicalRemoval.radicalPerms P16 S))
      (preimageClosure gT (RadicalRemoval.radicalPerms P16 S)) :=
    ⟨(hTs.isSimpleMod _ hT).1.le, fun a ha b hb =>
      hTs.base_normalIn.2 a ((hTs.normalIn _ hT).1 ha) b hb⟩
  rw [PairStabW.GenPairF.length_eltProgs_eq_relIndex M OL hR (hTs.isSimpleMod _ hT)
    (hTs.isNonabelianMod _ hT)]
  refine le_trans ?_ (Lemma10.prod_relIndex_ibGens_le M P16 O15 O11 O6 OL hRob hQ hS)
  refine List.single_le_prod (fun x hx => ?_) _ (List.mem_map_of_mem hgT)
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact relIndex_pos_perm _ _

end Orders

end SingleExponentialLIP.WordRAM.PointFilterClosed
