import SingleExponentialLIP.Cost.PointFilterClosedTailSizes
import SingleExponentialLIP.Cost.PointFilterClosedTailPolyB
import SingleExponentialLIP.WordRAM.CostMono2

/-!
# Lemma 10's word-RAM cost in closed form

The repaired contract bound of Lemma 10's word-RAM code (`ctimeBits K Q S`,
`WordRAM/Groups/PointFilter5.lean`: `Lemma10W.time + Lemma10W.alloc` at the digit bounds
`isoL d (matBits Q)`, `isoBits d (matBits Q)`) of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* (Lemma 10: `2^{O(d)} poly(b)` time) is put in closed form,
for isometries `S` of a positive definite `Q` (the inputs on which the point filter calls it under
its guard).

## Main definitions

* `l10TimeB K d s bQ`, `l10AllocB K d s bQ`: the stage bounds of `Lemma10W.time`,
  `Lemma10W.alloc` at uniform arguments (dimension `d`, `s` generators, bit bound `bQ` of `Q`):
  the radical generators at `c₁₆ (3^d + s + 1)^{c₁₆}`, the socle factors at `3^{2d}` lists of at
  most `facB K d s` generators, the generators of `H` at `(3^d + (3^d + 2^d))²`, Lemma 9's
  transversal at `3^{3d} 2^{3d}`, the transversal of `H/J` at `240^{2d}` ([GK00], [Rob24]), the
  generators of `J` at `3^{2d}` with programs of at most `4 · 240^{2d} + 4` instructions, the
  [LST26] outputs at `c_Q (3^d + facB + 2 rB + 1)^{c_Q}` and the factor orders at `240^d`.

## Main results

* `pairTransversalTime_polyB`, `pairTransversalAlloc_polyB`, `pairStabGensTime_polyB`,
  `pairStabGensAlloc_polyB`: the orbit searches of the pair stabilizer at the concrete codes
  `conjPairsCode`, `pairSetEqvCode` are polynomial (their generic costs take the codes' time
  fields, which the generator cannot type).
* **`ctimeBits_le`**: `ctimeBits K Q S ≤ l10TimeB K d |S| (matBits Q) +
  l10AllocB K d |S| (matBits Q)` under [GK00], [Rob24], `Q.PosDef` and isometric `S`.
* **`l10Bound_polyB`**, **`ctimeBits_closedForm`**: for every `K` there are `A`, `e` with
  `ctimeBits K Q S ≤ A (2^d (d + |S| + matBits Q + 1))^e`.
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm

/-! ### The orbit searches of the pair stabilizer -/

section Orbit

variable {α : Type*} {sz : SizeFun α} {O : MembershipOracle}

/-- The transversal search of `H/J` (`PairTransversalW.time`) is polynomial. -/
theorem pairTransversalTime_polyB {C : MembershipCode O} {N nh nr s ℓ : α → ℕ}
    (hN : PolyB sz N) (hnh : PolyB sz nh) (hnr : PolyB sz nr) (hs : PolyB sz s)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => PairStabW.PairTransversalW.time C (N x) (nh x) (nr x) (s x) (ℓ x)) := by
  unfold PairStabW.PairTransversalW.time PairStabW.ActOrbitW.transTime PairStabW.ActOrbitW.time
    PairStabW.ActOrbitW.roundTime PairStabW.ActOrbitW.entryTime PairStabW.ActOrbitW.taskTime
  simp only [PairStabW.conjPairsCode, PairStabW.pairSetEqvCode]
  fun_prop

/-- The cells of the transversal search of `H/J` are polynomial. -/
theorem pairTransversalAlloc_polyB {C : MembershipCode O} {N nr s ℓ : α → ℕ}
    (hN : PolyB sz N) (hnr : PolyB sz nr) (hs : PolyB sz s) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => PairStabW.PairTransversalW.alloc C (N x) (nr x) (s x) (ℓ x)) := by
  unfold PairStabW.PairTransversalW.alloc PairStabW.ActOrbitW.transAlloc
    PairStabW.ActOrbitW.alloc PairStabW.ActOrbitW.entryAlloc
  simp only [PairStabW.conjPairsCode, PairStabW.pairSetEqvCode]
  fun_prop

/-- The generators of `J` (`PairStabGensW.time`: orbit search, Schreier phase, conversion,
pruning) are polynomial. -/
theorem pairStabGensTime_polyB {C : MembershipCode O} {N nh nr s ℓ : α → ℕ}
    (hN : PolyB sz N) (hnh : PolyB sz nh) (hnr : PolyB sz nr) (hs : PolyB sz s)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => PairStabW.PairStabGensW.time C (N x) (nh x) (nr x) (s x) (ℓ x)) := by
  unfold PairStabW.PairStabGensW.time PairStabW.ActOrbitW.stabTime PairStabW.ActOrbitW.time
    PairStabW.ActOrbitW.roundTime PairStabW.ActOrbitW.entryTime PairStabW.ActOrbitW.taskTime
    PairStabW.ActOrbitW.schTime PairStabW.ActOrbitW.schEntryTime PairStabW.ActOrbitW.schTaskTime
  simp only [PairStabW.conjPairsCode, PairStabW.pairSetEqvCode]
  fun_prop

/-- The cells of the generators of `J` are polynomial. -/
theorem pairStabGensAlloc_polyB {C : MembershipCode O} {N nh nr s ℓ : α → ℕ}
    (hN : PolyB sz N) (hnh : PolyB sz nh) (hnr : PolyB sz nr) (hs : PolyB sz s)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => PairStabW.PairStabGensW.alloc C (N x) (nh x) (nr x) (s x) (ℓ x)) := by
  unfold PairStabW.PairStabGensW.alloc PairStabW.ActOrbitW.stabAlloc PairStabW.ActOrbitW.alloc
    PairStabW.ActOrbitW.entryAlloc PairStabW.ActOrbitW.schAlloc
  simp only [PairStabW.conjPairsCode, PairStabW.pairSetEqvCode]
  fun_prop

end Orbit

/-! ### The stage bounds at uniform arguments -/

section Bound

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The degree of the combined action of Lemma 9 (`RemoveRadicalW.degC`), squared: the bound on the
generators of `H`. -/
abbrev hGensB (d : ℕ) : ℕ := (3 ^ d + (3 ^ d + 2 ^ d)) * (3 ^ d + (3 ^ d + 2 ^ d))

/-- The bound of [LST26] on the degree and the number of images at a factor of `I_B`. -/
def qBd (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (d s : ℕ) : ℕ :=
  citedPolyBound K.CQ.c (3 ^ d + (facB K d s + rBd K d s + rBd K d s))

/-- **The stage bound of stage 3** (`Lemma10W.time3_le`). -/
def l10T3 (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (d s : ℕ) : ℕ :=
  citedPolyBound K.C15.c (3 ^ d + s + rBd K d s) +
    3 ^ d * 3 ^ d * SocleFactorsW.iterTimeBound K.C11 K.C6 (3 ^ d) s (rBd K d s)
      (max (citedPolyBound K.C15.c (3 ^ d + s + rBd K d s))
        (citedPolyBound K.C6.c (3 ^ d + s + rBd K d s))) +
    5 * (3 ^ d * 3 ^ d) + 52

/-- **Lemma 10's instruction bound at uniform arguments**, for dimension `d`, `s` generators and
the bit bound `bQ` of the form. -/
def l10TimeB (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (d s bQ : ℕ) : ℕ :=
  (RemoveRadicalW.PowsW.time d +
      RemoveRadicalW.time K.CP K.CM d s (Lemma10W.isoL d bQ) (Lemma10W.isoB d bQ) + 30) +
    (PermOf3ListW.time s d (Lemma10W.isoL d bQ) + citedPolyBound K.CP.c (3 ^ d + s) + 20) +
    l10T3 K d s +
    (RemoveRadicalW.IbIdxW.time K.CM K.CQ (3 ^ d) (3 ^ d * 3 ^ d) (facB K d s) +
      RadicalRemovalW.GatherW.time (3 ^ d * 3 ^ d) + 20) +
    (PermOf3ListW.time (hGensB d) d (Lemma10W.isoL d bQ) +
      (10 * (3 ^ d * 3 ^ d) + 3 ^ d * 3 ^ d * (PairStabW.GenPairW.time K.CM K.CQ (3 ^ d)
        (facB K d s) (rBd K d s) (qBd K d s) (qBd K d s) (240 ^ d) + 30) + 40) + 20) +
    (PairStabW.PairTransversalW.time K.CM (3 ^ d) (hGensB d) (rBd K d s) (3 ^ d * 3 ^ d)
      (240 ^ d * 240 ^ d) + 10) +
    (PairStabW.PairStabGensW.time K.CM (3 ^ d) (hGensB d) (rBd K d s) (3 ^ d * 3 ^ d)
      (240 ^ d * 240 ^ d) + 10) +
    (Lemma10W.EvalProgsW.time d (Lemma10W.isoL d bQ) (3 ^ d * 3 ^ d)
        (4 * (240 ^ d * 240 ^ d) + 4) + RemoveRadicalW.PairFstListW.time (3 ^ d * 3 ^ d) + 20) +
    (Lemma10W.EvalProgsW.time d (Lemma10W.isoL d bQ) (240 ^ d * 240 ^ d)
        (2 * (240 ^ d * 240 ^ d)) +
      RemoveRadicalW.ProdTransW.time (3 ^ (3 * d) * 2 ^ (3 * d)) (240 ^ d * 240 ^ d) d
        (Lemma10W.isoL d bQ) + 20) +
    (GLOneW.time d + RemoveRadicalW.RhoW.time K.CM K.CQ d (3 ^ d * 3 ^ d) (Lemma10W.isoL d bQ)
      (facB K d s) + 30) +
    (Lemma10W.PermsW.time K.CM K.CQ d (3 ^ d * 3 ^ d) (Lemma10W.isoL d bQ) (facB K d s)
      (3 ^ d * 3 ^ d) + 20) + 20

/-- **Lemma 10's cell bound at uniform arguments.** -/
def l10AllocB (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (d s bQ : ℕ) : ℕ :=
  (1 + RemoveRadicalW.alloc K.CP K.CM d s (Lemma10W.isoL d bQ) (Lemma10W.isoB d bQ) +
      (3 ^ d + (3 ^ d + 2 ^ d))) +
    (PermOf3ListW.alloc s d + citedPolyBound K.CP.c (3 ^ d + s)) +
    l10T3 K d s +
    (RemoveRadicalW.IbIdxW.alloc K.CM K.CQ (3 ^ d) (3 ^ d * 3 ^ d) (facB K d s) +
      (1 + 3 ^ d * 3 ^ d)) +
    (PermOf3ListW.alloc (hGensB d) d +
      (1 + 2 * (3 ^ d * 3 ^ d) + 3 ^ d * 3 ^ d * PairStabW.GenPairW.alloc K.CM K.CQ (3 ^ d)
        (facB K d s) (rBd K d s) (qBd K d s) (qBd K d s) (240 ^ d))) +
    PairStabW.PairTransversalW.alloc K.CM (3 ^ d) (rBd K d s) (3 ^ d * 3 ^ d)
      (240 ^ d * 240 ^ d) +
    PairStabW.PairStabGensW.alloc K.CM (3 ^ d) (hGensB d) (rBd K d s) (3 ^ d * 3 ^ d)
      (240 ^ d * 240 ^ d) +
    (Lemma10W.EvalProgsW.alloc d (Lemma10W.isoL d bQ) (3 ^ d * 3 ^ d)
        (4 * (240 ^ d * 240 ^ d) + 4) + RemoveRadicalW.PairFstListW.alloc (3 ^ d * 3 ^ d)) +
    (Lemma10W.EvalProgsW.alloc d (Lemma10W.isoL d bQ) (240 ^ d * 240 ^ d)
        (2 * (240 ^ d * 240 ^ d)) +
      RemoveRadicalW.ProdTransW.alloc (3 ^ (3 * d) * 2 ^ (3 * d)) (240 ^ d * 240 ^ d) d
        (Lemma10W.isoL d bQ)) +
    (GLOneW.alloc d + RemoveRadicalW.RhoW.alloc K.CM K.CQ d (3 ^ d * 3 ^ d) (facB K d s)) +
    Lemma10W.PermsW.alloc K.CM K.CQ d (3 ^ d * 3 ^ d) (facB K d s) (3 ^ d * 3 ^ d)

variable {d : ℕ}

/-- The factor lists of `I_B` have at most `facB` generators. -/
theorem length_le_facB_of_mem_IBF (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
    (S : List (GL (Fin d) ℤ)) :
    ∀ gT ∈ Lemma10W.IBF M P16 O15 O11 O6 OL S, gT.length ≤ facB K d S.length := by
  intro gT hgT
  have hsub := (Lemma10.ibGens_sublist (M := M) (OL := OL) (Ts := Lemma10.factorsF P16 O15 O11 O6 S)
    (gR := RadicalRemoval.radicalPerms P16 S)).subset hgT
  have h1 := Lemma10W.le_facL (Lemma10W.TsF P16 O15 O11 O6 S) (Lemma10W.gRF P16 S) gT hsub
  have h2 := facL_le K S
  omega

/-- The [LST26] outputs at the factors of `I_B` are within `qBd`. -/
theorem run_lst_le_qBd (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (S : List (GL (Fin d) ℤ)) :
    ∀ gT ∈ Lemma10W.IBF M P16 O15 O11 O6 OL S,
      (OL.run (gT ++ Lemma10W.gRF P16 S) (Lemma10W.gRF P16 S)).1 ≤ qBd K d S.length ∧
      (OL.run (gT ++ Lemma10W.gRF P16 S) (Lemma10W.gRF P16 S)).2.length ≤ qBd K d S.length := by
  intro gT hgT
  have h1 := run_lst_le K.CQ gT (Lemma10W.gRF P16 S)
  have hF := length_le_facB_of_mem_IBF K S gT hgT
  have hR : (Lemma10W.gRF P16 S).length ≤ rBd K d S.length := Lemma10W.length_gRF_le K S
  have hm : citedPolyBound K.CQ.c (3 ^ d + (gT.length + (Lemma10W.gRF P16 S).length +
      (Lemma10W.gRF P16 S).length)) ≤ qBd K d S.length :=
    citedPolyBound_le_of_le _ (by omega)
  exact ⟨h1.1.trans hm, h1.2.trans hm⟩

variable (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) (K : Lemma10W.Codes M P16 O15 O11 O6 OL)
  {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
  (hS : ∀ s ∈ S, IsQIsometry Q s) (L : ℕ)
include hRob hQ hS

/-- Stage 5 at uniform arguments. -/
theorem time5_le :
    Lemma10W.time5 K S L ≤ PermOf3ListW.time (hGensB d) d L +
      (10 * (3 ^ d * 3 ^ d) + 3 ^ d * 3 ^ d * (PairStabW.GenPairW.time K.CM K.CQ (3 ^ d)
        (facB K d S.length) (rBd K d S.length) (qBd K d S.length) (qBd K d S.length) (240 ^ d) +
          30) + 40) + 20 := by
  have hR : (Lemma10W.gRF P16 S).length ≤ rBd K d S.length := Lemma10W.length_gRF_le K S
  have hA := assignTime_le K.CM K.CQ (Lemma10W.gRF P16 S) (Lemma10W.IBF M P16 O15 O11 O6 OL S)
    (length_IBF_le S) (length_le_facB_of_mem_IBF K S) (run_lst_le_qBd K S)
    (length_eltProgs_le hRob hQ hS)
  have hG := PairStabW.GenPairW.time_mono (C := K.CM) (CQ := K.CQ) (N := 3 ^ d)
    (sT := facB K d S.length) (m := qBd K d S.length) (s := qBd K d S.length) (M := 240 ^ d)
    le_rfl le_rfl hR le_rfl le_rfl le_rfl
  have hG' := Nat.mul_le_mul_left (3 ^ d * 3 ^ d) (Nat.add_le_add_right hG 30)
  have hP : PermOf3ListW.time (Lemma10W.hT M P16 S).1.length d L ≤
      PermOf3ListW.time (hGensB d) d L := by
    have := length_hT_fst_le (M := M) (P16 := P16) S
    gcongr
  unfold Lemma10W.time5
  omega

/-- Stage 5's cells at uniform arguments. -/
theorem alloc5_le :
    Lemma10W.alloc5 K S ≤ PermOf3ListW.alloc (hGensB d) d +
      (1 + 2 * (3 ^ d * 3 ^ d) + 3 ^ d * 3 ^ d * PairStabW.GenPairW.alloc K.CM K.CQ (3 ^ d)
        (facB K d S.length) (rBd K d S.length) (qBd K d S.length) (qBd K d S.length)
          (240 ^ d)) := by
  have hR : (Lemma10W.gRF P16 S).length ≤ rBd K d S.length := Lemma10W.length_gRF_le K S
  have hA := assignAlloc_le K.CM K.CQ (Lemma10W.gRF P16 S) (Lemma10W.IBF M P16 O15 O11 O6 OL S)
    (length_IBF_le S) (length_le_facB_of_mem_IBF K S) (run_lst_le_qBd K S)
    (length_eltProgs_le hRob hQ hS)
  have hG := PairStabW.GenPairW.alloc_mono (C := K.CM) (CQ := K.CQ) (N := 3 ^ d)
    (sT := facB K d S.length) (m := qBd K d S.length) (s := qBd K d S.length) (M := 240 ^ d)
    le_rfl le_rfl hR le_rfl le_rfl le_rfl
  have hG' := Nat.mul_le_mul_left (3 ^ d * 3 ^ d) hG
  have hP : PermOf3ListW.alloc (Lemma10W.hT M P16 S).1.length d ≤
      PermOf3ListW.alloc (hGensB d) d := by
    have := length_hT_fst_le (M := M) (P16 := P16) S
    gcongr
  unfold Lemma10W.alloc5
  omega

omit hRob in
/-- Stage 7b at uniform arguments. -/
theorem time7b_le (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    Lemma10W.time7b K S L ≤ Lemma10W.EvalProgsW.time d L (240 ^ d * 240 ^ d)
        (2 * (240 ^ d * 240 ^ d)) +
      RemoveRadicalW.ProdTransW.time (3 ^ (3 * d) * 2 ^ (3 * d)) (240 ^ d * 240 ^ d) d L + 20 := by
  have hPT := Lemma10W.length_PTF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) hGK hRob hQ hS
  have hp := progL_PTF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  have hp' : Lemma10W.progL (Lemma10W.PTF M P16 O15 O11 O6 OL S) ≤ 2 * (240 ^ d * 240 ^ d) := by
    omega
  have hT1 := Lemma10W.length_hT_snd_le (M := M) (P16 := P16) hQ hS
  unfold Lemma10W.time7b
  gcongr

omit hRob in
/-- Stage 7b's cells at uniform arguments. -/
theorem alloc7b_le (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    Lemma10W.alloc7b K S L ≤ Lemma10W.EvalProgsW.alloc d L (240 ^ d * 240 ^ d)
        (2 * (240 ^ d * 240 ^ d)) +
      RemoveRadicalW.ProdTransW.alloc (3 ^ (3 * d) * 2 ^ (3 * d)) (240 ^ d * 240 ^ d) d L := by
  have hPT := Lemma10W.length_PTF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) hGK hRob hQ hS
  have hp := progL_PTF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  have hp' : Lemma10W.progL (Lemma10W.PTF M P16 O15 O11 O6 OL S) ≤ 2 * (240 ^ d * 240 ^ d) := by
    omega
  have hT1 := Lemma10W.length_hT_snd_le (M := M) (P16 := P16) hQ hS
  unfold Lemma10W.alloc7b
  gcongr

omit hRob in
/-- Stage 7a at uniform arguments. -/
theorem time7a_le (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    Lemma10W.time7a K S L ≤ Lemma10W.EvalProgsW.time d L (3 ^ d * 3 ^ d)
        (4 * (240 ^ d * 240 ^ d) + 4) + RemoveRadicalW.PairFstListW.time (3 ^ d * 3 ^ d) + 20 := by
  have hPT := Lemma10W.length_PTF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) hGK hRob hQ hS
  have hp := progL_PSF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  have hp' : Lemma10W.progL (Lemma10W.PSF M P16 O15 O11 O6 OL S) ≤
      4 * (240 ^ d * 240 ^ d) + 4 := by omega
  have hPS := length_PSF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  unfold Lemma10W.time7a
  gcongr

omit hRob in
/-- Stage 7a's cells at uniform arguments. -/
theorem alloc7a_le (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    Lemma10W.alloc7a K S L ≤ Lemma10W.EvalProgsW.alloc d L (3 ^ d * 3 ^ d)
        (4 * (240 ^ d * 240 ^ d) + 4) + RemoveRadicalW.PairFstListW.alloc (3 ^ d * 3 ^ d) := by
  have hPT := Lemma10W.length_PTF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) hGK hRob hQ hS
  have hp := progL_PSF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  have hp' : Lemma10W.progL (Lemma10W.PSF M P16 O15 O11 O6 OL S) ≤
      4 * (240 ^ d * 240 ^ d) + 4 := by omega
  have hPS := length_PSF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  unfold Lemma10W.alloc7a
  gcongr

omit hRob hQ hS in
/-- Stage 4 at uniform arguments. -/
theorem time4_le :
    Lemma10W.time4 K S ≤ RemoveRadicalW.IbIdxW.time K.CM K.CQ (3 ^ d) (3 ^ d * 3 ^ d)
        (facB K d S.length) + RadicalRemovalW.GatherW.time (3 ^ d * 3 ^ d) + 20 := by
  have h1 := Lemma10W.length_TsF_le (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) S
  have h2 := facL_le K S
  have h3 := length_ibIdx_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) S
  unfold Lemma10W.time4
  gcongr

omit hRob hQ hS in
/-- Stage 4's cells at uniform arguments. -/
theorem alloc4_le :
    Lemma10W.alloc4 K S ≤ RemoveRadicalW.IbIdxW.alloc K.CM K.CQ (3 ^ d) (3 ^ d * 3 ^ d)
        (facB K d S.length) + (1 + 3 ^ d * 3 ^ d) := by
  have h1 := Lemma10W.length_TsF_le (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) S
  have h2 := facL_le K S
  have h3 := length_ibIdx_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) S
  unfold Lemma10W.alloc4
  gcongr

omit hRob hQ hS in
/-- Stage 8a at uniform arguments. -/
theorem time8a_le :
    Lemma10W.time8a K S L ≤ GLOneW.time d + RemoveRadicalW.RhoW.time K.CM K.CQ d (3 ^ d * 3 ^ d) L
      (facB K d S.length) + 30 := by
  have h1 := Lemma10W.length_TsF_le (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) S
  have h2 := facL_le K S
  unfold Lemma10W.time8a
  gcongr

omit hRob hQ hS in
/-- Stage 8a's cells at uniform arguments. -/
theorem alloc8a_le :
    Lemma10W.alloc8a K S ≤ GLOneW.alloc d + RemoveRadicalW.RhoW.alloc K.CM K.CQ d (3 ^ d * 3 ^ d)
      (facB K d S.length) := by
  have h1 := Lemma10W.length_TsF_le (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) S
  have h2 := facL_le K S
  unfold Lemma10W.alloc8a
  gcongr

omit hRob hQ hS in
/-- Stage 8b at uniform arguments. -/
theorem time8b_le :
    Lemma10W.time8b K S L ≤ Lemma10W.PermsW.time K.CM K.CQ d (3 ^ d * 3 ^ d) L
      (facB K d S.length) (3 ^ d * 3 ^ d) + 20 := by
  have h1 := Lemma10W.length_TsF_le (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) S
  have h2 := facL_le K S
  have h3 := length_PSF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  unfold Lemma10W.time8b
  gcongr

omit hRob hQ hS in
/-- Stage 8b's cells at uniform arguments. -/
theorem alloc8b_le :
    Lemma10W.alloc8b K S ≤ Lemma10W.PermsW.alloc K.CM K.CQ d (3 ^ d * 3 ^ d)
      (facB K d S.length) (3 ^ d * 3 ^ d) := by
  have h1 := Lemma10W.length_TsF_le (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) S
  have h2 := facL_le K S
  have h3 := length_PSF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  unfold Lemma10W.alloc8b
  gcongr

omit hRob in
/-- Stage 6a at uniform arguments (`Lemma10W.time6a_le` at the orbit bound `240^{2d}`). -/
theorem time6a_le' (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    Lemma10W.time6a K S ≤ PairStabW.PairTransversalW.time K.CM (3 ^ d) (hGensB d)
      (rBd K d S.length) (3 ^ d * 3 ^ d) (240 ^ d * 240 ^ d) + 10 := by
  have h0 := Lemma10W.time6a_le K hGK hRob hQ hS
  have h1 : (Lemma10W.gHF M P16 S).length ≤ hGensB d := by
    unfold Lemma10W.gHF
    rw [List.length_map]
    exact length_hT_fst_le S
  have h2 : (Lemma10W.gRF P16 S).length ≤ rBd K d S.length := Lemma10W.length_gRF_le K S
  have h3 := length_IBF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  have h4 : PairStabW.PairTransversalW.time K.CM (3 ^ d) (Lemma10W.gHF M P16 S).length
      (Lemma10W.gRF P16 S).length (Lemma10W.IBF M P16 O15 O11 O6 OL S).length
      (240 ^ d * 240 ^ d) ≤ PairStabW.PairTransversalW.time K.CM (3 ^ d) (hGensB d)
      (rBd K d S.length) (3 ^ d * 3 ^ d) (240 ^ d * 240 ^ d) :=
    PairStabW.PairTransversalW.time_mono le_rfl h1 h2 h3 le_rfl
  omega

omit hRob in
/-- Stage 6a's cells at uniform arguments. -/
theorem alloc6a_le' (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    Lemma10W.alloc6a K S ≤ PairStabW.PairTransversalW.alloc K.CM (3 ^ d) (rBd K d S.length)
      (3 ^ d * 3 ^ d) (240 ^ d * 240 ^ d) := by
  have h0 := Lemma10W.alloc6a_le K hGK hRob hQ hS
  have h2 : (Lemma10W.gRF P16 S).length ≤ rBd K d S.length := Lemma10W.length_gRF_le K S
  have h3 := length_IBF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  exact h0.trans (PairStabW.PairTransversalW.alloc_mono le_rfl h2 h3 le_rfl)

omit hRob in
/-- Stage 6b at uniform arguments. -/
theorem time6b_le' (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    Lemma10W.time6b K S ≤ PairStabW.PairStabGensW.time K.CM (3 ^ d) (hGensB d)
      (rBd K d S.length) (3 ^ d * 3 ^ d) (240 ^ d * 240 ^ d) + 10 := by
  have h0 := Lemma10W.time6b_le K hGK hRob hQ hS
  have h1 : (Lemma10W.gHF M P16 S).length ≤ hGensB d := by
    unfold Lemma10W.gHF
    rw [List.length_map]
    exact length_hT_fst_le S
  have h2 : (Lemma10W.gRF P16 S).length ≤ rBd K d S.length := Lemma10W.length_gRF_le K S
  have h3 := length_IBF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  have h4 := PairStabW.PairStabGensW.time_mono' (C := K.CM) (N := 3 ^ d) (ℓ := 240 ^ d * 240 ^ d)
    le_rfl h1 h2 h3 le_rfl
  omega

omit hRob in
/-- Stage 6b's cells at uniform arguments. -/
theorem alloc6b_le' (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    Lemma10W.alloc6b K S ≤ PairStabW.PairStabGensW.alloc K.CM (3 ^ d) (hGensB d)
      (rBd K d S.length) (3 ^ d * 3 ^ d) (240 ^ d * 240 ^ d) := by
  have h0 := Lemma10W.alloc6b_le K hGK hRob hQ hS
  have h1 : (Lemma10W.gHF M P16 S).length ≤ hGensB d := by
    unfold Lemma10W.gHF
    rw [List.length_map]
    exact length_hT_fst_le S
  have h2 : (Lemma10W.gRF P16 S).length ≤ rBd K d S.length := Lemma10W.length_gRF_le K S
  have h3 := length_IBF_le (M := M) (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6) (OL := OL) S
  exact h0.trans (PairStabW.PairStabGensW.alloc_mono' le_rfl h1 h2 h3 le_rfl)

omit hRob hQ hS in
/-- Stage 3 at uniform arguments (`Lemma10W.time3_le`). -/
theorem time3_le' : Lemma10W.time3 K S ≤ l10T3 K d S.length :=
  Lemma10W.time3_le K S

omit hRob hQ hS in
/-- Stage 3's cells at uniform arguments. -/
theorem alloc3_le' : Lemma10W.alloc3 K S ≤ l10T3 K d S.length :=
  (Lemma10W.alloc3_le_time3 K S).trans (Lemma10W.time3_le K S)

omit hRob in
/-- **Lemma 10's repaired contract bound at uniform arguments**: for isometries `S` of a positive
definite `Q`, assuming [GK00] and [Rob24],
`ctimeBits K Q S ≤ l10TimeB K d |S| (matBits Q) + l10AllocB K d |S| (matBits Q)`. -/
theorem ctimeBits_le (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) :
    ctimeBits K Q S ≤ l10TimeB K d S.length (PointFilterW.Heights.matBits Q) +
      l10AllocB K d S.length (PointFilterW.Heights.matBits Q) := by
  have e : ctimeBits K Q S = Lemma10W.time K S (Lemma10W.isoL d (PointFilterW.Heights.matBits Q))
      (Lemma10W.isoB d (PointFilterW.Heights.matBits Q)) +
      Lemma10W.alloc K S (Lemma10W.isoL d (PointFilterW.Heights.matBits Q))
        (Lemma10W.isoB d (PointFilterW.Heights.matBits Q)) := by
    unfold ctimeBits
    rfl
  rw [e]
  have t3 := time3_le' K (S := S)
  have t4 := time4_le K (S := S)
  have t5 := time5_le hRob K hQ hS (Lemma10W.isoL d (PointFilterW.Heights.matBits Q))
  have t6a := time6a_le' K hQ hS hGK hRob
  have t6b := time6b_le' K hQ hS hGK hRob
  have t7a := time7a_le K hQ hS (Lemma10W.isoL d (PointFilterW.Heights.matBits Q)) hGK hRob
  have t7b := time7b_le K hQ hS (Lemma10W.isoL d (PointFilterW.Heights.matBits Q)) hGK hRob
  have t8a := time8a_le K (S := S) (Lemma10W.isoL d (PointFilterW.Heights.matBits Q))
  have t8b := time8b_le K (S := S) (Lemma10W.isoL d (PointFilterW.Heights.matBits Q))
  have a3 := alloc3_le' K (S := S)
  have a4 := alloc4_le K (S := S)
  have a5 := alloc5_le hRob K hQ hS
  have a6a := alloc6a_le' K hQ hS hGK hRob
  have a6b := alloc6b_le' K hQ hS hGK hRob
  have a7a := alloc7a_le K hQ hS (Lemma10W.isoL d (PointFilterW.Heights.matBits Q)) hGK hRob
  have a7b := alloc7b_le K hQ hS (Lemma10W.isoL d (PointFilterW.Heights.matBits Q)) hGK hRob
  have a8a := alloc8a_le K (S := S)
  have a8b := alloc8b_le K (S := S)
  unfold Lemma10W.time Lemma10W.alloc Lemma10W.time1 Lemma10W.alloc1 Lemma10W.time2
    Lemma10W.alloc2 l10TimeB l10AllocB
  omega

end Bound

/-! ### The closed form -/

section Closed

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The size of the domain `(d, s, bQ)` of Lemma 10's bound: `2^d (d + s + bQ + 1)`. -/
def l10Sz (x : ℕ × ℕ × ℕ) : ℕ := 2 ^ x.1 * (x.1 + x.2.1 + x.2.2 + 1)

/-- `x ≤ 2^d x` for `x ≥ 0`. -/
theorem le_two_pow_mul (d x : ℕ) : x ≤ 2 ^ d * x := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)

/-- **Lemma 10's bound at uniform arguments is polynomial** in `2^d (d + s + bQ + 1)`: the
dimension occurs in exponents (`3^d`, `2^d`, `240^d`, `3^{3d}`), the generator count and the bits
of the form polynomially. The shared bounds (`rBd`, `facB`, `qBd`, the digit bounds, stage 3) are
proved polynomial once. -/
theorem l10Bound_polyB (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    PolyB l10Sz (fun x : ℕ × ℕ × ℕ =>
      l10TimeB K x.1 x.2.1 x.2.2 + l10AllocB K x.1 x.2.1 x.2.2) := by
  have hd : LogB l10Sz (fun x : ℕ × ℕ × ℕ => x.1) :=
    LogB.of_two_pow_le fun x => by
      unfold l10Sz
      exact Nat.le_mul_of_pos_right _ (by omega)
  have hs : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => x.2.1) :=
    PolyB.of_le_size fun x => by
      unfold l10Sz
      exact (by omega : x.2.1 ≤ x.1 + x.2.1 + x.2.2 + 1).trans (le_two_pow_mul _ _)
  have hb : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => x.2.2) :=
    PolyB.of_le_size fun x => by
      unfold l10Sz
      exact (by omega : x.2.2 ≤ x.1 + x.2.1 + x.2.2 + 1).trans (le_two_pow_mul _ _)
  have hrB : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => rBd K x.1 x.2.1) := by
    unfold rBd
    fun_prop
  have hfB : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => facB K x.1 x.2.1) := by
    unfold facB
    fun_prop
  have hqB : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => qBd K x.1 x.2.1) := by
    unfold qBd
    fun_prop
  have hL : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => Lemma10W.isoL x.1 x.2.2) := by
    unfold Lemma10W.isoL
    fun_prop
  have hB : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => Lemma10W.isoB x.1 x.2.2) := by
    unfold Lemma10W.isoB
    fun_prop
  have hT3 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => l10T3 K x.1 x.2.1) := by
    unfold l10T3
    fun_prop
  have hN : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => 3 ^ x.1) := by fun_prop
  have hN2 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => 3 ^ x.1 * 3 ^ x.1) := by fun_prop
  have hO : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => 240 ^ x.1 * 240 ^ x.1) := by fun_prop
  have hM : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => 240 ^ x.1) := by fun_prop
  have hH : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => hGensB x.1) := by
    unfold hGensB
    fun_prop
  have hT1 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => 3 ^ (3 * x.1) * 2 ^ (3 * x.1)) := by fun_prop
  have hG1 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => PairStabW.GenPairW.time K.CM K.CQ (3 ^ x.1)
      (facB K x.1 x.2.1) (rBd K x.1 x.2.1) (qBd K x.1 x.2.1) (qBd K x.1 x.2.1) (240 ^ x.1)) := by
    fun_prop
  have hG2 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => PairStabW.GenPairW.alloc K.CM K.CQ (3 ^ x.1)
      (facB K x.1 x.2.1) (rBd K x.1 x.2.1) (qBd K x.1 x.2.1) (qBd K x.1 x.2.1) (240 ^ x.1)) := by
    fun_prop
  have hPT1 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => PairStabW.PairTransversalW.time K.CM (3 ^ x.1)
      (hGensB x.1) (rBd K x.1 x.2.1) (3 ^ x.1 * 3 ^ x.1) (240 ^ x.1 * 240 ^ x.1)) :=
    pairTransversalTime_polyB hN hH hrB hN2 hO
  have hPT2 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => PairStabW.PairTransversalW.alloc K.CM (3 ^ x.1)
      (rBd K x.1 x.2.1) (3 ^ x.1 * 3 ^ x.1) (240 ^ x.1 * 240 ^ x.1)) :=
    pairTransversalAlloc_polyB hN hrB hN2 hO
  have hPS1 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => PairStabW.PairStabGensW.time K.CM (3 ^ x.1)
      (hGensB x.1) (rBd K x.1 x.2.1) (3 ^ x.1 * 3 ^ x.1) (240 ^ x.1 * 240 ^ x.1)) :=
    pairStabGensTime_polyB hN hH hrB hN2 hO
  have hPS2 : PolyB l10Sz (fun x : ℕ × ℕ × ℕ => PairStabW.PairStabGensW.alloc K.CM (3 ^ x.1)
      (hGensB x.1) (rBd K x.1 x.2.1) (3 ^ x.1 * 3 ^ x.1) (240 ^ x.1 * 240 ^ x.1)) :=
    pairStabGensAlloc_polyB hN hH hrB hN2 hO
  unfold l10TimeB l10AllocB
  fun_prop

/-- **Lemma 10's repaired contract bound in closed form**: for every `K` there are `A`, `e` with
`ctimeBits K Q S ≤ A (2^d (d + |S| + matBits Q + 1))^e` for isometries `S` of a positive definite
`Q`, assuming [GK00] and [Rob24]. -/
theorem ctimeBits_closedForm (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) : ∃ A e : ℕ, ∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)), Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
    ctimeBits K Q S ≤
      A * (2 ^ d * (d + S.length + PointFilterW.Heights.matBits Q + 1)) ^ e := by
  obtain ⟨A, e, hAe⟩ := l10Bound_polyB K
  refine ⟨A * 2 ^ e, e, fun {d} Q S hQ hS => ?_⟩
  have h1 := ctimeBits_le K hQ hS hGK hRob
  have h2 := hAe (d, S.length, PointFilterW.Heights.matBits Q)
  have hx : 1 ≤ 2 ^ d * (d + S.length + PointFilterW.Heights.matBits Q + 1) :=
    Nat.mul_pos (Nat.two_pow_pos d) (by omega)
  have h3 : (l10Sz (d, S.length, PointFilterW.Heights.matBits Q) + 1) ^ e ≤
      2 ^ e * (2 ^ d * (d + S.length + PointFilterW.Heights.matBits Q + 1)) ^ e := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by unfold l10Sz; dsimp only; omega) e
  calc ctimeBits K Q S ≤ l10TimeB K d S.length (PointFilterW.Heights.matBits Q) +
        l10AllocB K d S.length (PointFilterW.Heights.matBits Q) := h1
    _ ≤ A * (l10Sz (d, S.length, PointFilterW.Heights.matBits Q) + 1) ^ e := h2
    _ ≤ A * (2 ^ e * (2 ^ d * (d + S.length + PointFilterW.Heights.matBits Q + 1)) ^ e) :=
        Nat.mul_le_mul_left A h3
    _ = A * 2 ^ e * (2 ^ d * (d + S.length + PointFilterW.Heights.matBits Q + 1)) ^ e := by ring

end Closed

end SingleExponentialLIP.WordRAM.PointFilterClosed
