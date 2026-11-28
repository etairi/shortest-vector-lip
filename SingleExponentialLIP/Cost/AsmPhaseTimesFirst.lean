import SingleExponentialLIP.Cost.AsmPhaseTimesPts

/-!
# The phases of Lemma 18's assembly: the first calls

At a split node of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) the first recursive call at a
label pair `(a, a')` is prepared by `AsmPhaseW.firstCodeOf` (`FirstW.time`): the slices of the
source and target labels of the relabeled node over the projections `π₁ = projF G B₁`,
`π₂ = projF G B₂` onto the child bases (`KeySliceW`), and the new pending translations (`ConsW`).
This file bounds its time on bounded data (`AsmFrameB`, `AsmTabB`, `VecB`) and puts the bound in
the form of the phase hypothesis of the final theorem. The projected labels have height at most
`projHt n W H` (Lemma 1, `ht_projF_le_poly`). No numbered statement of the paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `projHt`, `ht_projF_le_projHt`: the heights of the projections onto at most `W` vectors.
* `firstBound`, **`firstTime_le`**, `firstBound_polyB`.
* **`first_le_asmBdSize`**: the phase bound of the final theorem.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm WordRAM.AsmBounds

variable {n n' : ℕ}

/-- **The height bound of a projection** onto at most `W` vectors in dimension `n`, all data of
height at most `H` (Lemma 1, `ht_projF_le_poly` at `m = n² + W n`). -/
def projHt (n W H : ℕ) : ℕ :=
  32 * (n * n + W * n) ^ 4 * (H + 1)

/-- `projHt` is monotone. -/
@[gcongr] theorem projHt_mono {n₁ n₂ W W' H H' : ℕ} (hn : n₁ ≤ n₂) (hW : W ≤ W') (hH : H ≤ H') :
    projHt n₁ W H ≤ projHt n₂ W' H' := by
  unfold projHt; gcongr

/-- `H ≤ projHt n W H` for `n ≥ 1`. -/
theorem le_projHt {n W H : ℕ} (hn : 1 ≤ n) : H ≤ projHt n W H := by
  unfold projHt
  have h₁ : 1 ≤ n * n + W * n := le_add_right (Nat.mul_pos hn hn)
  have h₂ : 1 ≤ (n * n + W * n) ^ 4 := Nat.one_le_pow _ _ h₁
  nlinarith

/-- `projHt` is polynomial. -/
@[fun_prop]
theorem projHt_polyB {α : Type*} {sz : SizeFun α} {n W H : α → ℕ} (hn : PolyB sz n)
    (hW : PolyB sz W) (hH : PolyB sz H) : PolyB sz (fun x => projHt (n x) (W x) (H x)) := by
  unfold projHt; fun_prop

/-- **The heights of a projection** onto at most `W` vectors: `G`, the vectors and the projected
vector of height at most `H` give entries of height at most `projHt n W H`. -/
theorem ht_projF_le_projHt {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n}
    {W H : ℕ} (hV : V.length ≤ W) (hG : ∀ i j, ht (G i j) ≤ H) (hVH : ∀ v ∈ V, ∀ j, ht (v j) ≤ H)
    (hx : ∀ j, ht (x j) ≤ H) (j : Fin n) : ht (projF G V x j) ≤ projHt n W H :=
  ht_projF_le_poly (m := n * n + W * n) (Nat.le_add_right _ _)
    ((Nat.mul_le_mul_right n hV).trans (Nat.le_add_left _ _)) hG hVH hx j

/-- **The uniform bound of a first call** (`FirstW.time`): dimension `n`, child bases of at most
`W` vectors, at most `A` labels, at most `K` pending maps, heights (of `G` and of all data) at most
`H`. -/
def firstBound (n W A K H : ℕ) : ℕ :=
  2 * keySliceBound n A (projHt n W H) + 2 * AsmPhaseW.ConsW.time K + 140

/-- `firstBound` is monotone. -/
@[gcongr] theorem firstBound_mono {n₁ n₂ W W' A A' K K' H H' : ℕ} (hn : n₁ ≤ n₂) (hW : W ≤ W')
    (hA : A ≤ A') (hK : K ≤ K') (hH : H ≤ H') :
    firstBound n₁ W A K H ≤ firstBound n₂ W' A' K' H' := by
  unfold firstBound; gcongr

/-- **A first call at the uniform bound**: for a bounded frame `AsmFrameB B HO fr`, a bounded
relabeled node `AsmTabB B T'`, a bounded label pair, entries of `G` of height at most `b₀`, and
every word size `w ≥ 2`, `FirstW.time w G fr T' q ≤ firstBound n B.W B.A B.K (max B.H b₀)`. -/
theorem firstTime_le {w : ℕ} (hw : 2 ≤ w) {B : AsmBd} {HO : HermiteOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {b₀ : ℕ} (hG : ∀ i j, ht (G i j) ≤ b₀) {fr : AsmCoFrame n n'}
    {T' : AsmTab n n'} {q : Vec n × Vec n} (hfr : AsmFrameB B HO fr) (hT : AsmTabB B T')
    (hq₁ : VecB B q.1) (hq₂ : VecB B q.2) :
    AsmPhaseW.FirstW.time w G fr T' q ≤ firstBound n B.W B.A B.K (max B.H b₀) := by
  set H' := max B.H b₀
  have hG' : ∀ i j, ht (G i j) ≤ H' := fun i j => (hG i j).trans (le_max_right _ _)
  have hB₁ : ∀ v ∈ fr.B₁, ∀ j, ht (v j) ≤ H' := fun v hv j => (hfr.B₁ v hv j).trans (le_max_left _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- in dimension `0` every height is that of `0`
    have hz : ∀ (v : Vec 0) (j : Fin 0), ht (v j) ≤ projHt 0 B.W H' := fun _ j => j.elim0
    have k₁ := keySliceTime_le hw (X := T'.Y.map (projF G fr.B₂)) (K := T'.Y.map (projF G fr.B₁))
      (v := q.1) (N := B.A) (h := projHt 0 B.W H') (by rw [List.length_map]; exact hT.Y_len)
      (fun x _ j => hz x j) (hz _)
    have k₂ := keySliceTime_le hw (X := T'.Z.map (projF G fr.B₂)) (K := T'.Z.map (projF G fr.B₁))
      (v := q.2) (N := B.A) (h := projHt 0 B.W H') (by rw [List.length_map]; exact hT.Z_len)
      (fun x _ j => hz x j) (hz _)
    have c₁ := AsmPhaseW.ConsW.time_mono hT.keysY.1
    have c₂ := AsmPhaseW.ConsW.time_mono hT.keysZ.1
    unfold AsmPhaseW.FirstW.time firstBound
    omega
  have hP : ∀ (L : List (Vec n)), (∀ y ∈ L, ∀ j, ht (y j) ≤ B.H) →
      ∀ x ∈ L.map (projF G fr.B₁), ∀ j, ht (x j) ≤ projHt n B.W H' := by
    intro L hL x hx j
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ht_projF_le_projHt hfr.B₁_len hG' hB₁ (fun j => (hL y hy j).trans (le_max_left _ _)) j
  have hq : ∀ (v : Vec n), VecB B v → ∀ j, ht (v j) ≤ projHt n B.W H' := fun v hv j =>
    ((hv j).trans (le_max_left _ _)).trans (le_projHt hn)
  have k₁ := keySliceTime_le hw (X := T'.Y.map (projF G fr.B₂)) (K := T'.Y.map (projF G fr.B₁))
    (v := q.1) (N := B.A) (by rw [List.length_map]; exact hT.Y_len) (hP T'.Y hT.Y) (hq _ hq₁)
  have k₂ := keySliceTime_le hw (X := T'.Z.map (projF G fr.B₂)) (K := T'.Z.map (projF G fr.B₁))
    (v := q.2) (N := B.A) (by rw [List.length_map]; exact hT.Z_len) (hP T'.Z hT.Z) (hq _ hq₂)
  have c₁ := AsmPhaseW.ConsW.time_mono hT.keysY.1
  have c₂ := AsmPhaseW.ConsW.time_mono hT.keysZ.1
  unfold AsmPhaseW.FirstW.time firstBound
  omega

/-- `firstBound` is polynomial in the size of its arguments (at `H := max H b₀`). -/
theorem firstBound_polyB :
    PolyB AsmArgs.size (fun a : AsmArgs => firstBound a.n a.W a.A a.K (max a.H a.b₀)) := by
  have hn := logB_n.polyB
  have hW := logB_W.polyB
  have hA := polyB_A
  have hK := polyB_K
  have hH := polyB_H
  have hb := polyB_b₀
  unfold firstBound
  fun_prop

/-- **The first calls in the form of the final theorem**: there are `A`, `e` such that at the
uniform bounds `B = FinalCompose.asmBdOf h cS a` of every instance `a`, every word size `w ≥ 2` and
all bounded data, `(h.phases SC).first.time w a.G fr T' q ≤ A (asmBdSize … + 1)^e`. -/
theorem first_le_asmBdSize (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (cS : ℕ) :
    ∃ A e : ℕ, ∀ (a : Instance) (w : ℕ), 2 ≤ w →
      ∀ (fr : AsmCoFrame a.n a.n') (T' : AsmTab a.n a.n') (q : Vec a.n × Vec a.n),
        AsmFrameB (FinalCompose.asmBdOf h cS a) (LatticeCoW.hermiteOf h.O) fr →
        AsmTabB (FinalCompose.asmBdOf h cS a) T' → VecB (FinalCompose.asmBdOf h cS a) q.1 →
        VecB (FinalCompose.asmBdOf h cS a) q.2 →
        (h.phases SC).first.time w a.G fr T' q ≤
          A * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt
            (FinalCompose.asmBdOf h cS a) + 1) ^ e := by
  obtain ⟨A, e, hAe⟩ := le_asmBdSize_of_polyB firstBound_polyB 1 0
  refine ⟨A, e, fun a w hw fr T' q hfr hT hq₁ hq₂ => ?_⟩
  set B := FinalCompose.asmBdOf h cS a with hB
  have h₁ : (h.phases SC).first.time w a.G fr T' q = AsmPhaseW.FirstW.time w a.G fr T' q := rfl
  have h₂ := firstTime_le hw a.ht_G_le_entryHt hfr hT hq₁ hq₂
  have h₃ := hAe a.n a.n' a.entryHt B 0 (by rw [pow_zero, mul_one])
  rw [h₁]
  exact h₂.trans h₃

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
