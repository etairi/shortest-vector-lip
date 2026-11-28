import SingleExponentialLIP.Cost.AsmPhaseTimesMerge
import SingleExponentialLIP.Cost.PolyB.Step4
import SingleExponentialLIP.Cost.PolyB.Step5Groups
import SingleExponentialLIP.Cost.PolyB.ShellCosets

/-!
# The phases of Lemma 18's assembly: the time of a relabeled node

The node phase of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2; `AsmPhaseW.nodeCodeOf`,
`WordRAM/Machine/AsmPhaseNode3.lean`) relabels the target labels of a split node by the inverse
`t⁻¹` of a transversal element (`RelabelW`, through the label maps `ActListW`) and computes the pair
data of both sides (`SideDataW`: the projections onto the child bases `B₁`, `B₂` by
`Step4CoW.ProjFListW`, and the distinct projected labels by `DedupW`). Its instruction bound is
stated at the actual data: the relabeled labels (heights `AsmBounds.asmActHt`, `ht_actF_le`) and the
projected labels (Lemma 1's projection heights, `ht_projF_le_poly`). This file bounds it by an
explicit function of the dimensions, counts and heights, shows that function polynomial, and puts
the node phase of the final theorem in the form of the phase bounds of
`compactLatticeIsomorphismTheorem_of_phases_poly` (`FinalCompose2.lean`). No numbered statement of
the paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `nodeProjHt` (the projection heights), `nodePfBound`, `nodeSideBound` and
  **`nodeSideTime_le`** (`SideDataW` at the uniform bounds).
* `nodeBound` (`@[gcongr]` monotone), **`nodeTime_le`**: a relabeled node of a frame meeting
  `AsmFrameB B HO` at a transversal element costs at most `nodeBound n B.W B.A B.K B.H b₀` for Gram
  entries of height at most `b₀`; **`nodeBound_polyB`**.
* **`node_le_asmBdSize`**: the node phase of `h.phases SC` at the uniform bounds
  `FinalCompose.asmBdOf h cS a` is at most `A (asmBdSize n n' b₀ B + 1)^e`.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm PointFilterW.Heights

variable {n n' : ℕ}

/-! ### The pair data of one side -/

section Side

/-- **The height bound of a projected label** onto a list of at most `W` vectors in dimension `n`,
all data of height at most `h` (Lemma 1, `ht_projF_le_poly` at `m = n² + W n`). -/
def nodeProjHt (n W h : ℕ) : ℕ := 32 * (n * n + W * n) ^ 4 * (h + 1)

/-- `nodeProjHt` is monotone. -/
@[gcongr] theorem nodeProjHt_mono {n₁ n₂ W W' h h' : ℕ} (hn : n₁ ≤ n₂) (hW : W ≤ W')
    (hh : h ≤ h') : nodeProjHt n₁ W h ≤ nodeProjHt n₂ W' h' := by
  unfold nodeProjHt; gcongr

/-- **A projected label** (`projF G V x`): for `G`, `V` (at most `W` vectors) and `x` of height at
most `h`, entries of height at most `nodeProjHt n W h`. -/
theorem ht_projF_le_nodeProjHt {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n}
    {W h : ℕ} (hV : V.length ≤ W) (hG : ∀ i j, ht (G i j) ≤ h) (hVh : ∀ v ∈ V, ∀ j, ht (v j) ≤ h)
    (hx : ∀ j, ht (x j) ≤ h) (j : Fin n) : ht (projF G V x j) ≤ nodeProjHt n W h :=
  ht_projF_le_poly (Nat.le_add_right _ _)
    ((Nat.mul_le_mul_right n hV).trans (Nat.le_add_left _ _)) hG hVh hx j

/-- The bound of one projection (`ProjFListW` with its cells) at the bit bound `β`. -/
def nodePfBound (n A W β : ℕ) : ℕ :=
  Step4CoW.ProjFListW.time n A W β β + Step4CoW.ProjFListW.alloc n A W β β

/-- `nodePfBound` is monotone. -/
@[gcongr] theorem nodePfBound_mono {n₁ n₂ A A' W W' β β' : ℕ} (hn : n₁ ≤ n₂) (hA : A ≤ A')
    (hW : W ≤ W') (hβ : β ≤ β') : nodePfBound n₁ A W β ≤ nodePfBound n₂ A' W' β' := by
  unfold nodePfBound; gcongr

/-- **The uniform bound of `SideDataW`**: at most `A` labels, child bases of at most `W` vectors,
all data (and the Gram matrix) of height at most `h`. -/
def nodeSideBound (n W A h : ℕ) : ℕ :=
  2 * nodePfBound n A W (2 * h) + AsmPhaseW.DedupW.time n A (2 * nodeProjHt n W h) + 30

/-- `nodeSideBound` is monotone. -/
@[gcongr] theorem nodeSideBound_mono {n₁ n₂ W W' A A' h h' : ℕ} (hn : n₁ ≤ n₂) (hW : W ≤ W')
    (hA : A ≤ A') (hh : h ≤ h') : nodeSideBound n₁ W A h ≤ nodeSideBound n₂ W' A' h' := by
  unfold nodeSideBound; gcongr

/-- **`SideDataW` at the uniform bound**, at every word size `w ≥ 2`. -/
theorem nodeSideTime_le {w : ℕ} (hw : 2 ≤ w) {G : Matrix (Fin n) (Fin n) ℚ}
    {L B₁ B₂ : List (Vec n)} {W A h : ℕ} (hG : ∀ i j, ht (G i j) ≤ h) (hL : L.length ≤ A)
    (hLh : ∀ v ∈ L, ∀ i, ht (v i) ≤ h) (hB₁ : B₁.length ≤ W) (hB₁h : ∀ v ∈ B₁, ∀ i, ht (v i) ≤ h)
    (hB₂ : B₂.length ≤ W) (hB₂h : ∀ v ∈ B₂, ∀ i, ht (v i) ≤ h) :
    AsmPhaseW.SideDataW.time w G L B₁ B₂ ≤ nodeSideBound n W A h := by
  have hGb : matBits G ≤ 2 * h := PointFilterClosed.matBits_le_of_ht hG
  have hLb : AsmPhaseW.listBits L ≤ 2 * h := listBits_le_of_ht hLh
  have hpf : ∀ {V : List (Vec n)}, V.length ≤ W → (∀ v ∈ V, ∀ i, ht (v i) ≤ h) →
      AsmPhaseW.SideDataW.pfTime G L V ≤ nodePfBound n A W (2 * h) := by
    intro V hV hVh
    have hβ : AsmPhaseW.SideDataW.pfB G L V ≤ 2 * h :=
      max_le hGb (max_le hLb (listBits_le_of_ht hVh))
    unfold AsmPhaseW.SideDataW.pfTime nodePfBound
    gcongr
  have h₁ := hpf hB₁ hB₁h
  have h₂ := hpf hB₂ hB₂h
  have hdig : AsmPhaseW.listDigits w (L.map (projF G B₁)) ≤ 2 * nodeProjHt n W h := by
    refine listDigits_le_of_ht hw fun v hv i => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    exact ht_projF_le_nodeProjHt hB₁ hG hB₁h (hLh y hy) i
  have h₃ := AsmPhaseW.DedupW.time_mono (le_refl n) hL hdig
  unfold AsmPhaseW.SideDataW.time nodeSideBound
  omega

end Side

/-! ### A relabeled node -/

section Node

/-- **The uniform bound of the node phase** (`NodeW`): the relabeling of at most `A` target labels
(`ActListW` at rank `W`, heights `H`) and at most `K` pending maps, and the pair data of both
sides (the source labels of height `H`, the relabeled target labels of height
`asmActHt W H H`), with Gram entries of height at most `b₀`. -/
def nodeBound (n W A K H b₀ : ℕ) : ℕ :=
  actListBound n W A H H + AsmPhaseW.ConsW.time K + 120 + nodeSideBound n W A (max b₀ H) +
    nodeSideBound n W A (max b₀ (max H (AsmBounds.asmActHt W H H))) + 80

/-- `nodeBound` is monotone. -/
@[gcongr] theorem nodeBound_mono {n₁ n₂ W W' A A' K K' H H' b₀ b₀' : ℕ} (hn : n₁ ≤ n₂)
    (hW : W ≤ W') (hA : A ≤ A') (hK : K ≤ K') (hH : H ≤ H') (hb : b₀ ≤ b₀') :
    nodeBound n₁ W A K H b₀ ≤ nodeBound n₂ W' A' K' H' b₀' := by
  unfold nodeBound; gcongr

/-- **A relabeled node at the uniform bounds**: for a frame meeting `AsmFrameB B HO`, a
transversal element `t ∈ fr.R` and Gram entries of height at most `b₀`, the node routine costs at
most `nodeBound n B.W B.A B.K B.H b₀` at every word size `w ≥ 2`. -/
theorem nodeTime_le {w : ℕ} (hw : 2 ≤ w) {G : Matrix (Fin n) (Fin n) ℚ} {HO : HermiteOracle}
    {B : AsmBounds.AsmBd} {fr : AsmCoFrame n n'} {t : GL (Fin fr.node.w) ℤ} {b₀ : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ b₀) (hfr : AsmBounds.AsmFrameB B HO fr) (htR : t ∈ fr.R) :
    AsmPhaseW.NodeW.time w G fr t ≤ nodeBound n B.W B.A B.K B.H b₀ := by
  have hT := hfr.node
  have hwW : fr.node.w ≤ B.W := hT.w_le
  have hb : ∀ i k, ht (fr.node.basis i k) ≤ B.H := fun i k => hT.basis i k
  have hti : ∀ i j, ht ((t⁻¹).1 i j : ℚ) ≤ B.H := fun i j => (hfr.R t htR).2 i j
  have hZ : ∀ z ∈ fr.node.Z, ∀ k, ht (z k) ≤ B.H := fun z hz k => hT.Z z hz k
  -- the relabeling
  have hrel : AsmPhaseW.RelabelW.time fr t ≤ actListBound n B.W B.A B.H B.H +
      AsmPhaseW.ConsW.time B.K + 120 := by
    have h₁ := actListTime_le hwW hb hti hT.Z_len hZ
    have h₂ := AsmPhaseW.ConsW.time_mono hT.keysZ.1
    unfold AsmPhaseW.RelabelW.time
    omega
  -- the source side
  have hGh : ∀ i j, ht (G i j) ≤ max b₀ B.H := fun i j => (hG i j).trans (le_max_left _ _)
  have hside₁ := nodeSideTime_le hw hGh hT.Y_len
    (fun v hv i => (hT.Y v hv i).trans (le_max_right _ _)) hfr.B₁_len
    (fun v hv i => (hfr.B₁ v hv i).trans (le_max_right _ _)) hfr.B₂_len
    (fun v hv i => (hfr.B₂ v hv i).trans (le_max_right _ _))
  -- the relabeled target side
  have hGh₂ : ∀ i j, ht (G i j) ≤ max b₀ (max B.H (AsmBounds.asmActHt B.W B.H B.H)) :=
    fun i j => (hG i j).trans (le_max_left _ _)
  have hBh₂ : ∀ v ∈ fr.B₁, ∀ i, ht (v i) ≤ max b₀ (max B.H (AsmBounds.asmActHt B.W B.H B.H)) :=
    fun v hv i => ((hfr.B₁ v hv i).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hBh₂' : ∀ v ∈ fr.B₂, ∀ i, ht (v i) ≤ max b₀ (max B.H (AsmBounds.asmActHt B.W B.H B.H)) :=
    fun v hv i => ((hfr.B₂ v hv i).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hZh₂ : ∀ v ∈ fr.node.Z.map (AsmPhaseW.actF fr.node.basis t⁻¹), ∀ i,
      ht (v i) ≤ max b₀ (max B.H (AsmBounds.asmActHt B.W B.H B.H)) := by
    intro v hv i
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
    have := ht_actF_le hwW hb hti (hZ z hz) i
    rw [max_self] at this
    exact (this.trans (le_max_right _ _)).trans (le_max_right _ _)
  have hZl : (fr.node.Z.map (AsmPhaseW.actF fr.node.basis t⁻¹)).length ≤ B.A := by
    rw [List.length_map]
    exact hT.Z_len
  have hside₂ := nodeSideTime_le hw hGh₂ hZl hZh₂ hfr.B₁_len hBh₂ hfr.B₂_len hBh₂'
  show AsmPhaseW.RelabelW.time fr t + AsmPhaseW.SideDataW.time w G fr.node.Y fr.B₁ fr.B₂ +
      AsmPhaseW.SideDataW.time w G (fr.node.Z.map (AsmPhaseW.actF fr.node.basis t⁻¹)) fr.B₁
        fr.B₂ + 80 ≤ _
  unfold nodeBound
  omega

variable {α : Type*} {sz : SizeFun α}

/-- `actListβ` is polynomial. -/
private theorem actListβ_polyB' {n W H h : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W)
    (hH : PolyB sz H) (hh : PolyB sz h) :
    PolyB sz (fun x => actListβ (n x) (W x) (H x) (h x)) := by
  unfold actListβ
  fun_prop

/-- **The label maps' uniform bound is polynomial** (`PolyB`, all arguments `PolyB`). -/
theorem nodeActListBound_polyB {n W N H h : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W)
    (hN : PolyB sz N) (hH : PolyB sz H) (hh : PolyB sz h) :
    PolyB sz (fun x => actListBound (n x) (W x) (N x) (H x) (h x)) := by
  have := actListβ_polyB' hn hW hH hh
  unfold actListBound
  fun_prop

/-- **The node bound is polynomial** (`PolyB`, all arguments `PolyB`). -/
theorem nodeBound_polyB {n W A K H b₀ : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W)
    (hA : PolyB sz A) (hK : PolyB sz K) (hH : PolyB sz H) (hb₀ : PolyB sz b₀) :
    PolyB sz (fun x => nodeBound (n x) (W x) (A x) (K x) (H x) (b₀ x)) := by
  have h₁ := nodeActListBound_polyB hn hW hA hH hH
  unfold nodeBound nodeSideBound nodePfBound nodeProjHt AsmBounds.asmActHt AsmBounds.asmCoordHt
  fun_prop

end Node

/-! ### The node phase of the final theorem -/

section Phase

/-- The node bound at the uniform bounds is polynomial on the closed-form domain. -/
theorem nodePhaseBound_polyB :
    PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ =>
      nodeBound x.2.1 x.1.W x.1.A x.1.K x.1.H x.2.2.2) :=
  nodeBound_polyB mergeDom_n_logB.polyB mergeDom_W_logB.polyB mergeDom_A_polyB mergeDom_K_polyB
    mergeDom_H_polyB mergeDom_b₀_polyB

/-- **The node phase of the final theorem** (`(h.phases SC).node = nodeCodeOf`): at the uniform
bounds `B = FinalCompose.asmBdOf h cS a` of an instance `a`, for every word size `w ≥ 2`, every
frame meeting `AsmFrameB B (hermiteOf h.O)` and every transversal element `t ∈ fr.R`, the time is
at most `A (asmBdSize n n' b₀ B + 1)^e` (`b₀ = a.entryHt`), for absolute constants `A`, `e`. This
is the node bound `BN` of `compactLatticeIsomorphismTheorem_of_phases_poly`. -/
theorem node_le_asmBdSize (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (cS : ℕ) :
    ∃ A e : ℕ, ∀ (a : Instance) (w : ℕ), 2 ≤ w →
      ∀ (fr : AsmCoFrame a.n a.n') (t : GL (Fin fr.node.w) ℤ),
        AsmBounds.AsmFrameB (FinalCompose.asmBdOf h cS a) (LatticeCoW.hermiteOf h.O) fr →
        t ∈ fr.R →
        (h.phases SC).node.time w a.G fr t ≤
          A * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt
            (FinalCompose.asmBdOf h cS a) + 1) ^ e := by
  obtain ⟨A, e, hAe⟩ := mergeDom_le_asmBdSize nodePhaseBound_polyB
  refine ⟨A, e, fun a w hw fr t hfr htR => ?_⟩
  have h₁ := nodeTime_le hw a.ht_G_le_entryHt hfr htR
  exact h₁.trans (hAe (FinalCompose.asmBdOf h cS a) a.n a.n' a.entryHt)

end Phase

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
