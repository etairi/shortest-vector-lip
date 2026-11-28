import SingleExponentialLIP.Cost.AsmPhaseTimesBits
import SingleExponentialLIP.FinalCompose2
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFinal

/-!
# The phases of Lemma 18's assembly: the time of the merge

The merge phase of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2; `AsmPhaseW.mergeCodeOf`,
`WordRAM/Machine/AsmPhaseMerge2.lean`) rebases the second-call answers to the integral basis
`S = spanBasis H X` of the points (`RebaseElem`, `RebaseListW`) and merges the rebased cosets
(`MergeW`, Lemma 17, with the cited membership code). Its instruction bound is stated at the actual
data, in particular at the bit lengths and digit counts of the *rebased* cosets. This file bounds
the heights of a rebased coset (Level F: the change of basis by Cramer's rule, `ht_coordsIn_le`),
bounds the merge core `MergeCoreW` (also used by the leaf phase) by an explicit function of the
counts and heights, shows that function polynomial, and puts the merge phase of the final theorem in
the form of the phase bounds of `compactLatticeIsomorphismTheorem_of_phases_poly`
(`FinalCompose2.lean`). No numbered statement of the paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `mergeRebHt`, **`htCoset_rebaseList_le`**: a rebase of a coset of height at most `H` to a list of
  vectors of height at most `H` has the same rank, at most as many generators, and height at most
  `mergeRebHt C.d H` (polynomial in the rank and `H`).
* `mergeRebElemBound`, `mergeCoreBound` (`@[gcongr]` monotone), **`mergeCoreTime_le`**: the merge
  core at the uniform bounds (at most `N` answers of rank at most `D` with at most `G` generators,
  and all heights at most `H`); **`mergeCoreBound_polyB`** (`PolyB` for a `LogB` rank `D` and
  `PolyB` dimensions, counts and heights).
* The closed-form domain `AsmBd × ℕ × ℕ × ℕ` with the size `mergeDomSize` (`asmBdSize`), and its
  `LogB`/`PolyB` projections (`mergeDom_*`), shared with the node and frame phases.
* **`merge_le_asmBdSize`**: the merge phase of `h.phases SC` at the uniform bounds
  `FinalCompose.asmBdOf h cS a` is at most `A (asmBdSize n n' b₀ B + 1)^e`.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm PointFilterW.Heights

/-! ### Heights of a rebased coset (Level F) -/

section Rebase

variable {n n' : ℕ}

/-- An entry of `relMatQ B Y` is a coordinate of a vector of `Y` in `B`. -/
private theorem relMatQ_entry {d e m : ℕ} {B : Fin d → Vec m} {Y : Fin e → Vec m}
    {M : Matrix (Fin d) (Fin e) ℚ} (h : relMatQ B Y = some M) (k : Fin d) (i : Fin e) :
    ∃ c, coordsIn B (Y i) = some c ∧ M k i = c k := by
  unfold relMatQ at h
  split_ifs at h with hs
  obtain rfl := Option.some.inj h
  exact ⟨(coordsIn B (Y i)).get (hs i), (Option.some_get (hs i)).symm, rfl⟩

/-- The entries of `relMatQ B Y` (coordinates, Cramer's rule): height at most `asmCoordHt d H`. -/
private theorem ht_relMatQ_le {d e m : ℕ} {B : Fin d → Vec m} {Y : Fin e → Vec m}
    {M : Matrix (Fin d) (Fin e) ℚ} {H : ℕ} (hB : ∀ k l, ht (B k l) ≤ H)
    (hY : ∀ i l, ht (Y i l) ≤ H) (h : relMatQ B Y = some M) (k : Fin d) (i : Fin e) :
    ht (M k i) ≤ AsmBounds.asmCoordHt d H := by
  obtain ⟨c, hc, he⟩ := relMatQ_entry h k i
  rw [he]
  exact AsmBounds.ht_coordsIn_le hB (hY i) hc k

/-- An entry of a product of two `d × d` matrices with entries of heights at most `a` and `b`
has height at most `d (a + b + 1) + 2`. -/
private theorem ht_mul_entry_le {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℚ} {a b : ℕ}
    (hP : ∀ i j, ht (P i j) ≤ a) (hQ : ∀ i j, ht (Q i j) ≤ b) (i j : Fin d) :
    ht ((P * Q) i j) ≤ d * (a + b + 1) + 2 := by
  rw [Matrix.mul_apply]
  have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin d)))
    (f := fun k => P i k * Q k j) (h := a + b) fun k _ =>
      (ht_mul_le _ _).trans (Nat.add_le_add (hP i k) (hQ k j))
  rwa [Finset.card_univ, Fintype.card_fin] at h₁

/-- **The height bound of a rebased coset** of rank `d` from heights at most `H`: the conjugated
generators `P' g P` (two products with the coordinate matrices of height at most
`asmCoordHt d H`), which also bound the new representative images `C.rep P`, and the new basis. -/
def mergeRebHt (d H : ℕ) : ℕ :=
  max H (d * ((d * (AsmBounds.asmCoordHt d H + H + 1) + 2) + AsmBounds.asmCoordHt d H + 1) + 2)

/-- `mergeRebHt` is monotone. -/
@[gcongr] theorem mergeRebHt_mono {d d' H H' : ℕ} (hd : d ≤ d') (hH : H ≤ H') :
    mergeRebHt d H ≤ mergeRebHt d' H' := by
  unfold mergeRebHt AsmBounds.asmCoordHt; gcongr

/-- **A rebased coset** (`CosetF.rebaseList`, Level F): for a coset of height at most `H` and a
list `S` of vectors of height at most `H`, a rebase `D` has the rank of `C`, at most as many
generators, and height at most `mergeRebHt C.d H`. -/
theorem htCoset_rebaseList_le {C D : CosetF n n'} {S : List (Vec n)} {H : ℕ}
    (hC : htCoset C ≤ H) (hS : ∀ v ∈ S, ∀ i, ht (v i) ≤ H) (hD : C.rebaseList S = some D) :
    D.d = C.d ∧ D.gens.length ≤ C.gens.length ∧ htCoset D ≤ mergeRebHt C.d H := by
  obtain ⟨hsrc, hrep, hgen⟩ := htCoset_le_iff.1 hC
  unfold CosetF.rebaseList at hD
  split_ifs at hD with hlen
  set src' : Fin C.d → Vec n := fun i => S.get (Fin.cast hlen i) with hsrc'
  have hS' : ∀ i l, ht (src' i l) ≤ H := fun i l => hS _ (List.get_mem S _) l
  unfold CosetF.rebase at hD
  split at hD
  · rename_i P P' hP hP'
    split_ifs at hD with hall
    cases hD
    have hPh := ht_relMatQ_le hsrc hS' hP
    have hP'h := ht_relMatQ_le hS' hsrc hP'
    refine ⟨rfl, List.length_filterMap_le _ _, htCoset_le_iff.2 ⟨?_, ?_, ?_⟩⟩
    · intro i l
      exact (hS' i l).trans (le_max_left _ _)
    · intro i l
      show ht (colComb C.rep P i l) ≤ _
      have e : colComb C.rep P i l = ∑ k, P k i * C.rep k l := by
        rw [colComb, Finset.sum_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]
      rw [e]
      have h₁ := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin C.d)))
        (f := fun k => P k i * C.rep k l) (h := AsmBounds.asmCoordHt C.d H + H) fun k _ =>
          (ht_mul_le _ _).trans (Nat.add_le_add (hPh k i) (hrep k l))
      rw [Finset.card_univ, Fintype.card_fin] at h₁
      refine h₁.trans (le_trans ?_ (le_max_right _ _))
      have hd1 : 0 < C.d := Fin.pos i
      have hmul : AsmBounds.asmCoordHt C.d H + H + 1 ≤
          C.d * (AsmBounds.asmCoordHt C.d H + H + 1) := Nat.le_mul_of_pos_left _ hd1
      have : C.d * (AsmBounds.asmCoordHt C.d H + H + 1) ≤
          C.d * ((C.d * (AsmBounds.asmCoordHt C.d H + H + 1) + 2) +
            AsmBounds.asmCoordHt C.d H + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · intro g' hg' i j
      obtain ⟨g, hgC, hgg⟩ := List.mem_filterMap.1 hg'
      have hspec := conjGL?_spec hgg
      have e : ((g'.1 i j : ℤ) : ℚ) = (P' * ratMat g.1 * P) i j := by
        rw [← hspec]
        rfl
      rw [e]
      have hgr : ∀ k l, ht (ratMat g.1 k l) ≤ H := fun k l => hgen g hgC k l
      have h₁ := ht_mul_entry_le hP'h hgr
      exact (ht_mul_entry_le h₁ hPh i j).trans (le_max_right _ _)
  · cases hD

end Rebase

/-! ### The merge core -/

section MergeCore

variable {n n' : ℕ}

/-- **The uniform bound of the rebase of one answer** (`RebaseElem`, through `RebaseListW`), for a
coset of rank at most `D` with at most `G` generators and heights at most `H`. -/
def mergeRebElemBound (n n' D G H : ℕ) : ℕ :=
  RebaseListW.time n n' D (2 * H) (2 * H) (2 * H) G +
    RebaseListW.alloc n n' D (2 * H) (2 * H) (2 * H) G + 30

/-- `mergeRebElemBound` is monotone. -/
@[gcongr] theorem mergeRebElemBound_mono {n₁ n₂ n₁' n₂' D D' G G' H H' : ℕ} (hn : n₁ ≤ n₂)
    (hn' : n₁' ≤ n₂') (hD : D ≤ D') (hG : G ≤ G') (hH : H ≤ H') :
    mergeRebElemBound n₁ n₁' D G H ≤ mergeRebElemBound n₂ n₂' D' G' H' := by
  unfold mergeRebElemBound; gcongr

/-- The bits of a list of vectors of height at most `H`, as `AsmPhaseW.rebListBits`. -/
private theorem rebListBits_le_of_ht {k : ℕ} {L : List (Vec k)} {H : ℕ}
    (h : ∀ v ∈ L, ∀ i, ht (v i) ≤ H) : AsmPhaseW.rebListBits L ≤ 2 * H :=
  foldr_max_le fun v hv => vecBits_le_of_ht (h v hv)

/-- The bits of generators of height at most `H` (`AsmPhaseW.gensBits`). -/
private theorem gensBits_le_of_ht {d : ℕ} {gs : List (GL (Fin d) ℤ)} {H : ℕ}
    (h : ∀ g ∈ gs, ∀ i j, ht (g.1 i j : ℚ) ≤ H) : AsmPhaseW.gensBits gs ≤ 2 * H :=
  foldr_max_le fun g hg => intMatBits_le_of_ht (h g hg)

/-- **The rebase of one answer at the uniform bound**: at most `mergeRebElemBound n n' D G H + 10`
for a list `S` of height at most `H` and an answer meeting the bounds. -/
theorem mergeRebElemTime_le {S : List (Vec n)} {c : Option (CosetF n n')} {D G H : ℕ}
    (hS : ∀ v ∈ S, ∀ i, ht (v i) ≤ H)
    (hc : ∀ C, c = some C → C.d ≤ D ∧ C.gens.length ≤ G ∧ htCoset C ≤ H) :
    AsmPhaseW.RebaseElem.time S c ≤ mergeRebElemBound n n' D G H + 10 := by
  rcases c with _ | C
  · show 10 ≤ _
    omega
  obtain ⟨hd, hg, hh⟩ := hc C rfl
  have hb : AsmPhaseW.rebB C S ≤ 2 * H :=
    max_le (PointFilterClosed.famBits_src_le hh) (rebListBits_le_of_ht hS)
  have hβg : AsmPhaseW.rebβg C ≤ 2 * H :=
    gensBits_le_of_ht fun g hgm i j => (htCoset_le_iff.1 hh).2.2 g hgm i j
  have hβr : AsmPhaseW.rebβr C ≤ 2 * H := PointFilterClosed.famBits_rep_le hh
  show RebaseListW.time n n' C.d (AsmPhaseW.rebB C S) (AsmPhaseW.rebβg C) (AsmPhaseW.rebβr C)
      C.gens.length + RebaseListW.alloc n n' C.d (AsmPhaseW.rebB C S) (AsmPhaseW.rebβg C)
      (AsmPhaseW.rebβr C) C.gens.length + 30 ≤ _
  have h₁ := RebaseListW.time_mono (le_refl n) (le_refl n') hd hb hβg hβr hg
  have h₂ := RebaseListW.alloc_mono (le_refl n) (le_refl n') hd hb hβg hβr hg
  unfold mergeRebElemBound
  omega

/-- A rebased answer comes from an answer of the list. -/
private theorem mem_rebased {S : List (Vec n)} {cands : List (Option (CosetF n n'))}
    {E : CosetF n n'} (hE : E ∈ AsmPhaseW.MergeCoreW.rebased S cands) :
    ∃ C, some C ∈ cands ∧ C.rebaseList S = some E := by
  unfold AsmPhaseW.MergeCoreW.rebased at hE
  obtain ⟨c, hc, hcE⟩ := List.mem_filterMap.1 hE
  obtain ⟨C, rfl, hCE⟩ := Option.bind_eq_some_iff.1 hcE
  exact ⟨C, hc, hCE⟩

/-- **The uniform bound of the merge core** (`MergeCoreW`): the rebase of at most `N` answers
(`MapW` with `RebaseElem`), and Lemma 17's merge (`MergeW`, with the cited membership code `MC`) of
the rebased cosets: rank at most `D`, at most `N G` generators in all, heights at most
`mergeRebHt D H`. -/
def mergeCoreBound {O : MembershipOracle} (MC : MembershipCode O) (n n' N D G H : ℕ) : ℕ :=
  N * (N * (mergeRebElemBound n n' D G H + 10) + 50) + 40 +
    (MergeW.time MC n' D (2 * mergeRebHt D H) (N * G) N (2 * mergeRebHt D H) +
      MergeW.alloc MC n' D (2 * mergeRebHt D H) (N * G) N) + 30

/-- `mergeCoreBound` is monotone. -/
@[gcongr] theorem mergeCoreBound_mono {O : MembershipOracle} {MC : MembershipCode O}
    {n₁ n₂ n₁' n₂' N N' D D' G G' H H' : ℕ} (hn : n₁ ≤ n₂) (hn' : n₁' ≤ n₂') (hN : N ≤ N')
    (hD : D ≤ D') (hG : G ≤ G') (hH : H ≤ H') :
    mergeCoreBound MC n₁ n₁' N D G H ≤ mergeCoreBound MC n₂ n₂' N' D' G' H' := by
  unfold mergeCoreBound; gcongr

/-- **The merge core at the uniform bounds** (`MergeCoreW.time`, Level W): for a list `S` of
vectors of height at most `H` and at most `N` answers, each `none` or a coset of rank at most `D`
with at most `G` generators and height at most `H`, at every word size `w ≥ 2`. -/
theorem mergeCoreTime_le {O : MembershipOracle} (MC : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    {S : List (Vec n)} {cands : List (Option (CosetF n n'))} {N D G H : ℕ}
    (hSh : ∀ v ∈ S, ∀ i, ht (v i) ≤ H) (hN : cands.length ≤ N)
    (hc : ∀ c ∈ cands, ∀ C, c = some C → C.d ≤ D ∧ C.gens.length ≤ G ∧ htCoset C ≤ H) :
    AsmPhaseW.MergeCoreW.time MC w S cands ≤ mergeCoreBound MC n n' N D G H := by
  -- the rebase of the answers
  have hmap := mapTime_le (AsmPhaseW.RebaseElem.elemCode n n') w S hN
    (M := mergeRebElemBound n n' D G H + 10) fun c hc' =>
      mergeRebElemTime_le hSh (hc c hc')
  -- the rebased cosets
  set Ds := AsmPhaseW.MergeCoreW.rebased S cands with hDs
  have hE : ∀ E ∈ Ds, E.d ≤ D ∧ E.gens.length ≤ G ∧ htCoset E ≤ mergeRebHt D H := by
    intro E hE
    obtain ⟨C, hC, hCE⟩ := mem_rebased hE
    obtain ⟨hd, hg, hh⟩ := hc _ hC C rfl
    obtain ⟨e₁, e₂, e₃⟩ := htCoset_rebaseList_le hh hSh hCE
    exact ⟨e₁ ▸ hd, e₂.trans hg, e₃.trans (mergeRebHt_mono hd le_rfl)⟩
  have hlen : Ds.length ≤ N := (List.length_filterMap_le _ _).trans hN
  have hhead : AsmPhaseW.MergeCoreW.headRank Ds ≤ D := by
    unfold AsmPhaseW.MergeCoreW.headRank
    cases hDl : Ds with
    | nil => exact Nat.zero_le _
    | cons E Ds' =>
      show E.d ≤ D
      exact (hE E (by rw [hDl]; exact List.mem_cons_self)).1
  have hrep : AsmPhaseW.cosRepBits Ds ≤ 2 * mergeRebHt D H :=
    foldr_max_le fun E hEm => PointFilterClosed.famBits_rep_le (hE E hEm).2.2
  have hcount : AsmPhaseW.MergeCoreW.gensCount Ds ≤ N * G := by
    unfold AsmPhaseW.MergeCoreW.gensCount
    calc (Ds.map fun C => C.gens.length).sum ≤ (Ds.map fun _ => G).sum :=
          List.sum_le_sum fun E hEm => (hE E hEm).2.1
      _ = Ds.length * G := by rw [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ N * G := Nat.mul_le_mul_right _ hlen
  have hdig : AsmPhaseW.cosGenDigits w Ds ≤ 2 * mergeRebHt D H :=
    foldr_max_le fun E hEm => foldr_max_le fun g hg =>
      genDigits_le_of_ht hw ((htCoset_le_iff.1 (hE E hEm).2.2).2.2 g hg)
  have hmerge : AsmPhaseW.MergeCoreW.mergeTime MC w Ds ≤
      MergeW.time MC n' D (2 * mergeRebHt D H) (N * G) N (2 * mergeRebHt D H) +
        MergeW.alloc MC n' D (2 * mergeRebHt D H) (N * G) N := by
    unfold AsmPhaseW.MergeCoreW.mergeTime
    have h₁ := MergeW.time_mono (MC := MC) (le_refl n') hhead hrep hcount hlen hdig
    have h₂ := MergeW.alloc_mono (MC := MC) (le_refl n') hhead hrep hcount hlen
    omega
  show AsmPhaseW.MapW.time (AsmPhaseW.RebaseElem.elemCode n n') w S cands +
      AsmPhaseW.MergeCoreW.mergeTime MC w Ds + 30 ≤ _
  unfold mergeCoreBound
  omega

variable {α : Type*} {sz : SizeFun α}

/-- **The merge core bound is polynomial** (`PolyB`) for a fixed membership code, a `LogB` rank
bound `D` (Lemma 17's pruning tests on `GL_D(𝔽₃)`-size data) and `PolyB` dimensions, counts and
heights. -/
theorem mergeCoreBound_polyB {O : MembershipOracle} (MC : MembershipCode O) {n n' N D G H : α → ℕ}
    (hn : PolyB sz n) (hn' : PolyB sz n') (hN : PolyB sz N) (hD : LogB sz D) (hG : PolyB sz G)
    (hH : PolyB sz H) :
    PolyB sz (fun x => mergeCoreBound MC (n x) (n' x) (N x) (D x) (G x) (H x)) := by
  unfold mergeCoreBound mergeRebElemBound mergeRebHt AsmBounds.asmCoordHt
  fun_prop

end MergeCore

/-! ### The closed-form domain -/

section Domain

/-- **The size of the closed forms** of the phase bounds: `asmBdSize n n' b₀ B` at
`x = (B, n, n', b₀)` (dimensions and ranks in the exponent, counts and heights as factors). -/
def mergeDomSize (x : AsmBounds.AsmBd × ℕ × ℕ × ℕ) : ℕ :=
  SingleExponentialLIP.AsmBounds.asmBdSize x.2.1 x.2.2.1 x.2.2.2 x.1

/-- Powers of two of the dimensions and ranks are at most the size. -/
theorem mergeDom_two_pow_le (x : AsmBounds.AsmBd × ℕ × ℕ × ℕ) {k : ℕ}
    (hk : k ≤ x.2.1 + x.2.2.1 + x.1.W + x.1.CD) : 2 ^ k ≤ mergeDomSize x := by
  unfold mergeDomSize SingleExponentialLIP.AsmBounds.asmBdSize
  calc 2 ^ k ≤ 2 ^ (x.2.1 + x.2.2.1 + x.1.W + x.1.CD) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

/-- The counts, heights and the entry height are at most the size. -/
theorem mergeDom_le (x : AsmBounds.AsmBd × ℕ × ℕ × ℕ) {y : ℕ}
    (hy : y ≤ x.1.A + x.1.K + x.1.NG + x.1.NR + x.1.H + x.1.CG + x.2.2.2) :
    y ≤ mergeDomSize x := by
  unfold mergeDomSize SingleExponentialLIP.AsmBounds.asmBdSize
  calc y ≤ x.1.A + x.1.K + x.1.NG + x.1.NR + x.1.H + x.1.CG + x.2.2.2 + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow

/-- The dimension `n` is logarithmic in the size. -/
theorem mergeDom_n_logB : LogB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.2.1) :=
  LogB.of_two_pow_le fun x => mergeDom_two_pow_le x (by omega)

/-- The dimension `n'` is logarithmic in the size. -/
theorem mergeDom_n'_logB :
    LogB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.2.2.1) :=
  LogB.of_two_pow_le fun x => mergeDom_two_pow_le x (by omega)

/-- The label dimension `W` is logarithmic in the size. -/
theorem mergeDom_W_logB : LogB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.1.W) :=
  LogB.of_two_pow_le fun x => mergeDom_two_pow_le x (by omega)

/-- The coset rank bound `CD` is logarithmic in the size. -/
theorem mergeDom_CD_logB : LogB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.1.CD) :=
  LogB.of_two_pow_le fun x => mergeDom_two_pow_le x (by omega)

/-- The count `A` is polynomial in the size. -/
theorem mergeDom_A_polyB : PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.1.A) :=
  PolyB.of_le_size fun x => mergeDom_le x (by omega)

/-- The count `K` is polynomial in the size. -/
theorem mergeDom_K_polyB : PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.1.K) :=
  PolyB.of_le_size fun x => mergeDom_le x (by omega)

/-- The count `NG` is polynomial in the size. -/
theorem mergeDom_NG_polyB : PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.1.NG) :=
  PolyB.of_le_size fun x => mergeDom_le x (by omega)

/-- The count `NR` is polynomial in the size. -/
theorem mergeDom_NR_polyB : PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.1.NR) :=
  PolyB.of_le_size fun x => mergeDom_le x (by omega)

/-- The height `H` is polynomial in the size. -/
theorem mergeDom_H_polyB : PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.1.H) :=
  PolyB.of_le_size fun x => mergeDom_le x (by omega)

/-- The count `CG` is polynomial in the size. -/
theorem mergeDom_CG_polyB : PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.1.CG) :=
  PolyB.of_le_size fun x => mergeDom_le x (by omega)

/-- The entry height `b₀` is polynomial in the size. -/
theorem mergeDom_b₀_polyB :
    PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ => x.2.2.2) :=
  PolyB.of_le_size fun x => mergeDom_le x (by omega)

/-- **A bound polynomial on the domain is polynomial in `asmBdSize`**: from `PolyB mergeDomSize f`,
`f (B, n, n', b₀) ≤ A (asmBdSize n n' b₀ B + 1)^e` for all `B`, `n`, `n'`, `b₀`. -/
theorem mergeDom_le_asmBdSize {f : AsmBounds.AsmBd × ℕ × ℕ × ℕ → ℕ} (hf : PolyB mergeDomSize f) :
    ∃ A e : ℕ, ∀ (B : AsmBounds.AsmBd) (n n' b₀ : ℕ),
      f (B, n, n', b₀) ≤ A * (SingleExponentialLIP.AsmBounds.asmBdSize n n' b₀ B + 1) ^ e := by
  obtain ⟨A, e, hA⟩ := hf
  exact ⟨A, e, fun B n n' b₀ => hA (B, n, n', b₀)⟩

end Domain

/-! ### The merge phase of the final theorem -/

section Phase

/-- **The merge phase at the uniform bounds**: for every bound `B`, at most `NR` answers meeting
`AnsB B` and a list of vectors meeting `VecB B`, the merge code of `MC` (`MergeCodeW`) costs at most
`mergeCoreBound MC n n' NR CD CG H + 10 NR + 40`. -/
theorem mergeCodeTime_le {O : MembershipOracle} (MC : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    {n n' : ℕ} {B : AsmBounds.AsmBd} {S : List (Vec n)} {cands : List (Option (CosetF n n'))}
    (hS : ∀ v ∈ S, AsmBounds.VecB B v) (hc : cands.length ≤ B.NR)
    (hcv : ∀ c ∈ cands, AsmBounds.AnsB B c) :
    AsmPhaseW.MergeCodeW.time MC w S cands ≤
      mergeCoreBound MC n n' B.NR B.CD B.CG B.H + 10 * B.NR + 40 := by
  have h₁ := mergeCoreTime_le MC hw (N := B.NR) (D := B.CD) (G := B.CG) (H := B.H)
    (fun v hv i => hS v hv i) hc fun c hcm C hC => hcv c hcm C hC
  show AsmPhaseW.MergeCoreW.time MC w S cands + 10 * cands.length + 40 ≤ _
  omega

/-- The merge bound at the uniform bounds is polynomial on the closed-form domain. -/
theorem mergePhaseBound_polyB {O : MembershipOracle} (MC : MembershipCode O) :
    PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ =>
      mergeCoreBound MC x.2.1 x.2.2.1 x.1.NR x.1.CD x.1.CG x.1.H + 10 * x.1.NR + 40) := by
  have hn := mergeDom_n_logB.polyB
  have hn' := mergeDom_n'_logB.polyB
  have hNR := mergeDom_NR_polyB
  have hCD := mergeDom_CD_logB
  have hCG := mergeDom_CG_polyB
  have hH := mergeDom_H_polyB
  have := mergeCoreBound_polyB MC hn hn' hNR hCD hCG hH
  fun_prop

/-- **The merge phase of the final theorem** (`(h.phases SC).merge = mergeCodeOf h.MC`): at the
uniform bounds `B = FinalCompose.asmBdOf h cS a` of an instance `a`, for every word size `w ≥ 2`,
every list `S` of at most `B.W` vectors meeting `VecB B` and every list of at most `B.NR` answers
meeting `AnsB B`, the time is at most `A (asmBdSize n n' b₀ B + 1)^e`, for constants `A`, `e`
depending only on the membership code (not on `cS`, `SC`, `a`, `w`). This is the merge bound `BM`
of `compactLatticeIsomorphismTheorem_of_phases_poly`. -/
theorem merge_le_asmBdSize (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (cS : ℕ) :
    ∃ A e : ℕ, ∀ (a : Instance) (w : ℕ), 2 ≤ w →
      ∀ (S : List (Vec a.n)) (cands : List (Option (CosetF a.n a.n'))),
        S.length ≤ (FinalCompose.asmBdOf h cS a).W →
        (∀ v ∈ S, AsmBounds.VecB (FinalCompose.asmBdOf h cS a) v) →
        cands.length ≤ (FinalCompose.asmBdOf h cS a).NR →
        (∀ c ∈ cands, AsmBounds.AnsB (FinalCompose.asmBdOf h cS a) c) →
        (h.phases SC).merge.time w S cands ≤
          A * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt
            (FinalCompose.asmBdOf h cS a) + 1) ^ e := by
  obtain ⟨A, e, hAe⟩ := mergeDom_le_asmBdSize (mergePhaseBound_polyB h.MC)
  refine ⟨A, e, fun a w hw S cands _ hS hc hcv => ?_⟩
  have h₁ := mergeCodeTime_le h.MC hw hS hc hcv
  exact h₁.trans (hAe (FinalCompose.asmBdOf h cS a) a.n a.n' a.entryHt)

end Phase

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
