import CFSG.LocalAnalysis.StandardType.ChevTwoLieModel
import CFSG.Sporadic.Schreier.TitsOuter
import CFSG.Quasithin.Recognition.RuRank3Tits13
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIP.Groups.Degree.Special.Orbit

/-!
# (CF_{Q₆,60}) for the Tits group `²F₄(2)′` (M10 data plan §5, row Tits)

`R₆₀(²F₄(2)′) = 6` (`need_tits`). AxiomMath/CFSG identifies the catalog group `tits` with the
permutation group `titsD` on `1755` points (`CFSG.Sporadic.Schreier.Tits.titsModelEquiv` through
`CFSG.StandardType.ChevTwo.reeTitsModel_of_tits`), of order `17971200 = 2¹¹ · 3³ · 5² · 13`
(`card_titsD`), and provides an element `titsX13 ∈ titsA = ²F₄(2)` of order `13` whose centralizer
in `titsA` is `⟨titsX13⟩` (`orderOf_titsX13`, `mem_zpowers_of_commute_titsX13`). Since `titsD`
has index `2` in `titsA`, `titsX13 ∈ titsD`, and its centralizer in `titsD` is `⟨titsX13⟩`.

The Sylow certificate (`degreeBound_of_self_centralizing`, `Groups/Degree/Special/Orbit.lean`)
then gives `DegreeBound titsD ((17971200 / 13) % 13) = DegreeBound titsD 6` for every cover
(this is PN `13:6`, with the normalizer index computed by Sylow's theorem instead of an explicit
normalizing element), and `|Aut| ≤ 17971200 · 2 ≤ 60⁵`.

## Main results

* `degreeBound_titsD : DegreeBound titsD 6`.
* `cfBound_tits : ∀ hv : LieTypeIndex.tits.Valid, CFBound (CFSGIndex.lie ⟨.tits, hv⟩).Group`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Sporadic.Schreier.Tits CFSG.Quasithin.RuRank3 CFSG.StandardType.FrameRoute
  CFSG.HardMathSupport.Solomon.Coordinator.I1420

/-- `titsD` has index `2` in `titsA`. -/
theorem index_titsD_subgroupOf_titsA : (titsD.subgroupOf titsA).index = 2 := by
  have h := Subgroup.card_mul_index (titsD.subgroupOf titsA)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe titsD_le_titsA).toEquiv, card_titsD,
    card_titsA] at h
  omega

/-- The element `titsX13` of order `13` lies in the Tits group `titsD`. -/
theorem titsX13_mem_titsD : titsX13 ∈ titsD := by
  have h2 := Subgroup.mul_self_mem_of_index_two index_titsD_subgroupOf_titsA (titsX13A ^ 7)
  rw [Subgroup.mem_subgroupOf] at h2
  have e : ((titsX13A ^ 7 * titsX13A ^ 7 : titsA) : Equiv.Perm (Fin 1755)) = titsX13 := by
    rw [← pow_add, Subgroup.coe_pow]
    change titsX13 ^ 14 = titsX13
    rw [show 14 = 13 + 1 from rfl, pow_succ, titsX13_pow, one_mul]
  rwa [e] at h2

/-- `titsX13` as an element of `titsD`. -/
noncomputable def titsX13D : titsD := ⟨titsX13, titsX13_mem_titsD⟩

theorem orderOf_titsX13D : orderOf titsX13D = 13 := by
  rw [← Subgroup.orderOf_coe]
  exact orderOf_titsX13

/-- The centralizer of `titsX13` in `titsD` is `⟨titsX13⟩`. -/
theorem mem_zpowers_of_commute_titsX13D {g : titsD} (hg : g * titsX13D = titsX13D * g) :
    g ∈ Subgroup.zpowers titsX13D := by
  let c : titsA := ⟨g, titsD_le_titsA g.2⟩
  have h0 : (g : Equiv.Perm (Fin 1755)) * titsX13 = titsX13 * g := congrArg Subtype.val hg
  have hc : c * titsX13A = titsX13A * c := Subtype.ext h0
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_commute_titsX13 hc)
  refine Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩
  have h1 := congrArg Subtype.val hn
  rw [Subgroup.coe_zpow] at h1 ⊢
  exact h1

instance finite_titsD : Finite titsD :=
  Nat.finite_of_card_ne_zero (by rw [card_titsD]; norm_num)

/-- **The Tits group: degree at least `6` for every cover** (Sylow certificate at `13`). -/
theorem degreeBound_titsD : DegreeBound titsD 6 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h := degreeBound_of_self_centralizing orderOf_titsX13D
    (fun g hg => mem_zpowers_of_commute_titsX13D hg) (by rw [card_titsD]; norm_num)
  rwa [card_titsD] at h

/-- **(CF_{Q₆,60}) for the Tits group `²F₄(2)′`.** -/
theorem cfBound_tits (hv : LieTypeIndex.tits.Valid) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.tits, hv⟩).Group := by
  obtain ⟨e⟩ := titsModelEquiv (CFSGIndex.lie ⟨LieTypeIndex.tits, hv⟩).Group 2 1
    (CFSG.StandardType.ChevTwo.reeTitsModel_of_tits hv (MulEquiv.refl _))
  have : Finite (CFSGIndex.lie ⟨LieTypeIndex.tits, hv⟩).Group := Finite.of_equiv _ e.symm.toEquiv
  refine cfBound_lie_of_degreeBound ⟨_, hv⟩ (degreeBound_titsD.of_mulEquiv e.symm) ?_
  simp only [lieOrderFormula, tmLieOut]
  decide

end ShortestVectorLIP.Degree
