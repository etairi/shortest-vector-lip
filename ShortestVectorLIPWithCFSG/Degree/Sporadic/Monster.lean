import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIP.Groups.Degree.Sporadic.ExtraspecialCover
import CFSG.Sporadic.Bridge.MonsterModelsGriess
import CFSG.Monster.Generated.TwoLocal
import CFSG.Monster.Spin.Extraspecial
import CFSG.Quasithin.Background.FourListSporadicPfM

/-!
# The degree bound for the Monster (M10 data plan §6, row `M`; work package D6)

`DegreeBound` (`Groups/Degree/Transport.lean`) for TauCeti's catalog group of the Monster `M`,
from the extraspecial subgroup `2^{1+24}` of AxiomMath/CFSG's Griess model
(`docs/notes/M10-data-plan.md`, §6; `docs/notes/M10-phase0b.md`, Table A, row `M`):

* `CFSG.Monster.Generated.Gmat` is the rational Griess model of `M`, isomorphic to the catalog
  group (`CFSG.Blueprint.NativeSporadic.MonsterModel.iso_gmat_tauCeti`), and finite (a library
  instance);
* `Qmat ≤ Gmat` is the image of the extraspecial group `Q = 2^{1+24}` of the spin model
  (`CFSG.Monster.Spin.natCard_Q : Nat.card Q = 2 ^ 25`) under the injective `rhoEquiv`, so
  `|Qmat| = 2^25` (`monster_natCard_Qmat`); its center is `⟨xmat⟩`, of order `2`
  (`center_Qmat`, `orderOf_xmat`), and every commutator lies in `⟨xmat⟩` (`comm_Qmat`);
* hence `[Qmat : Z(Qmat)] ≥ 2^24`, and the class-two trace bound (toolkit T6,
  `natCard_quotient_center_le_finrank_sq`) gives `2^12 ≤ dim W` for every faithful complex
  representation `W` of `Gmat` (`monster_le_finrank_gmat`);
* the Schur multiplier of `M` is trivial (`natCard_hopfMultiplier_sporadic`), so every finite
  perfect central extension of `M` is an isomorphism (`degreeBound_of_natCard_ker_eq_one`).

## Main results

* `degreeBound_M : DegreeBound (CFSGIndex.sporadic .M).Group 4096`.
* `natCard_M`: `|M| = 808017424794512875886459904961710757005754368000000000`
  (`CFSG.Quasithin.FourListSporadic.card_carrier_monster`); `finite_M`.
* `sporadicCF60_M : SporadicCF60 .M 32` (`R₆₀(M) = 32`, plan §1.2: `2 |M| ≤ 60^31`) and
  `cfBound_M : CFBound (CFSGIndex.sporadic .M).Group`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §6; `docs/notes/M10-phase0b.md`, Table A.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti
open CFSG.Monster CFSG.Monster.Spin CFSG.Monster.Griess CFSG.Monster.Visible
  CFSG.Monster.Generated

/-- **`|Qmat| = 2^25`**: `rhoEquiv` maps the extraspecial group `Q = 2^{1+24}` of the spin model
bijectively onto `Qmat`. -/
theorem monster_natCard_Qmat : Nat.card Qmat = 2 ^ 25 := by
  rw [← CFSG.Monster.Spin.natCard_Q]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun r => ⟨rhoEquiv r, rhoEquiv_mem_rhoQ r⟩) ⟨?_, ?_⟩)
  · intro a b hab
    exact rhoEquiv_injective (congrArg Subtype.val hab)
  · rintro ⟨f, hf⟩
    obtain ⟨r, rfl⟩ := mem_rhoQ.1 hf
    exact ⟨r, rfl⟩

/-- `Qmat ≤ Gmat`. -/
theorem monster_Qmat_le_Gmat : Qmat ≤ Gmat := Qmat_le_Hmat.trans Hmat_le_Gmat

/-- The central involution `xmat` of `Qmat` lies in `Gmat`. -/
theorem monster_xmat_mem_Gmat : xmat ∈ Gmat := monster_Qmat_le_Gmat xmat_mem_Qmat

/-- **The extraspecial bound in the Griess model**: every faithful complex representation of
`Gmat` has dimension at least `2^12` (toolkit T6 with `Qmat = 2^{1+24}`). -/
theorem monster_le_finrank_gmat {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Gmat →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    2 ^ 12 ≤ finrank ℂ W := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Q : Subgroup Gmat := Qmat.subgroupOf Gmat with hQdef
  set z : Gmat := ⟨xmat, monster_xmat_mem_Gmat⟩ with hzdef
  have hz : orderOf z = 2 := by rw [hzdef, Subgroup.orderOf_mk, orderOf_xmat]
  have hzQ : ∀ x ∈ Q, z * x = x * z := by
    intro x hx
    rw [hQdef, Subgroup.mem_subgroupOf] at hx
    have h1 := (center_Qmat xmat xmat_mem_Qmat).2 (Subgroup.mem_zpowers xmat) x hx
    exact Subtype.ext h1.symm
  have hcomm : ∀ x ∈ Q, ∀ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z := by
    intro x hx y hy
    rw [hQdef, Subgroup.mem_subgroupOf] at hx hy
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (comm_Qmat x hx y hy)
    exact Subgroup.mem_zpowers_iff.2 ⟨n, Subtype.ext (by simpa using hn)⟩
  have hρz : ρ z ≠ 1 := by
    intro h1
    have h2 : z = 1 := hρ (h1.trans (map_one ρ).symm)
    rw [h2, orderOf_one] at hz
    norm_num at hz
  have hcardQ : Nat.card Q = 2 ^ 25 := by
    rw [hQdef, Nat.card_congr (Subgroup.subgroupOfEquivOfLe monster_Qmat_le_Gmat).toEquiv,
      monster_natCard_Qmat]
  have hzp : Nat.card (Subgroup.zpowers xmat) = 2 := by rw [Nat.card_zpowers, orderOf_xmat]
  have : Finite (Subgroup.zpowers xmat) := Nat.finite_of_card_ne_zero (by rw [hzp]; norm_num)
  have hcen : Nat.card (Subgroup.center Q) ≤ 2 := by
    let f : Subgroup.center Q → Subgroup.zpowers xmat := fun c =>
      ⟨((c : Q) : Gmat), by
        have hc := Subgroup.mem_center_iff.1 c.2
        have hmem : (((c : Q) : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB) ∈ Qmat := (c : Q).2
        refine (center_Qmat _ hmem).1 fun x hx => ?_
        have := hc ⟨⟨x, monster_Qmat_le_Gmat hx⟩, Subgroup.mem_subgroupOf.2 hx⟩
        exact congrArg (fun g : Q => ((g : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB)) this⟩
    have hf : Function.Injective f := by
      intro a b hab
      have h1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext (Subtype.ext h1))
    rw [← hzp]
    exact Nat.card_le_card_of_injective f hf
  have hQZ : 2 ^ 24 ≤ Nat.card (Q ⧸ Subgroup.center Q) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Q)
    rw [hcardQ] at h1
    have h2 := Nat.mul_le_mul_left (Nat.card (Q ⧸ Subgroup.center Q)) hcen
    rw [← h1] at h2
    omega
  have h2 := natCard_quotient_center_le_finrank_sq ρ Q hz hzQ hcomm hρz
  have h3 : (2 ^ 12) ^ 2 ≤ finrank ℂ W ^ 2 := by
    rw [← pow_mul]
    exact hQZ.trans h2
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h3

/-- The Griess model is isomorphic to the catalog group of the Monster
(`MonsterModel.iso_gmat_tauCeti`). -/
theorem monster_nonempty_mulEquiv : Nonempty (Gmat ≃* (CFSGIndex.sporadic .M).Group) := by
  obtain ⟨e⟩ := CFSG.Blueprint.NativeSporadic.MonsterModel.iso_gmat_tauCeti
  exact ⟨e⟩

/-- **The degree bound for the Griess model**: `DegreeBound Gmat 4096`. -/
theorem degreeBound_gmat : DegreeBound Gmat 4096 := by
  obtain ⟨e⟩ := monster_nonempty_mulEquiv
  refine degreeBound_of_natCard_ker_eq_one ?_ fun _ W _ _ _ ρ hρ => monster_le_finrank_gmat ρ hρ
  intro L _ _ _ π hπ hker
  have h1 := natCard_ker_dvd_hopfMultiplier_of_mulEquiv π hπ hker e
  rw [natCard_hopfMultiplier_sporadic .M] at h1
  exact Nat.dvd_one.mp h1

/-- **The degree bound for the Monster**: every faithful irreducible complex representation of
every perfect central extension of `M` has dimension at least `4096`. -/
theorem degreeBound_M : DegreeBound (CFSGIndex.sporadic .M).Group 4096 := by
  obtain ⟨e⟩ := monster_nonempty_mulEquiv
  exact degreeBound_gmat.of_mulEquiv e

/-- **The order of the Monster** (`CFSG.Quasithin.FourListSporadic.card_carrier_monster`). -/
theorem natCard_M :
    Nat.card (CFSGIndex.sporadic .M).Group =
      808017424794512875886459904961710757005754368000000000 := by
  obtain ⟨b⟩ := CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group .M
  rw [← Nat.card_congr b.toEquiv]
  exact CFSG.Quasithin.FourListSporadic.card_carrier_monster

/-- The catalog group of the Monster is finite. -/
theorem finite_M : Finite (CFSGIndex.sporadic .M).Group :=
  Nat.finite_of_card_ne_zero (by rw [natCard_M]; norm_num)

/-- **The sporadic input of (CF_{Q₆,60}) for the Monster**, with `R₆₀(M) = 32`:
`DegreeBound M 32` and `|Aut M| ≤ 2 |M| ≤ 60^31`. -/
theorem sporadicCF60_M : SporadicCF60 .M 32 := by
  have := finite_M
  exact sporadicCF60_of (degreeBound_M.mono (by norm_num)) (by rw [natCard_M]; norm_num)

/-- **`CFBound` for the Monster.** -/
theorem cfBound_M : CFBound (CFSGIndex.sporadic .M).Group := sporadicCF60_M.cfBound

end ShortestVectorLIP.Degree
