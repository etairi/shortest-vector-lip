import ShortestVectorLIP.Groups.HM16.Seress.Lemma29
import ShortestVectorLIP.Groups.HM16.Seress.SmallE

/-!
# [Ser96, Theorem 2.1] for `p ∈ {2, 3}` (M5, workstream WS3a)

"Let `H ≤ GL(d, p)` be a primitive solvable linear group, acting on `V = GF(p)^d`. Then `H` has
a base of size at most 3. Moreover, when the minimal base size of `H` is 3, `H` has at least
five non-equivalent minimal bases."

**Target** (`seressPrimitive_of`): `SeressPrimitive (· ≤ 3)` from `MaxPrimitiveStructure`
(WS1: [Ser96, Lemmas 2.2, 2.3]), `PrimeOrdTransferAll` (WS1: `C/B` for `e = 16`),
`SmallSpBounds` (WS2: `|Sp(2, q)|`, `Sp(4, 2)`, `Sp(4, 3)`, `Sp82Dichotomy`), `PalfyWolf` (WS2)
and `SeressCertificates` (WS3b: the computer cases).

Proof: pass to a maximal solvable primitive overgroup ([Ser96]: "It is enough to prove
Theorem 2.1 in the case when `H` is a maximal primitive solvable linear group") with
`SeressData` (`SeressData.seressConclusion_of_data`), and split on `(P, e)`, `P = p^a`:

* `e = 1`: `SeressData.seressConclusion_e_one`; `e = 2` (then `p = 3`):
  `SeressData.seressConclusion_e_two`;
* `(P, e) ∈ {(4, 3), (3, 4), (3, 8)}`: `SeressCertificates`;
* `(P, e) = (3, 16)`: `SeressData.seressConclusion_three_sixteen` ([Ser96, Lemma 2.9]);
* otherwise ([Ser96, Lemmas 2.4, 2.5, 2.8, Corollary 2.6]): a regular orbit of `B`
  (`SeressData.exists_regular_B` with `seressIneq3_all`), `|C/B| ≤ seressX e`
  (`SeressData.card_C_le_seressX`) and (5) (`seressIneq5_all`) in
  `SeressData.seressConclusion_of_lemma25`.
-/

namespace ShortestVectorLIP.HM16

section Primitive

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

theorem seress_two_mul_add_one_le_three_pow (a : ℕ) : 2 * a + 1 ≤ 3 ^ a := by
  induction a with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

namespace SeressData

variable (D : SeressData p G)

/-- **[Ser96, Theorem 2.1]** for a group `G` with `SeressData`, `p ≤ 3`, from the interface
facts on `D` and the computer cases. -/
theorem seressConclusion_of_data [Nontrivial V] (hp3 : p ≤ 3) (hCard : D.CardCBound)
    (hFP : D.FixedPoints) (hT : D.PrimeOrdTransfer) (hB : SmallSpBounds) (hPW : PalfyWolf)
    (hC : (p ^ D.a = 4 ∧ D.e = 3) ∨ (p ^ D.a = 3 ∧ D.e = 4) ∨ (p ^ D.a = 3 ∧ D.e = 8) →
      SeressConclusion G) :
    SeressConclusion G := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hp : p = 2 ∨ p = 3 := by omega
  have hae : 0 < D.a * D.e := by
    rw [← D.finrank_eq]
    exact Module.finrank_pos
  have ha : 0 < D.a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hae; omega
  have he : 0 < D.e := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hae; omega
  rcases (show D.e = 1 ∨ D.e = 2 ∨ 3 ≤ D.e by omega) with he1 | he2 | he3
  · exact D.seressConclusion_e_one hCard hFP ha he1
  · rcases hp with rfl | rfl
    · exfalso
      have h1 := D.prime_dvd 2 Nat.prime_two (by rw [he2])
      have h2 : 2 ∣ 2 ^ D.a := dvd_pow_self 2 ha.ne'
      have h3 := Nat.dvd_sub h2 h1
      have h4 : 1 ≤ 2 ^ D.a := Nat.one_le_two_pow
      rw [show 2 ^ D.a - (2 ^ D.a - 1) = 1 by omega] at h3
      exact absurd h3 (by norm_num)
    · exact D.seressConclusion_e_two hFP ha he2 (seress_two_mul_add_one_le_three_pow _)
  · by_cases hgap : (p ^ D.a = 4 ∧ D.e = 3) ∨ (p ^ D.a = 3 ∧ D.e = 4) ∨ (p ^ D.a = 3 ∧ D.e = 8)
    · exact hC hgap
    by_cases h316 : p ^ D.a = 3 ∧ D.e = 16
    · obtain ⟨hP3, he16⟩ := h316
      rcases hp with rfl | rfl
      · exfalso
        have h2 : 2 ∣ 2 ^ D.a := dvd_pow_self 2 ha.ne'
        rw [hP3] at h2
        norm_num at h2
      · have ha1 : D.a = 1 := Nat.pow_right_injective (a := 3) (by norm_num)
          (hP3.trans (pow_one 3).symm)
        exact D.seressConclusion_three_sixteen hFP hCard hT hB hPW rfl ha1 he16
    · obtain ⟨v₁, -, hv₁⟩ := D.exists_regular_B hFP he
        (seressIneq3_all hp ha he3 D.prime_dvd hgap)
      exact D.seressConclusion_of_lemma25 hFP ha (seressX D.e)
        (D.card_C_le_seressX hCard hB hPW) v₁ hv₁
        (seressIneq5_all hp ha he3 D.prime_dvd hgap h316)

end SeressData

end Primitive

/-- **WS3a target: [Ser96, Theorem 2.1] for `p ∈ {2, 3}`**: every solvable primitive linear
group over `𝔽₂` or `𝔽₃` has a base of size `2`, or five pairwise non-equivalent bases of
size `3`. -/
theorem seressPrimitive_of (hS : MaxPrimitiveStructure) (hT : PrimeOrdTransferAll)
    (hB : SmallSpBounds) (hPW : PalfyWolf) (hC : SeressCertificates) :
    SeressPrimitive (· ≤ 3) := by
  intro p _ hp3 V _ _ _ G hsolv hprim
  obtain ⟨H, hGH, hH⟩ := exists_isMaxSolvablePrimitive_le G hsolv hprim
  refine SeressConclusion.mono hGH ?_
  have : Nontrivial V := hH.isPrimitiveLin.1.1
  obtain ⟨D, hCard, hFP⟩ := hS p V H hH
  exact D.seressConclusion_of_data hp3 hCard hFP (hT p V H D hH) hB hPW (hC p V H hH D)

end ShortestVectorLIP.HM16
