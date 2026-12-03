import ShortestVectorLIP.Groups.HM16.Seress.Extraspecial
import ShortestVectorLIP.Groups.HM16.Cert.Bridge

/-!
# [Ser96, Theorem 2.1], case `(p^a, e) = (3, 4)`: identification and order bound

The two extraspecial groups `2^{1+4}_±` in `GL(4, 3)` (plan `docs/notes/M5-plan.md`, §3.4,
C4). Given a chain of two pairs in `B` (`Seress/Pairs.lean`), the first hyperbolic and the
second of type `q`, a vector `v₀ ≠ 0` fixed by `x₁` and by `x₂` (`q = false`), resp. by `x₁`
and `X + Y` (`q = true`, the quaternion pair `(X, Y)`), gives the basis
`v₀, y₂ v₀, y₁ v₀, y₁ y₂ v₀` resp. `v₀, -X v₀, y₁ v₀, -y₁ X v₀` in which the pairs are the
generators of `gl43DDE = D₈ ∘ D₈`, resp. `gl43DQE = D₈ ∘ Q₈` (`Cert/Small.lean`). The span
certificates `gl43DDSpan`, `gl43DQSpan` (matrix units `E_{0t}` as combinations of words, checked
by `decide +kernel`) make this basis map an isomorphism and give Schur's lemma, and the
stabilizer chain gives `|N(B)| ≤ 2 · 18 · 8 · 4 · 2 = 2304`, resp.
`2 · 10 · 8 · 6 · 4 = 3840` (`seress_finish_F3`).

Main results: `seress_gl43DD`, `seress_gl43DQ` (`SeressConclusion` for every subgroup of
`N_{GL(V)}(B)`).
-/

namespace ShortestVectorLIP.HM16

/-- Matrix units `E_{0t}` of `M₄(𝔽₃)` as combinations of words in the generators of `D₈ ∘ D₈`
(coefficient, word). -/
def gl43DDSpan : List (List (ℕ × List ℕ)) := [
  [(1, []), (1, [2]), (1, [0]), (1, [0, 2])],
  [(1, [3]), (1, [2, 3]), (1, [0, 3]), (1, [0, 2, 3])],
  [(1, [1]), (1, [2, 1]), (1, [0, 1]), (1, [0, 2, 1])],
  [(1, [1, 3]), (1, [2, 1, 3]), (1, [0, 1, 3]), (1, [0, 2, 1, 3])]]

/-- Matrix units `E_{0t}` of `M₄(𝔽₃)` as combinations of words in the generators of `D₈ ∘ Q₈`
(coefficient, word). -/
def gl43DQSpan : List (List (ℕ × List ℕ)) := [
  [(1, []), (2, [3]), (2, [2, 3]), (1, [0]), (2, [0, 3]), (2, [0, 2, 3])],
  [(1, [2]), (2, [3, 2]), (2, [2, 3, 2]), (1, [0, 2]), (2, [0, 3, 2]), (2, [0, 2, 3, 2])],
  [(1, [1]), (2, [3, 1]), (2, [2, 3, 1]), (1, [0, 1]), (2, [0, 3, 1]), (2, [0, 2, 3, 1])],
  [(1, [1, 2]), (2, [3, 1, 2]), (2, [2, 3, 1, 2]), (1, [0, 1, 2]), (2, [0, 3, 1, 2]),
   (2, [0, 2, 3, 1, 2])]]

/-- The span certificate for `D₈ ∘ D₈` passes (kernel evaluation). -/
theorem gl43DDSpan_check : certSpanCheck 3 4 gl43DDEData gl43DDSpan = true := by decide +kernel

/-- The span certificate for `D₈ ∘ Q₈` passes (kernel evaluation). -/
theorem gl43DQSpan_check : certSpanCheck 3 4 gl43DQEData gl43DQSpan = true := by decide +kernel

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

/-- **[Ser96, Thm 2.1] for `B ≅ D₈ ∘ D₈` in `GL(4, 3)`**: every subgroup of `N_{GL(V)}(B)`
satisfies `SeressConclusion`. -/
theorem seress_gl43DD (hfr : Module.finrank (ZMod 3) V = 4) {B : Subgroup (V ≃ₗ[ZMod 3] V)}
    (hB : IsSeressES2 (seressNeg V) B) (x₁ y₁ x₂ y₂ : V ≃ₗ[ZMod 3] V)
    (hL : SeressPairChain (seressNeg V) B [(x₁, y₁, false), (x₂, y₂, false)])
    (G : Subgroup (V ≃ₗ[ZMod 3] V)) (hG : G ≤ Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 3] V))) :
    SeressConclusion G := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hfr]; norm_num)
  have hL' := hL
  obtain ⟨-, -, hp₁, hx₂, hy₂, hp₂, -⟩ := hL'
  dsimp only at hp₁ hx₂ hy₂ hp₂
  obtain ⟨-, hx₁x₂, hy₁x₂⟩ := mem_seressCent.mp hx₂
  obtain ⟨-, hx₁y₂, hy₁y₂⟩ := mem_seressCent.mp hy₂
  have r1 := hp₁.xy_apply
  have r2 := hp₂.xy_apply
  have q1 := hp₁.yy_apply
  have q2 := hp₂.yy_apply
  have c12 : ∀ v, x₁ (y₂ v) = y₂ (x₁ v) := seress_apply_of_commute hx₁y₂
  have c21 : ∀ v, x₂ (y₁ v) = y₁ (x₂ v) := seress_apply_of_commute hy₁x₂.symm
  have cyy : ∀ v, y₂ (y₁ v) = y₁ (y₂ v) := seress_apply_of_commute hy₁y₂.symm
  -- the fixed vector
  obtain ⟨v₁, -, hv₁0, hv₁⟩ := seress_exists_fixed_step ⊤
    (by obtain ⟨v, hv⟩ := exists_ne (0 : V); exact ⟨v, trivial, hv⟩) x₁ y₁ (by simp) (by simp)
    hp₁.xx_apply r1
  obtain ⟨v₀, hv₀S, hv₀0, hx₂v₀⟩ := seress_exists_fixed_step (fixedSpace x₁)
    ⟨v₁, mem_fixedSpace.mpr hv₁, hv₁0⟩ x₂ y₂
    (fun v hv => mem_fixedSpace.mpr (by
      rw [seress_apply_of_commute hx₁x₂, mem_fixedSpace.mp hv]))
    (fun v hv => mem_fixedSpace.mpr (by rw [c12, mem_fixedSpace.mp hv]))
    hp₂.xx_apply r2
  have hx₁v₀ : x₁ v₀ = v₀ := mem_fixedSpace.mp hv₀S
  let φ : Fin 4 → V := ![v₀, y₂ v₀, y₁ v₀, y₁ (y₂ v₀)]
  refine seress_finish_F3 hfr hB hL (by simp) gl43DDSpan_check rfl φ (Nat.zero_lt_succ 3) hv₀0
    ?_ 2304 (by simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]; decide)
    (fun hN G' hG' => gl43DD_seressConclusion hN G' hG') G hG
  intro i hi t
  simp only [gl43DDEData, List.length_cons, List.length_nil] at hi
  interval_cases i <;> fin_cases t <;>
    simp [φ, Fin.sum_univ_four, certMat, gl43DDEData, seressChainPt, seress_two_smul,
      r1, r2, q1, q2, c12, c21, cyy, hx₁v₀, hx₂v₀]

/-- **[Ser96, Thm 2.1] for `B ≅ D₈ ∘ Q₈` in `GL(4, 3)`**: every subgroup of `N_{GL(V)}(B)`
satisfies `SeressConclusion`. -/
theorem seress_gl43DQ (hfr : Module.finrank (ZMod 3) V = 4) {B : Subgroup (V ≃ₗ[ZMod 3] V)}
    (hB : IsSeressES2 (seressNeg V) B) (x₁ y₁ X Y : V ≃ₗ[ZMod 3] V)
    (hL : SeressPairChain (seressNeg V) B [(x₁, y₁, false), (X, Y, true)])
    (G : Subgroup (V ≃ₗ[ZMod 3] V)) (hG : G ≤ Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 3] V))) :
    SeressConclusion G := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hfr]; norm_num)
  have hL' := hL
  obtain ⟨-, -, hp₁, hX, hY, hp₂, -⟩ := hL'
  dsimp only at hp₁ hX hY hp₂
  obtain ⟨-, hx₁X, hy₁X⟩ := mem_seressCent.mp hX
  obtain ⟨-, hx₁Y, hy₁Y⟩ := mem_seressCent.mp hY
  have r1 := hp₁.xy_apply
  have q1 := hp₁.yy_apply
  have rXX := hp₂.xx_apply_neg
  have rYY := hp₂.yy_apply_neg
  have rXY := hp₂.xy_apply
  have rYX : ∀ v, Y (X v) = -(X (Y v)) := fun v => by rw [rXY, neg_neg]
  have c1X : ∀ v, x₁ (X v) = X (x₁ v) := seress_apply_of_commute hx₁X
  have c1Y : ∀ v, x₁ (Y v) = Y (x₁ v) := seress_apply_of_commute hx₁Y
  have cXy : ∀ v, X (y₁ v) = y₁ (X v) := seress_apply_of_commute hy₁X.symm
  have cYy : ∀ v, Y (y₁ v) = y₁ (Y v) := seress_apply_of_commute hy₁Y.symm
  -- the fixed vector
  obtain ⟨v₁, -, hv₁0, hv₁⟩ := seress_exists_fixed_step ⊤
    (by obtain ⟨v, hv⟩ := exists_ne (0 : V); exact ⟨v, trivial, hv⟩) x₁ y₁ (by simp) (by simp)
    hp₁.xx_apply r1
  obtain ⟨v₀, hv₀S, hv₀0, hXYv₀⟩ := seress_exists_fixed_Q (fixedSpace x₁)
    ⟨v₁, mem_fixedSpace.mpr hv₁, hv₁0⟩ X Y
    (fun v hv => mem_fixedSpace.mpr (by rw [c1X, mem_fixedSpace.mp hv]))
    (fun v hv => mem_fixedSpace.mpr (by rw [c1Y, mem_fixedSpace.mp hv]))
    rXX rYY rXY
  have hx₁v₀ : x₁ v₀ = v₀ := mem_fixedSpace.mp hv₀S
  have hYv₀ : Y v₀ = v₀ - X v₀ := eq_sub_of_add_eq (by rw [add_comm]; exact hXYv₀)
  let φ : Fin 4 → V := ![v₀, -X v₀, y₁ v₀, -y₁ (X v₀)]
  refine seress_finish_F3 hfr hB hL (by simp) gl43DQSpan_check rfl φ (Nat.zero_lt_succ 3) hv₀0
    ?_ 3840 (by simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]; decide)
    (fun hN G' hG' => gl43DQ_seressConclusion hN G' hG') G hG
  intro i hi t
  simp only [gl43DQEData, List.length_cons, List.length_nil] at hi
  interval_cases i <;> fin_cases t <;>
    simp [φ, Fin.sum_univ_four, certMat, gl43DQEData, seressChainPt, seress_two_smul,
      r1, q1, rXX, rYX, c1X, cXy, cYy, hx₁v₀, hYv₀] <;> abel

end ShortestVectorLIP.HM16
