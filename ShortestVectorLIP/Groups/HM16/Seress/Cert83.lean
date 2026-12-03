import ShortestVectorLIP.Groups.HM16.Seress.Extraspecial
import ShortestVectorLIP.Groups.HM16.Cert.Bridge

/-!
# [Ser96, Theorem 2.1], case `(p^a, e) = (3, 8)`: identification and order bound

The two extraspecial groups `2^{1+6}_±` in `GL(8, 3)` (plan `docs/notes/M5-plan.md`, §3.4,
C5). Given a chain of three pairs in `B` (`Seress/Pairs.lean`), the first two hyperbolic and
the third of type `q`, a vector `v₀ ≠ 0` fixed by `x₁, x₂, x₃` (`q = false`), resp. by `x₁, x₂`
and `X + Y` (`q = true`, the quaternion pair `(X, Y)`), gives the basis
`y₁^{t₂} y₂^{t₁} y₃^{t₀} v₀`, resp. `y₁^{t₂} y₂^{t₁} u_{t₀}` with `u₀ = v₀`, `u₁ = -X v₀`
(`t = 4t₂ + 2t₁ + t₀`), in which the pairs are the generators of `gl83PlusE = D₈ ∘ D₈ ∘ D₈`,
resp. `gl83MinusE = D₈ ∘ D₈ ∘ Q₈` (`Cert/GL83.lean`). The span certificates `gl83PlusSpan`,
`gl83MinusSpan` make this basis map an isomorphism and give Schur's lemma, and the stabilizer
chain gives `|N(B)| ≤ 2 · 70 · 32 · 18 · 8 · 4 · 2 = 5160960`, resp.
`2 · 54 · 32 · 10 · 8 · 6 · 4 = 6635520` (`seress_finish_F3`): the orders
`2⁷ |O^±(6, 2)|` of the normalizers, without computing `O^±(6, 2)`.

Main results: `seress_gl83Plus`, `seress_gl83Minus` (`SeressConclusion` for every subgroup of
`N_{GL(V)}(B)`).
-/

namespace ShortestVectorLIP.HM16

/-- Matrix units `E_{0t}` of `M₈(𝔽₃)` as combinations of words in the generators of
`D₈ ∘ D₈ ∘ D₈` (coefficient, word). -/
def gl83PlusSpan : List (List (ℕ × List ℕ)) := [
  [(2, []), (2, [4]), (2, [2]), (2, [2, 4]), (2, [0]), (2, [0, 4]), (2, [0, 2]), (2, [0, 2, 4])],
  [(2, [5]), (2, [4, 5]), (2, [2, 5]), (2, [2, 4, 5]), (2, [0, 5]), (2, [0, 4, 5]),
   (2, [0, 2, 5]), (2, [0, 2, 4, 5])],
  [(2, [3]), (2, [4, 3]), (2, [2, 3]), (2, [2, 4, 3]), (2, [0, 3]), (2, [0, 4, 3]),
   (2, [0, 2, 3]), (2, [0, 2, 4, 3])],
  [(2, [3, 5]), (2, [4, 3, 5]), (2, [2, 3, 5]), (2, [2, 4, 3, 5]), (2, [0, 3, 5]),
   (2, [0, 4, 3, 5]), (2, [0, 2, 3, 5]), (2, [0, 2, 4, 3, 5])],
  [(2, [1]), (2, [4, 1]), (2, [2, 1]), (2, [2, 4, 1]), (2, [0, 1]), (2, [0, 4, 1]),
   (2, [0, 2, 1]), (2, [0, 2, 4, 1])],
  [(2, [1, 5]), (2, [4, 1, 5]), (2, [2, 1, 5]), (2, [2, 4, 1, 5]), (2, [0, 1, 5]),
   (2, [0, 4, 1, 5]), (2, [0, 2, 1, 5]), (2, [0, 2, 4, 1, 5])],
  [(2, [1, 3]), (2, [4, 1, 3]), (2, [2, 1, 3]), (2, [2, 4, 1, 3]), (2, [0, 1, 3]),
   (2, [0, 4, 1, 3]), (2, [0, 2, 1, 3]), (2, [0, 2, 4, 1, 3])],
  [(2, [1, 3, 5]), (2, [4, 1, 3, 5]), (2, [2, 1, 3, 5]), (2, [2, 4, 1, 3, 5]),
   (2, [0, 1, 3, 5]), (2, [0, 4, 1, 3, 5]), (2, [0, 2, 1, 3, 5]), (2, [0, 2, 4, 1, 3, 5])]]

/-- Matrix units `E_{0t}` of `M₈(𝔽₃)` as combinations of words in the generators of
`D₈ ∘ D₈ ∘ Q₈` (coefficient, word). -/
def gl83MinusSpan : List (List (ℕ × List ℕ)) := [
  [(2, []), (1, [5]), (1, [4, 5]), (2, [2]), (1, [2, 5]), (1, [2, 4, 5]), (2, [0]),
   (1, [0, 5]), (1, [0, 4, 5]), (2, [0, 2]), (1, [0, 2, 5]), (1, [0, 2, 4, 5])],
  [(2, [4]), (1, [5, 4]), (1, [4, 5, 4]), (2, [2, 4]), (1, [2, 5, 4]), (1, [2, 4, 5, 4]),
   (2, [0, 4]), (1, [0, 5, 4]), (1, [0, 4, 5, 4]), (2, [0, 2, 4]), (1, [0, 2, 5, 4]),
   (1, [0, 2, 4, 5, 4])],
  [(2, [3]), (1, [5, 3]), (1, [4, 5, 3]), (2, [2, 3]), (1, [2, 5, 3]), (1, [2, 4, 5, 3]),
   (2, [0, 3]), (1, [0, 5, 3]), (1, [0, 4, 5, 3]), (2, [0, 2, 3]), (1, [0, 2, 5, 3]),
   (1, [0, 2, 4, 5, 3])],
  [(2, [3, 4]), (1, [5, 3, 4]), (1, [4, 5, 3, 4]), (2, [2, 3, 4]), (1, [2, 5, 3, 4]),
   (1, [2, 4, 5, 3, 4]), (2, [0, 3, 4]), (1, [0, 5, 3, 4]), (1, [0, 4, 5, 3, 4]),
   (2, [0, 2, 3, 4]), (1, [0, 2, 5, 3, 4]), (1, [0, 2, 4, 5, 3, 4])],
  [(2, [1]), (1, [5, 1]), (1, [4, 5, 1]), (2, [2, 1]), (1, [2, 5, 1]), (1, [2, 4, 5, 1]),
   (2, [0, 1]), (1, [0, 5, 1]), (1, [0, 4, 5, 1]), (2, [0, 2, 1]), (1, [0, 2, 5, 1]),
   (1, [0, 2, 4, 5, 1])],
  [(2, [1, 4]), (1, [5, 1, 4]), (1, [4, 5, 1, 4]), (2, [2, 1, 4]), (1, [2, 5, 1, 4]),
   (1, [2, 4, 5, 1, 4]), (2, [0, 1, 4]), (1, [0, 5, 1, 4]), (1, [0, 4, 5, 1, 4]),
   (2, [0, 2, 1, 4]), (1, [0, 2, 5, 1, 4]), (1, [0, 2, 4, 5, 1, 4])],
  [(2, [1, 3]), (1, [5, 1, 3]), (1, [4, 5, 1, 3]), (2, [2, 1, 3]), (1, [2, 5, 1, 3]),
   (1, [2, 4, 5, 1, 3]), (2, [0, 1, 3]), (1, [0, 5, 1, 3]), (1, [0, 4, 5, 1, 3]),
   (2, [0, 2, 1, 3]), (1, [0, 2, 5, 1, 3]), (1, [0, 2, 4, 5, 1, 3])],
  [(2, [1, 3, 4]), (1, [5, 1, 3, 4]), (1, [4, 5, 1, 3, 4]), (2, [2, 1, 3, 4]),
   (1, [2, 5, 1, 3, 4]), (1, [2, 4, 5, 1, 3, 4]), (2, [0, 1, 3, 4]), (1, [0, 5, 1, 3, 4]),
   (1, [0, 4, 5, 1, 3, 4]), (2, [0, 2, 1, 3, 4]), (1, [0, 2, 5, 1, 3, 4]),
   (1, [0, 2, 4, 5, 1, 3, 4])]]

/-- The span certificate for `D₈ ∘ D₈ ∘ D₈` passes (kernel evaluation). -/
theorem gl83PlusSpan_check : certSpanCheck 3 8 gl83PlusEData gl83PlusSpan = true := by
  decide +kernel

/-- The span certificate for `D₈ ∘ D₈ ∘ Q₈` passes (kernel evaluation). -/
theorem gl83MinusSpan_check : certSpanCheck 3 8 gl83MinusEData gl83MinusSpan = true := by
  decide +kernel

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

/-- **[Ser96, Thm 2.1] for `B ≅ D₈ ∘ D₈ ∘ D₈` in `GL(8, 3)`**: every subgroup of
`N_{GL(V)}(B)` satisfies `SeressConclusion`. -/
theorem seress_gl83Plus (hfr : Module.finrank (ZMod 3) V = 8) {B : Subgroup (V ≃ₗ[ZMod 3] V)}
    (hB : IsSeressES2 (seressNeg V) B) (x₁ y₁ x₂ y₂ x₃ y₃ : V ≃ₗ[ZMod 3] V)
    (hL : SeressPairChain (seressNeg V) B [(x₁, y₁, false), (x₂, y₂, false), (x₃, y₃, false)])
    (G : Subgroup (V ≃ₗ[ZMod 3] V)) (hG : G ≤ Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 3] V))) :
    SeressConclusion G := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hfr]; norm_num)
  have hL' := hL
  obtain ⟨-, -, hp₁, hx₂, hy₂, hp₂, hx₃, hy₃, hp₃, -⟩ := hL'
  dsimp only at hp₁ hx₂ hy₂ hp₂ hx₃ hy₃ hp₃
  obtain ⟨-, hx₁x₂, hy₁x₂⟩ := mem_seressCent.mp hx₂
  obtain ⟨-, hx₁y₂, hy₁y₂⟩ := mem_seressCent.mp hy₂
  obtain ⟨hx₃', hx₂x₃, hy₂x₃⟩ := mem_seressCent.mp hx₃
  obtain ⟨hy₃', hx₂y₃, hy₂y₃⟩ := mem_seressCent.mp hy₃
  obtain ⟨-, hx₁x₃, hy₁x₃⟩ := mem_seressCent.mp hx₃'
  obtain ⟨-, hx₁y₃, hy₁y₃⟩ := mem_seressCent.mp hy₃'
  have r1 := hp₁.xy_apply
  have r2 := hp₂.xy_apply
  have r3 := hp₃.xy_apply
  have q1 := hp₁.yy_apply
  have q2 := hp₂.yy_apply
  have q3 := hp₃.yy_apply
  have c12 : ∀ v, x₁ (y₂ v) = y₂ (x₁ v) := seress_apply_of_commute hx₁y₂
  have c13 : ∀ v, x₁ (y₃ v) = y₃ (x₁ v) := seress_apply_of_commute hx₁y₃
  have c21 : ∀ v, x₂ (y₁ v) = y₁ (x₂ v) := seress_apply_of_commute hy₁x₂.symm
  have c23 : ∀ v, x₂ (y₃ v) = y₃ (x₂ v) := seress_apply_of_commute hx₂y₃
  have c31 : ∀ v, x₃ (y₁ v) = y₁ (x₃ v) := seress_apply_of_commute hy₁x₃.symm
  have c32 : ∀ v, x₃ (y₂ v) = y₂ (x₃ v) := seress_apply_of_commute hy₂x₃.symm
  have d21 : ∀ v, y₂ (y₁ v) = y₁ (y₂ v) := seress_apply_of_commute hy₁y₂.symm
  have d31 : ∀ v, y₃ (y₁ v) = y₁ (y₃ v) := seress_apply_of_commute hy₁y₃.symm
  have d32 : ∀ v, y₃ (y₂ v) = y₂ (y₃ v) := seress_apply_of_commute hy₂y₃.symm
  -- the fixed vector
  obtain ⟨v₁, -, hv₁0, hv₁⟩ := seress_exists_fixed_step ⊤
    (by obtain ⟨v, hv⟩ := exists_ne (0 : V); exact ⟨v, trivial, hv⟩) x₁ y₁ (by simp) (by simp)
    hp₁.xx_apply r1
  obtain ⟨v₂, hv₂S, hv₂0, hv₂⟩ := seress_exists_fixed_step (fixedSpace x₁)
    ⟨v₁, mem_fixedSpace.mpr hv₁, hv₁0⟩ x₂ y₂
    (fun v hv => mem_fixedSpace.mpr (by
      rw [seress_apply_of_commute hx₁x₂, mem_fixedSpace.mp hv]))
    (fun v hv => mem_fixedSpace.mpr (by rw [c12, mem_fixedSpace.mp hv]))
    hp₂.xx_apply r2
  obtain ⟨v₀, hv₀S, hv₀0, hx₃v₀⟩ := seress_exists_fixed_step (fixedSpace x₁ ⊓ fixedSpace x₂)
    ⟨v₂, ⟨hv₂S, mem_fixedSpace.mpr hv₂⟩, hv₂0⟩ x₃ y₃
    (fun v hv => ⟨mem_fixedSpace.mpr (by
      rw [seress_apply_of_commute hx₁x₃, mem_fixedSpace.mp hv.1]), mem_fixedSpace.mpr (by
      rw [seress_apply_of_commute hx₂x₃, mem_fixedSpace.mp hv.2])⟩)
    (fun v hv => ⟨mem_fixedSpace.mpr (by rw [c13, mem_fixedSpace.mp hv.1]),
      mem_fixedSpace.mpr (by rw [c23, mem_fixedSpace.mp hv.2])⟩)
    hp₃.xx_apply r3
  have hx₁v₀ : x₁ v₀ = v₀ := mem_fixedSpace.mp hv₀S.1
  have hx₂v₀ : x₂ v₀ = v₀ := mem_fixedSpace.mp hv₀S.2
  let φ : Fin 8 → V := ![v₀, y₃ v₀, y₂ v₀, y₂ (y₃ v₀), y₁ v₀, y₁ (y₃ v₀), y₁ (y₂ v₀),
    y₁ (y₂ (y₃ v₀))]
  refine seress_finish_F3 hfr hB hL (by simp) gl83PlusSpan_check rfl φ (Nat.zero_lt_succ 7)
    hv₀0 ?_ 5160960
    (by simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]; decide)
    (fun hN G' hG' => gl83Plus_seressConclusion hN G' hG') G hG
  intro i hi t
  simp only [gl83PlusEData, List.length_cons, List.length_nil] at hi
  interval_cases i <;> fin_cases t <;>
    simp [φ, Fin.sum_univ_eight, certMat, gl83PlusEData, seressChainPt, seress_two_smul,
      r1, r2, r3, q1, q2, q3, c12, c13, c21, c23, c31, c32, d21, d31, d32, hx₁v₀, hx₂v₀, hx₃v₀]

/-- **[Ser96, Thm 2.1] for `B ≅ D₈ ∘ D₈ ∘ Q₈` in `GL(8, 3)`**: every subgroup of
`N_{GL(V)}(B)` satisfies `SeressConclusion`. -/
theorem seress_gl83Minus (hfr : Module.finrank (ZMod 3) V = 8) {B : Subgroup (V ≃ₗ[ZMod 3] V)}
    (hB : IsSeressES2 (seressNeg V) B) (x₁ y₁ x₂ y₂ X Y : V ≃ₗ[ZMod 3] V)
    (hL : SeressPairChain (seressNeg V) B [(x₁, y₁, false), (x₂, y₂, false), (X, Y, true)])
    (G : Subgroup (V ≃ₗ[ZMod 3] V)) (hG : G ≤ Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 3] V))) :
    SeressConclusion G := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hfr]; norm_num)
  have hL' := hL
  obtain ⟨-, -, hp₁, hx₂, hy₂, hp₂, hX, hY, hp₃, -⟩ := hL'
  dsimp only at hp₁ hx₂ hy₂ hp₂ hX hY hp₃
  obtain ⟨-, hx₁x₂, hy₁x₂⟩ := mem_seressCent.mp hx₂
  obtain ⟨-, hx₁y₂, hy₁y₂⟩ := mem_seressCent.mp hy₂
  obtain ⟨hX', hx₂X, hy₂X⟩ := mem_seressCent.mp hX
  obtain ⟨hY', hx₂Y, hy₂Y⟩ := mem_seressCent.mp hY
  obtain ⟨-, hx₁X, hy₁X⟩ := mem_seressCent.mp hX'
  obtain ⟨-, hx₁Y, hy₁Y⟩ := mem_seressCent.mp hY'
  have r1 := hp₁.xy_apply
  have r2 := hp₂.xy_apply
  have q1 := hp₁.yy_apply
  have q2 := hp₂.yy_apply
  have rXX := hp₃.xx_apply_neg
  have rYY := hp₃.yy_apply_neg
  have rXY := hp₃.xy_apply
  have rYX : ∀ v, Y (X v) = -(X (Y v)) := fun v => by rw [rXY, neg_neg]
  have c12 : ∀ v, x₁ (y₂ v) = y₂ (x₁ v) := seress_apply_of_commute hx₁y₂
  have c21 : ∀ v, x₂ (y₁ v) = y₁ (x₂ v) := seress_apply_of_commute hy₁x₂.symm
  have d21 : ∀ v, y₂ (y₁ v) = y₁ (y₂ v) := seress_apply_of_commute hy₁y₂.symm
  have c1X : ∀ v, x₁ (X v) = X (x₁ v) := seress_apply_of_commute hx₁X
  have c1Y : ∀ v, x₁ (Y v) = Y (x₁ v) := seress_apply_of_commute hx₁Y
  have c2X : ∀ v, x₂ (X v) = X (x₂ v) := seress_apply_of_commute hx₂X
  have c2Y : ∀ v, x₂ (Y v) = Y (x₂ v) := seress_apply_of_commute hx₂Y
  have cX1 : ∀ v, X (y₁ v) = y₁ (X v) := seress_apply_of_commute hy₁X.symm
  have cY1 : ∀ v, Y (y₁ v) = y₁ (Y v) := seress_apply_of_commute hy₁Y.symm
  have cX2 : ∀ v, X (y₂ v) = y₂ (X v) := seress_apply_of_commute hy₂X.symm
  have cY2 : ∀ v, Y (y₂ v) = y₂ (Y v) := seress_apply_of_commute hy₂Y.symm
  -- the fixed vector
  obtain ⟨v₁, -, hv₁0, hv₁⟩ := seress_exists_fixed_step ⊤
    (by obtain ⟨v, hv⟩ := exists_ne (0 : V); exact ⟨v, trivial, hv⟩) x₁ y₁ (by simp) (by simp)
    hp₁.xx_apply r1
  obtain ⟨v₂, hv₂S, hv₂0, hv₂⟩ := seress_exists_fixed_step (fixedSpace x₁)
    ⟨v₁, mem_fixedSpace.mpr hv₁, hv₁0⟩ x₂ y₂
    (fun v hv => mem_fixedSpace.mpr (by
      rw [seress_apply_of_commute hx₁x₂, mem_fixedSpace.mp hv]))
    (fun v hv => mem_fixedSpace.mpr (by rw [c12, mem_fixedSpace.mp hv]))
    hp₂.xx_apply r2
  obtain ⟨v₀, hv₀S, hv₀0, hXYv₀⟩ := seress_exists_fixed_Q (fixedSpace x₁ ⊓ fixedSpace x₂)
    ⟨v₂, ⟨hv₂S, mem_fixedSpace.mpr hv₂⟩, hv₂0⟩ X Y
    (fun v hv => ⟨mem_fixedSpace.mpr (by rw [c1X, mem_fixedSpace.mp hv.1]),
      mem_fixedSpace.mpr (by rw [c2X, mem_fixedSpace.mp hv.2])⟩)
    (fun v hv => ⟨mem_fixedSpace.mpr (by rw [c1Y, mem_fixedSpace.mp hv.1]),
      mem_fixedSpace.mpr (by rw [c2Y, mem_fixedSpace.mp hv.2])⟩)
    rXX rYY rXY
  have hx₁v₀ : x₁ v₀ = v₀ := mem_fixedSpace.mp hv₀S.1
  have hx₂v₀ : x₂ v₀ = v₀ := mem_fixedSpace.mp hv₀S.2
  have hYv₀ : Y v₀ = v₀ - X v₀ := eq_sub_of_add_eq (by rw [add_comm]; exact hXYv₀)
  let φ : Fin 8 → V := ![v₀, -X v₀, y₂ v₀, -y₂ (X v₀), y₁ v₀, -y₁ (X v₀), y₁ (y₂ v₀),
    -y₁ (y₂ (X v₀))]
  refine seress_finish_F3 hfr hB hL (by simp) gl83MinusSpan_check rfl φ (Nat.zero_lt_succ 7)
    hv₀0 ?_ 6635520
    (by simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]; decide)
    (fun hN G' hG' => gl83Minus_seressConclusion hN G' hG') G hG
  intro i hi t
  simp only [gl83MinusEData, List.length_cons, List.length_nil] at hi
  interval_cases i <;> fin_cases t <;>
    simp [φ, Fin.sum_univ_eight, certMat, gl83MinusEData, seressChainPt, seress_two_smul,
      r1, r2, q1, q2, rXX, rYX, c12, c21, d21, c1X, c2X, cX1, cY1, cX2, cY2, hx₁v₀, hx₂v₀,
      hYv₀] <;> abel

end ShortestVectorLIP.HM16
