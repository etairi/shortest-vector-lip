import ShortestVectorLIP.Groups.HM16.Cert.Normalizer

/-!
# [Ser96, Thm 2.1], cases `e = 4, p^a = 3` and `e = 3, p^a = 4`: kernel certificates

The two smaller computer-checked cases of [Ser96, Thm 2.1] (plan `docs/notes/M5-plan.md`, §6,
C3–C4), with the orbit-product certificates of `Cert/Code.lean`:

* `GL(4,3)`, `E = D₈ ∘ D₈ = 2^{1+4}_+` (`|N| = 2304`): `32 · 18 · 4 = 2304`, five bases of size 3;
* `GL(4,3)`, `E = D₈ ∘ Q₈ = 2^{1+4}_-` (`|N| = 3840`): `80 · 48 = 3840`, a base of size 2;
* `GL(6,2)`, `E = 3^{1+2}` acting on `𝔽₄³ = 𝔽₂⁶` (`|N| = 1296`): `27 · 16 · 3 = 1296`, five bases of
  size 3. Here `𝔽₄ = 𝔽₂[ω]` with basis `(1, ω)` in each coordinate, `E = ⟨diag(1, ω, ω²), (1 2 3)⟩`.

The order bounds `|N| ≤ U` are hypotheses (proved by theory elsewhere).
-/

namespace ShortestVectorLIP.HM16

/-- Generators of `D₈ ∘ D₈ ≤ GL(4,3)`.
Pairs (matrix, inverse); matrices act on columns. -/
def gl43DDEData : List (List (List ℕ) × List (List ℕ)) := [
  ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]],
   [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]),
  ([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
   [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]),
  ([[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 1, 0], [0, 0, 0, 2]],
   [[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 1, 0], [0, 0, 0, 2]]),
  ([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
   [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])]

/-- The extraspecial group `2^{1+4}_+ ≤ GL(4,3)`. -/
def gl43DDE : Subgroup (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4) := certGroup 3 4 gl43DDEData

/-- Elements of `N(gl43DDE)`: triples (matrix, inverse, words of the conjugates of the
generators of `gl43DDE`). -/
def gl43DDNormData : List (List (List ℕ) × List (List ℕ) × List (List ℕ)) := [
  ([[2, 2, 0, 0], [0, 0, 2, 2], [0, 0, 2, 1], [1, 2, 0, 0]],
   [[1, 0, 0, 2], [1, 0, 0, 1], [0, 1, 1, 0], [0, 1, 2, 0]],
   [[2, 0], [3, 0], [2, 3, 1, 0], [0]]),
  ([[1, 2, 2, 2], [1, 1, 2, 1], [1, 2, 1, 1], [1, 1, 1, 2]],
   [[1, 1, 1, 1], [2, 1, 2, 1], [2, 2, 1, 1], [2, 1, 1, 2]],
   [[1], [2, 3, 2, 0], [3], [2, 0, 1, 0]]),
  ([[0, 0, 2, 1], [2, 1, 0, 0], [1, 1, 0, 0], [0, 0, 2, 2]],
   [[0, 1, 2, 0], [0, 2, 2, 0], [1, 0, 0, 1], [2, 0, 0, 1]],
   [[3, 2, 3, 0], [3, 0], [3, 2, 1, 0], [1, 0, 1]]),
  ([[2, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
   [[2, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
   [[0], [2, 0, 1, 0], [2], [2, 3, 2, 0]]),
  ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
   [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
   [[0], [3, 1], [2, 0], [3]]),
  ([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]],
   [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]],
   [[2], [3], [0], [1]])]

/-- The size-3 orbit-product certificate for `N(D₈ ∘ D₈) ≤ GL(4,3)`. -/
def gl43DDCert : CertData3 where
  gens₁ := [
      [[2, 2, 0, 0], [0, 0, 2, 2], [0, 0, 2, 1], [1, 2, 0, 0]],
      [[1, 2, 2, 2], [1, 1, 2, 1], [1, 2, 1, 1], [1, 1, 1, 2]]]
  gens₂ := [
      [[0, 0, 2, 1], [2, 1, 0, 0], [1, 1, 0, 0], [0, 0, 2, 2]],
      [[2, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
      [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]]
  gens₃ := [
      [[2, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
      [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]]
  v₁ := 39
  v₂ := 27
  w := [10, 37, 64, 19, 46]
  n₁ := 32
  n₂ := 18
  m := 4

/-- The orbit-product certificate `gl43DDCert` passes the checker (kernel evaluation). -/
theorem gl43DDCert_check : CertData3.check 3 4 gl43DDCert = true := by decide +kernel

/-- The certificate's matrices lie in `N(gl43DDE)` (kernel evaluation). -/
theorem gl43DDNorm_check : certNormCheck 3 4 gl43DDEData gl43DDNormData
    (gl43DDCert.gens₁ ++ gl43DDCert.gens₂ ++ gl43DDCert.gens₃) = true := by decide +kernel

/-- Every subgroup `G ≤ GL(4, 3)` containing the certificate's matrices with `|G| ≤ 2304`
has five bases of size 3, pairwise non-equivalent under `G`. -/
theorem gl43DD_bases_of_acts (G : Subgroup (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4))
    (hgen : ∀ M ∈ gl43DDCert.gens₁ ++ gl43DDCert.gens₂ ++ gl43DDCert.gens₃,
      CertActs 3 4 G M)
    (hG : Nat.card G ≤ 2304) :
    ∃ B : Fin 5 → Fin 3 → CertV 3 4, (∀ k, ∀ g ∈ G, (∀ i, g (B k i) = B k i) → g = 1) ∧
      Pairwise fun k k' => ¬ ∃ g ∈ G, ∀ i, g (B k i) = B k' i :=
  CertData3.exists_bases gl43DDCert gl43DDCert_check rfl G hgen (hG.trans_eq (by rfl))

/-- **[Ser96, Thm 2.1] for `N_{GL(4,3)}(gl43DDE)`**, given the order bound `|N| ≤ 2304`: five
bases of size 3, pairwise non-equivalent under `N`. -/
theorem gl43DD_bases_normalizer
    (hN : Nat.card (Subgroup.normalizer
      (gl43DDE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4))) ≤ 2304) :
    ∃ B : Fin 5 → Fin 3 → CertV 3 4,
      (∀ k, ∀ g ∈ Subgroup.normalizer (gl43DDE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4)),
        (∀ i, g (B k i) = B k i) → g = 1) ∧
      Pairwise fun k k' => ¬ ∃ g ∈ Subgroup.normalizer
        (gl43DDE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4)), ∀ i, g (B k i) = B k' i :=
  gl43DD_bases_of_acts _ (certNormCheck_spec gl43DDNorm_check) hN

/-- Generators of `D₈ ∘ Q₈ ≤ GL(4,3)`.
Pairs (matrix, inverse); matrices act on columns. -/
def gl43DQEData : List (List (List ℕ) × List (List ℕ)) := [
  ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]],
   [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]]),
  ([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
   [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]),
  ([[0, 1, 0, 0], [2, 0, 0, 0], [0, 0, 0, 1], [0, 0, 2, 0]],
   [[0, 2, 0, 0], [1, 0, 0, 0], [0, 0, 0, 2], [0, 0, 1, 0]]),
  ([[1, 1, 0, 0], [1, 2, 0, 0], [0, 0, 1, 1], [0, 0, 1, 2]],
   [[2, 2, 0, 0], [2, 1, 0, 0], [0, 0, 2, 2], [0, 0, 2, 1]])]

/-- The extraspecial group `2^{1+4}_- ≤ GL(4,3)`. -/
def gl43DQE : Subgroup (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4) := certGroup 3 4 gl43DQEData

/-- Elements of `N(gl43DQE)`: triples (matrix, inverse, words of the conjugates of the
generators of `gl43DQE`). -/
def gl43DQNormData : List (List (List ℕ) × List (List ℕ) × List (List ℕ)) := [
  ([[2, 0, 2, 0], [0, 2, 0, 2], [2, 1, 1, 2], [1, 1, 2, 2]],
   [[1, 0, 2, 1], [0, 1, 1, 1], [1, 0, 1, 2], [0, 1, 2, 2]],
   [[2, 3, 1, 0], [0], [2, 0], [3, 0]]),
  ([[2, 2, 0, 2], [1, 2, 2, 0], [2, 1, 2, 0], [2, 2, 0, 1]],
   [[2, 1, 2, 2], [2, 2, 1, 2], [0, 1, 1, 0], [1, 0, 0, 2]],
   [[2, 0, 1], [3, 2, 1, 0], [1, 0], [3, 1]]),
  ([[0, 2, 0, 0], [2, 2, 0, 0], [0, 0, 2, 0], [0, 0, 2, 1]],
   [[1, 2, 0, 0], [2, 0, 0, 0], [0, 0, 2, 0], [0, 0, 2, 1]],
   [[0], [3, 2, 1, 0], [2, 3], [3, 0]]),
  ([[0, 1, 0, 0], [2, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
   [[0, 2, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
   [[0], [2, 0, 1], [2], [3, 2, 2, 0]]),
  ([[0, 1, 0, 0], [2, 2, 0, 0], [0, 0, 1, 0], [0, 0, 2, 1]],
   [[2, 2, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 1, 1]],
   [[0], [3, 0, 1], [3], [2, 3, 0]])]

/-- The size-2 orbit-product certificate for `N(D₈ ∘ Q₈) ≤ GL(4,3)`. -/
def gl43DQCert : CertData2 where
  gens₁ := [
      [[2, 0, 2, 0], [0, 2, 0, 2], [2, 1, 1, 2], [1, 1, 2, 2]],
      [[2, 2, 0, 2], [1, 2, 2, 0], [2, 1, 2, 0], [2, 2, 0, 1]]]
  gens₂ := [
      [[0, 2, 0, 0], [2, 2, 0, 0], [0, 0, 2, 0], [0, 0, 2, 1]],
      [[0, 1, 0, 0], [2, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
      [[0, 1, 0, 0], [2, 2, 0, 0], [0, 0, 1, 0], [0, 0, 2, 1]]]
  v₁ := 27
  v₂ := 12
  n₁ := 80
  n₂ := 48

/-- The orbit-product certificate `gl43DQCert` passes the checker (kernel evaluation). -/
theorem gl43DQCert_check : CertData2.check 3 4 gl43DQCert = true := by decide +kernel

/-- The certificate's matrices lie in `N(gl43DQE)` (kernel evaluation). -/
theorem gl43DQNorm_check : certNormCheck 3 4 gl43DQEData gl43DQNormData
    (gl43DQCert.gens₁ ++ gl43DQCert.gens₂) = true := by decide +kernel

/-- Every subgroup `G ≤ GL(4, 3)` containing the certificate's matrices with `|G| ≤ 3840`
has a base of size 2. -/
theorem gl43DQ_base_of_acts (G : Subgroup (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4))
    (hgen : ∀ M ∈ gl43DQCert.gens₁ ++ gl43DQCert.gens₂, CertActs 3 4 G M)
    (hG : Nat.card G ≤ 3840) :
    ∃ v : Fin 2 → CertV 3 4, ∀ g ∈ G, (∀ i, g (v i) = v i) → g = 1 :=
  CertData2.exists_base gl43DQCert gl43DQCert_check G hgen (hG.trans_eq (by rfl))

/-- **[Ser96, Thm 2.1] for `N_{GL(4,3)}(gl43DQE)`**, given the order bound `|N| ≤ 3840`: a base
of size 2. -/
theorem gl43DQ_base_normalizer
    (hN : Nat.card (Subgroup.normalizer
      (gl43DQE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4))) ≤ 3840) :
    ∃ v : Fin 2 → CertV 3 4,
      ∀ g ∈ Subgroup.normalizer (gl43DQE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4)),
        (∀ i, g (v i) = v i) → g = 1 :=
  gl43DQ_base_of_acts _ (certNormCheck_spec gl43DQNorm_check) hN

/-- Generators of `3^{1+2} ≤ GL(3,4) ≤ GL(6,2)`.
Pairs (matrix, inverse); matrices act on columns. -/
def gl62EData : List (List (List ℕ) × List (List ℕ)) := [
  ([[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0]],
   [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1]]),
  ([[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]],
   [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]])]

/-- The extraspecial group `3^{1+2} ≤ GL(6,2)`. -/
def gl62E : Subgroup (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6) := certGroup 2 6 gl62EData

/-- Elements of `N(gl62E)`: triples (matrix, inverse, words of the conjugates of the
generators of `gl62E`). -/
def gl62NormData : List (List (List ℕ) × List (List ℕ) × List (List ℕ)) := [
  ([[1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
   [[0, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0],
    [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
   [[0], [1, 0]]),
  ([[0, 1, 1, 0, 0, 1], [1, 0, 1, 1, 1, 0], [1, 1, 1, 0, 1, 0], [0, 1, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 0], [1, 0, 1, 0, 1, 1]],
   [[0, 1, 1, 1, 0, 1], [1, 0, 0, 1, 1, 0], [1, 0, 1, 0, 0, 1], [1, 1, 1, 1, 1, 0],
    [0, 1, 1, 0, 1, 0], [1, 0, 1, 1, 1, 1]],
   [[0, 0, 1], [1, 1, 0, 0]]),
  ([[1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1], [1, 0, 0, 1, 1, 1], [0, 1, 1, 1, 1, 0],
    [1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1]],
   [[1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1], [1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1],
    [1, 0, 0, 1, 1, 1], [0, 1, 1, 1, 1, 0]],
   [[1, 1], [0]]),
  ([[1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
    [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0]],
   [[1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
    [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0]],
   [[0], [1, 1]]),
  ([[0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
    [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0]],
   [[0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
    [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0]],
   [[0], [1, 0, 1]]),
  ([[0, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
   [[1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
   [[0], [0, 0, 1, 0, 0]])]

/-- The size-3 orbit-product certificate for `N(3^{1+2}) ≤ GL(6,2)`. -/
def gl62Cert : CertData3 where
  gens₁ := [
      [[1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 0, 0],
       [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
      [[0, 1, 1, 0, 0, 1], [1, 0, 1, 1, 1, 0], [1, 1, 1, 0, 1, 0], [0, 1, 1, 1, 1, 1],
       [0, 1, 0, 1, 1, 0], [1, 0, 1, 0, 1, 1]]]
  gens₂ := [
      [[1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1], [1, 0, 0, 1, 1, 1], [0, 1, 1, 1, 1, 0],
       [1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1]],
      [[1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
       [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0]],
      [[0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
       [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0]]]
  gens₃ := [
      [[0, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0],
       [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]]
  v₁ := 40
  v₂ := 16
  w := [2, 34, 18, 50, 10]
  n₁ := 27
  n₂ := 16
  m := 3

/-- The orbit-product certificate `gl62Cert` passes the checker (kernel evaluation). -/
theorem gl62Cert_check : CertData3.check 2 6 gl62Cert = true := by decide +kernel

/-- The certificate's matrices lie in `N(gl62E)` (kernel evaluation). -/
theorem gl62Norm_check : certNormCheck 2 6 gl62EData gl62NormData
    (gl62Cert.gens₁ ++ gl62Cert.gens₂ ++ gl62Cert.gens₃) = true := by decide +kernel

/-- Every subgroup `G ≤ GL(6, 2)` containing the certificate's matrices with `|G| ≤ 1296`
has five bases of size 3, pairwise non-equivalent under `G`. -/
theorem gl62_bases_of_acts (G : Subgroup (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6))
    (hgen : ∀ M ∈ gl62Cert.gens₁ ++ gl62Cert.gens₂ ++ gl62Cert.gens₃,
      CertActs 2 6 G M)
    (hG : Nat.card G ≤ 1296) :
    ∃ B : Fin 5 → Fin 3 → CertV 2 6, (∀ k, ∀ g ∈ G, (∀ i, g (B k i) = B k i) → g = 1) ∧
      Pairwise fun k k' => ¬ ∃ g ∈ G, ∀ i, g (B k i) = B k' i :=
  CertData3.exists_bases gl62Cert gl62Cert_check rfl G hgen (hG.trans_eq (by rfl))

/-- **[Ser96, Thm 2.1] for `N_{GL(6,2)}(gl62E)`**, given the order bound `|N| ≤ 1296`: five
bases of size 3, pairwise non-equivalent under `N`. -/
theorem gl62_bases_normalizer
    (hN : Nat.card (Subgroup.normalizer
      (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6))) ≤ 1296) :
    ∃ B : Fin 5 → Fin 3 → CertV 2 6,
      (∀ k, ∀ g ∈ Subgroup.normalizer (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6)),
        (∀ i, g (B k i) = B k i) → g = 1) ∧
      Pairwise fun k k' => ¬ ∃ g ∈ Subgroup.normalizer
        (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6)), ∀ i, g (B k i) = B k' i :=
  gl62_bases_of_acts _ (certNormCheck_spec gl62Norm_check) hN

end ShortestVectorLIP.HM16
