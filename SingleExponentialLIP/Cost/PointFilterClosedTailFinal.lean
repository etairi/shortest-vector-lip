import SingleExponentialLIP.Cost.PointFilterClosedTailHits

/-!
# The point filter of the final theorem in closed form (Corollary 1)

The point filter of the final theorem, `h.P = pointFilterCodeFixed …` (`Final.lean`, with the
repaired bound of `WordRAM/Groups/PointFilter5.lean`), costs `ttimeG` instructions: the guard, the
coordinate stages, and, only when the guard holds, the tail (Lemma 10, the transversal loop and the
union step). With the closed forms of the outer stages (`Cost/PointFilterClosedOuter.lean`), of
Lemma 10 (`Cost/PointFilterClosedTailLemma10.lean`) and of the transversal loop and the union step
(`Cost/PointFilterClosedTailHits.lean`), this file proves Corollary 1's bound `2^{O(d)} poly(b)` for
the time function of the word-RAM point filter of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*.

## Main results

* `closed_arith`: `A (2^d Y)^e ≤ A c^e (2^d P)^{p e}` for `Y ≤ c P^p` (`p ≥ 1`), the
  arithmetic that moves each component bound to the common size.
* `relK_le_poly`: the bit bound `relK` of the coordinate solver is polynomial.
* **`coreT_closedForm`**: for all codes there are `A`, `e` such that, for positive definite `G` and
  a coset passing the guard, the three tail terms at the coordinate records cost at most
  `A (2^{C.d} S)^e`, `S = pfSize n n' C.d H R K k`.
* **`time_P_closedForm`**: for every `h : CitedResults` there are `A`, `e` with
  `h.P.time w G G' C X Y ≤ A (2^{C.d} pfSize n n' C.d H R K k)^e` for every positive definite `G`,
  every coset `C` (no validity; both cases of the guard) and record lists `X`, `Y`, under the bounds
  `H` (heights of `G`, of the coset and of the record entries), `R` (record counts), `K` (arities)
  and `k` (generators); `time_P_le` states it with the named constants `pfConst h`, `pfExp h`.
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm Algorithm.PointFilterF PointFilterW PointFilterW.Heights

/-! ### Arithmetic -/

section Arith

/-- `A (2^d Y)^e ≤ A c^e (2^d P)^{p e}` for `Y ≤ c P^p`, `1 ≤ p`. -/
theorem closed_arith {A e c p d P Y : ℕ} (hp : 1 ≤ p) (hY : Y ≤ c * P ^ p) :
    A * (2 ^ d * Y) ^ e ≤ A * c ^ e * (2 ^ d * P) ^ (p * e) := by
  have h1 : 2 ^ d ≤ (2 ^ d) ^ p := by
    calc 2 ^ d = (2 ^ d) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ d) ^ p := Nat.pow_le_pow_right (Nat.two_pow_pos d) hp
  have h2 : 2 ^ d * Y ≤ c * (2 ^ d * P) ^ p := by
    calc 2 ^ d * Y ≤ (2 ^ d) ^ p * (c * P ^ p) := Nat.mul_le_mul h1 hY
      _ = c * (2 ^ d * P) ^ p := by rw [mul_pow]; ring
  calc A * (2 ^ d * Y) ^ e ≤ A * (c * (2 ^ d * P) ^ p) ^ e :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left h2 e)
    _ = A * c ^ e * (2 ^ d * P) ^ (p * e) := by rw [mul_pow, ← pow_mul]; ring

/-- `x^a ≤ x^b` for `x ≥ 1`, `a ≤ b`. -/
theorem pow_le_pow_of_one_le {x a b : ℕ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Nat.pow_le_pow_right hx hab

/-- `outerBits a H ≤ 14 P³` for `a, H ≤ P`, `1 ≤ P`. -/
theorem outerBits_le_cube {a H P : ℕ} (ha : a ≤ P) (hH : H ≤ P) (hP : 1 ≤ P) :
    outerBits a H ≤ 14 * P ^ 3 := by
  unfold outerBits
  have h1 : a * a ≤ P * P := Nat.mul_le_mul ha ha
  have h2 : a * a * (3 * H + 1) ≤ P * P * (3 * P + 1) := Nat.mul_le_mul h1 (by omega)
  have h3 : P * P * (3 * P + 1) ≤ 4 * P ^ 3 := by
    have : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ hP
    nlinarith
  have h4 : P ≤ P ^ 3 := by
    calc P = P ^ 1 := (pow_one _).symm
      _ ≤ P ^ 3 := Nat.pow_le_pow_right hP (by norm_num)
  omega

/-- The size `pfSize` is at least `1`. -/
theorem one_le_pfSize (n n' d H R K k : ℕ) : 1 ≤ pfSize n n' d H R K k := by
  unfold pfSize; omega

end Arith

/-! ### The coordinate solver's bit bound -/

section RelK

/-- **`relK` is polynomial**: `relK m d b ≤ A (m + d + b + 1)^e`. -/
theorem relK_le_poly : ∃ A e : ℕ, ∀ m d b : ℕ, relK m d b ≤ A * (m + d + b + 1) ^ e := by
  have h1 : PolyB (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) (fun x => x.1) :=
    PolyB.of_le_size fun x => by omega
  have h2 : PolyB (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) (fun x => x.2.1) :=
    PolyB.of_le_size fun x => by omega
  have h3 : PolyB (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) (fun x => x.2.2) :=
    PolyB.of_le_size fun x => by omega
  obtain ⟨A, e, h⟩ := PointFilterClosedPolyB.relK_polyB h1 h2 h3
  exact ⟨A, e, fun m d b => h (m, d, b)⟩

/-- The constant of `relK_le_poly`. -/
noncomputable def relKConst : ℕ := relK_le_poly.choose

/-- The exponent of `relK_le_poly`. -/
noncomputable def relKExp : ℕ := relK_le_poly.choose_spec.choose

/-- `relK m d b ≤ relKConst (m + d + b + 1)^relKExp`. -/
theorem relK_le (m d b : ℕ) : relK m d b ≤ relKConst * (m + d + b + 1) ^ relKExp :=
  relK_le_poly.choose_spec.choose_spec m d b

end RelK

/-! ### The tail under the guard -/

section Core

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- The bounds `|num|, den ≤ 2^b` of the entries of a family from its bits. -/
theorem num_den_le_of_famBits_le {m k : ℕ} {V : Fin m → Fin k → ℚ} {b : ℕ} (h : famBits V ≤ b) :
    ∀ i j, (V i j).num.natAbs ≤ 2 ^ b ∧ (V i j).den ≤ 2 ^ b :=
  fun i j => num_den_le_of_ratBits_le ((ratBits_le_famBits V i j).trans h)

/-- The bounds `|num|, den ≤ 2^b` of the entries of records from their bits. -/
theorem num_den_le_of_recBits_le {k : ℕ} {X : List (Record k)} {b : ℕ} (h : recBits X ≤ b) :
    ∀ r ∈ X, ∀ v ∈ r.2, ∀ l, (v l).num.natAbs ≤ 2 ^ b ∧ (v l).den ≤ 2 ^ b :=
  fun _ hr _ hv l => num_den_le_of_ratBits_le ((ratBits_le_recBits hr hv l).trans h)

/-- **The coordinate records' bits at uniform arguments**: for a family `B` and records `X` with
entries of bits at most `b ≤ outerBits a H` and `m ≤ a`, `d` the rank, the coordinate records have
entries of at most `2 relK a d (outerBits a H)` bits. -/
theorem ratBits_coordRecords_le_uniform {m d a H : ℕ} {B : Fin d → Vec m} {X : List (Record m)}
    {X₀ : List (Record d)} (hm : m ≤ a) (hB : famBits B ≤ outerBits a H)
    (hX : recBits X ≤ outerBits a H) (h : coordRecords B X = some X₀) :
    ∀ r ∈ X₀, ∀ v ∈ r.2, ∀ k, ratBits (v k) ≤ 2 * relK a d (outerBits a H) := by
  intro r hr v hv k
  have h1 := ratBits_coordRecords_le (num_den_le_of_famBits_le hB) (num_den_le_of_recBits_le hX)
    h r hr v hv k
  have h2 : relK m d (outerBits a H) ≤ relK a d (outerBits a H) := relK_mono hm le_rfl le_rfl
  omega

/-- **The tail under the guard in closed form**: for all codes there are `A`, `e` such that for
positive definite `G` and a coset passing the guard, under the bounds `H`, `R`, `K`, `k`,
`coreT MC CLC (lemma10CodeBits K10) w G C X Y ≤ A (2^{C.d} pfSize n n' C.d H R K k)^e` (Lemma 10,
the transversal loop and the union step at the coordinate records). -/
theorem coreT_closedForm (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K10 : Lemma10W.Codes M P16 O15 O11 O6 OL) : ∃ A e : ℕ, ∀ (w : ℕ) {n n' : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) (H R K k : ℕ), G.PosDef → pfGuard G C →
    (∀ i j, ht (G i j) ≤ H) → htCoset C ≤ H → (∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) →
    (∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) → X.length ≤ R → Y.length ≤ R →
    (∀ r ∈ X, r.2.length ≤ K) → (∀ r ∈ Y, r.2.length ≤ K) → C.gens.length ≤ k →
    coreT MC CLC (lemma10CodeBits K10) w G C X Y ≤
      A * (2 ^ C.d * pfSize n n' C.d H R K k) ^ e := by
  obtain ⟨A₁, e₁, h₁⟩ := ctimeBits_closedForm hGK hRob K10
  obtain ⟨A₂, e₂, h₂⟩ := hitsB_polyB MC CLC
  obtain ⟨A₃, e₃, h₃⟩ := asmB_polyB MC CLC
  set c : ℕ := 40 + 2 * relKConst * 17 ^ relKExp with hc
  set p : ℕ := 3 * relKExp + 3 with hp
  refine ⟨A₁ * c ^ e₁ + A₂ * 2 ^ e₂ * c ^ e₂ + A₃ * 2 ^ e₃ * c ^ e₃, p * (e₁ + e₂ + e₃),
    fun w {n n'} G C X Y H R K k hG hg hGH hC hX hY hXR hYR hXK hYK hk => ?_⟩
  set P := pfSize n n' C.d H R K k with hPdef
  have hP1 : 1 ≤ P := one_le_pfSize n n' C.d H R K k
  have hp1 : 1 ≤ p := by omega
  have hnP : n + n' ≤ P := by rw [hPdef]; unfold pfSize; omega
  have hHP : H ≤ P := by rw [hPdef]; unfold pfSize; omega
  have hdP : C.d ≤ P := by rw [hPdef]; unfold pfSize; omega
  have hRP : R ≤ P := by rw [hPdef]; unfold pfSize; omega
  have hKP : K ≤ P := by rw [hPdef]; unfold pfSize; omega
  have hkP : k ≤ P := by rw [hPdef]; unfold pfSize; omega
  have h3P : P ^ 3 ≤ P ^ p := pow_le_pow_of_one_le hP1 (by omega)
  have hBQ := outerBits_le_cube hnP hHP hP1
  -- the uniform bit bounds
  have hQpd := posDef_gram_of_pfGuard hG hg
  have hS : ∀ s ∈ C.gens, IsQIsometry (C.gram G) s := hg.2
  have hbQ : matBits (C.gram G) ≤ outerBits (n + n') H := by
    have h1 := matBits_gram_le hGH hC
    have h2 : n * n ≤ (n + n') * (n + n') := Nat.mul_le_mul (by omega) (by omega)
    have h3 : n * n * (3 * H + 1) ≤ (n + n') * (n + n') * (3 * H + 1) := Nat.mul_le_mul_right _ h2
    unfold outerBits
    omega
  have hB2 : 2 * H ≤ outerBits (n + n') H := by unfold outerBits; omega
  have hsrc : famBits C.src ≤ outerBits (n + n') H := (famBits_src_le hC).trans hB2
  have hrep : famBits C.rep ≤ outerBits (n + n') H := (famBits_rep_le hC).trans hB2
  have hXb : recBits X ≤ outerBits (n + n') H := (recBits_le_of_ht hX).trans hB2
  have hYb : recBits Y ≤ outerBits (n + n') H := (recBits_le_of_ht hY).trans hB2
  -- the relK bound
  have hrel : 2 * relK (n + n') C.d (outerBits (n + n') H) ≤
      2 * relKConst * 17 ^ relKExp * P ^ (3 * relKExp) := by
    have h1 := relK_le (n + n') C.d (outerBits (n + n') H)
    have h2 : n + n' + C.d + outerBits (n + n') H + 1 ≤ 17 * P ^ 3 := by
      have : P ≤ P ^ 3 := by
        calc P = P ^ 1 := (pow_one _).symm
          _ ≤ P ^ 3 := Nat.pow_le_pow_right hP1 (by norm_num)
      omega
    have h3 : (n + n' + C.d + outerBits (n + n') H + 1) ^ relKExp ≤
        17 ^ relKExp * P ^ (3 * relKExp) := by
      calc (n + n' + C.d + outerBits (n + n') H + 1) ^ relKExp ≤ (17 * P ^ 3) ^ relKExp :=
            Nat.pow_le_pow_left h2 _
        _ = 17 ^ relKExp * P ^ (3 * relKExp) := by rw [mul_pow, ← pow_mul]
    calc 2 * relK (n + n') C.d (outerBits (n + n') H) ≤
          2 * (relKConst * (n + n' + C.d + outerBits (n + n') H + 1) ^ relKExp) :=
          Nat.mul_le_mul_left 2 h1
      _ ≤ 2 * (relKConst * (17 ^ relKExp * P ^ (3 * relKExp))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h3)
      _ = 2 * relKConst * 17 ^ relKExp * P ^ (3 * relKExp) := by ring
  have hPp : P ^ (3 * relKExp) ≤ P ^ p := pow_le_pow_of_one_le hP1 (by omega)
  unfold coreT
  rcases hX0 : coordRecords C.src X with _ | X₀
  · simp
  rcases hY0 : coordRecords C.rep Y with _ | Y₀
  · simp
  simp only [Option.bind_some, Option.map_some, Option.getD_some]
  unfold coreCost
  have eL : (lemma10CodeBits K10).time w (C.gram G) C.gens = ctimeBits K10 (C.gram G) C.gens := rfl
  rw [eL]
  -- the coordinate records
  have hX0b := ratBits_coordRecords_le_uniform (Nat.le_add_right n n') hsrc hXb hX0
  have hY0b := ratBits_coordRecords_le_uniform (Nat.le_add_left n' n) hrep hYb hY0
  have hX0R : X₀.length ≤ R := by rw [length_coordRecords hX0]; exact hXR
  have hY0R : Y₀.length ≤ R := by rw [length_coordRecords hY0]; exact hYR
  have hX0K : tupMax X₀ ≤ K := by rw [tupMax_coordRecords hX0]; exact tupMax_le_of hXK
  have hY0K : tupMax Y₀ ≤ K := by rw [tupMax_coordRecords hY0]; exact tupMax_le_of hYK
  -- Lemma 10
  have t1 := h₁ (C.gram G) C.gens hQpd hS
  have t1' : 2 ^ C.d * (C.d + C.gens.length + matBits (C.gram G) + 1) ≤ 2 ^ C.d * (c * P ^ p) := by
    refine Nat.mul_le_mul_left _ ?_
    have : P ≤ P ^ 3 := by
      calc P = P ^ 1 := (pow_one _).symm
        _ ≤ P ^ 3 := Nat.pow_le_pow_right hP1 (by norm_num)
    have : c * P ^ 3 ≤ c * P ^ p := Nat.mul_le_mul_left _ h3P
    have : 40 * P ^ 3 ≤ c * P ^ 3 := Nat.mul_le_mul_right _ (by omega)
    omega
  have t1'' := closed_arith (A := A₁) (e := e₁) (d := C.d) hp1
    (show C.d + C.gens.length + matBits (C.gram G) + 1 ≤ c * P ^ p by
      have := t1'
      exact Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos _))
  -- the transversal loop
  have t2 := hitsTime_le hHM hGK hRob MC CLC (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) hQpd hS le_rfl hX0b hY0b hX0R hY0R hX0K hY0K
  have t2a := hitsAlloc_le hHM hGK hRob MC CLC (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) hQpd hS le_rfl hX0b hY0b hX0R hY0R hX0K hY0K
  have t2b := h₂ (C.d, matBits (C.gram G), 2 * relK (n + n') C.d (outerBits (n + n') H), R, K)
  have hsz2 : hitsSz (C.d, matBits (C.gram G), 2 * relK (n + n') C.d (outerBits (n + n') H), R, K)
      + 1 ≤ 2 * (2 ^ C.d * (c * P ^ p)) := by
    unfold hitsSz
    dsimp only
    have h4 : C.d + matBits (C.gram G) + 2 * relK (n + n') C.d (outerBits (n + n') H) + R + K + 1
        ≤ c * P ^ p := by
      have : P ≤ P ^ 3 := by
        calc P = P ^ 1 := (pow_one _).symm
          _ ≤ P ^ 3 := Nat.pow_le_pow_right hP1 (by norm_num)
      have e1 : 2 * relKConst * 17 ^ relKExp * P ^ (3 * relKExp) ≤
          2 * relKConst * 17 ^ relKExp * P ^ p := Nat.mul_le_mul_left _ hPp
      have e2 : c * P ^ p = 40 * P ^ p + 2 * relKConst * 17 ^ relKExp * P ^ p := by
        rw [hc]; ring
      have e3 : 20 * P ^ 3 ≤ 40 * P ^ p := by
        have := Nat.mul_le_mul_left 40 h3P
        omega
      omega
    have h5 : 2 ^ C.d * (C.d + matBits (C.gram G) + 2 * relK (n + n') C.d (outerBits (n + n') H)
        + R + K + 1) ≤ 2 ^ C.d * (c * P ^ p) := Nat.mul_le_mul_left _ h4
    have h6 : 1 ≤ 2 ^ C.d * (C.d + matBits (C.gram G) +
        2 * relK (n + n') C.d (outerBits (n + n') H) + R + K + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    omega
  have t2c : hitsB MC CLC C.d (matBits (C.gram G)) (2 * relK (n + n') C.d (outerBits (n + n') H))
      R K ≤ A₂ * 2 ^ e₂ * c ^ e₂ * (2 ^ C.d * P) ^ (p * e₂) := by
    refine t2b.trans ?_
    calc A₂ * (hitsSz (C.d, matBits (C.gram G), 2 * relK (n + n') C.d (outerBits (n + n') H), R, K)
          + 1) ^ e₂ ≤ A₂ * (2 * (2 ^ C.d * (c * P ^ p))) ^ e₂ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz2 _)
      _ = A₂ * 2 ^ e₂ * (2 ^ C.d * (c * P ^ p)) ^ e₂ := by rw [mul_pow]; ring
      _ ≤ A₂ * 2 ^ e₂ * (c ^ e₂ * (2 ^ C.d * P) ^ (p * e₂)) := by
          refine Nat.mul_le_mul_left _ ?_
          have := closed_arith (A := 1) (e := e₂) (d := C.d) (P := P) hp1 (le_refl (c * P ^ p))
          simpa using this
      _ = A₂ * 2 ^ e₂ * c ^ e₂ * (2 ^ C.d * P) ^ (p * e₂) := by ring
  -- the union step
  have t3 := asmCost_le hHM hGK hRob MC CLC (P16 := P16) (O15 := O15) (O11 := O11) (O6 := O6)
    (OL := OL) C hQpd hS (X₀ := X₀) (Y₀ := Y₀) (bQ := matBits (C.gram G)) le_rfl hX0R hY0R hrep
  have t3b := h₃ (C.d, n', matBits (C.gram G), outerBits (n + n') H, R)
  have hsz3 : hitsSz (C.d, n', matBits (C.gram G), outerBits (n + n') H, R) + 1 ≤
      2 * (2 ^ C.d * (c * P ^ p)) := by
    unfold hitsSz
    dsimp only
    have h4 : C.d + n' + matBits (C.gram G) + outerBits (n + n') H + R + 1 ≤ c * P ^ p := by
      have : P ≤ P ^ 3 := by
        calc P = P ^ 1 := (pow_one _).symm
          _ ≤ P ^ 3 := Nat.pow_le_pow_right hP1 (by norm_num)
      have e2 : 40 * P ^ 3 ≤ c * P ^ p := by
        have := Nat.mul_le_mul_left 40 h3P
        have : 40 * P ^ p ≤ c * P ^ p := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    have h5 : 2 ^ C.d * (C.d + n' + matBits (C.gram G) + outerBits (n + n') H + R + 1) ≤
        2 ^ C.d * (c * P ^ p) := Nat.mul_le_mul_left _ h4
    have h6 : 1 ≤ 2 ^ C.d * (C.d + n' + matBits (C.gram G) + outerBits (n + n') H + R + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    omega
  have t3c : asmB MC CLC C.d n' (matBits (C.gram G)) (outerBits (n + n') H) R ≤
      A₃ * 2 ^ e₃ * c ^ e₃ * (2 ^ C.d * P) ^ (p * e₃) := by
    refine t3b.trans ?_
    calc A₃ * (hitsSz (C.d, n', matBits (C.gram G), outerBits (n + n') H, R) + 1) ^ e₃ ≤
          A₃ * (2 * (2 ^ C.d * (c * P ^ p))) ^ e₃ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz3 _)
      _ = A₃ * 2 ^ e₃ * (2 ^ C.d * (c * P ^ p)) ^ e₃ := by rw [mul_pow]; ring
      _ ≤ A₃ * 2 ^ e₃ * (c ^ e₃ * (2 ^ C.d * P) ^ (p * e₃)) := by
          refine Nat.mul_le_mul_left _ ?_
          have := closed_arith (A := 1) (e := e₃) (d := C.d) (P := P) hp1 (le_refl (c * P ^ p))
          simpa using this
      _ = A₃ * 2 ^ e₃ * c ^ e₃ * (2 ^ C.d * P) ^ (p * e₃) := by ring
  have hasm : AsmW.cost MC C (C.gram G) (hitsOf CL M P16 O15 O11 O6 OL G C X₀ Y₀) ≤
      asmB MC CLC C.d n' (matBits (C.gram G)) (outerBits (n + n') H) R := t3
  have hhits : HitsW.time MC CLC (l10Out M P16 O15 O11 O6 OL C).m
        (l10Out M P16 O15 O11 O6 OL C).gens.length (l10Out M P16 O15 O11 O6 OL C).perms.length
        (C.gram G) (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀ +
      HitsW.alloc MC CLC (l10Out M P16 O15 O11 O6 OL C).m
        (l10Out M P16 O15 O11 O6 OL C).gens.length (l10Out M P16 O15 O11 O6 OL C).perms.length
        (C.gram G) (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀ ≤
      hitsB MC CLC C.d (matBits (C.gram G)) (2 * relK (n + n') C.d (outerBits (n + n') H)) R K := by
    unfold hitsB
    exact Nat.add_le_add t2 t2a
  -- the exponents
  have hE : ∀ e, e ≤ e₁ + e₂ + e₃ →
      (2 ^ C.d * P) ^ (p * e) ≤ (2 ^ C.d * P) ^ (p * (e₁ + e₂ + e₃)) :=
    fun e he => pow_le_pow_of_one_le (Nat.mul_pos (Nat.two_pow_pos _) hP1)
      (Nat.mul_le_mul_left _ he)
  have x1 := hE e₁ (by omega)
  have x2 := hE e₂ (by omega)
  have x3 := hE e₃ (by omega)
  have y1 : A₁ * c ^ e₁ * (2 ^ C.d * P) ^ (p * e₁) ≤
      A₁ * c ^ e₁ * (2 ^ C.d * P) ^ (p * (e₁ + e₂ + e₃)) := Nat.mul_le_mul_left _ x1
  have y2 : A₂ * 2 ^ e₂ * c ^ e₂ * (2 ^ C.d * P) ^ (p * e₂) ≤
      A₂ * 2 ^ e₂ * c ^ e₂ * (2 ^ C.d * P) ^ (p * (e₁ + e₂ + e₃)) := Nat.mul_le_mul_left _ x2
  have y3 : A₃ * 2 ^ e₃ * c ^ e₃ * (2 ^ C.d * P) ^ (p * e₃) ≤
      A₃ * 2 ^ e₃ * c ^ e₃ * (2 ^ C.d * P) ^ (p * (e₁ + e₂ + e₃)) := Nat.mul_le_mul_left _ x3
  have hsum : (A₁ * c ^ e₁ + A₂ * 2 ^ e₂ * c ^ e₂ + A₃ * 2 ^ e₃ * c ^ e₃) *
      (2 ^ C.d * P) ^ (p * (e₁ + e₂ + e₃)) =
      A₁ * c ^ e₁ * (2 ^ C.d * P) ^ (p * (e₁ + e₂ + e₃)) +
        A₂ * 2 ^ e₂ * c ^ e₂ * (2 ^ C.d * P) ^ (p * (e₁ + e₂ + e₃)) +
        A₃ * 2 ^ e₃ * c ^ e₃ * (2 ^ C.d * P) ^ (p * (e₁ + e₂ + e₃)) := by ring
  have hmain : ctimeBits K10 (C.gram G) C.gens ≤ A₁ * c ^ e₁ * (2 ^ C.d * P) ^ (p * e₁) :=
    t1.trans t1''
  rw [hsum]
  omega

end Core

/-! ### The point filter of the final theorem -/

section Final

/-- `A x^a + B x^b ≤ (A + B) x^{a + b}` for `x ≥ 1`. -/
theorem add_pow_le_pow {A B a b x : ℕ} (hx : 1 ≤ x) :
    A * x ^ a + B * x ^ b ≤ (A + B) * x ^ (a + b) := by
  have h1 : x ^ a ≤ x ^ (a + b) := pow_le_pow_of_one_le hx (Nat.le_add_right a b)
  have h2 : x ^ b ≤ x ^ (a + b) := pow_le_pow_of_one_le hx (Nat.le_add_left b a)
  calc A * x ^ a + B * x ^ b ≤ A * x ^ (a + b) + B * x ^ (a + b) :=
        Nat.add_le_add (Nat.mul_le_mul_left A h1) (Nat.mul_le_mul_left B h2)
    _ = (A + B) * x ^ (a + b) := (add_mul A B _).symm

/-- **Corollary 1's bound for the point filter of the final theorem**: for every
`h : CitedResults` there are `A`, `e` with
`h.P.time w G G' C X Y ≤ A (2^{C.d} pfSize n n' C.d H R K k)^e` for every positive definite `G`,
every coset `C` (both cases of the guard; no validity hypothesis), and records `X`, `Y`, where `H`
bounds the heights of the entries of `G`, of the coset (`htCoset`) and of the records, `R` the
numbers of records, `K` their arities and `k` the number of generators of `C`. The constants
depend only on `h` (through the constants of the cited codes). -/
theorem time_P_closedForm (h : CitedResults) : ∃ A e : ℕ, ∀ (w : ℕ) {n n' : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n')
    (X : List (Record n)) (Y : List (Record n')) (H R K k : ℕ), G.PosDef →
    (∀ i j, ht (G i j) ≤ H) → htCoset C ≤ H → (∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) →
    (∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) → X.length ≤ R → Y.length ≤ R →
    (∀ r ∈ X, r.2.length ≤ K) → (∀ r ∈ Y, r.2.length ≤ K) → C.gens.length ≤ k →
    h.P.time w G G' C X Y ≤ A * (2 ^ C.d * pfSize n n' C.d H R K k) ^ e := by
  obtain ⟨A₁, e₁, h₁⟩ := coreT_closedForm h.halasiMaroti h.guralnickKantor h.robinson h.MC h.CLC
    h.lemma10Codes
  refine ⟨outerConst + stageCEConst + 80 + A₁, outerExp + stageCEExp + e₁,
    fun w {n n'} G G' C X Y H R K k hG hGH hC hX hY hXR hYR hXK hYK hk => ?_⟩
  have e0 : h.P.time w G G' C X Y =
      ttimeG h.MC h.CLC (lemma10CodeBits h.lemma10Codes) w G G' C X Y := rfl
  rw [e0]
  have h2 := ttimeG_le_closedForm_add_core h.MC h.CLC (lemma10CodeBits h.lemma10Codes) w
    (G' := G') hGH hC hX hY hXR hYR hXK hYK hk
  have hx : 1 ≤ 2 ^ C.d * pfSize n n' C.d H R K k :=
    Nat.mul_pos (Nat.two_pow_pos _) (one_le_pfSize _ _ _ _ _ _ _)
  have h4 := add_pow_le_pow (A := outerConst + stageCEConst + 80) (B := A₁)
    (a := outerExp + stageCEExp) (b := e₁) hx
  split_ifs at h2 with hg
  · have h3 := h₁ w G C X Y H R K k hG hg hGH hC hX hY hXR hYR hXK hYK hk
    omega
  · have h5 : (outerConst + stageCEConst + 80) * (2 ^ C.d * pfSize n n' C.d H R K k) ^
        (outerExp + stageCEExp) ≤ (outerConst + stageCEConst + 80 + A₁) *
          (2 ^ C.d * pfSize n n' C.d H R K k) ^ (outerExp + stageCEExp + e₁) := by
      refine Nat.mul_le_mul (Nat.le_add_right _ _) (pow_le_pow_of_one_le hx (Nat.le_add_right _ _))
    omega

/-- The constant of `time_P_closedForm`. -/
noncomputable def pfConst (h : CitedResults) : ℕ := (time_P_closedForm h).choose

/-- The exponent of `time_P_closedForm`. -/
noncomputable def pfExp (h : CitedResults) : ℕ := (time_P_closedForm h).choose_spec.choose

/-- **Corollary 1's bound with named constants.** -/
theorem time_P_le (h : CitedResults) (w : ℕ) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    (G' : Matrix (Fin n') (Fin n') ℚ) {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {H R K k : ℕ} (hG : G.PosDef) (hGH : ∀ i j, ht (G i j) ≤ H)
    (hC : htCoset C ≤ H) (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hXR : X.length ≤ R) (hYR : Y.length ≤ R)
    (hXK : ∀ r ∈ X, r.2.length ≤ K) (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    h.P.time w G G' C X Y ≤ pfConst h * (2 ^ C.d * pfSize n n' C.d H R K k) ^ pfExp h :=
  (time_P_closedForm h).choose_spec.choose_spec w G G' C X Y H R K k hG hGH hC hX hY hXR hYR hXK
    hYK hk

end Final

end SingleExponentialLIP.WordRAM.PointFilterClosed
