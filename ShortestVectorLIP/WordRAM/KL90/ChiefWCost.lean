import ShortestVectorLIP.WordRAM.KL90.ChiefW
import ShortestVectorLIP.WordRAM.KL90.MnActWCost
import ShortestVectorLIP.WordRAM.KL90.SocleWCost

/-!
# [KL90] stage W5 on the word RAM: the running time of P11(iii) and its code

The instruction bounds of `MnLoopW` (Luk87 §6, `MnLoopW.lean`) and `ChiefW` (P11(iii),
`ChiefW.lean`) are put in the growth class `PolyB` of `Cost/PolyB.lean`, given cited polynomial
bounds of the coset-action code `A` and the simplicity test `P`; this gives the certificate of
`ChiefW.chiefCodeOf` and the code of `kl90ChiefSeriesOracle O hFT hS`. No result of the paper is
proved here.

## Main results

* `MnLoopW.kpB_polyB`, `MnLoopW.kpSum_le`, `MnLoopW.rawT_polyB`, **`MnLoopW.exists_time_le`**;
* `ChiefW.iterB_polyB`, `ChiefW.time_polyB`, **`ChiefW.exists_time_le`** (`∃ c ≥ 4, ∀ N g k,
  ChiefW.time C A P N g k ≤ citedPolyBound c (N + g + k)`);
* `ChiefW.chiefCode` (the constant chosen from the certificate) and **`ChiefW.kl90ChiefSeriesCode Rd
  C hFT hS hRd : QuotientChiefSeriesCode (kl90ChiefSeriesOracle O hFT hS)`**: the program
  `ChiefW.program C (mnActCodeW C) (pnsFnCodeOf Rd C)` (one fixed program:
  `kl90ChiefSeriesCode_code`), for kl-w4's round code `Rd` with a polynomial bound.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

variable {O : MembershipOracle} {p : PNSFn}

/-! ### `MnLoopW` -/

section MnLoopCost

variable {α : Type*} {sz : SizeFun α} (C : MembershipCode O)

/-- `MnLoopW.kpB` is `PolyB`. -/
@[fun_prop]
theorem MnLoopW.kpB_polyB {n m s u : α → ℕ} (hn : PolyB sz n) (hm : PolyB sz m)
    (hs : PolyB sz s) (hu : PolyB sz u) :
    PolyB sz (fun x => MnLoopW.kpB C (n x) (m x) (s x) (u x)) := by
  unfold MnLoopW.kpB; fun_prop

/-- `MnLoopW.pruneB` is `PolyB`. -/
@[fun_prop]
theorem MnLoopW.pruneB_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun x => MnLoopW.pruneB C (n x)) := by
  unfold MnLoopW.pruneB; fun_prop

/-- A bound on `kpSum` from a polynomial bound on `kpB`. -/
theorem MnLoopW.kpSum_le {A e : ℕ}
    (hAe : ∀ n m s u, MnLoopW.kpB C n m s u ≤ A * (n + m + s + u + 1) ^ e) (n s : ℕ) :
    MnLoopW.kpSum C n s ≤
      (n + 1) * ((SsubW.lenB n + 1) * (A * (n + n + s + SsubW.lenB n + 1) ^ e)) := by
  unfold MnLoopW.kpSum
  calc ∑ m ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (SsubW.lenB n + 1), MnLoopW.kpB C n m s u
      ≤ ∑ m ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (SsubW.lenB n + 1),
          A * (n + n + s + SsubW.lenB n + 1) ^ e := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_range] at hm hu
        exact (hAe n m s u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e))
    _ = (n + 1) * ((SsubW.lenB n + 1) * (A * (n + n + s + SsubW.lenB n + 1) ^ e)) := by simp

/-- `MnLoopW.kpSum` is `PolyB`. -/
theorem MnLoopW.kpSum_polyB {n s : α → ℕ} (hn : PolyB sz n) (hs : PolyB sz s) :
    PolyB sz (fun x => MnLoopW.kpSum C (n x) (s x)) := by
  have h1 : PolyB (fun q : ℕ × ℕ × ℕ × ℕ => quadSize q) (fun q => q.1) :=
    PolyB.of_le_size fun _ => by unfold quadSize; omega
  have h2 : PolyB (fun q : ℕ × ℕ × ℕ × ℕ => quadSize q) (fun q => q.2.1) :=
    PolyB.of_le_size fun _ => by unfold quadSize; omega
  have h3 : PolyB (fun q : ℕ × ℕ × ℕ × ℕ => quadSize q) (fun q => q.2.2.1) :=
    PolyB.of_le_size fun _ => by unfold quadSize; omega
  have h4 : PolyB (fun q : ℕ × ℕ × ℕ × ℕ => quadSize q) (fun q => q.2.2.2) :=
    PolyB.of_le_size fun _ => by unfold quadSize; omega
  obtain ⟨A, e, hAe⟩ := MnLoopW.kpB_polyB C h1 h2 h3 h4
  refine PolyB.mono (g := fun x => (n x + 1) * ((SsubW.lenB (n x) + 1) *
    (A * (n x + n x + s x + SsubW.lenB (n x) + 1) ^ e))) (by fun_prop) fun x => ?_
  exact MnLoopW.kpSum_le C (fun n m s u => hAe (n, m, s, u)) (n x) (s x)

variable (A : MnActCodeW O) (P : PnsFnCodeW p) {cA cP : ℕ}

/-- `MnLoopW.iterB` is `PolyB` for a coset-action code and a test with cited polynomial bounds. -/
theorem MnLoopW.iterB_polyB (hA : ∀ n s t, A.time n s t ≤ citedPolyBound cA (n + s + t))
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s)) {n s a : α → ℕ} (hn : PolyB sz n)
    (hs : PolyB sz s) (ha : PolyB sz a) :
    PolyB sz (fun x => MnLoopW.iterB C A P (n x) (s x) (a x)) := by
  have h1 := socleCost_polyB_of_cited₃ hA hn hs ha
  have h2 := socleCost_polyB_of_cited₂ hP hn hs
  have h3 := MnLoopW.kpSum_polyB C hn hs
  unfold MnLoopW.iterB; fun_prop

/-- **`MnLoopW.rawT` is `PolyB`** in the sum of its arguments. -/
theorem MnLoopW.rawT_polyB (hA : ∀ n s t, A.time n s t ≤ citedPolyBound cA (n + s + t))
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s)) :
    PolyB mnwTriSize (fun q => MnLoopW.rawT C A P q.1 q.2.1 q.2.2) := by
  have h1 : PolyB mnwTriSize (fun q => q.1) := PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  have h2 : PolyB mnwTriSize (fun q => q.2.1) :=
    PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  have h3 : PolyB mnwTriSize (fun q => q.2.2) :=
    PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  have h4 := MnLoopW.iterB_polyB C A P hA hP h1 h2
    (show PolyB mnwTriSize fun q => max q.2.2 (q.1 * q.1) by fun_prop)
  unfold MnLoopW.rawT; fun_prop

/-- **Luk87 §6 within a cited polynomial bound**: `MnLoopW.time C A P n s a ≤
citedPolyBound c (n + s + a)`. -/
theorem MnLoopW.exists_time_le (hA : ∀ n s t, A.time n s t ≤ citedPolyBound cA (n + s + t))
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s)) :
    ∃ c, ∀ n s a, MnLoopW.time C A P n s a ≤ citedPolyBound c (n + s + a) := by
  obtain ⟨B, e, hBe⟩ := MnLoopW.rawT_polyB C A P hA hP
  exact ⟨max 1 (max B (e + 3)), fun n s a => le_citedPolyBound_of_polyBound
    (mnwEnv3_le (B := MnLoopW.rawT C A P) (A := B) (e := e) (fun i j k => hBe (i, j, k)) n s a)⟩

end MnLoopCost

/-! ### `ChiefW` -/

section ChiefCost

variable {α : Type*} {sz : SizeFun α} (C : MembershipCode O) (A : MnActCodeW O)
  (P : PnsFnCodeW p) {cM : ℕ}

/-- `ChiefW.iterB` is `PolyB` for a maximal-normal-subgroup loop with a cited polynomial bound. -/
theorem ChiefW.iterB_polyB
    (hM : ∀ n s a, MnLoopW.time C A P n s a ≤ citedPolyBound cM (n + s + a)) {n g k : α → ℕ}
    (hn : PolyB sz n) (hg : PolyB sz g) (hk : PolyB sz k) :
    PolyB sz (fun x => ChiefW.iterB C A P (n x) (g x) (k x)) := by
  have h1 := socleCost_polyB_of_cited₃ hM hn
    (show PolyB sz fun x => chB (g x) (k x) (n x) by fun_prop) hk
  unfold ChiefW.iterB; fun_prop

/-- **`ChiefW.time` is `PolyB`.** -/
theorem ChiefW.time_polyB
    (hM : ∀ n s a, MnLoopW.time C A P n s a ≤ citedPolyBound cM (n + s + a)) {n g k : α → ℕ}
    (hn : PolyB sz n) (hg : PolyB sz g) (hk : PolyB sz k) :
    PolyB sz (fun x => ChiefW.time C A P (n x) (g x) (k x)) := by
  have h1 := ChiefW.iterB_polyB C A P hM hn hg hk
  unfold ChiefW.time ChiefW.mainT; fun_prop

variable {cA cP : ℕ}

/-- **The certificate of P11(iii)**: `ChiefW.time C A P N g k ≤ citedPolyBound c (N + g + k)` for
a constant `c ≥ 4`, for a coset-action code and a simplicity test with cited polynomial bounds. -/
theorem ChiefW.exists_time_le (hA : ∀ n s t, A.time n s t ≤ citedPolyBound cA (n + s + t))
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s)) :
    ∃ c, 4 ≤ c ∧ ∀ N g k, ChiefW.time C A P N g k ≤ citedPolyBound c (N + g + k) := by
  obtain ⟨cM, hM⟩ := MnLoopW.exists_time_le C A P hA hP
  have h1 : PolyB mnwTriSize (fun q => q.1) := PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  have h2 : PolyB mnwTriSize (fun q => q.2.1) :=
    PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  have h3 : PolyB mnwTriSize (fun q => q.2.2) :=
    PolyB.of_le_size fun _ => by unfold mnwTriSize; omega
  obtain ⟨B, e, hBe⟩ := ChiefW.time_polyB C A P hM h1 h2 h3
  refine ⟨max 1 (max (max 4 B) e), le_trans (le_max_left 4 B)
    (le_trans (le_max_left _ _) (le_max_right 1 _)), fun N g k => ?_⟩
  exact le_citedPolyBound_of_polyBound
    ((hBe (N, g, k)).trans (Nat.mul_le_mul_right _ (le_max_right 4 B)))

/-- **The code of P11(iii)** with the constant chosen from the certificate
`ChiefW.exists_time_le`. -/
noncomputable def ChiefW.chiefCode (hp : PnsSizeOK p) (hspec : PNSSpec p)
    (hA : ∀ n s t, A.time n s t ≤ citedPolyBound cA (n + s + t))
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s)) :
    QuotientChiefSeriesCode (kl90ChiefSeriesOracleOf O p hspec) :=
  ChiefW.chiefCodeOf C A P hp hspec (ChiefW.exists_time_le C A P hA hP).choose
    (ChiefW.exists_time_le C A P hA hP).choose_spec.1
    (ChiefW.exists_time_le C A P hA hP).choose_spec.2

/-- **One fixed program**: the code of `ChiefW.chiefCode` is `ChiefW.program C A P`. -/
theorem ChiefW.chiefCode_code (hp : PnsSizeOK p) (hspec : PNSSpec p)
    (hA : ∀ n s t, A.time n s t ≤ citedPolyBound cA (n + s + t))
    (hP : ∀ m s, P.time m s ≤ citedPolyBound cP (m + s)) :
    (ChiefW.chiefCode C A P hp hspec hA hP).code = ChiefW.program C A P := rfl

end ChiefCost

/-! ### The code of `kl90ChiefSeriesOracle` -/

section Luks

variable (Rd : PnsRoundCode O) (C : MembershipCode O)

/-- **The code of `kl90ChiefSeriesOracle O hFT hS`** ([KL90, P11(iii)] for `G/K` a direct product
of nonabelian simple groups, Luks's simplicity test): the program
`ChiefW.program C (mnActCodeW C) (pnsFnCodeOf Rd C)`, for a membership code `C` and a round code
`Rd` with a polynomial bound. -/
noncomputable def ChiefW.kl90ChiefSeriesCode (hFT : FeitThompson) (hS : SchreierConjecture)
    (hRd : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => Rd.time q.1 q.2)) :
    QuotientChiefSeriesCode (kl90ChiefSeriesOracle O hFT hS) :=
  ChiefW.chiefCode C (mnActCodeW C) (pnsFnCodeOf Rd C) (pnsSizeOK_pnsFn O) (pnsFn_spec O hFT hS)
    (mnActCodeW_exists_time_le C).choose_spec.2 (pnsFnCodeOf_exists_time_le Rd C hRd).choose_spec

/-- **One fixed program**: the code of `ChiefW.kl90ChiefSeriesCode` is
`ChiefW.program C (mnActCodeW C) (pnsFnCodeOf Rd C)`. -/
theorem ChiefW.kl90ChiefSeriesCode_code (hFT : FeitThompson) (hS : SchreierConjecture)
    (hRd : PolyB (fun q : ℕ × ℕ => q.1 + q.2) (fun q => Rd.time q.1 q.2)) :
    (ChiefW.kl90ChiefSeriesCode Rd C hFT hS hRd).code =
      ChiefW.program C (mnActCodeW C) (pnsFnCodeOf Rd C) := rfl

end Luks

end ShortestVectorLIP.WordRAM.KL90W
