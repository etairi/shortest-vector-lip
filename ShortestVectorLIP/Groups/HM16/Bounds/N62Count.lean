import ShortestVectorLIP.Groups.HM16.Cert.Small
import ShortestVectorLIP.Groups.HM16.Bounds.N62Data
import ShortestVectorLIP.Groups.HM16.Bounds.PrimeCounts

/-!
# [HM16] for solvable groups: element counts of `N(3^{1+2}) ≤ GL(6, 2)` (M5, workstream WS2)

Soundness of the kernel data `Bounds/N62Data.lean`: given `|N(gl62E)| ≤ 1296` (m5-ws3's
`SeressData.exists_conj_gl62`), the `1296` listed matrices are exactly the elements of
`N = N(gl62E)`, so `x² = 1` has `118` solutions in `N`, `x³ = 1` has `99`, and `|N| = 1296`
gives prime orders `2` and `3` (`primeCounts_n62`). [Ser96, §2]: "`(3^{1+2} SL(2,3)) C₂` has
`117` elements of order `2` and `98` elements of order `3`".

The column codes are evaluated by `f2Apply` (exclusive or of the columns selected by the bits);
`certVec_f2Apply` proves it equal to the linear map. Elements are certified as products of the
generators `gl62NormData` (`Cert/Small.lean`), which lie in `N` by `gl62Norm_check`.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (§2, Lemma 2.11).
-/

namespace ShortestVectorLIP.HM16

open Matrix

/-- `N(gl62E)`. -/
abbrev n62N : Subgroup (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6) :=
  Subgroup.normalizer (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6))

theorem certVec_two_digit (n x : ℕ) (i : Fin n) :
    certVec 2 n x i = if x.testBit i then 1 else 0 := by
  simp only [certVec, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (i : ℕ)) with h | h <;> simp [h]

theorem certVec_xor_two (n a b : ℕ) :
    certVec 2 n (a ^^^ b) = certVec 2 n a + certVec 2 n b := by
  funext i
  simp only [Pi.add_apply, certVec_two_digit, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem certVec_zero_two (n : ℕ) : certVec 2 n 0 = 0 := by
  funext i; simp [certVec]

theorem f2Apply_zero (cols : List ℕ) : f2Apply cols 0 = 0 := by
  induction cols with
  | nil => rfl
  | cons c cs ih => simp [f2Apply, ih]

theorem f2Apply_lt (cols : List ℕ) (h : ∀ c ∈ cols, c < 2 ^ 6) (x : ℕ) :
    f2Apply cols x < 2 ^ 6 := by
  induction cols generalizing x with
  | nil => simp [f2Apply]
  | cons c cs ih =>
    simp only [f2Apply]
    refine Nat.xor_lt_two_pow ?_ (ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc')) _)
    split_ifs
    · exact h c List.mem_cons_self
    · positivity

/-- `f2Apply` is the sum of the columns selected by the bits of `x`. -/
theorem certVec_f2Apply (cols : List ℕ) (x : ℕ) :
    certVec 2 6 (f2Apply cols x) = ∑ j ∈ Finset.range cols.length,
      ((x / 2 ^ j % 2 : ℕ) : ZMod 2) • certVec 2 6 (cols.getD j 0) := by
  induction cols generalizing x with
  | nil => simp [f2Apply, certVec_zero_two]
  | cons c cs ih =>
    rw [f2Apply, certVec_xor_two, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_cons_succ, Nat.div_div_eq_div_mul, ← pow_succ']
    · rw [pow_zero, Nat.div_one, List.getD_cons_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [h, ite_eq_right (by omega), certVec_zero_two, Nat.cast_zero, zero_smul]
      · rw [h, ite_eq_left rfl, Nat.cast_one, one_smul]

theorem certVec_two_eq_sum (x : ℕ) :
    certVec 2 6 x = ∑ j ∈ Finset.range 6, ((x / 2 ^ j % 2 : ℕ) : ZMod 2) • certVec 2 6 (2 ^ j) := by
  rw [Finset.sum_range]
  simp_rw [certVec_pow (p := 2) (n := 6) (by norm_num)]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- `f2Apply cols` computes `g` when `cols` are the column codes of `g`. -/
theorem f2Apply_spec (g : CertV 2 6 →ₗ[ZMod 2] CertV 2 6) (cols : List ℕ)
    (hlen : cols.length = 6) (hcol : ∀ j < 6, certVec 2 6 (cols.getD j 0) =
      g (certVec 2 6 (2 ^ j))) (x : ℕ) :
    certVec 2 6 (f2Apply cols x) = g (certVec 2 6 x) := by
  rw [certVec_f2Apply, hlen, certVec_two_eq_sum x, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, hcol j (Finset.mem_range.mp hj)]

/-- The generators. -/
noncomputable def n62Gen (i : ℕ) : CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6 :=
  certEquiv 2 6 (gl62NormData.getD i ([], [], [])).1 (gl62NormData.getD i ([], [], [])).2.1

theorem n62GenCols_check : ∀ i < 6, ∀ j < 6, (n62GenCols.getD i []).getD j 0 =
    certMulVec 2 6 (gl62NormData.getD i ([], [], [])).1 (2 ^ j) := by decide +kernel

theorem n62Gen_spec (i : ℕ) (hi : i < 6) : n62Gen i ∈ n62N ∧ (n62GenCols.getD i []).length = 6 ∧
    ∀ j < 6, certVec 2 6 ((n62GenCols.getD i []).getD j 0) = n62Gen i (certVec 2 6 (2 ^ j)) := by
  have h := gl62Norm_check
  simp only [certNormCheck, Bool.and_eq_true, List.all_eq_true] at h
  have ht : gl62NormData.getD i ([], [], []) ∈ gl62NormData := by
    rw [List.getD_eq_getElem _ _ (by simp [gl62NormData]; omega)]
    exact List.getElem_mem _
  have hc := h.1 _ ht
  have hinv : certInvCheck 2 6 (gl62NormData.getD i ([], [], [])).1
      (gl62NormData.getD i ([], [], [])).2.1 = true := by
    simp only [certConjCheck, Bool.and_eq_true] at hc
    exact hc.1.1
  have hlen : ∀ i < 6, (n62GenCols.getD i []).length = 6 := by decide
  refine ⟨certConj_mem_normalizer hc, hlen i hi, fun j hj => ?_⟩
  rw [n62GenCols_check i hi j hj, n62Gen, certEquiv_apply hinv,
    (certMulVec_spec 2 6 _ (certInvCheck_spec hinv).2.1 _).2]

/-- The columns of `g`. -/
def N62Cols (g : CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6) (c : List ℕ) : Prop :=
  ∀ j < 6, certVec 2 6 (c.getD j 0) = g (certVec 2 6 (2 ^ j))

/-- Soundness of the stack walk. -/
theorem n62Walk_sound (P : List ℕ → Prop)
    (hstep : ∀ q i c, P q → i < 6 → c = q.map (f2Apply (n62GenCols.getD i [])) → P c) :
    ∀ (es : List (ℕ × ℕ × List ℕ)) (st : List (List ℕ)), (∀ s ∈ st, P s) →
      n62Walk st es = true → ∀ e ∈ es, P e.2.2 := by
  intro es
  induction es with
  | nil => intro _ _ _ e he; simp at he
  | cons e es ih =>
    intro st hst hw
    rw [n62Walk] at hw
    split at hw
    · simp at hw
    · rename_i q rest hdrop
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
      obtain ⟨⟨hi, hc⟩, hw'⟩ := hw
      have hmem : ∀ s ∈ q :: rest, s ∈ st := fun s hs => by
        have hs' : s ∈ st.drop e.1 := by rw [hdrop]; exact hs
        exact List.mem_of_mem_drop hs'
      have hq : P q := hst q (hmem q List.mem_cons_self)
      have hnew : P e.2.2 := hstep q _ _ hq hi hc
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hnew
      · refine ih _ (fun s hs => ?_) hw' e' he'
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hnew
        · exact hst s (hmem s hs)

/-- **Every listed matrix is an element of `N`.** -/
theorem n62_mem : ∀ c ∈ n62L, ∃ g ∈ n62N, N62Cols g c := by
  have h := n62Check_eq
  simp only [n62Check, Bool.and_eq_true] at h
  obtain ⟨-, hw⟩ := h
  have hstep : ∀ q i c, (∃ g ∈ n62N, N62Cols g q) → i < 6 →
      c = q.map (f2Apply (n62GenCols.getD i [])) → ∃ g ∈ n62N, N62Cols g c := by
    rintro q i c ⟨g, hg, hgc⟩ hi rfl
    obtain ⟨hgi, hleni, hcoli⟩ := n62Gen_spec i hi
    refine ⟨n62Gen i * g, Subgroup.mul_mem _ hgi hg, fun j hj => ?_⟩
    rw [← f2Apply_zero (n62GenCols.getD i []), List.getD_map,
      f2Apply_spec (n62Gen i : CertV 2 6 →ₗ[ZMod 2] CertV 2 6) _ hleni hcoli, hgc j hj]
    rfl
  have hid : ∃ g ∈ n62N, N62Cols g [1, 2, 4, 8, 16, 32] :=
    ⟨1, Subgroup.one_mem _, fun j hj => by interval_cases j <;> rfl⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hid
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact n62Walk_sound _ hstep n62Data _ (by simpa using hid) hw e he

theorem n62_shape : ∀ c ∈ n62L, c.length = 6 ∧ ∀ x ∈ c, x < 2 ^ 6 := by
  have h := n62Check_eq
  simp only [n62Check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro c hc
  exact ⟨(h.1.1.2 c hc).1, fun x hx => by simpa using (h.1.1.2 c hc).2 x hx⟩

theorem n62_nodup : n62L.Nodup := by
  have h := n62Check_eq
  simp only [n62Check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem n62_length : n62L.length = 1296 := by
  have h := n62Check_eq
  simp only [n62Check, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem n62_getD_lt {c : List ℕ} (hc : c ∈ n62L) (j : ℕ) : c.getD j 0 < 2 ^ 6 := by
  by_cases hj : j < c.length
  · rw [List.getD_eq_getElem _ _ hj]; exact (n62_shape c hc).2 _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; norm_num

/-- Two listed column lists of the same map are equal. -/
theorem n62_cols_unique {c c' : List ℕ} (hc : c ∈ n62L) (hc' : c' ∈ n62L)
    {g : CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6} (h : N62Cols g c) (h' : N62Cols g c') : c = c' := by
  have hl := (n62_shape c hc).1
  have hl' := (n62_shape c' hc').1
  refine List.ext_getElem (by rw [hl, hl']) fun j h1 h2 => ?_
  have hj : j < 6 := by omega
  have := certVec_injOn 2 6 _ _ (n62_getD_lt hc j) (n62_getD_lt hc' j)
    ((h j hj).trans (h' j hj).symm)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem prime_eq_two_or_three_of_dvd_1296 {r : ℕ} (hr : r.Prime) (h : r ∣ 1296) :
    r = 2 ∨ r = 3 := by
  rw [show (1296 : ℕ) = 2 ^ 4 * 3 ^ 4 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h))

/-- **Element counts of `N(gl62E)`**, given `|N(gl62E)| ≤ 1296`: `|N| = 1296`, `118` solutions
of `x² = 1`, `99` of `x³ = 1` ([Ser96, §2]: `117` involutions and `98` elements of order `3`). -/
theorem primeCounts_n62 (hN : Nat.card n62N ≤ 1296) :
    PrimeCounts n62N 118 99 ∧ Nat.card n62N = 1296 := by
  classical
  have hmem : ∀ k : Fin n62L.length, ∃ g ∈ n62N, N62Cols g n62L[k] := fun k =>
    n62_mem _ (List.getElem_mem _)
  choose ψ hψN hψ using hmem
  let Ψ : Fin n62L.length → n62N := fun k => ⟨ψ k, hψN k⟩
  have hΨinj : Function.Injective Ψ := by
    intro k k' h
    have h' : ψ k = ψ k' := congrArg Subtype.val h
    have hcc := n62_cols_unique (List.getElem_mem _) (List.getElem_mem _) (hψ k) (h' ▸ hψ k')
    exact Fin.ext ((n62_nodup.getElem_inj_iff).mp hcc)
  have : Fintype n62N := Fintype.ofFinite _
  have hcard : Nat.card n62N = 1296 := le_antisymm hN (by
    have := Nat.card_le_card_of_injective Ψ hΨinj
    simpa [n62_length] using this)
  have hsurj : Function.Surjective Ψ :=
    ((Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨinj, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard, n62_length]⟩).2
  choose idx hidx using hsurj
  have hcode : ∀ g : n62N, N62Cols (g : CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6) n62L[idx g] :=
    fun g => by
      have := hψ (idx g)
      have h2 : ψ (idx g) = g := congrArg Subtype.val (hidx g)
      rwa [h2] at this
  have hin : ∀ g : n62N, n62L[idx g] ∈ n62L := fun g => List.getElem_mem _
  have happ : ∀ (g : n62N) (x : ℕ), certVec 2 6 (f2Apply n62L[idx g] x) =
      (g : CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6) (certVec 2 6 x) := fun g x =>
    f2Apply_spec ((g : CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6) : CertV 2 6 →ₗ[ZMod 2] CertV 2 6) _
      (n62_shape _ (hin g)).1 (hcode g) x
  have hpow : ∀ j < 6, (2 : ℕ) ^ j < 2 ^ 6 := fun j hj => Nat.pow_lt_pow_right (by norm_num) hj
  have hinjI : ∀ g g' : n62N, n62L[idx g] = n62L[idx g'] → g = g' := fun g g' h => by
    have := (n62_nodup.getElem_inj_iff).mp h
    rw [← hidx g, ← hidx g', Fin.ext this]
  have hcount : ∀ (P : List ℕ → Bool) (Q : n62N → Prop), (∀ g, Q g → P n62L[idx g] = true) →
      Nat.card {g : n62N // Q g} ≤ (n62L.filter P).length := by
    intro P Q hPQ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Finset.card_le_card_of_injOn (fun g => n62L[idx g]) (fun g hg => ?_)
      (fun g _ g' _ h => hinjI g g' h)).trans (List.toFinset_card_le _)
    rw [Finset.mem_coe, Finset.mem_filter] at hg
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
    exact ⟨hin g, hPQ g hg.2⟩
  have hg1 : ∀ (g : n62N) (n : ℕ), g ^ n = 1 →
      ∀ v, ((g : CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6) ^ n) v = v := fun g n hg v => by
    have := congrArg Subtype.val hg
    rw [Subgroup.coe_pow, Subgroup.coe_one] at this
    rw [this]; rfl
  refine ⟨⟨(hcount n62Sq _ fun g hg => ?_).trans n62_sq_count,
    (hcount n62Cu _ fun g hg => ?_).trans n62_cu_count, fun g hg => ?_⟩, hcard⟩
  · rw [n62Sq, List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [beq_iff_eq]
    refine certVec_injOn 2 6 _ _ (f2Apply_lt _ (n62_shape _ (hin g)).2 _) (hpow j hj) ?_
    rw [happ, hcode g j hj]
    have := hg1 g 2 hg (certVec 2 6 (2 ^ j))
    rw [pow_two] at this
    exact this
  · rw [n62Cu, List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [beq_iff_eq]
    refine certVec_injOn 2 6 _ _ (f2Apply_lt _ (n62_shape _ (hin g)).2 _) (hpow j hj) ?_
    rw [happ, happ, hcode g j hj]
    have := hg1 g 3 hg (certVec 2 6 (2 ^ j))
    rw [pow_succ, pow_two] at this
    exact this
  · have := orderOf_dvd_natCard g
    rw [hcard] at this
    exact prime_eq_two_or_three_of_dvd_1296 hg this

end ShortestVectorLIP.HM16
