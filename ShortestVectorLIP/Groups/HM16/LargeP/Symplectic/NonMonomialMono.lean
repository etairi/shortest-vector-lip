import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.OddR

/-!
# A base of size two for the monomial model, `r = 2`, `-1` a non-square (M5, WS5)

Let `F` be a field of characteristic at least `5` in which `-1` is not a square (for finite
`F`: `|F| ≡ 3 mod 4`). For the monomial model `N = monoN F 𝔽₂^m` the diagonal data `δ` of an
element of the normalizer fixing `e₀` ([HP16, Theorem 5.5]) satisfy `δ(a)² = ψ(a) = ±1`, hence
`δ(a) = ±1` (`nsq_delta_sq`). So `y(σ w) = δ(w) y(w)` forces `y(σ w)² = y(w)²`, and a vector
`y` with four values of distinct squares `0, 1, 4, 9` pins down `σ`:

* `y(e₀) = 2`, `y(e_i) = 3` (`i ≥ 1`), `y(e_i + e_{i+1}) = 0` (`i + 2 < m`), `y = 1` elsewhere
  (`nsqY`).

`σ` fixes `e₀`, permutes the other `e_i`, and preserves the "path" `e_i + e_{i+1}`, so it fixes
the standard basis; then `δ = 1` off the at most `m - 2` zeros of `y`, and the ¾-lemma
([HP16, Theorem 5.5(4)]) gives `δ = 1` (`nsqYg_fix`, for any values `a₂, a₃` whose `e`-th powers
are distinct from each other and from `1`, when `δ^e = 1`; `nsqY_fix`). This gives a base of
size two for the normalizer of `monoN F 𝔽₂^m` for every `m` (`monoBaseTwo_nonsquare`), a short
replacement for [HP16, Theorems 5.8, 5.12] when `q ≡ 3 mod 4`. Without the hypothesis on `-1`,
`δ⁴ = 1` (`nsq_delta_pow_four`) and the values `α, α²` with `α⁴, α⁸ ≠ 1` work
(`monoBaseTwo_two_of_pow`; for a finite field: `q ∉ {3, 5, 9}`). The zeros of `y` are few, so
every translate of the support meets the support (`nsqY_exists_pair`); the non-monomial case
(`NonMonomialBase.lean`) uses this.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

section NsqField

variable {F : Type*} [Field F]

/-- In a field of characteristic at least `5` in which `-1` is not a square, `2, 3, 5 ≠ 0`
(characteristic `5` is excluded since `2² = -1` there). -/
theorem nsq_natCast_ne_zero (hp : 5 ≤ ringChar F) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1) {n : ℕ}
    (hn : n = 2 ∨ n = 3 ∨ n = 5) : (n : F) ≠ 0 := by
  intro h
  have hdvd : ringChar F ∣ n := (ringChar.spec F n).mp h
  have hle := Nat.le_of_dvd (by rcases hn with rfl | rfl | rfl <;> norm_num) hdvd
  rcases hn with rfl | rfl | rfl
  · omega
  · omega
  · apply hsq
    refine ⟨2, ?_⟩
    have h' : (5 : F) = 0 := by exact_mod_cast h
    linear_combination h'

/-- **The diagonal data are `±1`** (`r = 2`, `-1` a non-square): if `δ` satisfies
`MonoFixData` on a group of exponent `2`, then `δ(a)² = 1`. -/
theorem nsq_delta_sq {W : Type*} [AddCommGroup W] (h2 : ∀ w : W, w + w = 0)
    (hsq : ¬ ∃ μ : F, μ ^ 2 = -1) {δ : W → F} (hd : MonoFixData δ) (a : W) : δ a ^ 2 = 1 := by
  obtain ⟨-, h0, hch⟩ := hd
  obtain ⟨c, -, ψ, h⟩ := hch a
  have ha := h a
  rw [sub_self, h0, mul_one] at ha
  have hz := h 0
  rw [h0, AddChar.map_zero_eq_one, mul_one, zero_sub,
    show -a = a from neg_eq_of_add_eq_zero_left (h2 a)] at hz
  have hψ : ψ a * ψ a = 1 := by
    rw [← AddChar.map_add_eq_mul, h2, AddChar.map_zero_eq_one]
  have hδ : δ a ^ 2 = ψ a := by
    calc δ a ^ 2 = c * ψ a * δ a := by rw [sq, ← ha]
      _ = (c * δ a) * ψ a := by ring
      _ = ψ a := by rw [← hz, one_mul]
  rcases mul_self_eq_one_iff.mp hψ with h1 | h1
  · rw [hδ, h1]
  · exact absurd ⟨δ a, hδ.trans h1⟩ hsq

end NsqField

section NsqY

variable {m : ℕ}

/-- `e₀` (the basis vector of index `0`). -/
def nsqP2 (m : ℕ) (w : Fin m → ZMod 2) : Prop := ∃ i : Fin m, (i : ℕ) = 0 ∧ w = sympE 2 i

/-- The basis vectors `e_i`, `i ≥ 1`. -/
def nsqP3 (m : ℕ) (w : Fin m → ZMod 2) : Prop := ∃ i : Fin m, (i : ℕ) ≠ 0 ∧ w = sympE 2 i

/-- The path `e_i + e_{i+1}`, `i + 2 < m`. -/
def nsqP0 (m : ℕ) (w : Fin m → ZMod 2) : Prop :=
  ∃ i j : Fin m, (j : ℕ) = i + 1 ∧ (j : ℕ) + 1 < m ∧ w = sympE 2 i + sympE 2 j

instance (m : ℕ) : DecidablePred (nsqP2 m) := fun _ => by unfold nsqP2; infer_instance
instance (m : ℕ) : DecidablePred (nsqP3 m) := fun _ => by unfold nsqP3; infer_instance
instance (m : ℕ) : DecidablePred (nsqP0 m) := fun _ => by unfold nsqP0; infer_instance

/-- **The second base vector** for `r = 2`, with values `a₂` at `e₀`, `a₃` at the other `e_i`,
`0` on the path `e_i + e_{i+1}` (`i + 2 < m`), and `1` elsewhere. -/
def nsqYg {F : Type*} [Field F] (a₂ a₃ : F) (m : ℕ) (w : Fin m → ZMod 2) : F :=
  if nsqP2 m w then a₂ else if nsqP3 m w then a₃ else if nsqP0 m w then 0 else 1

/-- The vector `nsqYg 2 3` used when `-1` is not a square. -/
def nsqY (F : Type*) [Field F] (m : ℕ) (w : Fin m → ZMod 2) : F := nsqYg (2 : F) 3 m w

theorem nsq_sympE_injective : Function.Injective (fun i : Fin m => sympE 2 i) := by
  intro i j h
  have := congrFun h i
  simp only [sympE_same] at this
  by_contra hij
  rw [sympE_ne hij] at this
  exact one_ne_zero this

/-- A basis vector is not a sum of two distinct basis vectors. -/
theorem nsq_sympE_ne_add {i j k : Fin m} (hij : i ≠ j) : sympE 2 k ≠ sympE 2 i + sympE 2 j := by
  intro h
  have hi := congrFun h i
  have hj := congrFun h j
  rw [Pi.add_apply, sympE_same, sympE_ne hij] at hi
  rw [Pi.add_apply, sympE_same, sympE_ne (Ne.symm hij)] at hj
  by_cases hk : i = k
  · subst hk
    rw [sympE_ne (Ne.symm hij)] at hj
    exact zero_ne_one (hj.trans (zero_add 1))
  · rw [sympE_ne hk] at hi
    exact zero_ne_one (hi.trans (add_zero 1))

/-- Two pairs of distinct basis vectors with the same sum coincide. -/
theorem nsq_add_eq_add {i j a b : Fin m} (hij : i ≠ j) (hab : a ≠ b)
    (h : sympE 2 i + sympE 2 j = sympE 2 a + sympE 2 b) : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have key : ∀ x : Fin m, (sympE 2 i + sympE 2 j) x = 1 → x = a ∨ x = b := by
    intro x hx
    rw [h] at hx
    by_contra hne
    push Not at hne
    rw [Pi.add_apply, sympE_ne hne.1, sympE_ne hne.2, add_zero] at hx
    exact zero_ne_one hx
  have hi := key i (by rw [Pi.add_apply, sympE_same, sympE_ne hij, add_zero])
  have hj := key j (by rw [Pi.add_apply, sympE_same, sympE_ne (Ne.symm hij), zero_add])
  rcases hi with rfl | rfl
  · exact Or.inl ⟨rfl, hj.resolve_left (Ne.symm hij)⟩
  · exact Or.inr ⟨rfl, hj.resolve_right (Ne.symm hij)⟩

theorem nsqP2_not_nsqP3 {w : Fin m → ZMod 2} (h : nsqP2 m w) : ¬ nsqP3 m w := by
  obtain ⟨i, hi, rfl⟩ := h
  rintro ⟨j, hj, he⟩
  have := nsq_sympE_injective he
  rw [this] at hi
  exact hj hi

theorem nsqP0_not_single {w : Fin m → ZMod 2} (h : nsqP0 m w) (k : Fin m) : w ≠ sympE 2 k := by
  obtain ⟨i, j, hij, -, rfl⟩ := h
  have hne : i ≠ j := fun h' => by rw [h'] at hij; omega
  exact fun h' => nsq_sympE_ne_add hne h'.symm

variable {F : Type*} [Field F]

theorem nsqYg_pow_two_iff {a₂ a₃ : F} {e : ℕ} (he : e ≠ 0) (h2 : a₂ ≠ 0) (h23 : a₂ ^ e ≠ a₃ ^ e)
    (h21 : a₂ ^ e ≠ 1) (w : Fin m → ZMod 2) : nsqYg a₂ a₃ m w ^ e = a₂ ^ e ↔ nsqP2 m w := by
  unfold nsqYg
  split_ifs with hA hB hC
  · exact ⟨fun _ => hA, fun _ => rfl⟩
  · exact ⟨fun h => absurd h.symm h23, fun h => absurd h hA⟩
  · refine ⟨fun h => absurd ?_ h2, fun h => absurd h hA⟩
    rw [zero_pow he] at h
    exact pow_eq_zero_iff he |>.mp h.symm
  · exact ⟨fun h => absurd (by rw [← h, one_pow]) h21, fun h => absurd h hA⟩

theorem nsqYg_pow_three_iff {a₂ a₃ : F} {e : ℕ} (he : e ≠ 0) (h3 : a₃ ≠ 0)
    (h23 : a₂ ^ e ≠ a₃ ^ e) (h31 : a₃ ^ e ≠ 1) (w : Fin m → ZMod 2) :
    nsqYg a₂ a₃ m w ^ e = a₃ ^ e ↔ nsqP3 m w := by
  unfold nsqYg
  split_ifs with hA hB hC
  · exact ⟨fun h => absurd h h23, fun h => absurd h (nsqP2_not_nsqP3 hA)⟩
  · exact ⟨fun _ => hB, fun _ => rfl⟩
  · refine ⟨fun h => absurd ?_ h3, fun h => absurd h hB⟩
    rw [zero_pow he] at h
    exact pow_eq_zero_iff he |>.mp h.symm
  · exact ⟨fun h => absurd (by rw [← h, one_pow]) h31, fun h => absurd h hB⟩

theorem nsqYg_eq_zero_iff {a₂ a₃ : F} (h2 : a₂ ≠ 0) (h3 : a₃ ≠ 0) (w : Fin m → ZMod 2) :
    nsqYg a₂ a₃ m w = 0 ↔ nsqP0 m w := by
  unfold nsqYg
  split_ifs with hA hB hC
  · refine ⟨fun h => absurd h h2, fun h => ?_⟩
    obtain ⟨i, -, rfl⟩ := hA
    exact absurd rfl (nsqP0_not_single h i)
  · refine ⟨fun h => absurd h h3, fun h => ?_⟩
    obtain ⟨i, -, rfl⟩ := hB
    exact absurd rfl (nsqP0_not_single h i)
  · exact ⟨fun _ => hC, fun _ => rfl⟩
  · exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h hC⟩

/-- At most `m - 2` vectors are zeros of `y`. -/
theorem nsqP0_card_le : (Finset.univ.filter (nsqP0 m)).card ≤ m - 2 := by
  classical
  let f : Fin m → Fin m → ZMod 2 := fun i =>
    sympE 2 i + sympE 2 ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ i.pos⟩
  have hsub : Finset.univ.filter (nsqP0 m) ⊆
      (Finset.univ.filter fun i : Fin m => (i : ℕ) + 2 < m).image f := by
    intro w hw
    obtain ⟨i, j, hij, hj, rfl⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
    simp only [f]
    congr 2
    exact Fin.ext (by
      change ((i : ℕ) + 1) % m = j
      rw [Nat.mod_eq_of_lt (by omega), hij])
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [← Finset.card_range (m - 2)]
  refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_) (fun a _ b _ h => Fin.ext h)
  have := (Finset.mem_filter.mp hi).2
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

theorem nsq_four_mul_lt (m : ℕ) : 4 * (m - 2) < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> norm_num
    · have h4 : 4 ≤ 2 ^ n :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ]
      omega

/-- **The fixed-point analysis** for `r = 2`: if `δ^e = 1` and the `e`-th powers of `a₂`, `a₃`,
`1` are distinct, then `y(σ w) = δ(w) y(w)` (`y = nsqYg a₂ a₃`) forces `σ = 1` and `δ = 1`. -/
theorem nsqYg_fix {a₂ a₃ : F} {e : ℕ} (he : e ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (h23 : a₂ ^ e ≠ a₃ ^ e) (h21 : a₂ ^ e ≠ 1) (h31 : a₃ ^ e ≠ 1)
    (σ : (Fin m → ZMod 2) ≃+ (Fin m → ZMod 2)) (δ : (Fin m → ZMod 2) → F) (hd : MonoFixData δ)
    (hδe : ∀ w, δ w ^ e = 1) (hy : ∀ w, nsqYg a₂ a₃ m (σ w) = δ w * nsqYg a₂ a₃ m w) :
    (∀ w, σ w = w) ∧ ∀ w, δ w = 1 := by
  classical
  have hsq' : ∀ w, nsqYg a₂ a₃ m (σ w) ^ e = nsqYg a₂ a₃ m w ^ e := fun w => by
    rw [hy, mul_pow, hδe, one_mul]
  have hP2 : ∀ w, nsqP2 m w → nsqP2 m (σ w) := fun w h =>
    (nsqYg_pow_two_iff he ha₂ h23 h21 _).mp
      (by rw [hsq']; exact (nsqYg_pow_two_iff he ha₂ h23 h21 _).mpr h)
  have hP3 : ∀ w, nsqP3 m w → nsqP3 m (σ w) := fun w h =>
    (nsqYg_pow_three_iff he ha₃ h23 h31 _).mp
      (by rw [hsq']; exact (nsqYg_pow_three_iff he ha₃ h23 h31 _).mpr h)
  have hP0 : ∀ w, nsqP0 m w → nsqP0 m (σ w) := by
    intro w h
    have h0 := (nsqYg_eq_zero_iff ha₂ ha₃ w).mpr h
    refine (nsqYg_eq_zero_iff ha₂ ha₃ _).mp ?_
    rw [hy, h0, mul_zero]
  have hσinj : ∀ a b : Fin m, σ (sympE 2 a) = σ (sympE 2 b) → a = b := fun a b h =>
    nsq_sympE_injective (σ.injective h)
  -- `σ` maps basis vectors to basis vectors and fixes `e₀`
  have hmap : ∀ i : Fin m, ∃ j : Fin m, σ (sympE 2 i) = sympE 2 j := by
    intro i
    by_cases hi : (i : ℕ) = 0
    · obtain ⟨j, -, hj⟩ := hP2 _ ⟨i, hi, rfl⟩
      exact ⟨j, hj⟩
    · obtain ⟨j, -, hj⟩ := hP3 _ ⟨i, hi, rfl⟩
      exact ⟨j, hj⟩
  have hfix0 : ∀ i : Fin m, (i : ℕ) = 0 → σ (sympE 2 i) = sympE 2 i := by
    intro i hi
    obtain ⟨j, hj0, hj⟩ := hP2 _ ⟨i, hi, rfl⟩
    rw [hj, show j = i from Fin.ext (hj0.trans hi.symm)]
  -- the path: induction along `e₀, e₁, …`
  have hpath : ∀ n : ℕ, ∀ i : Fin m, (i : ℕ) ≤ n → (i : ℕ) + 1 < m →
      σ (sympE 2 i) = sympE 2 i := by
    intro n
    induction n with
    | zero => exact fun i hi _ => hfix0 i (by omega)
    | succ n ih =>
      intro i hi hm
      rcases Nat.lt_or_ge (i : ℕ) (n + 1) with hlt | hge
      · exact ih i (by omega) hm
      · have hin : (i : ℕ) = n + 1 := by omega
        let i' : Fin m := ⟨n, by omega⟩
        have hi' : σ (sympE 2 i') = sympE 2 i' := ih i' le_rfl (by simp only [i']; omega)
        obtain ⟨j, hj⟩ := hmap i
        have hP : nsqP0 m (sympE 2 i' + sympE 2 i) := ⟨i', i, by simp only [i']; omega, hm, rfl⟩
        obtain ⟨a, b, hab, hb, he⟩ := hP0 _ hP
        rw [map_add, hi', hj] at he
        have hji' : i' ≠ j := by
          intro h'
          have : σ (sympE 2 i) = σ (sympE 2 i') := by rw [hj, hi', h']
          have := hσinj _ _ this
          rw [this] at hin
          simp only [i'] at hin
          omega
        have hab' : a ≠ b := fun h' => by rw [h'] at hab; omega
        rcases nsq_add_eq_add hji' hab' he with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · rw [hj, show j = i from Fin.ext (by rw [h2', hab, ← h1]; simp only [i']; omega)]
        · exfalso
          have hjn : (j : ℕ) + 1 = n := by
            have : (i' : ℕ) = (b : ℕ) := by rw [h1]
            simp only [i'] at this
            rw [h2']
            omega
          have hjfix := ih j (by omega) (by omega)
          have := hσinj _ _ (hj.trans hjfix.symm)
          rw [this] at hin
          omega
  have hσe : ∀ i : Fin m, σ (sympE 2 i) = sympE 2 i := by
    intro i
    rcases Nat.lt_or_ge ((i : ℕ) + 1) m with hlt | hge
    · exact hpath i i le_rfl hlt
    · obtain ⟨j, hj⟩ := hmap i
      rcases Nat.lt_or_ge ((j : ℕ) + 1) m with hj1 | hj1
      · have := hσinj _ _ (hj.trans (hpath j j le_rfl hj1).symm)
        rw [this] at hge
        omega
      · rw [hj, show j = i from Fin.ext (by omega)]
  have hσ : ∀ w, σ w = w := symp_eq_refl_of_basis hσe
  refine ⟨hσ, symp_delta_eq_one_of_bad hd (Finset.univ.filter (nsqP0 m)) (fun w hw => ?_) ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nsqYg_eq_zero_iff ha₂ ha₃ w).mp ?_⟩
    by_contra h0
    have := hy w
    rw [hσ] at this
    exact hw (mul_right_cancel₀ h0 (this.symm.trans (one_mul _).symm))
  · rw [symp_card_pi]
    have := nsq_four_mul_lt m
    have := nsqP0_card_le (m := m)
    omega

/-- **The fixed-point analysis** for `r = 2`, `-1` a non-square (`y = nsqY`): `δ = ±1`, and the
squares `4, 9, 1` of the values `2, 3, 1` are distinct in characteristic `≥ 7`. -/
theorem nsqY_fix (hp : 5 ≤ ringChar F) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    (σ : (Fin m → ZMod 2) ≃+ (Fin m → ZMod 2)) (δ : (Fin m → ZMod 2) → F) (hd : MonoFixData δ)
    (hy : ∀ w, nsqY F m (σ w) = δ w * nsqY F m w) : (∀ w, σ w = w) ∧ ∀ w, δ w = 1 := by
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast nsq_natCast_ne_zero hp hsq (n := 2) (by norm_num)
  have h3 : (3 : F) ≠ 0 := by exact_mod_cast nsq_natCast_ne_zero hp hsq (n := 3) (by norm_num)
  have h5 : (5 : F) ≠ 0 := by exact_mod_cast nsq_natCast_ne_zero hp hsq (n := 5) (by norm_num)
  have h2w : ∀ w : Fin m → ZMod 2, w + w = 0 := fun w => by
    funext i
    exact (by decide : ∀ x : ZMod 2, x + x = 0) (w i)
  refine nsqYg_fix (e := 2) (by norm_num) h2 h3 ?_ ?_ ?_ σ δ hd (nsq_delta_sq h2w hsq hd) hy
  · intro h
    apply h5
    linear_combination -h
  · intro h
    apply h3
    linear_combination h
  · intro h
    have h8 : (2 : F) ^ 3 = 0 := by linear_combination h
    exact h2 (pow_eq_zero_iff (by norm_num) |>.mp h8)

/-- For `r = 2` (no hypothesis on `-1`): `δ(a)⁴ = 1`, since `δ(a)² = ψ(a) = ±1`. -/
theorem nsq_delta_pow_four {W : Type*} [AddCommGroup W] (h2 : ∀ w : W, w + w = 0)
    {δ : W → F} (hd : MonoFixData δ) (a : W) : δ a ^ 4 = 1 := by
  obtain ⟨-, h0, hch⟩ := hd
  obtain ⟨c, -, ψ, h⟩ := hch a
  have ha := h a
  rw [sub_self, h0, mul_one] at ha
  have hz := h 0
  rw [h0, AddChar.map_zero_eq_one, mul_one, zero_sub,
    show -a = a from neg_eq_of_add_eq_zero_left (h2 a)] at hz
  have hψ : ψ a * ψ a = 1 := by
    rw [← AddChar.map_add_eq_mul, h2, AddChar.map_zero_eq_one]
  have hδ : δ a ^ 2 = ψ a := by
    calc δ a ^ 2 = c * ψ a * δ a := by rw [sq, ← ha]
      _ = (c * δ a) * ψ a := by ring
      _ = ψ a := by rw [← hz, one_mul]
  calc δ a ^ 4 = (δ a ^ 2) * (δ a ^ 2) := by ring
    _ = 1 := by rw [hδ, hψ]

/-- **The normalizer of `monoN F 𝔽₂^m` has a base of size two** whenever `char F ≠ 2` and
some `α ≠ 0` has `α⁴ ≠ 1` and `α⁸ ≠ 1` (for a finite field: `|F| ∉ {3, 5, 9}`): `x = e₀`,
`y = nsqYg α α²` (the fourth powers `α⁴, α⁸, 1` are distinct, and `δ⁴ = 1`). -/
theorem monoBaseTwo_two_of_pow [Finite F] (hc : ringChar F ≠ 2) {α : F} (hα0 : α ≠ 0)
    (hα4 : α ^ 4 ≠ 1) (hα8 : α ^ 8 ≠ 1) (m : ℕ) : MonoBaseTwo F (Fin m → ZMod 2) := by
  classical
  have hζ : IsPrimitiveRoot (-1 : F) 2 := by
    have : CharP F (ringChar F) := ringChar.charP F
    exact IsPrimitiveRoot.neg_one (ringChar F) hc
  have h2w : ∀ w : Fin m → ZMod 2, w + w = 0 := fun w => by
    funext i
    exact (by decide : ∀ x : ZMod 2, x + x = 0) (w i)
  refine monoBaseTwo_of_fix (fun w hw => exists_addChar_ne_one_pi hζ hw) (nsqYg α (α ^ 2) m)
    fun σ δ hd hy => nsqYg_fix (e := 4) (by norm_num) hα0 (pow_ne_zero 2 hα0) ?_ hα4 ?_ σ δ hd
      (nsq_delta_pow_four h2w hd) hy
  · intro h
    apply hα4
    have h' : α ^ 4 * (α ^ 4 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) hα0
    · exact sub_eq_zero.mp h0
  · rw [← pow_mul]
    exact hα8

/-- Every translate of the support of `y` meets the support. -/
theorem nsqY_exists_pair (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a : Fin m → ZMod 2) :
    ∃ w, nsqY F m w ≠ 0 ∧ nsqY F m (w + a) ≠ 0 := by
  unfold nsqY
  classical
  set B := Finset.univ.filter (nsqP0 m)
  have hB : B.card ≤ m - 2 := nsqP0_card_le
  have hlt : (B ∪ B.image (· + a)).card < (Finset.univ : Finset (Fin m → ZMod 2)).card := by
    rw [Finset.card_univ, symp_card_pi]
    have h1 := Finset.card_union_le B (B.image (· + a))
    have h2' := Finset.card_image_le (s := B) (f := (· + a))
    have := nsq_four_mul_lt m
    omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_union, not_or] at hw
  refine ⟨w, fun h => hw.1 ?_, fun h => hw.2 ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nsqYg_eq_zero_iff h2 h3 w).mp h⟩
  · refine Finset.mem_image.mpr ⟨w + a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nsqYg_eq_zero_iff h2 h3 _).mp h⟩, ?_⟩
    funext i
    simp only [Pi.add_apply]
    rw [add_assoc, (by decide : ∀ x : ZMod 2, x + x = 0) (a i), add_zero]

/-- **The normalizer of `monoN F 𝔽₂^m` has a base of size two** when `char F ≥ 5` and `-1` is
not a square in `F`: `x = e₀`, `y = nsqY`. -/
theorem monoBaseTwo_nonsquare [Fintype F] (hp : 5 ≤ ringChar F) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    (m : ℕ) : MonoBaseTwo F (Fin m → ZMod 2) := by
  classical
  have hζ : IsPrimitiveRoot (-1 : F) 2 := by
    have : CharP F (ringChar F) := ringChar.charP F
    exact IsPrimitiveRoot.neg_one (ringChar F) (by omega)
  exact monoBaseTwo_of_fix (fun w hw => exists_addChar_ne_one_pi hζ hw) (nsqY F m)
    fun σ δ hd hy => nsqY_fix hp hsq σ δ hd hy

end NsqY

end ShortestVectorLIP.HM16
