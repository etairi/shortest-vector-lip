import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.NonMonomialSetup

/-!
# `r = 2`, `-1` a non-square: the structure of a non-monomial `N` (M5, WS5)

Let `Z ≤ N ≤ GL(V)` be in the symplectic setting with `r = 2` over a finite field `F` of
characteristic at least `5` in which `-1` is not a square, `V` irreducible for `N`, and `S₀ ≤ N`
of maximal order with `S₀ ∩ Z = 1`, `A = S₀ Z`. If `A` is not self-centralizing in `N` (the
non-monomial case of [HP16, Definition 5.2]), this file produces (`exists_nmData`) the data
`NMData` used by `NonMonomialBasis.lean` and `NonMonomialBase.lean`
(`docs/notes/M5-WS5-review.md`, §B.5; `docs/notes/M5-WS5d-handoff.md`):

* `i, j ∈ C_N(S₀)` with `i² = j² = -1`, `ij = -ji` (a quaternion group `Q`; `nm_exists_ij`:
  elements of `C_N(S₀) ∖ A` have `x² ∈ -Z²` by maximality of `S₀`, and `C_N(C_N(A)) = A`);
* `N₁ = C_N(i, j)`, in which `A` is self-centralizing (`nm_selfCentralizing`), and
  `N = N₁ · {1, i, j, ij}` (`nm_exists_decomp`, by the signs `x i x⁻¹ i⁻¹ = ±1`);
* a complement `S` of `A` in `N₁` (`symp_two_exists_complement`);
* `u = a j + b ij` with `a² + b² = -1`, an involution commuting with `N₁` and anticommuting
  with `i`, and a common eigenvector `w` of `S₀` and `u` (`nm_exists_eigen`); then
  `j w ∈ span {w, i w}`;
* `D₁ = {a ∈ A | a w = w}`, and every `n ∈ N` is `s z d q` (`s ∈ S`, `z ∈ Z`, `d ∈ D₁`,
  `q ∈ {1, i, j, ij}`).

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

section Signs

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `a` anticommutes with `c`: `a c = -c a`. -/
def NMAnti (a c : V ≃ₗ[F] V) : Prop := ∀ v, a (c v) = -c (a v)

theorem nmAnti_mul_comm {a b c : V ≃ₗ[F] V} (ha : NMAnti a c) (hb : b * c = c * b) :
    NMAnti (a * b) c := fun v => by
  have := congrArg (fun g : V ≃ₗ[F] V => g v) hb
  change b (c v) = c (b v) at this
  change a (b (c v)) = -c (a (b v))
  rw [this, ha]

theorem comm_mul_nmAnti {a b c : V ≃ₗ[F] V} (ha : a * c = c * a) (hb : NMAnti b c) :
    NMAnti (a * b) c := fun v => by
  have := congrArg (fun g : V ≃ₗ[F] V => g (b v)) ha
  change a (c (b v)) = c (a (b v)) at this
  change a (b (c v)) = -c (a (b v))
  rw [hb, map_neg, this]

theorem nmAnti_mul_nmAnti {a b c : V ≃ₗ[F] V} (ha : NMAnti a c) (hb : NMAnti b c) :
    (a * b) * c = c * (a * b) := LinearEquiv.ext fun v => by
  change a (b (c v)) = c (a (b v))
  rw [hb, map_neg, ha, neg_neg]

theorem nmAnti_symm {a c : V ≃ₗ[F] V} (h : NMAnti a c) : NMAnti c a := fun v => by
  rw [h, neg_neg]

theorem nmAnti_false [Nontrivial V] (h2 : (2 : F) ≠ 0) {a c : V ≃ₗ[F] V} (ha : NMAnti a c)
    (hc : a * c = c * a) : False := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := congrArg (fun g : V ≃ₗ[F] V => g v) hc
  change a (c v) = c (a v) at h1
  rw [ha] at h1
  have h3 : (2 : F) • c (a v) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← neg_neg (c (a v))]
    rw [h1, neg_add_cancel]
  rcases smul_eq_zero.mp h3 with h | h
  · exact h2 h
  · exact hv (a.injective (c.injective (by rw [h, map_zero, map_zero])))

variable [Nontrivial V] {N : Subgroup (V ≃ₗ[F] V)}

omit [Nontrivial V] in
theorem symp_two_comm_or_anti [Nontrivial V] (hset : SympSetting (scalarSubgroup F V) N 2)
    {x c : V ≃ₗ[F] V} (hx : x ∈ N) (hc : c ∈ N) : x * c = c * x ∨ NMAnti x c := by
  by_cases h : x * c = c * x
  · exact Or.inl h
  · exact Or.inr (symp_two_anticomm hset hx hc h)

/-- If `n = p q` and `n` anticommutes with `c` exactly when `q` does, then `p` commutes with
`c`. -/
theorem nm_comm_of_sign (hset : SympSetting (scalarSubgroup F V) N 2) (h2 : (2 : F) ≠ 0)
    {p q c : V ≃ₗ[F] V} (hp : p ∈ N) (hq : q ∈ N) (hc : c ∈ N)
    (h : NMAnti (p * q) c ↔ NMAnti q c) : p * c = c * p := by
  rcases symp_two_comm_or_anti hset hp hc with h1 | h1
  · exact h1
  · exfalso
    rcases symp_two_comm_or_anti hset hq hc with h3 | h3
    · exact nmAnti_false h2 (h.mp (nmAnti_mul_comm h1 h3)) h3
    · exact nmAnti_false h2 (h.mpr h3) (nmAnti_mul_nmAnti h1 h3)

end Signs

section Cent

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `C_N(i, j)`. -/
def nmCent (N : Subgroup (V ≃ₗ[F] V)) (i j : V ≃ₗ[F] V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {x | x ∈ N ∧ x * i = i * x ∧ x * j = j * x}
  mul_mem' := by
    rintro x y ⟨hx, hxi, hxj⟩ ⟨hy, hyi, hyj⟩
    refine ⟨N.mul_mem hx hy, ?_, ?_⟩
    · rw [mul_assoc, hyi, ← mul_assoc, hxi, mul_assoc]
    · rw [mul_assoc, hyj, ← mul_assoc, hxj, mul_assoc]
  one_mem' := ⟨N.one_mem, by rw [one_mul, mul_one], by rw [one_mul, mul_one]⟩
  inv_mem' := by
    rintro x ⟨hx, hxi, hxj⟩
    exact ⟨N.inv_mem hx, (Commute.inv_left (hxi : Commute x i)).eq,
      (Commute.inv_left (hxj : Commute x j)).eq⟩

theorem mem_nmCent {N : Subgroup (V ≃ₗ[F] V)} {i j x : V ≃ₗ[F] V} :
    x ∈ nmCent N i j ↔ x ∈ N ∧ x * i = i * x ∧ x * j = j * x :=
  Iff.rfl

variable [Nontrivial V] {N : Subgroup (V ≃ₗ[F] V)}

/-- **`N = C_N(i, j) · {1, i, j, ij}`** for anticommuting `i, j ∈ N`. -/
theorem nm_exists_decomp (hset : SympSetting (scalarSubgroup F V) N 2) (h2 : (2 : F) ≠ 0)
    {i j : V ≃ₗ[F] V} (hi : i ∈ N) (hj : j ∈ N) (hij : NMAnti i j) {n : V ≃ₗ[F] V}
    (hn : n ∈ N) : ∃ q : V ≃ₗ[F] V, (q = 1 ∨ q = i ∨ q = j ∨ q = i * j) ∧
      n * q⁻¹ ∈ nmCent N i j := by
  have hji : NMAnti j i := nmAnti_symm hij
  have hijN : i * j ∈ N := N.mul_mem hi hj
  have hiji : NMAnti (i * j) i := comm_mul_nmAnti rfl hji
  have hijj : NMAnti (i * j) j := nmAnti_mul_comm hij rfl
  have hn1 : ∀ c : V ≃ₗ[F] V, ¬ NMAnti (1 : V ≃ₗ[F] V) c := fun c h =>
    nmAnti_false h2 h (by rw [one_mul, mul_one])
  have hself : ∀ c : V ≃ₗ[F] V, ¬ NMAnti c c := fun c h => nmAnti_false h2 h rfl
  -- the sign of `n` decides `q`
  have key : ∀ q : V ≃ₗ[F] V, q ∈ N → (NMAnti n i ↔ NMAnti q i) → (NMAnti n j ↔ NMAnti q j) →
      n * q⁻¹ ∈ nmCent N i j := by
    intro q hq h1 h3
    have hp : n * q⁻¹ ∈ N := N.mul_mem hn (N.inv_mem hq)
    refine ⟨hp, nm_comm_of_sign hset h2 hp hq hi ?_, nm_comm_of_sign hset h2 hp hq hj ?_⟩
    · rwa [inv_mul_cancel_right]
    · rwa [inv_mul_cancel_right]
  have hnot : ∀ {c : V ≃ₗ[F] V}, n * c = c * n → ¬ NMAnti n c := fun hc h => nmAnti_false h2 h hc
  rcases symp_two_comm_or_anti hset hn hi with hni | hni <;>
    rcases symp_two_comm_or_anti hset hn hj with hnj | hnj
  · refine ⟨1, Or.inl rfl, key 1 N.one_mem ?_ ?_⟩
    · exact ⟨fun h => absurd h (hnot hni), fun h => absurd h (hn1 i)⟩
    · exact ⟨fun h => absurd h (hnot hnj), fun h => absurd h (hn1 j)⟩
  · refine ⟨i, Or.inr (Or.inl rfl), key i hi ?_ ?_⟩
    · exact ⟨fun h => absurd h (hnot hni), fun h => absurd h (hself i)⟩
    · exact ⟨fun _ => hij, fun _ => hnj⟩
  · refine ⟨j, Or.inr (Or.inr (Or.inl rfl)), key j hj ?_ ?_⟩
    · exact ⟨fun _ => hji, fun _ => hni⟩
    · exact ⟨fun h => absurd h (hnot hnj), fun h => absurd h (hself j)⟩
  · refine ⟨i * j, Or.inr (Or.inr (Or.inr rfl)), key (i * j) hijN ?_ ?_⟩
    · exact ⟨fun _ => hiji, fun _ => hni⟩
    · exact ⟨fun _ => hijj, fun _ => hnj⟩

/-- `C_N(i, j)` is in the symplectic setting. -/
theorem nmCent_sympSetting (hset : SympSetting (scalarSubgroup F V) N 2) (h2 : (2 : F) ≠ 0)
    {i j : V ≃ₗ[F] V} (hi : i ∈ N) (hj : j ∈ N) (hij : NMAnti i j) :
    SympSetting (scalarSubgroup F V) (nmCent N i j) 2 where
  central := hset.central
  le := fun z hz => ⟨hset.le hz, (hset.central z hz i).symm, (hset.central z hz j).symm⟩
  comm := fun x hx y hy => hset.comm x hx.1 y hy.1
  center := by
    intro x hx hxc
    refine hset.center x hx.1 fun n hn => ?_
    obtain ⟨q, hq, hp⟩ := nm_exists_decomp hset h2 hi hj hij hn
    have hxq : x * q = q * x := by
      rcases hq with rfl | rfl | rfl | rfl
      · rw [one_mul, mul_one]
      · exact hx.2.1
      · exact hx.2.2
      · rw [← mul_assoc, hx.2.1, mul_assoc, hx.2.2, mul_assoc]
    have hxp := hxc _ hp
    calc x * n = x * (n * q⁻¹) * q := by group
      _ = n * q⁻¹ * x * q := by rw [hxp]
      _ = n * q⁻¹ * (x * q) := by group
      _ = n * q⁻¹ * (q * x) := by rw [hxq]
      _ = n * x := by group
  prime := hset.prime
  pow := fun x hx => hset.pow x hx.1

end Cent

section IJ

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Nontrivial V] {N : Subgroup (V ≃ₗ[F] V)}

/-- Elements commuting with `S₀` outside `S₀ Z` have `(z x)² = -1` for some scalar `z`, when
`S₀` is maximal with `S₀ ∩ Z = 1`. -/
theorem nm_bad (hset : SympSetting (scalarSubgroup F V) N 2) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    {S₀ : Subgroup (V ≃ₗ[F] V)} (hS₀N : S₀ ≤ N) (hS₀Z : S₀ ⊓ scalarSubgroup F V = ⊥)
    (hmax : ∀ T : Subgroup (V ≃ₗ[F] V), T ≤ N → T ⊓ scalarSubgroup F V = ⊥ →
      Nat.card T ≤ Nat.card S₀)
    (hn : ∀ s ∈ S₀, ∀ z ∈ scalarSubgroup F V, s * z * s⁻¹ ∈ scalarSubgroup F V)
    {x : V ≃ₗ[F] V} (hx : x ∈ N) (hxS : ∀ s ∈ S₀, s * x = x * s)
    (hxA : x ∉ sympProd S₀ (scalarSubgroup F V) hn) :
    ∃ z ∈ scalarSubgroup F V, ∀ v, (z * x) ((z * x) v) = -v := by
  obtain ⟨z, hz, hcase⟩ := exists_sq_eq_one_or_neg hset hsq hx
  rcases hcase with h1 | h1
  · exact absurd (hset.mem_of_max hS₀N hS₀Z hmax hn hx hxS ⟨z, hz, h1⟩) hxA
  · refine ⟨z, hz, fun v => ?_⟩
    have := h1 v
    rwa [pow_two] at this

/-- **The quaternion pair** ([HP16, Definition 5.2]): if `S₀ Z` is not self-centralizing, there
are `i, j ∈ C_N(S₀)` with `i² = j² = -1` and `ij = -ji`. -/
theorem nm_exists_ij (hset : SympSetting (scalarSubgroup F V) N 2) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    {S₀ : Subgroup (V ≃ₗ[F] V)} (hS₀N : S₀ ≤ N) (hS₀Z : S₀ ⊓ scalarSubgroup F V = ⊥)
    (hmax : ∀ T : Subgroup (V ≃ₗ[F] V), T ≤ N → T ⊓ scalarSubgroup F V = ⊥ →
      Nat.card T ≤ Nat.card S₀)
    (hn : ∀ s ∈ S₀, ∀ z ∈ scalarSubgroup F V, s * z * s⁻¹ ∈ scalarSubgroup F V)
    {x₀ : V ≃ₗ[F] V} (hx₀ : x₀ ∈ N) (hx₀S : ∀ s ∈ S₀, s * x₀ = x₀ * s)
    (hx₀A : x₀ ∉ sympProd S₀ (scalarSubgroup F V) hn) :
    ∃ i ∈ N, ∃ j ∈ N, (∀ s ∈ S₀, s * i = i * s) ∧ (∀ s ∈ S₀, s * j = j * s) ∧
      (∀ v, i (i v) = -v) ∧ (∀ v, j (j v) = -v) ∧ NMAnti i j := by
  set Z := scalarSubgroup F V with hZdef
  set A := sympProd S₀ Z hn with hAdef
  have hZA : Z ≤ A := le_sympProd_right hn
  have hAN : A ≤ N := sympProd_le hS₀N hset.le
  have hcz : ∀ z ∈ Z, ∀ x : V ≃ₗ[F] V, ∀ s ∈ S₀, s * x = x * s → s * (z * x) = (z * x) * s :=
    fun z hz x s _ h => by rw [← mul_assoc, hset.central z hz s, mul_assoc, h, mul_assoc]
  have hcA : ∀ z ∈ Z, ∀ x, x ∉ A → z * x ∉ A := by
    intro z hz x hx h
    apply hx
    have := A.mul_mem (hZA (Z.inv_mem hz)) h
    rwa [inv_mul_cancel_left] at this
  obtain ⟨z, hz, hi2⟩ := nm_bad hset hsq hS₀N hS₀Z hmax hn hx₀ hx₀S hx₀A
  set i := z * x₀ with hidef
  have hiN : i ∈ N := N.mul_mem (hset.le hz) hx₀
  have hiS : ∀ s ∈ S₀, s * i = i * s := fun s hs => hcz z hz x₀ s hs (hx₀S s hs)
  have hiA : i ∉ A := hcA z hz x₀ hx₀A
  -- `i` commutes with `A`
  have hiA' : ∀ a ∈ A, a * i = i * a := by
    rintro _ ⟨s, hs, z', hz', rfl⟩
    rw [mul_assoc, ← hset.central z' hz' i, ← mul_assoc, hiS s hs, mul_assoc]
  -- `j`: an element of `C_N(A)` not commuting with `i`
  have hpp := perp_perp_eq hset.central scalarHom_injective hset.comm hset.center hZA hAN
  obtain ⟨y, hy, hyi⟩ : ∃ y ∈ N ⊓ Subgroup.centralizer (A : Set (V ≃ₗ[F] V)), y * i ≠ i * y := by
    by_contra hcon
    push Not at hcon
    apply hiA
    rw [← hpp]
    exact ⟨hiN, Subgroup.mem_centralizer_iff.mpr fun y hy => hcon y hy⟩
  have hyN : y ∈ N := hy.1
  have hyS : ∀ s ∈ S₀, s * y = y * s := fun s hs =>
    Subgroup.mem_centralizer_iff.mp hy.2 s (le_sympProd_left hn hs)
  have hyA : y ∉ A := fun h => hyi (hiA' y h)
  obtain ⟨z', hz', hj2⟩ := nm_bad hset hsq hS₀N hS₀Z hmax hn hyN hyS hyA
  set j := z' * y with hjdef
  have hjN : j ∈ N := N.mul_mem (hset.le hz') hyN
  have hji : i * j ≠ j * i := by
    intro h
    apply hyi
    have e : i * j = z' * (i * y) := by rw [hjdef, ← mul_assoc, hset.central z' hz' i, mul_assoc]
    rw [e, hjdef, mul_assoc] at h
    exact (mul_left_cancel h).symm
  refine ⟨i, hiN, j, hjN, hiS, fun s hs => hcz z' hz' y s hs (hyS s hs), hi2, hj2,
    symp_two_anticomm hset hiN hjN hji⟩

/-- **`A = S₀ Z` is self-centralizing in `C_N(i, j)`**. -/
theorem nm_selfCentralizing (hset : SympSetting (scalarSubgroup F V) N 2)
    (hsq : ¬ ∃ μ : F, μ ^ 2 = -1) (h2 : (2 : F) ≠ 0)
    {S₀ : Subgroup (V ≃ₗ[F] V)} (hS₀N : S₀ ≤ N) (hS₀Z : S₀ ⊓ scalarSubgroup F V = ⊥)
    (hmax : ∀ T : Subgroup (V ≃ₗ[F] V), T ≤ N → T ⊓ scalarSubgroup F V = ⊥ →
      Nat.card T ≤ Nat.card S₀)
    (hn : ∀ s ∈ S₀, ∀ z ∈ scalarSubgroup F V, s * z * s⁻¹ ∈ scalarSubgroup F V)
    {i j : V ≃ₗ[F] V} (hiN : i ∈ N) (hiS : ∀ s ∈ S₀, s * i = i * s)
    (hjS : ∀ s ∈ S₀, s * j = j * s) (hi2 : ∀ v, i (i v) = -v) (hij : NMAnti i j)
    {x : V ≃ₗ[F] V} (hx : x ∈ nmCent N i j)
    (hxA : ∀ a ∈ sympProd S₀ (scalarSubgroup F V) hn, a * x = x * a) :
    x ∈ sympProd S₀ (scalarSubgroup F V) hn := by
  set Z := scalarSubgroup F V with hZdef
  obtain ⟨hxN, hxi, hxj⟩ := hx
  have hxS : ∀ s ∈ S₀, s * x = x * s := fun s hs => hxA s (le_sympProd_left hn hs)
  by_contra hA
  obtain ⟨z, hz, hz2⟩ := nm_bad hset hsq hS₀N hS₀Z hmax hn hxN hxS hA
  set y := z * x * i with hydef
  have hyN : y ∈ N := N.mul_mem (N.mul_mem (hset.le hz) hxN) hiN
  have hzxi : (z * x) * i = i * (z * x) := by
    rw [mul_assoc, hxi, ← mul_assoc, ← hset.central z hz i, mul_assoc]
  have hyS : ∀ s ∈ S₀, s * y = y * s := by
    intro s hs
    calc s * (z * x * i) = (s * z) * x * i := by group
      _ = z * (s * x) * i := by rw [hset.central z hz s]; group
      _ = z * x * (s * i) := by rw [hxS s hs]; group
      _ = z * x * i * s := by rw [hiS s hs]; group
  have hy2 : y ^ 2 = 1 := by
    refine LinearEquiv.ext fun v => ?_
    have e := congrArg (fun g : V ≃ₗ[F] V => g (i v)) hzxi
    change (z * x) (i (i v)) = i ((z * x) (i v)) at e
    change (z * x) (i ((z * x) (i v))) = v
    rw [← e, hi2, map_neg, map_neg, hz2, neg_neg]
  have hyA := hset.mem_of_max hS₀N hS₀Z hmax hn hyN hyS ⟨1, Z.one_mem, by rw [one_mul]; exact hy2⟩
  -- elements of `A` commute with `j`, but `y` anticommutes with `j`
  have hyj : y * j = j * y := by
    obtain ⟨s, hs, z', hz', he⟩ := hyA
    rw [he, mul_assoc, ← hset.central z' hz' j, ← mul_assoc, hjS s hs, mul_assoc]
  have hzxj : (z * x) * j = j * (z * x) := by
    rw [mul_assoc, hxj, ← mul_assoc, ← hset.central z hz j, mul_assoc]
  exact nmAnti_false h2 (comm_mul_nmAnti hzxj hij) hyj

end IJ

section Eigen

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Nontrivial V]

omit [Fintype F] in
/-- **The vector `w`** ([HP16, §5.2], review §B.5 step 2): with `a² + b² = -1`,
`u = a j + b ij` is an involution commuting with everything commuting with `i, j`, and
anticommuting with `i`; a common eigenvector `w` of `S₀` and `u` has `j w ∈ span {w, i w}`. -/
theorem nm_exists_eigen (hp : 5 ≤ ringChar F) {S₀ : Subgroup (V ≃ₗ[F] V)}
    (hS₀c : ∀ s ∈ S₀, ∀ t ∈ S₀, s * t = t * s) (hS₀2 : ∀ s ∈ S₀, s ^ 2 = 1)
    {i j : V ≃ₗ[F] V} (hi2 : ∀ v, i (i v) = -v) (hj2 : ∀ v, j (j v) = -v) (hij : NMAnti i j)
    (hS₀i : ∀ s ∈ S₀, s * i = i * s) (hS₀j : ∀ s ∈ S₀, s * j = j * s) :
    ∃ u : V →ₗ[F] V, ∃ ε : F, ∃ w : V, w ≠ 0 ∧ ε ≠ 0 ∧ (∀ s ∈ S₀, ∃ c : F, s w = c • w) ∧
      u w = ε • w ∧ (∀ v, u (i v) = -i (u v)) ∧
      (∀ x : V ≃ₗ[F] V, x * i = i * x → x * j = j * x → ∀ v, u (x v) = x (u v)) ∧
      ∃ α β : F, j w = α • w + β • i w := by
  have hc : CharP F (ringChar F) := ringChar.charP F
  have hne : NeZero (ringChar F) := ⟨by omega⟩
  obtain ⟨a', b', hab'⟩ := CharP.sq_add_sq F (ringChar F) (-1)
  set a : F := (a' : F)
  set b : F := (b' : F)
  have hab : a ^ 2 + b ^ 2 = -1 := by rw [hab']; push_cast; ring
  let u : V →ₗ[F] V := a • (j : V →ₗ[F] V) + b • ((i * j : V ≃ₗ[F] V) : V →ₗ[F] V)
  have hu : ∀ v, u v = a • j v + b • i (j v) := fun v => rfl
  have hjij : ∀ v, j (i (j v)) = i v := fun v => by
    rw [nmAnti_symm hij, hj2, map_neg, neg_neg]
  have huu : ∀ v, u (u v) = v := by
    intro v
    simp only [hu, map_add, map_smul, map_neg, hj2, hjij, hi2]
    linear_combination (norm := module) -(hab • v)
  have hui : ∀ v, u (i v) = -i (u v) := by
    intro v
    simp only [hu, map_add, map_smul, map_neg, nmAnti_symm hij v, hi2]
    module
  have hux : ∀ x : V ≃ₗ[F] V, x * i = i * x → x * j = j * x → ∀ v, u (x v) = x (u v) := by
    intro x hxi hxj v
    have e1 := congrArg (fun g : V ≃ₗ[F] V => g v) hxj
    have e2 := congrArg (fun g : V ≃ₗ[F] V => g (j v)) hxi
    change x (j v) = j (x v) at e1
    change x (i (j v)) = i (x (j v)) at e2
    rw [hu, hu, map_add, map_smul, map_smul, e2, e1]
  let ue : V ≃ₗ[F] V := LinearEquiv.ofInvolutive u huu
  have hue : ∀ v, ue v = u v := fun v => rfl
  have hζ : IsPrimitiveRoot (-1 : F) 2 := IsPrimitiveRoot.neg_one (ringChar F) (by omega)
  obtain ⟨w, hw0, hw⟩ := symp_exists_common_eigen (T := insert ue (S₀ : Set (V ≃ₗ[F] V)))
    (by
      intro s hs t ht
      have hcomm : ∀ s ∈ S₀, ue * s = s * ue := fun s hs => LinearEquiv.ext fun v => by
        change u (s v) = s (u v)
        exact hux s (hS₀i s hs) (hS₀j s hs) v
      rcases hs with rfl | hs <;> rcases ht with rfl | ht
      · rfl
      · exact hcomm t ht
      · exact (hcomm s hs).symm
      · exact hS₀c s hs t ht) hζ (by norm_num)
    (by
      intro t ht
      rcases ht with rfl | ht
      · exact LinearEquiv.ext fun v => by
          change u (u v) = v
          exact huu v
      · exact hS₀2 t ht)
  obtain ⟨ε, hε⟩ := hw ue (Set.mem_insert _ _)
  rw [hue] at hε
  have hε0 : ε ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hε
    exact hw0 (by rw [← huu w, hε, map_zero])
  refine ⟨u, ε, w, hw0, hε0, fun s hs => hw s (Set.mem_insert_of_mem _ hs), hε, hui, hux,
    -(a * ε), b * ε, ?_⟩
  have h1 : a • j w + b • i (j w) = ε • w := by rw [← hu]; exact hε
  have h2' : a • i (j w) - b • j w = ε • i w := by
    have := congrArg i h1
    rw [map_add, map_smul, map_smul, hi2, map_smul] at this
    rw [← this]
    module
  linear_combination (norm := module) (-a) • h1 + b • h2' + hab • j w

end Eigen

section Data

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **The data of a non-monomial `N`** (review §B.5): `i, j ∈ N` with `i² = j² = -1`,
`ij = -ji`; `D₁, S ≤ N` commuting with `i, j`, both elementary abelian; `D₁` fixes `w ≠ 0`;
every `n ∈ N` is `s z d q` (`s ∈ S`, `z` scalar, `d ∈ D₁`, `q ∈ {1, i, j, ij}`); the only `s ∈ S`
commuting with `D₁` is `1`; `j w ∈ span {w, i w}`; and an endomorphism `u` commuting with
`D₁` and `S` separates `w` and `i w`. -/
structure NMData (N D₁ S : Subgroup (V ≃ₗ[F] V)) (i j : V ≃ₗ[F] V) (w : V) : Prop where
  i_mem : i ∈ N
  j_mem : j ∈ N
  i_sq : ∀ v, i (i v) = -v
  j_sq : ∀ v, j (j v) = -v
  anti : NMAnti i j
  D₁_le : D₁ ≤ N
  S_le : S ≤ N
  D₁_i : ∀ d ∈ D₁, d * i = i * d
  D₁_j : ∀ d ∈ D₁, d * j = j * d
  S_i : ∀ s ∈ S, s * i = i * s
  S_j : ∀ s ∈ S, s * j = j * s
  D₁_comm : ∀ d ∈ D₁, ∀ d' ∈ D₁, d * d' = d' * d
  S_comm : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s
  S_sq : ∀ s ∈ S, s ^ 2 = 1
  fix : ∀ d ∈ D₁, d w = w
  w_ne : w ≠ 0
  decomp : ∀ n ∈ N, ∃ s ∈ S, ∃ z ∈ scalarSubgroup F V, ∃ d ∈ D₁, ∃ q : V ≃ₗ[F] V,
    (q = 1 ∨ q = i ∨ q = j ∨ q = i * j) ∧ n = s * z * d * q
  pair : ∀ s ∈ S, (∀ d ∈ D₁, d * s = s * d) → s = 1
  jw : ∃ α β : F, j w = α • w + β • i w
  sep : ∃ u : V →ₗ[F] V, ∃ ε : F, ε ≠ 0 ∧ (∀ d ∈ D₁, ∀ v, u (d v) = d (u v)) ∧
    (∀ s ∈ S, ∀ v, u (s v) = s (u v)) ∧ u w = ε • w ∧ u (i w) = -(ε • i w)

variable [Fintype F] [FiniteDimensional F V]

/-- **The non-monomial case produces `NMData`**: if `S₀ ≤ N` has maximal order with
`S₀ ∩ Z = 1` and some `x₀ ∈ N` commutes with `S₀` but is not in `S₀ Z`. -/
theorem exists_nmData (hp : 5 ≤ ringChar F) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1) [Nontrivial V]
    {N : Subgroup (V ≃ₗ[F] V)} (hset : SympSetting (scalarSubgroup F V) N 2)
    {S₀ : Subgroup (V ≃ₗ[F] V)} (hS₀N : S₀ ≤ N) (hS₀Z : S₀ ⊓ scalarSubgroup F V = ⊥)
    (hmax : ∀ T : Subgroup (V ≃ₗ[F] V), T ≤ N → T ⊓ scalarSubgroup F V = ⊥ →
      Nat.card T ≤ Nat.card S₀)
    {x₀ : V ≃ₗ[F] V} (hx₀ : x₀ ∈ N) (hx₀S : ∀ s ∈ S₀, s * x₀ = x₀ * s)
    (hx₀A : ¬ ∃ s ∈ S₀, ∃ z ∈ scalarSubgroup F V, x₀ = s * z) :
    ∃ D₁ S : Subgroup (V ≃ₗ[F] V), ∃ i j : V ≃ₗ[F] V, ∃ w : V, NMData N D₁ S i j w := by
  set Z := scalarSubgroup F V with hZdef
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast nsq_natCast_ne_zero hp hsq (n := 2) (by norm_num)
  have hn : ∀ s ∈ S₀, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z := fun s _ z hz => by
    rw [hset.central z hz s, mul_inv_cancel_right]
    exact hz
  set A := sympProd S₀ Z hn with hAdef
  have hZA : Z ≤ A := le_sympProd_right hn
  have hx₀A' : x₀ ∉ A := fun ⟨s, hs, z, hz, he⟩ => hx₀A ⟨s, hs, z, hz, he⟩
  obtain ⟨i, hiN, j, hjN, hiS, hjS, hi2, hj2, hij⟩ :=
    nm_exists_ij hset hsq hS₀N hS₀Z hmax hn hx₀ hx₀S hx₀A'
  set N₁ := nmCent N i j with hN₁def
  have hset₁ := nmCent_sympSetting hset h2 hiN hjN hij
  have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro _ ⟨s, hs, z, hz, rfl⟩ _ ⟨t, ht, w, hw, rfl⟩
    have hst := hset.comm_of_inf_eq_bot hS₀N hS₀Z hs ht
    calc s * z * (t * w) = s * t * (z * w) := by
          rw [mul_assoc s, ← mul_assoc z, ← hset.central z hz t]; group
      _ = t * s * (w * z) := by rw [hst, hset.central z hz w]
      _ = t * w * (s * z) := by
          have h' : s * w = w * s := hset.central w hw s
          calc t * s * (w * z) = t * (s * w) * z := by group
            _ = t * (w * s) * z := by rw [h']
            _ = t * w * (s * z) := by group
  have hAi : ∀ a ∈ A, a * i = i * a := by
    rintro _ ⟨s, hs, z, hz, rfl⟩
    rw [mul_assoc, ← hset.central z hz i, ← mul_assoc, hiS s hs, mul_assoc]
  have hAj : ∀ a ∈ A, a * j = j * a := by
    rintro _ ⟨s, hs, z, hz, rfl⟩
    rw [mul_assoc, ← hset.central z hz j, ← mul_assoc, hjS s hs, mul_assoc]
  have hAN₁ : A ≤ N₁ := fun a ha => ⟨sympProd_le hS₀N hset.le ha, hAi a ha, hAj a ha⟩
  have hself : ∀ x ∈ N₁, (∀ a ∈ A, a * x = x * a) → x ∈ A := fun x hx hxa =>
    nm_selfCentralizing hset hsq h2 hS₀N hS₀Z hmax hn hiN hiS hjS hi2 hij hx hxa
  have hgood : ∀ a ∈ A, ∃ z ∈ Z, (z * a) ^ 2 = 1 := by
    rintro _ ⟨s, hs, z, hz, rfl⟩
    refine ⟨z⁻¹, Z.inv_mem hz, ?_⟩
    rw [← mul_assoc, ← hset.central z⁻¹ (Z.inv_mem hz) s, mul_assoc, inv_mul_cancel, mul_one]
    exact hset.pow_eq_one_of_inf_eq_bot hS₀N hS₀Z hs
  obtain ⟨S, hSN₁, hSA, hcard⟩ := symp_two_exists_complement hset₁ hsq hZA hAN₁ hAab hself hgood
  have hSZ : S ⊓ Z = ⊥ := eq_bot_iff.mpr fun x hx => by
    rw [← hSA]
    exact ⟨hx.1, hZA hx.2⟩
  -- the vector `w`
  obtain ⟨u, ε, w, hw0, hε0, hwS, huw, hui, hux, hjw⟩ := nm_exists_eigen hp
    (fun s hs t ht => hset.comm_of_inf_eq_bot hS₀N hS₀Z hs ht)
    (fun s hs => hset.pow_eq_one_of_inf_eq_bot hS₀N hS₀Z hs) hi2 hj2 hij hiS hjS
  have hAw : ∀ a ∈ A, ∃ c : F, c ≠ 0 ∧ a w = c • w := by
    rintro _ ⟨s, hs, z, hz, rfl⟩
    obtain ⟨c, hc⟩ := hwS s hs
    obtain ⟨d, hd⟩ := hz
    have hdc : d * c ≠ 0 := by
      intro h0
      have : (s * z) w = 0 := by
        change s (z w) = 0
        rw [hd, map_smul, hc, smul_smul, h0, zero_smul]
      exact hw0 ((s * z).injective (this.trans (map_zero _).symm))
    refine ⟨d * c, hdc, ?_⟩
    change s (z w) = _
    rw [hd, map_smul, hc, smul_smul]
  -- `D₁ = {a ∈ A | a w = w}`
  let D₁ : Subgroup (V ≃ₗ[F] V) :=
    { carrier := {d | d ∈ A ∧ d w = w}
      mul_mem' := by
        rintro x y ⟨hx, hxw⟩ ⟨hy, hyw⟩
        refine ⟨A.mul_mem hx hy, ?_⟩
        change x (y w) = w
        rw [hyw, hxw]
      one_mem' := ⟨A.one_mem, rfl⟩
      inv_mem' := by
        rintro x ⟨hx, hxw⟩
        refine ⟨A.inv_mem hx, ?_⟩
        change x.symm w = w
        rw [LinearEquiv.symm_apply_eq]
        exact hxw.symm }
  have hmemD : ∀ d, d ∈ D₁ ↔ d ∈ A ∧ d w = w := fun d => Iff.rfl
  have hAZD : ∀ a ∈ A, ∃ z ∈ Z, ∃ d ∈ D₁, a = z * d := by
    intro a ha
    obtain ⟨c, hc0, hc⟩ := hAw a ha
    refine ⟨symp_smulEquiv c hc0, symp_smulEquiv_mem hc0, (symp_smulEquiv c hc0)⁻¹ * a,
      (hmemD _).mpr ⟨A.mul_mem (hZA (Z.inv_mem (symp_smulEquiv_mem hc0))) ha, ?_⟩, by group⟩
    change (symp_smulEquiv c hc0).symm (a w) = w
    rw [LinearEquiv.symm_apply_eq, hc, symp_smulEquiv_apply]
  refine ⟨D₁, S, i, j, w, ⟨hiN, hjN, hi2, hj2, hij, fun d hd => sympProd_le hS₀N hset.le hd.1,
    fun s hs => (hSN₁ hs).1, fun d hd => hAi d hd.1, fun d hd => hAj d hd.1,
    fun s hs => (hSN₁ hs).2.1, fun s hs => (hSN₁ hs).2.2,
    fun d hd d' hd' => hAab d hd.1 d' hd'.1,
    fun s hs t ht => hset₁.comm_of_inf_eq_bot hSN₁ hSZ hs ht,
    fun s hs => hset₁.pow_eq_one_of_inf_eq_bot hSN₁ hSZ hs, fun d hd => hd.2, hw0, ?_, ?_,
    hjw, u, ε, hε0, fun d hd v => hux d (hAi d hd.1) (hAj d hd.1) v,
    fun s hs v => hux s (hSN₁ hs).2.1 (hSN₁ hs).2.2 v, huw, ?_⟩⟩
  · -- the decomposition `n = s z d q`
    intro n hn'
    obtain ⟨q, hq, hp⟩ := nm_exists_decomp hset h2 hiN hjN hij hn'
    obtain ⟨s, hs, a, ha, hsa⟩ := symp_exists_mul_of_card hSN₁ hAN₁ hSA hcard hp
    obtain ⟨z, hz, d, hd, rfl⟩ := hAZD a ha
    refine ⟨s, hs, z, hz, d, hd, q, hq, ?_⟩
    calc n = n * q⁻¹ * q := by group
      _ = s * z * d * q := by rw [hsa]; group
  · -- the pairing
    intro s hs hsD
    have hsA : s ∈ A := hself s (hSN₁ hs) fun a ha => by
      obtain ⟨z, hz, d, hd, rfl⟩ := hAZD a ha
      rw [mul_assoc, hsD d hd, ← mul_assoc, ← hset.central z hz s, mul_assoc]
    have : s ∈ S ⊓ A := ⟨hs, hsA⟩
    rwa [hSA, Subgroup.mem_bot] at this
  · rw [hui, huw, map_smul]

end Data

end ShortestVectorLIP.HM16
