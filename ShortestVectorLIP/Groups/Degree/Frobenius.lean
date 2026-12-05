import ShortestVectorLIP.Groups.Degree.PrimeOrder
import ShortestVectorLIP.Groups.Degree.Center

/-!
# The affine Frobenius lemma (M10 data plan, toolkit T7)

Covers whose center contains the local prime (`docs/notes/M10-data-plan.md`, §2, item T7; used
with `2³:7` for the covers of `U₆(2)`, `O₇(3)`, `O⁺₈(2)` with even center, §5).

**Statement** (`le_finrank_of_affineFrobenius`). Let `π : L → X` be a surjective homomorphism of
finite groups with central kernel, and `ρ` a faithful irreducible representation of `L` over an
algebraically closed field of characteristic zero. Let `E ≤ X` be elementary abelian of order
`r ^ k`, `r` prime, `k` odd, and let `h ∈ X` with `h ^ s = 1`, `s` prime, normalize `E`, act on
`E` irreducibly (the only `h`-invariant subgroups of `E` are `⊥` and `E`) and without nontrivial
fixed points. Then `s ≤ dim W`.

**Proof.** (i) `Ē = π⁻¹(E)` is abelian: commutators of `Ē` are central, so act as scalars
`B a b`; `B` is a bimultiplicative alternating pairing with values `r`-th roots of unity. The
image in `E` of the centralizer of `Ē` in `Ē` is `h`-invariant, so it is `E` (then `Ē` is
abelian) or trivial; in the second case `B` is nondegenerate modulo `ker π`, so
`|E| = [Ē : ker π]` is an even power of `r` (`exists_natCard_quotient_eq_pow_two_mul`, the
hyperbolic-pair induction), contradicting `k` odd. (ii) A lift `h̃` of `h` normalizes the abelian
group `Ē`, `h̃ ^ s` is central, and `h̃` does not centralize `Ē`; a weight `χ` of `Ē` with
`χ (h̃ a₀ h̃⁻¹ a₀⁻¹) ≠ 1` has `s` distinct conjugates under `⟨h̃⟩` (`s` prime), so `s ≤ dim W`
by the weight-orbit lemma (`le_finrank_of_conj_ne_of_pow_commute`).

The plan's proof uses the affine structure of the weights over the central character; the
argument here needs neither that nor the uniqueness of the fixed weight.

## Main results

* `exists_natCard_quotient_eq_pow_two_mul`: a bimultiplicative alternating pairing with values
  `r`-th roots of unity, nondegenerate modulo `N`, has `[H : N]` an even power of `r`.
* `le_finrank_of_conj_ne_of_pow_commute`: the orbit bound (ii).
* `le_finrank_of_affineFrobenius`: **the affine Frobenius lemma**.
* `eq_bot_or_eq_of_orderOf_eq`, `le_finrank_of_affineFrobenius_of_orderOf`: irreducibility follows
  from `orderOf (r : ZMod s) = k` (and `h ^ s = 1`, no fixed points), so for `2³:7` the
  hypotheses are decidable.

## References

* `docs/notes/M10-data-plan.md`, §2 (T7), §5.
-/

namespace ShortestVectorLIP.Degree

open Module
open scoped commutatorElement

universe u

/-! ## Nondegenerate alternating pairings -/

section Parity

variable {K : Type*} [Field K]

/-- **Nondegenerate alternating pairings have square index.** Let `B : H → H → K` (`H` a finite
group, `K` a field) be multiplicative in the first argument, skew (`B a b * B b a = 1`),
alternating (`B a a = 1`), with values `r`-th roots of unity (`r` prime), and nondegenerate
modulo `N` (`a ∈ N ↔ ∀ b, B a b = 1`). Then `[H : N] = r ^ (2 * m)` for some `m`. (Induction:
a hyperbolic pair `a, b` with `B a b ≠ 1` splits off a factor `r ^ 2`.) -/
theorem exists_natCard_quotient_eq_pow_two_mul {r : ℕ} [hr : Fact r.Prime] :
    ∀ (n : ℕ) {H : Type u} [Group H] [Finite H] (N : Subgroup H) (B : H → H → K),
      Nat.card (H ⧸ N) = n →
      (∀ a a' b, B (a * a') b = B a b * B a' b) → (∀ a b, B a b * B b a = 1) →
      (∀ a, B a a = 1) → (∀ a b, B a b ^ r = 1) → (∀ a, a ∈ N ↔ ∀ b, B a b = 1) →
      ∃ m, n = r ^ (2 * m) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ N B hn hmul hskew halt hpow hN
  have hr0 : r ≠ 0 := hr.out.ne_zero
  have hne0 : ∀ a b, B a b ≠ 0 := fun a b h0 => by
    have h1 := hpow a b
    rw [h0, zero_pow hr0] at h1
    exact zero_ne_one h1
  have hinvB : ∀ a x, B a x = (B x a)⁻¹ := fun a x => eq_inv_of_mul_eq_one_left (hskew a x)
  have hone : ∀ x, B 1 x = 1 := fun x => by
    have h1 := hmul 1 1 x
    rw [one_mul] at h1
    exact (mul_eq_left₀ (hne0 1 x)).mp h1.symm
  have hone' : ∀ x, B x 1 = 1 := fun x => by rw [hinvB, hone, inv_one]
  have hmulr : ∀ a x y, B a (x * y) = B a x * B a y := fun a x y => by
    rw [hinvB, hmul, mul_inv, ← hinvB, ← hinvB]
  have hpowr : ∀ a x (i : ℕ), B a (x ^ i) = B a x ^ i := fun a x i => by
    induction i with
    | zero => rw [pow_zero, pow_zero, hone']
    | succ i ihi => rw [pow_succ, hmulr, ihi, pow_succ]
  have hinvr : ∀ a x, B a x⁻¹ = (B a x)⁻¹ := fun a x => by
    have h1 := hmulr a x x⁻¹
    rw [mul_inv_cancel, hone'] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  by_cases htop : ∀ a, a ∈ N
  · have hNtop : N = ⊤ := eq_top_iff.mpr fun a _ => htop a
    refine ⟨0, ?_⟩
    rw [← hn, ← Subgroup.index_eq_card, hNtop, Subgroup.index_top, mul_zero, pow_zero]
  push Not at htop
  obtain ⟨a, ha⟩ := htop
  rw [hN] at ha
  push Not at ha
  obtain ⟨b, hab⟩ := ha
  have hζ : IsPrimitiveRoot (B a b) r :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (hpow a b) hab)
  have hη : IsPrimitiveRoot (B b a) r := by
    rw [hinvB b a]
    exact hζ.inv
  -- the subgroup `P = {a, b}^⊥`
  let P : Subgroup H :=
    { carrier := {c | B a c = 1 ∧ B b c = 1}
      mul_mem' := fun {c c'} hc hc' =>
        ⟨by rw [hmulr, hc.1, hc'.1, one_mul], by rw [hmulr, hc.2, hc'.2, one_mul]⟩
      one_mem' := ⟨hone' a, hone' b⟩
      inv_mem' := fun {c} hc =>
        ⟨by rw [hinvr, hc.1, inv_one], by rw [hinvr, hc.2, inv_one]⟩ }
  have hmemP : ∀ c, c ∈ P ↔ B a c = 1 ∧ B b c = 1 := fun c => Iff.rfl
  have hNP : N ≤ P := fun c hc => by
    rw [hN] at hc
    exact ⟨by rw [hinvB, hc a, inv_one], by rw [hinvB, hc b, inv_one]⟩
  -- `P` has index `r ^ 2`
  let Φ : H →* Kˣ × Kˣ :=
    { toFun := fun c => (Units.mk0 (B a c) (hne0 a c), Units.mk0 (B b c) (hne0 b c))
      map_one' := by
        refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> simp [hone']
      map_mul' := fun c c' => by
        refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> simp [hmulr] }
  have hΦ : ∀ c, ((Φ c).1 : K) = B a c ∧ ((Φ c).2 : K) = B b c := fun c => ⟨rfl, rfl⟩
  have hker : Φ.ker = P := by
    ext c
    rw [MonoidHom.mem_ker, hmemP, Prod.ext_iff, Units.ext_iff, Units.ext_iff]
    exact Iff.rfl
  have hrange : Nat.card Φ.range = r ^ 2 := by
    apply le_antisymm
    · let ι : Φ.range → rootsOfUnity r K × rootsOfUnity r K := fun x =>
        (⟨(x : Kˣ × Kˣ).1, by
          obtain ⟨c, hc⟩ := x.2
          rw [mem_rootsOfUnity, ← hc]
          exact Units.ext (by rw [Units.val_pow_eq_pow_val, (hΦ c).1, hpow, Units.val_one])⟩,
        ⟨(x : Kˣ × Kˣ).2, by
          obtain ⟨c, hc⟩ := x.2
          rw [mem_rootsOfUnity, ← hc]
          exact Units.ext (by rw [Units.val_pow_eq_pow_val, (hΦ c).2, hpow, Units.val_one])⟩)
      have hι : Function.Injective ι := by
        intro x y hxy
        have h1 := congrArg (fun p => ((p.1 : Kˣ), (p.2 : Kˣ))) hxy
        exact Subtype.ext (Prod.ext (Prod.ext_iff.mp h1).1 (Prod.ext_iff.mp h1).2)
      have : NeZero r := ⟨hr0⟩
      calc Nat.card Φ.range ≤ Nat.card (rootsOfUnity r K × rootsOfUnity r K) :=
            Nat.card_le_card_of_injective ι hι
        _ = Nat.card (rootsOfUnity r K) * Nat.card (rootsOfUnity r K) := Nat.card_prod _ _
        _ ≤ r * r := Nat.mul_le_mul (card_rootsOfUnity K r) (card_rootsOfUnity K r)
        _ = r ^ 2 := (sq r).symm
    · let κ : Fin r × Fin r → Φ.range := fun p =>
        ⟨Φ (b ^ (p.1 : ℕ) * a ^ (p.2 : ℕ)), ⟨_, rfl⟩⟩
      have hκ : Function.Injective κ := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ hij
        have h1 := congrArg (fun x : Φ.range => ((x : Kˣ × Kˣ).1 : K)) hij
        have h2 := congrArg (fun x : Φ.range => ((x : Kˣ × Kˣ).2 : K)) hij
        simp only [κ, (hΦ _).1, (hΦ _).2, hmulr, hpowr, halt, one_pow, mul_one, one_mul] at h1 h2
        exact Prod.ext (Fin.ext (hζ.pow_inj i.2 i'.2 h1)) (Fin.ext (hη.pow_inj j.2 j'.2 h2))
      have : Finite Φ.range := Finite.of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
      calc r ^ 2 = Nat.card (Fin r × Fin r) := by rw [Nat.card_prod, Nat.card_fin, sq]
        _ ≤ Nat.card Φ.range := Nat.card_le_card_of_injective κ hκ
  have hidxP : P.index = r ^ 2 := by rw [← hker, Subgroup.index_ker, hrange]
  -- every element is a product of an element of `⟨a, b⟩` and an element of `P`
  have hdecomp : ∀ e, ∃ p, p⁻¹ * e ∈ P ∧ ∀ c ∈ P, B c p = 1 := by
    intro e
    have : NeZero r := ⟨hr0⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (hpow a e)
    obtain ⟨j, -, hj⟩ := hη.eq_pow_of_pow_eq_one (hpow b e)
    refine ⟨b ^ i * a ^ j, ⟨?_, ?_⟩, fun c hc => ?_⟩
    · rw [hmulr, hinvr, hmulr, hpowr, hpowr, halt, one_pow, mul_one, hi, inv_mul_cancel₀
        (hne0 a e)]
    · rw [hmulr, hinvr, hmulr, hpowr, hpowr, halt, one_pow, one_mul, hj, inv_mul_cancel₀
        (hne0 b e)]
    · rw [hmulr, hpowr, hpowr, hinvB c b, hinvB c a, hc.1, hc.2, inv_one, one_pow, one_pow,
        mul_one]
  -- the recursive call on `P`
  have hcardP : Nat.card (P ⧸ N.subgroupOf P) * r ^ 2 = n := by
    rw [← hn, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card, ← hidxP]
    exact Subgroup.relIndex_mul_index hNP
  have hnpos : 0 < n := by
    rw [← hn, ← Subgroup.index_eq_card]
    exact Subgroup.index_pos
  have hlt : Nat.card (P ⧸ N.subgroupOf P) < n := by
    have hr2 : 1 < r ^ 2 := Nat.one_lt_pow two_ne_zero hr.out.one_lt
    rw [← hcardP]
    exact lt_mul_of_one_lt_right (Nat.pos_of_mul_pos_right (hcardP ▸ hnpos)) hr2
  obtain ⟨m, hm⟩ := ih _ hlt (H := P) (N.subgroupOf P) (fun c d => B c d) rfl
    (fun c c' d => hmul c c' d) (fun c d => hskew c d) (fun c => halt c)
    (fun c d => hpow c d) (fun c => by
      rw [Subgroup.mem_subgroupOf, hN]
      constructor
      · intro hc d
        exact hc d
      · intro hc e
        obtain ⟨p, hp, hcp⟩ := hdecomp e
        have h1 := hc ⟨p⁻¹ * e, hp⟩
        rw [show e = p * (p⁻¹ * e) by group, hmulr, hcp c c.2, one_mul]
        exact h1)
  refine ⟨m + 1, ?_⟩
  rw [← hcardP, hm, mul_add, mul_one, pow_add]

end Parity

/-! ## The orbit bound -/

section Orbit

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L : Type*} [Group L]

/-- **The orbit bound** (step (ii) of the affine Frobenius lemma). Let `A ≤ L` be abelian
(`L` finite, `ρ` faithful), `h` normalize `A` with `h ^ s` (`s` prime) centralizing `A`, and
let `h` not centralize `A` (`h * a₀ * h⁻¹ ≠ a₀`). Then `s ≤ dim W`. -/
theorem le_finrank_of_conj_ne_of_pow_commute [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] [Finite L] (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    (A : Subgroup L) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {h : L}
    (hh : ∀ a ∈ A, h * a * h⁻¹ ∈ A) {s : ℕ} [hs : Fact s.Prime]
    (hhs : ∀ a ∈ A, h ^ s * a = a * h ^ s) {a₀ : L} (ha₀ : a₀ ∈ A)
    (hha₀ : h * a₀ * h⁻¹ ≠ a₀) : s ≤ finrank K W := by
  have hc₀ : h * a₀ * h⁻¹ * a₀⁻¹ ∈ A := A.mul_mem (hh a₀ ha₀) (A.inv_mem ha₀)
  have hρc₀ : ρ (h * a₀ * h⁻¹ * a₀⁻¹) ≠ 1 := fun h1 =>
    hha₀ (mul_inv_eq_one.mp (hρ (h1.trans (map_one ρ).symm)))
  obtain ⟨χ, v, hv0, hv, hχ⟩ := exists_weight_ne_one ρ (U := (A : Set L)) hA
    (fun u _ => isOfFinOrder_of_finite u) hc₀ hρc₀
  have hv' : ∀ u ∈ A, ρ u v = χ u • v := hv
  have hmul : ∀ a ∈ A, ∀ b ∈ A, χ (a * b) = χ a * χ b := fun a ha b hb =>
    weight_mul ρ hv0 (hv' a ha) (hv' b hb) (hv' _ (A.mul_mem ha hb))
  have hinv : ∀ a ∈ A, χ a * χ a⁻¹ = 1 := fun a ha => by
    rw [← hmul a ha _ (A.inv_mem ha), mul_inv_cancel]
    exact weight_one ρ hv0 (hv' 1 A.one_mem)
  -- `χ` is not invariant under conjugation by `h`
  have hnot : ¬ ∀ y ∈ A, χ (h * y * h⁻¹) = χ y := by
    intro hall
    apply hχ
    rw [hmul _ (hh a₀ ha₀) _ (A.inv_mem ha₀), hall a₀ ha₀, hinv a₀ ha₀]
  -- invariance under `h ^ m` with `0 < m < s` would give invariance under `h`
  have key : ∀ m : ℕ, 0 < m → m < s → (∀ y ∈ A, χ (h ^ m * y * (h ^ m)⁻¹) = χ y) → False := by
    intro m hm0 hms hm
    have hiter : ∀ t : ℕ, ∀ y ∈ A, χ (h ^ (m * t) * y * (h ^ (m * t))⁻¹) = χ y := by
      intro t
      induction t with
      | zero => intro y _; simp
      | succ t ih =>
        intro y hy
        rw [show h ^ (m * (t + 1)) * y * (h ^ (m * (t + 1)))⁻¹ =
            h ^ m * (h ^ (m * t) * y * (h ^ (m * t))⁻¹) * (h ^ m)⁻¹ by
          rw [mul_add, mul_one, pow_add]; group,
          hm _ (conj_pow_mem_of_forall_conj_mem hh (m * t) hy), ih y hy]
    have hmz : (m : ZMod s) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hm0 hms
    set w := ((m : ZMod s)⁻¹).val with hw
    have hwm : (m * w) % s = 1 := by
      have h1 : ((m * w : ℕ) : ZMod s) = 1 := by
        push_cast
        rw [hw, ZMod.natCast_zmod_val, mul_inv_cancel₀ hmz]
      rw [← ZMod.val_natCast, h1, ZMod.val_one]
    have hdecomp : m * w = s * (m * w / s) + 1 := by
      have := Nat.div_add_mod (m * w) s
      rw [hwm] at this
      exact this.symm
    apply hnot
    intro y hy
    have hcomm : ∀ t : ℕ, h ^ (s * t) * y = y * h ^ (s * t) := fun t => by
      rw [pow_mul]
      exact ((Commute.pow_left (hhs y hy) t) : Commute ((h ^ s) ^ t) y).eq
    have e : h ^ (m * w) * y * (h ^ (m * w))⁻¹ = h * y * h⁻¹ := by
      rw [hdecomp, pow_add, pow_one]
      calc h ^ (s * (m * w / s)) * h * y * (h ^ (s * (m * w / s)) * h)⁻¹
          = h * (h ^ (s * (m * w / s)) * y) * h⁻¹ * (h ^ (s * (m * w / s)))⁻¹ := by group
        _ = h * (y * h ^ (s * (m * w / s))) * h⁻¹ * (h ^ (s * (m * w / s)))⁻¹ := by
          rw [hcomm]
        _ = h * y * h⁻¹ := by group
    rw [← e, hiter w y hy]
  have hcard := card_le_finrank_of_conj_weight ρ hv0 hv (ι := Fin s)
    (fun j => (h ^ (j : ℕ))⁻¹)
    (fun j u hu => by rw [inv_inv]; exact conj_pow_mem_of_forall_conj_mem hh j hu) ?_
  · simpa using hcard
  intro i j hij
  simp only [inv_inv] at hij
  by_contra hne
  have hcase : ∀ i j : Fin s, (i : ℕ) < j →
      (∀ u ∈ A, χ (h ^ (i : ℕ) * u * (h ^ (i : ℕ))⁻¹) = χ (h ^ (j : ℕ) * u * (h ^ (j : ℕ))⁻¹)) →
      False := by
    intro i j hij' hχij
    obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + i := ⟨j - i, by omega⟩
    refine key m (by omega) (by omega) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := exists_conj_eq_of_forall_conj_mem (h := h ^ (i : ℕ))
      (fun x hx => conj_pow_mem_of_forall_conj_mem hh i hx) hy
    rw [hχij x hx, hm]
    congr 1
    rw [pow_add]
    group
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
  · exact hcase i j h1 hij
  · exact hcase j i h1 fun u hu => (hij u hu).symm

end Orbit

/-! ## The affine Frobenius lemma -/

section Main

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L X : Type*} [Group L]
  [Group X]

/-- **The affine Frobenius lemma** (toolkit T7). Let `π : L → X` be a surjective homomorphism of
finite groups with central kernel and `ρ` a faithful irreducible representation of `L` over an
algebraically closed field of characteristic zero. Let `E ≤ X` be abelian of exponent `r`
(`r` prime) and order `r ^ k` with `k` odd, and let `h ∈ X` with `h ^ s = 1` (`s` prime)
normalize `E`, act irreducibly on `E` (every `h`-invariant subgroup of `E` is `⊥` or `E`) and
fix no nontrivial element of `E`. Then `s ≤ dim W`. -/
theorem le_finrank_of_affineFrobenius [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    [Finite L] {π : L →* X} (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) (hirr : HM16.IsIrreducibleLin ρ.range)
    (E : Subgroup X) (hE : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) {r k : ℕ} [hr : Fact r.Prime]
    (hEr : ∀ x ∈ E, x ^ r = 1) (hcard : Nat.card E = r ^ k) (hk : Odd k) {h : X}
    (hhE : ∀ x ∈ E, h * x * h⁻¹ ∈ E)
    (hirrE : ∀ F : Subgroup X, F ≤ E → (∀ x ∈ F, h * x * h⁻¹ ∈ F) → F = ⊥ ∨ F = E)
    (hfpf : ∀ x ∈ E, h * x = x * h → x = 1) {s : ℕ} [hs : Fact s.Prime] (hhs : h ^ s = 1) :
    s ≤ finrank K W := by
  classical
  set Ebar := E.comap π with hEbar
  obtain ⟨h', hh'⟩ := hπ h
  have hconjE : ∀ a ∈ Ebar, h' * a * h'⁻¹ ∈ Ebar := fun a ha => by
    change π (h' * a * h'⁻¹) ∈ E
    rw [map_mul, map_mul, map_inv, hh']
    exact hhE _ ha
  have hconjE' : ∀ a ∈ Ebar, h'⁻¹ * a * h' ∈ Ebar := fun a ha => by
    obtain ⟨x, hx, hxa⟩ := exists_conj_eq_of_forall_conj_mem hconjE ha
    rw [← hxa]
    convert hx using 1
    group
  have hcomm_ker : ∀ a ∈ Ebar, ∀ b ∈ Ebar, ⁅a, b⁆ ∈ π.ker := by
    intro a ha b hb
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hE _ ha _ hb
  -- step (i): `Ē` is abelian
  have hab : ∀ a ∈ Ebar, ∀ b ∈ Ebar, a * b = b * a := by
    let R : Subgroup L := Ebar ⊓ Subgroup.centralizer (Ebar : Set L)
    have hmemR : ∀ a, a ∈ R ↔ a ∈ Ebar ∧ ∀ b ∈ Ebar, b * a = a * b := fun a => by
      simp only [R, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    have hF := hirrE (R.map π)
      (by
        rintro _ ⟨a, ha, rfl⟩
        exact ((hmemR a).mp ha).1)
      (by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨h' * a * h'⁻¹, ?_, by rw [map_mul, map_mul, map_inv, hh']⟩
        rw [SetLike.mem_coe, hmemR] at ha ⊢
        refine ⟨hconjE a ha.1, fun b hb => ?_⟩
        have h1 := ha.2 _ (hconjE' b hb)
        calc b * (h' * a * h'⁻¹) = h' * ((h'⁻¹ * b * h') * a) * h'⁻¹ := by group
          _ = h' * (a * (h'⁻¹ * b * h')) * h'⁻¹ := by rw [h1]
          _ = h' * a * h'⁻¹ * b := by group)
    rcases hF with hF | hF
    · -- the image of the centralizer is trivial: the commutator pairing is nondegenerate
      exfalso
      have hR : ∀ a ∈ Ebar, (∀ b ∈ Ebar, b * a = a * b) → a ∈ π.ker := by
        intro a ha hcen
        have h1 : π a ∈ R.map π := ⟨a, (hmemR a).mpr ⟨ha, hcen⟩, rfl⟩
        rw [hF, Subgroup.mem_bot] at h1
        exact h1
      have hcen : ∀ a b : Ebar, ⁅(a : L), (b : L)⁆ ∈ Subgroup.center L := fun a b =>
        hker (hcomm_ker a a.2 b b.2)
      have hscal : ∀ a b : Ebar, ∃ c : K, ∀ v, ρ ⁅(a : L), (b : L)⁆ v = c • v := fun a b =>
        exists_smul_of_mem_center ρ hirr (hcen a b)
      choose B hB using hscal
      have : Nontrivial W := hirr.1
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
      have huniq : ∀ (g : L) (c c' : K), (∀ v, ρ g v = c • v) → (∀ v, ρ g v = c' • v) →
          c = c' := fun g c c' h1 h2 => smul_left_injective K hv₀ ((h1 v₀).symm.trans (h2 v₀))
      have hone_of : ∀ (g : L) (c : K), g = 1 → (∀ v, ρ g v = c • v) → c = 1 := by
        intro g c hg hc
        refine huniq g c 1 hc fun v => ?_
        rw [hg, map_one, one_smul]
        rfl
      have hP1 : ∀ a a' b : Ebar, B (a * a') b = B a b * B a' b := by
        intro a a' b
        have hc := Subgroup.mem_center_iff.mp (hcen a' b) (a : L)
        have e : ⁅((a * a' : Ebar) : L), (b : L)⁆ =
            ⁅(a' : L), (b : L)⁆ * ⁅(a : L), (b : L)⁆ := by
          rw [Subgroup.coe_mul]
          calc ⁅(a : L) * a', (b : L)⁆ =
              (a : L) * ⁅(a' : L), (b : L)⁆ * (a : L)⁻¹ * ⁅(a : L), (b : L)⁆ := by
                simp only [commutatorElement_def]
                group
            _ = ⁅(a' : L), (b : L)⁆ * ⁅(a : L), (b : L)⁆ := by rw [hc, mul_inv_cancel_right]
        refine huniq _ _ _ (hB (a * a') b) fun v => ?_
        rw [e, ← rep_apply_apply, hB a b, map_smul, hB a' b, smul_smul]
      have hP2 : ∀ a b : Ebar, B a b * B b a = 1 := by
        intro a b
        apply smul_left_injective K hv₀
        change (B a b * B b a) • v₀ = (1 : K) • v₀
        rw [← smul_smul, ← hB b a, ← map_smul, ← hB a b, rep_apply_apply,
          ← commutatorElement_inv, inv_mul_cancel, map_one, one_smul]
        rfl
      have hP3 : ∀ a : Ebar, B a a = 1 := fun a =>
        hone_of _ _ (commutatorElement_self _) (hB a a)
      have hcomm_of_ker : ∀ (a : L) (b : L), a ∈ π.ker → ⁅a, b⁆ = 1 := fun a b ha =>
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hker ha) b).symm
      have hP1pow : ∀ (a b : Ebar) (i : ℕ), B (a ^ i) b = B a b ^ i := by
        intro a b i
        induction i with
        | zero =>
          rw [pow_zero, pow_zero]
          exact hone_of _ _ (by rw [OneMemClass.coe_one, commutatorElement_one_left]) (hB 1 b)
        | succ i ih => rw [pow_succ, hP1, ih, pow_succ]
      have hP4 : ∀ a b : Ebar, B a b ^ r = 1 := by
        intro a b
        rw [← hP1pow]
        have hk' : ((a ^ r : Ebar) : L) ∈ π.ker := by
          rw [MonoidHom.mem_ker, Subgroup.coe_pow, map_pow]
          exact hEr _ a.2
        exact hone_of _ _ (hcomm_of_ker _ _ hk') (hB (a ^ r) b)
      set N := (π.comp Ebar.subtype).ker with hN
      have hP5 : ∀ a : Ebar, a ∈ N ↔ ∀ b, B a b = 1 := by
        intro a
        rw [hN, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
        constructor
        · intro ha b
          exact hone_of _ _ (hcomm_of_ker _ _ ha) (hB a b)
        · intro ha
          refine hR a a.2 fun b hb => ?_
          have h1 : ρ ⁅(a : L), b⁆ = 1 := LinearEquiv.ext fun v => by
            rw [hB a ⟨b, hb⟩, ha, one_smul]
            rfl
          have h2 := hρ (h1.trans (map_one ρ).symm)
          exact (commutatorElement_eq_one_iff_mul_comm.mp h2).symm
      obtain ⟨m, hm⟩ := exists_natCard_quotient_eq_pow_two_mul (K := K) (r := r) _ N B rfl hP1 hP2
        hP3 hP4 hP5
      have hidx : Nat.card (Ebar ⧸ N) = Nat.card E := by
        rw [← Subgroup.index_eq_card, hN, Subgroup.index_ker, MonoidHom.range_comp,
          Subgroup.range_subtype, hEbar, Subgroup.map_comap_eq_self_of_surjective hπ]
      rw [hidx, hcard] at hm
      have hkm := Nat.pow_right_injective hr.out.two_le hm
      obtain ⟨j, hj⟩ := hk
      omega
    · -- the centralizer maps onto `E`: `Ē` is abelian
      intro a ha b hb
      have h1 : π a ∈ R.map π := by
        rw [hF]
        exact ha
      obtain ⟨a', ha', ha'a⟩ := h1
      have hz : a'⁻¹ * a ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, ha'a, inv_mul_cancel]
      have hzc := Subgroup.mem_center_iff.mp (hker hz)
      rw [SetLike.mem_coe, hmemR] at ha'
      calc a * b = a' * (a'⁻¹ * a) * b := by group
        _ = a' * b * (a'⁻¹ * a) := by rw [mul_assoc a' (a'⁻¹ * a) b, ← hzc b, ← mul_assoc]
        _ = b * a' * (a'⁻¹ * a) := by rw [← ha'.2 b hb]
        _ = b * a := by group
  -- step (ii): the orbit bound for `Ē` and the lift `h'`
  have hhs' : ∀ a ∈ Ebar, h' ^ s * a = a * h' ^ s := by
    intro a _
    have hk' : h' ^ s ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow, hh', hhs]
    exact (Subgroup.mem_center_iff.mp (hker hk') a).symm
  obtain ⟨x, hxE, hx1⟩ : ∃ x ∈ E, x ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hbot : E = ⊥ := (Subgroup.eq_bot_iff_forall E).mpr hcon
    rw [hbot, Subgroup.card_bot] at hcard
    rcases Nat.pow_eq_one.mp hcard.symm with h1 | h1
    · exact hr.out.one_lt.ne' h1
    · rw [h1] at hk
      exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) hk
  obtain ⟨a₀, rfl⟩ := hπ x
  refine le_finrank_of_conj_ne_of_pow_commute ρ hρ Ebar hab hconjE hhs' (a₀ := a₀) hxE ?_
  intro heq
  apply hx1
  apply hfpf _ hxE
  have h1 := congrArg π heq
  rw [map_mul, map_mul, map_inv, hh'] at h1
  calc h * π a₀ = h * π a₀ * h⁻¹ * h := by group
    _ = π a₀ * h := by rw [h1]

/-- **Irreducibility from the order of `r` modulo `s`.** Let `E ≤ X` (finite) have order `r ^ k`
(`r` prime) and let `h` with `h ^ s = 1` (`s` prime) fix no nontrivial element of `E`. If `r` has
multiplicative order `k` modulo `s`, every `h`-invariant subgroup `F ≤ E` is `⊥` or `E`: the
nontrivial elements of `F` fall into `⟨h⟩`-orbits of size `s`
(`Equiv.Perm.card_fixedPoints_modEq`), so `|F| = r ^ j ≡ 1 [MOD s]` and `k ∣ j`. -/
theorem eq_bot_or_eq_of_orderOf_eq {X : Type*} [Group X] [Finite X] {E : Subgroup X}
    {r k : ℕ} [hr : Fact r.Prime] (hcard : Nat.card E = r ^ k) {h : X}
    (hfpf : ∀ x ∈ E, h * x = x * h → x = 1) {s : ℕ} [hs : Fact s.Prime] (hhs : h ^ s = 1)
    (hord : orderOf (r : ZMod s) = k) (F : Subgroup X) (hFE : F ≤ E)
    (hF : ∀ x ∈ F, h * x * h⁻¹ ∈ F) : F = ⊥ ∨ F = E := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨j, hjk, hj⟩ := (Nat.dvd_prime_pow hr.out).mp (hcard ▸ Subgroup.card_dvd_of_le hFE)
  let f : F → F := fun x => ⟨h * x * h⁻¹, hF x x.2⟩
  have hfn : ∀ (n : ℕ) (x : F), ((f^[n] x : F) : X) = h ^ n * x * (h ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      change h * ((f^[n] x : F) : X) * h⁻¹ = _
      rw [ih, pow_succ']
      group
  have hfs : f^[s ^ 1] = id := by
    funext x
    apply Subtype.ext
    rw [pow_one, hfn, hhs, inv_one, one_mul, mul_one]
    rfl
  have hfix : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨1, ?_⟩, ?_⟩
    · apply Subtype.ext
      change h * 1 * h⁻¹ = 1
      group
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      apply Subtype.ext
      have h1 : h * (x : X) * h⁻¹ = x := congrArg Subtype.val (show f x = x from hx)
      have h2 : h * (x : X) = x * h := by
        calc h * (x : X) = h * (x : X) * h⁻¹ * h := by group
          _ = x * h := by rw [h1]
      exact hfpf x (hFE x.2) h2
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := s) (n := 1) hfs
  rw [hfix, ← Nat.card_eq_fintype_card, hj] at hmod
  have h1 : (r : ZMod s) ^ j = 1 := by
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ s).mpr hmod
    push_cast at h2
    exact h2
  have hkj : k ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one h1
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · left
    apply Subgroup.eq_bot_of_card_eq
    rw [hj, hj0, pow_zero]
  · right
    have hjk' : j = k := le_antisymm hjk (Nat.le_of_dvd hj0 hkj)
    apply Subgroup.eq_of_le_of_card_ge hFE
    rw [hcard, hj, hjk']

/-- **The affine Frobenius lemma, order form** (toolkit T7): as `le_finrank_of_affineFrobenius`,
with the irreducibility of `h` on `E` replaced by `orderOf (r : ZMod s) = k` (for `2³:7`:
`orderOf (2 : ZMod 7) = 3`). -/
theorem le_finrank_of_affineFrobenius_of_orderOf [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] [Finite L] {π : L →* X} (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    (hirr : HM16.IsIrreducibleLin ρ.range) (E : Subgroup X)
    (hE : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) {r k : ℕ} [hr : Fact r.Prime]
    (hEr : ∀ x ∈ E, x ^ r = 1) (hcard : Nat.card E = r ^ k) (hk : Odd k) {h : X}
    (hhE : ∀ x ∈ E, h * x * h⁻¹ ∈ E) (hfpf : ∀ x ∈ E, h * x = x * h → x = 1) {s : ℕ}
    [hs : Fact s.Prime] (hhs : h ^ s = 1) (hord : orderOf (r : ZMod s) = k) :
    s ≤ finrank K W := by
  have : Finite X := Finite.of_surjective π hπ
  exact le_finrank_of_affineFrobenius hπ hker ρ hρ hirr E hE hEr hcard hk hhE
    (fun F hFE hF => eq_bot_or_eq_of_orderOf_eq hcard hfpf hhs hord F hFE hF) hfpf hhs

end Main

end ShortestVectorLIP.Degree
