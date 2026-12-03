import Mathlib

/-!
# Counting distinguishing colourings (M5, workstream WS4)

For a finite group `Γ` acting on a finite set `X`, a colouring `c : X → Fin 4` fixed by `g`
is constant on the cycles of `g` (the orbits of `⟨g⟩`), so at most `4^{cyc(g)}` colourings are
fixed by `g` (`cnt_card_fixed_le`). Each cycle that is not a fixed point has at least two
points, so `2 cyc(g) ≤ |X| + |C_X(g)|` (`cnt_two_mul_cycles_le`). Hence, if every `g ≠ 1` has
at most `m` cycles and `|Γ| 4^m ≤ 4^{|X|}`, some colouring is fixed by no `g ≠ 1`
(`cnt_exists_distinguishing`): the union of the fixed sets has fewer than `4^{|X|}` elements.
This is the counting behind the distinguishing colourings of primitive solvable groups
(Gluck's method, as in [Ser96, proof of Theorem 1.2] and [MW93, §5]).

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Theorem 1.2).
* [MW93] O. Manz and T. R. Wolf, *Representations of Solvable Groups*, LMS Lecture Note Series
  185, Cambridge University Press, 1993 (§5).
-/

namespace ShortestVectorLIP.HM16

open MulAction

section Count

variable {Γ : Type*} (X : Type*) [Group Γ] [MulAction Γ X]

/-- The number of cycles of `g` on `X` (orbits of `⟨g⟩`, fixed points included). -/
noncomputable def cntCycles (g : Γ) : ℕ :=
  Nat.card (orbitRel.Quotient (Subgroup.zpowers g) X)

variable {X}

/-- A colouring fixed by `g` is fixed by every power of `g`. -/
theorem cnt_zpow_invariant {α : Type*} {c : X → α} {g : Γ} (hc : ∀ x, c (g • x) = c x)
    (n : ℤ) (x : X) : c ((g ^ n) • x) = c x := by
  induction n using Int.induction_on generalizing x with
  | zero => rw [zpow_zero, one_smul]
  | succ n ih => rw [zpow_add_one, mul_smul, ih, hc]
  | pred n ih =>
    rw [zpow_sub_one, mul_smul, ih]
    have := hc (g⁻¹ • x)
    rwa [smul_inv_smul, eq_comm] at this

/-- **At most `4^{cyc(g)}` colourings are fixed by `g`.** -/
theorem cnt_card_fixed_le [Finite X] (g : Γ) :
    Nat.card {c : X → Fin 4 // ∀ x, c (g • x) = c x} ≤ 4 ^ cntCycles X g := by
  let Q := orbitRel.Quotient (Subgroup.zpowers g) X
  let φ : {c : X → Fin 4 // ∀ x, c (g • x) = c x} → (Q → Fin 4) := fun c q => c.1 q.out
  have hinj : Function.Injective φ := by
    intro c₁ c₂ h
    refine Subtype.ext (funext fun x => ?_)
    have hq := congrFun h (Quotient.mk (orbitRel (Subgroup.zpowers g) X) x)
    have hout : (Quotient.mk (orbitRel (Subgroup.zpowers g) X) x).out ∈
        orbit (Subgroup.zpowers g) x := Quotient.mk_out (s := orbitRel _ X) x
    obtain ⟨⟨h, hh⟩, hhx⟩ := hout
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have e₁ := cnt_zpow_invariant c₁.2 n x
    have e₂ := cnt_zpow_invariant c₂.2 n x
    change c₁.1 _ = c₂.1 _ at hq
    rw [← hhx] at hq
    change c₁.1 ((g ^ n) • x) = c₂.1 ((g ^ n) • x) at hq
    rw [e₁, e₂] at hq
    exact hq
  calc Nat.card {c : X → Fin 4 // ∀ x, c (g • x) = c x} ≤ Nat.card (Q → Fin 4) :=
        Nat.card_le_card_of_injective φ hinj
    _ = 4 ^ cntCycles X g := by rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

/-- **Cycles versus fixed points**: `2 cyc(g) ≤ |X| + |C_X(g)|`. -/
theorem cnt_two_mul_cycles_le [Finite X] (g : Γ) :
    2 * cntCycles X g ≤ Nat.card X + Nat.card (fixedBy X g) := by
  classical
  let H := Subgroup.zpowers g
  let Q := orbitRel.Quotient H X
  have := Fintype.ofFinite X
  have : Fintype Q := Fintype.ofFinite Q
  let o : Q → ℕ := fun q => Nat.card (orbit H q.out)
  have hX : Nat.card X = ∑ q, o q := by
    rw [Nat.card_congr (selfEquivSigmaOrbits H X), Nat.card_sigma]
  have ho1 : ∀ q, 1 ≤ o q := fun q =>
    Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨_, mem_orbit_self q.out⟩, inferInstance⟩)
  let S := Finset.univ.filter fun q : Q => o q = 1
  have hfix : ∀ q ∈ S, q.out ∈ fixedBy X g := by
    intro q hq
    have h1 : o q = 1 := (Finset.mem_filter.mp hq).2
    obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp h1
    have hgo : g • q.out ∈ orbit H q.out := ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩
    have e1 := ha ⟨_, hgo⟩
    have e2 := ha ⟨_, mem_orbit_self q.out⟩
    exact congrArg Subtype.val (e1.trans e2.symm)
  have hS : S.card ≤ Nat.card (fixedBy X g) := by
    rw [Nat.card_eq_card_toFinset]
    refine Finset.card_le_card_of_injOn (fun q => q.out) (fun q hq => ?_) ?_
    · exact Finset.mem_coe.mpr (Set.mem_toFinset.mpr (hfix q (Finset.mem_coe.mp hq)))
    · intro q₁ _ q₂ _ h
      exact Quotient.out_injective h
  have hsum : ∑ q : Q, (2 : ℕ) ≤ ∑ q : Q, (o q + if o q = 1 then 1 else 0) := by
    refine Finset.sum_le_sum fun q _ => ?_
    have := ho1 q
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← hX, Finset.sum_boole] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_id] at hsum
  have hQ : cntCycles X g = Fintype.card Q := Nat.card_eq_fintype_card
  rw [hQ, mul_comm]
  exact hsum.trans (Nat.add_le_add_left hS _)

/-- **Counting** (Gluck's method): if every `g ≠ 1` has at most `m` cycles and
`|Γ| 4^m ≤ 4^{|X|}`, then some colouring `X → Fin 4` is fixed only by the identity. -/
theorem cnt_exists_distinguishing [Finite Γ] [Finite X] (m : ℕ)
    (hcyc : ∀ g : Γ, g ≠ 1 → cntCycles X g ≤ m) (hlt : Nat.card Γ * 4 ^ m ≤ 4 ^ Nat.card X) :
    ∃ c : X → Fin 4, ∀ g : Γ, (∀ x, c (g • x) = c x) → g = 1 := by
  classical
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite X
  by_contra hno
  push Not at hno
  let T : Γ → Finset (X → Fin 4) := fun g => Finset.univ.filter fun c => ∀ x, c (g • x) = c x
  have hcover : (Finset.univ : Finset (X → Fin 4)) ⊆
      (Finset.univ.filter fun g : Γ => g ≠ 1).biUnion T := by
    intro c _
    obtain ⟨g, hg, hg1⟩ := hno c
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
  have hT : ∀ g : Γ, g ≠ 1 → (T g).card ≤ 4 ^ m := by
    intro g hg
    have h1 : (T g).card = Nat.card {c : X → Fin 4 // ∀ x, c (g • x) = c x} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    exact (cnt_card_fixed_le g).trans (Nat.pow_le_pow_right (by norm_num) (hcyc g hg))
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ∑ g ∈ Finset.univ.filter (fun g : Γ => g ≠ 1), (T g).card ≤
      ∑ g ∈ Finset.univ.filter (fun g : Γ => g ≠ 1), 4 ^ m :=
    Finset.sum_le_sum fun g hg => hT g (Finset.mem_filter.mp hg).2
  have hcardF : (Finset.univ.filter fun g : Γ => g ≠ 1).card = Fintype.card Γ - 1 := by
    rw [Finset.filter_ne' Finset.univ (1 : Γ), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [Finset.sum_const, smul_eq_mul, hcardF] at h2
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
  have h3 := h1.trans h2
  have hpos : 0 < 4 ^ m := by positivity
  have hG : 1 ≤ Fintype.card Γ := Fintype.card_pos
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlt
  have : (Fintype.card Γ - 1) * 4 ^ m < Fintype.card Γ * 4 ^ m :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  omega

end Count

end ShortestVectorLIP.HM16
