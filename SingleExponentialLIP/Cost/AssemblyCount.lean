import SingleExponentialLIP.Shell.Quantile

/-!
# The call count of Lemma 18 (Eqs. (31) and (32))

The recursion of Lemma 18 splits the label space `E = E₁ ⊥ E₂` with `dim Eᵢ ≤ 2w/3` and, for each
of the `q = [G : H]` transversal elements `t`, makes one second call on `E₁` with all `M` points
and one first call on `E₂` for each pair of first-step pieces of equal size `s`. With `l_{t,s}`,
`r_{t,s}` the numbers of source and target pieces of size `s`, Eq. (31) gives
`Σ_s l_{t,s} r_{t,s} s² ≤ M²` (`sum_sq_of_eq_le`). The paper shows that the number `N(w, M)` of
invocations satisfies `N(w, M) ≤ 2^{cw} M²` for `c = 3(a + 2)` when `q ≤ 2^{aw}` uniformly.

This module proves that bound for abstract recursion trees (`AssemblyTree.size_le`). A node
records its label dimension `w` and point count `M`; validity (`AssemblyTree.Valid a`) requires
that nodes of label dimension at most one are leaves (the group has order at most two and is
enumerated), that every child has label dimension at most `2w/3` and at least one point, and
that the squared point counts of the children sum to at most `2 · 2^{aw} M²`: per transversal
element, `M²` for the second call and at most `M²` for the first calls by (31).
-/

namespace SingleExponentialLIP

open Finset

/-- **Eq. (31).** Pairing pieces of equal size: if the source pieces have sizes `x i` and the
target pieces sizes `y j`, the squared sizes of the equal-size pairs sum to at most
`(Σ x)(Σ y)`. -/
theorem sum_sq_of_eq_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (x : ι → ℕ) (y : κ → ℕ) :
    ∑ p ∈ (s ×ˢ t).filter (fun p => x p.1 = y p.2), x p.1 ^ 2 ≤
      (∑ i ∈ s, x i) * ∑ j ∈ t, y j := by
  calc ∑ p ∈ (s ×ˢ t).filter (fun p => x p.1 = y p.2), x p.1 ^ 2
      = ∑ p ∈ (s ×ˢ t).filter (fun p => x p.1 = y p.2), x p.1 * y p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2, sq]
    _ ≤ ∑ p ∈ s ×ˢ t, x p.1 * y p.2 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (∑ i ∈ s, x i) * ∑ j ∈ t, y j := by
        rw [Finset.sum_product, Finset.sum_mul_sum]

/-- A recursion tree of Lemma 18: each node records its label dimension `w` and point count
`M`. -/
inductive AssemblyTree
  | node (w M : ℕ) (children : List AssemblyTree)

namespace AssemblyTree

/-- The label dimension of the root. -/
def dim : AssemblyTree → ℕ
  | node w _ _ => w

/-- The point count of the root. -/
def points : AssemblyTree → ℕ
  | node _ M _ => M

mutual
/-- The number of invocations in a recursion tree, including its root. -/
def size : AssemblyTree → ℕ
  | node _ _ cs => 1 + sizeList cs

/-- The total number of invocations of a list of trees. -/
def sizeList : List AssemblyTree → ℕ
  | [] => 0
  | c :: cs => size c + sizeList cs
end

theorem sizeList_eq (cs : List AssemblyTree) : sizeList cs = (cs.map size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem size_node (w M : ℕ) (cs : List AssemblyTree) :
    (node w M cs).size = 1 + (cs.map size).sum := by
  rw [← sizeList_eq]
  rfl

/-- Validity of a recursion tree of Lemma 18 with index bound `q ≤ 2^{aw}`: nodes of label
dimension at most one are leaves; children have label dimension at most `2w/3` and at least one
point; and the squared point counts of the children sum to at most `2 · 2^{aw} M²` (one second
call with `M` points and first calls whose squared sizes sum to at most `M²` by (31), for each of
at most `2^{aw}` transversal elements). -/
inductive Valid (a : ℕ) : AssemblyTree → Prop
  | node {w M : ℕ} {cs : List AssemblyTree}
      (hleaf : w ≤ 1 → cs = [])
      (hdim : ∀ c ∈ cs, 3 * c.dim ≤ 2 * w)
      (hpos : ∀ c ∈ cs, 1 ≤ c.points)
      (hmass : (cs.map fun c => c.points ^ 2).sum ≤ 2 * 2 ^ (a * w) * M ^ 2)
      (hvalid : ∀ c ∈ cs, Valid a c) :
      Valid a (node w M cs)

/-- A sum over a list bounded termwise. -/
theorem sum_map_le_sum_map {cs : List AssemblyTree} {f g : AssemblyTree → ℕ}
    (h : ∀ c ∈ cs, f c ≤ g c) : (cs.map f).sum ≤ (cs.map g).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h c (List.mem_cons_self ..))
      (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem sum_map_mul_left (cs : List AssemblyTree) (k : ℕ) (f : AssemblyTree → ℕ) :
    (cs.map fun c => k * f c).sum = k * (cs.map f).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- **Lemma 18, call count.** A valid recursion tree with `M ≥ 1` points at the root and label
dimension `w` has at most `2^{cw} M²` invocations, where `c = 3(a + 2)`. -/
theorem size_le {a : ℕ} {t : AssemblyTree} (h : t.Valid a) (hM : 1 ≤ t.points) :
    t.size ≤ 2 ^ (3 * (a + 2) * t.dim) * t.points ^ 2 := by
  induction h with
  | @node w M cs hleaf hdim hpos hmass hvalid ih =>
    simp only [dim, points] at hM ⊢
    have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
    rw [size_node]
    rcases Nat.lt_or_ge w 2 with hw | hw
    · rw [hleaf (by omega)]
      simp only [List.map_nil, List.sum_nil, add_zero]
      calc 1 ≤ 1 * 1 := le_rfl
        _ ≤ 2 ^ (3 * (a + 2) * w) * M ^ 2 :=
          Nat.mul_le_mul (Nat.one_le_two_pow) hM2
    · -- every child is bounded by `2^{2(a+2)w}` times its squared size
      have hchild : ∀ c ∈ cs, c.size ≤ 2 ^ (2 * (a + 2) * w) * c.points ^ 2 := by
        intro c hc
        refine (ih c hc (hpos c hc)).trans (Nat.mul_le_mul_right _ ?_)
        apply Nat.pow_le_pow_right (by norm_num)
        have := hdim c hc
        nlinarith
      have hsum : (cs.map size).sum ≤ 2 ^ (2 * (a + 2) * w) * (2 * 2 ^ (a * w) * M ^ 2) := by
        calc (cs.map size).sum
            ≤ (cs.map fun c => 2 ^ (2 * (a + 2) * w) * c.points ^ 2).sum :=
              sum_map_le_sum_map hchild
          _ = 2 ^ (2 * (a + 2) * w) * (cs.map fun c => c.points ^ 2).sum :=
              sum_map_mul_left cs _ _
          _ ≤ 2 ^ (2 * (a + 2) * w) * (2 * 2 ^ (a * w) * M ^ 2) :=
              Nat.mul_le_mul_left _ hmass
      -- `1 + 2^{(3a+4)w+1} M² ≤ 2^{(3a+6)w} M²` for `w ≥ 2`
      have hexp : 2 ^ (2 * (a + 2) * w) * (2 * 2 ^ (a * w) * M ^ 2) =
          2 ^ ((3 * a + 4) * w + 1) * M ^ 2 := by
        rw [show (3 * a + 4) * w + 1 = 2 * (a + 2) * w + (a * w + 1) by ring, pow_add, pow_succ]
        ring
      have hbig : 2 * 2 ^ ((3 * a + 4) * w + 1) ≤ 2 ^ (3 * (a + 2) * w) := by
        rw [← pow_succ']
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith
      calc 1 + (cs.map size).sum
          ≤ 1 + 2 ^ ((3 * a + 4) * w + 1) * M ^ 2 := by rw [← hexp]; omega
        _ ≤ 2 ^ ((3 * a + 4) * w + 1) * M ^ 2 + 2 ^ ((3 * a + 4) * w + 1) * M ^ 2 := by
            have : 1 ≤ 2 ^ ((3 * a + 4) * w + 1) * M ^ 2 :=
              Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
            omega
        _ = (2 * 2 ^ ((3 * a + 4) * w + 1)) * M ^ 2 := by ring
        _ ≤ 2 ^ (3 * (a + 2) * w) * M ^ 2 := Nat.mul_le_mul_right _ hbig

end AssemblyTree

end SingleExponentialLIP
