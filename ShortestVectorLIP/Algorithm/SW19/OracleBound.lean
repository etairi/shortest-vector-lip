import ShortestVectorLIP.Algorithm.SW19.Oracle

/-!
# [SW19]: a closed-form bound on the potential and the fuel (M9, F7)

The potential `reqPot` of `Algorithm/SW19/Oracle.lean` bounds the number of nodes of the call tree
below a valid request (the node inequalities `reqPot_diag_calls`, …, `reqPot_obj_calls`); the fuel
of the oracle at an object `X` over `Fin N` is `sw19Fuel N X = potObj N X + 1`. This file bounds
both in closed form, single exponential in `N` and polynomial in the tree size of `X`:

`potObj N X ≤ 645 (2^N (t + 1))^84 ≤ 2^{84 N} (84 (t + 1))^84` for `t = N + objSize X`

(`potObj_le_closed`, `sw19Fuel_le_closed`). The constants are not optimized.

## The argument

With the base `B = 2^N (t + 1)` and `N ≤ t` (`potBase_pow_le`: `2^{aN} (t + 1)^b ≤ B^a` for
`b ≤ a`):

* `potInt N ≤ 3 B⁶`, `potHyperFactor N ≤ 13 B⁶`, `potHyperMax N K ≤ 13 B¹² (K + 1)³`;
* `potSetFactor N M ≤ 20 B¹² (M + 1)⁴`, `potSetOf N M ≤ 20 B¹² (M + 1)⁵`;
* for `K ≤ t`: `potSetCm N K + 1 ≤ 2 B¹⁴`, so `potSetOf N (potSetCm N K) ≤ 640 B⁸²`;
* `potObj N X ≤ s Q(s)` with `s = objSize X` and
  `Q(s) = potNode N s = 2 + s potInt N + s potSetOf N (potSetCm N s)`, by induction on `X`
  (`potObj_le_size_mul`; every node of the tree pays at most `Q(s)`), and `Q(s) ≤ 645 B⁸³` for
  `s ≤ t`.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open CLObj

/-! ### The base -/

section Base

/-- **The base inequality**: `2^{aN} (t + 1)^b ≤ (2^N (t + 1))^a` for `b ≤ a`. -/
theorem potBase_pow_le {N t a b : ℕ} (hb : b ≤ a) :
    2 ^ (a * N) * (t + 1) ^ b ≤ (2 ^ N * (t + 1)) ^ a := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm N a]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos t) hb)

/-- The base is positive. -/
theorem one_le_potBase (N t : ℕ) : 1 ≤ 2 ^ N * (t + 1) :=
  Nat.one_le_iff_ne_zero.2 (by positivity)

/-- Powers of the base are positive. -/
theorem one_le_potBase_pow (N t k : ℕ) : 1 ≤ (2 ^ N * (t + 1)) ^ k :=
  Nat.one_le_pow _ _ (one_le_potBase N t)

/-- Powers of the base are monotone in the exponent. -/
theorem potBase_pow_mono {N t a b : ℕ} (h : a ≤ b) :
    (2 ^ N * (t + 1)) ^ a ≤ (2 ^ N * (t + 1)) ^ b :=
  Nat.pow_le_pow_right (one_le_potBase N t) h

/-- Sizes `s ≤ t` satisfy `s + 1 ≤ B`. -/
theorem succ_le_potBase {N t s : ℕ} (hs : s ≤ t) : s + 1 ≤ 2 ^ N * (t + 1) :=
  (Nat.succ_le_succ hs).trans (Nat.le_mul_of_pos_left _ (by positivity))

end Base

/-! ### The potentials of the procedures -/

section Procedures

variable {N t : ℕ}

/-- `potInt N ≤ 3 B⁶`. -/
theorem potInt_le_base (hN : N ≤ t) : potInt N ≤ 3 * (2 ^ N * (t + 1)) ^ 6 := by
  have h₁ : 2 ^ (6 * N) * (N + 1) ^ 2 ≤ (2 ^ N * (t + 1)) ^ 6 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hN) 2)).trans
      (potBase_pow_le (by norm_num))
  have h₂ := one_le_potBase_pow N t 6
  unfold potInt
  omega

/-- `potHyperFactor N ≤ 13 B⁶`. -/
theorem potHyperFactor_le_base (hN : N ≤ t) : potHyperFactor N ≤ 13 * (2 ^ N * (t + 1)) ^ 6 := by
  have h₁ := potInt_le_base hN
  have h₂ := one_le_potBase_pow N t 6
  unfold potHyperFactor
  omega

/-- `potHyperMax N K ≤ 13 B¹² (K + 1)³`. -/
theorem potHyperMax_le_base (hN : N ≤ t) (K : ℕ) :
    potHyperMax N K ≤ 13 * (2 ^ N * (t + 1)) ^ 12 * (K + 1) ^ 3 := by
  have h₁ : 2 ^ (6 * N) * (N + 1) ≤ (2 ^ N * (t + 1)) ^ 6 := by
    have := potBase_pow_le (N := N) (t := t) (a := 6) (b := 1) (by norm_num)
    rw [pow_one] at this
    exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ hN)).trans this
  unfold potHyperMax
  calc potHyperFactor N * (2 ^ (6 * N) * (N + 1) * (K + 1) ^ 3)
      ≤ (13 * (2 ^ N * (t + 1)) ^ 6) * ((2 ^ N * (t + 1)) ^ 6 * (K + 1) ^ 3) :=
        Nat.mul_le_mul (potHyperFactor_le_base hN) (Nat.mul_le_mul_right _ h₁)
    _ = 13 * (2 ^ N * (t + 1)) ^ 12 * (K + 1) ^ 3 := by
        generalize 2 ^ N * (t + 1) = B
        ring

/-- `potSetFactor N M ≤ 20 B¹² (M + 1)⁴`. -/
theorem potSetFactor_le_base (hN : N ≤ t) (M : ℕ) :
    potSetFactor N M ≤ 20 * (2 ^ N * (t + 1)) ^ 12 * (M + 1) ^ 4 := by
  have hI := potInt_le_base hN
  have hH := potHyperMax_le_base hN M
  have hQP : (2 ^ N * (t + 1)) ^ 6 ≤ (2 ^ N * (t + 1)) ^ 12 := potBase_pow_mono (by norm_num)
  have hP : 1 ≤ (2 ^ N * (t + 1)) ^ 12 := one_le_potBase_pow N t 12
  unfold potSetFactor
  generalize (2 ^ N * (t + 1)) ^ 12 = P at hH hQP hP ⊢
  generalize (2 ^ N * (t + 1)) ^ 6 = Q at hI hQP
  have hm₁ : M ≤ (M + 1) ^ 4 := by
    have : M + 1 ≤ (M + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hm₂ : M * (M + 1) ^ 3 ≤ (M + 1) ^ 4 := by
    rw [pow_succ' (M + 1) 3]
    exact Nat.mul_le_mul_right _ (Nat.le_succ M)
  have hm₃ : 1 ≤ (M + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos M)
  have e₁ : 2 * (M * potInt N) ≤ 6 * (P * (M + 1) ^ 4) := by
    have : M * potInt N ≤ M * (3 * Q) := Nat.mul_le_mul_left _ hI
    have : M * (3 * Q) ≤ 3 * (P * (M + 1) ^ 4) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hm₁ hQP |>.trans_eq (Nat.mul_comm _ _))
    omega
  have e₂ : M * potHyperMax N M ≤ 13 * (P * (M + 1) ^ 4) := by
    calc M * potHyperMax N M ≤ M * (13 * P * (M + 1) ^ 3) := Nat.mul_le_mul_left _ hH
      _ = 13 * P * (M * (M + 1) ^ 3) := by ring
      _ ≤ 13 * P * (M + 1) ^ 4 := Nat.mul_le_mul_left _ hm₂
      _ = 13 * (P * (M + 1) ^ 4) := by ring
  have e₃ : 1 ≤ P * (M + 1) ^ 4 := Nat.mul_le_mul hP hm₃
  have e₄ : 20 * P * (M + 1) ^ 4 = 20 * (P * (M + 1) ^ 4) := by ring
  rw [e₄]
  omega

/-- `potSetOf N M ≤ 20 B¹² (M + 1)⁵`. -/
theorem potSetOf_le_base (hN : N ≤ t) (M : ℕ) :
    potSetOf N M ≤ 20 * (2 ^ N * (t + 1)) ^ 12 * (M + 1) ^ 5 :=
  calc potSetOf N M ≤ (M + 1) * (20 * (2 ^ N * (t + 1)) ^ 12 * (M + 1) ^ 4) :=
        Nat.mul_le_mul (Nat.le_succ M) (potSetFactor_le_base hN M)
    _ = 20 * (2 ^ N * (t + 1)) ^ 12 * (M + 1) ^ 5 := by
        generalize 2 ^ N * (t + 1) = B
        ring

/-- `potSetCm N K + 1 ≤ 2 B¹⁴` for `K ≤ t`. -/
theorem potSetCm_succ_le_base (hN : N ≤ t) {K : ℕ} (hK : K ≤ t) :
    potSetCm N K + 1 ≤ 2 * (2 ^ N * (t + 1)) ^ 14 := by
  have h₁ : potSetCm N K ≤ (2 ^ N * (t + 1)) ^ 14 := by
    unfold potSetCm
    calc 2 ^ (14 * N) * (N + 1) * (K + 1) ^ 3 ≤ 2 ^ (14 * N) * (t + 1) * (t + 1) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hN))
            (Nat.pow_le_pow_left (Nat.succ_le_succ hK) 3)
      _ = 2 ^ (14 * N) * (t + 1) ^ 4 := by ring
      _ ≤ (2 ^ N * (t + 1)) ^ 14 := potBase_pow_le (by norm_num)
  have h₂ := one_le_potBase_pow N t 14
  omega

/-- `potSetOf N (potSetCm N K) ≤ 640 B⁸²` for `K ≤ t`. -/
theorem potSetOf_potSetCm_le_base (hN : N ≤ t) {K : ℕ} (hK : K ≤ t) :
    potSetOf N (potSetCm N K) ≤ 640 * (2 ^ N * (t + 1)) ^ 82 :=
  calc potSetOf N (potSetCm N K) ≤ 20 * (2 ^ N * (t + 1)) ^ 12 * (potSetCm N K + 1) ^ 5 :=
        potSetOf_le_base hN _
    _ ≤ 20 * (2 ^ N * (t + 1)) ^ 12 * (2 * (2 ^ N * (t + 1)) ^ 14) ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (potSetCm_succ_le_base hN hK) 5)
    _ = 640 * (2 ^ N * (t + 1)) ^ 82 := by
        generalize 2 ^ N * (t + 1) = B
        ring

end Procedures

/-! ### The potential of CL_Object -/

section Obj

variable {N : ℕ}

/-- The cost per node of the tree of an object of size at most `s`. -/
def potNode (N s : ℕ) : ℕ :=
  2 + s * potInt N + s * potSetOf N (potSetCm N s)

/-- `potNode N` is monotone. -/
theorem potNode_mono {s s' : ℕ} (h : s ≤ s') : potNode N s ≤ potNode N s' := by
  unfold potNode
  have h₁ : potSetCm N s ≤ potSetCm N s' := by
    unfold potSetCm
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 3)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
    (Nat.mul_le_mul h (potSetOf_mono h₁))

/-- A list of objects has at most as many entries as its total tree size. -/
theorem listLength_le_objListSize (l : List (HFObj N)) : l.length ≤ Keys.objListSize l := by
  rw [Keys.objListSize_eq_sum]
  induction l with
  | nil => exact le_rfl
  | cons X l ih =>
    rw [List.length_cons, List.map_cons, List.sum_cons]
    have := Keys.one_le_objSize X
    omega

/-- **Every node of the tree pays at most `potNode`**: `potObj N X ≤ s · potNode N s`, `s` the tree
size of `X`. -/
theorem potObj_le_size_mul (X : HFObj N) :
    potObj N X ≤ Keys.objSize X * potNode N (Keys.objSize X) := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    rw [potObj, Keys.objSize, Nat.one_mul, potNode]
    omega
  | coset ρ S =>
    rw [potObj, Keys.objSize]
    have h : 1 + potInt N ≤ potNode N (S.length + 2) := by
      unfold potNode
      have : potInt N ≤ (S.length + 2) * potInt N := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact h.trans (Nat.le_mul_of_pos_left _ (by omega))
  | tuple l ih =>
    rw [potObj, Keys.objSize]
    set s := Keys.objListSize l + 1 with hs
    have hlist : potObjList N l ≤ Keys.objListSize l * potNode N s := by
      rw [potObjList_eq_sum, Keys.objListSize_eq_sum, ← List.sum_map_mul_right]
      refine List.sum_le_sum fun X hX => (ih X hX).trans (Nat.mul_le_mul_left _ (potNode_mono ?_))
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := Keys.objSize) hX)
      rw [← Keys.objListSize_eq_sum] at this
      omega
    have hlen := listLength_le_objListSize l
    have hnode : 1 + l.length * potInt N ≤ potNode N s := by
      unfold potNode
      have : l.length * potInt N ≤ s * potInt N := Nat.mul_le_mul_right _ (by omega)
      omega
    calc 1 + potObjList N l + l.length * potInt N ≤
          Keys.objListSize l * potNode N s + potNode N s := by omega
      _ = s * potNode N s := by rw [hs, Nat.add_mul, Nat.one_mul]
  | set l ih =>
    rw [potObj, Keys.objSize]
    set s := Keys.objListSize l + 1 with hs
    have hlist : potObjList N l ≤ Keys.objListSize l * potNode N s := by
      rw [potObjList_eq_sum, Keys.objListSize_eq_sum, ← List.sum_map_mul_right]
      refine List.sum_le_sum fun X hX => (ih X hX).trans (Nat.mul_le_mul_left _ (potNode_mono ?_))
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := Keys.objSize) hX)
      rw [← Keys.objListSize_eq_sum] at this
      omega
    have hlen := listLength_le_objListSize l
    have hnode : 1 + l.length * potSetOf N (potSetCm N l.length) ≤ potNode N s := by
      unfold potNode
      have h₁ : potSetCm N l.length ≤ potSetCm N s := by
        unfold potSetCm
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (by omega)) 3)
      have : l.length * potSetOf N (potSetCm N l.length) ≤ s * potSetOf N (potSetCm N s) :=
        Nat.mul_le_mul (by omega) (potSetOf_mono h₁)
      omega
    calc 1 + potObjList N l + l.length * potSetOf N (potSetCm N l.length) ≤
          Keys.objListSize l * potNode N s + potNode N s := by omega
      _ = s * potNode N s := by rw [hs, Nat.add_mul, Nat.one_mul]

/-- `potNode N s ≤ 645 B⁸³` for `s ≤ t`. -/
theorem potNode_le_base {t s : ℕ} (hN : N ≤ t) (hs : s ≤ t) :
    potNode N s ≤ 645 * (2 ^ N * (t + 1)) ^ 83 := by
  have hI := potInt_le_base hN
  have hS := potSetOf_potSetCm_le_base hN hs
  have hsB : s ≤ 2 ^ N * (t + 1) := (Nat.le_succ s).trans (succ_le_potBase hs)
  have h₇ : (2 ^ N * (t + 1)) ^ 7 ≤ (2 ^ N * (t + 1)) ^ 83 := potBase_pow_mono (by norm_num)
  have h₁ := one_le_potBase_pow N t 83
  have e₁ : s * potInt N ≤ 3 * (2 ^ N * (t + 1)) ^ 83 :=
    calc s * potInt N ≤ (2 ^ N * (t + 1)) * (3 * (2 ^ N * (t + 1)) ^ 6) := Nat.mul_le_mul hsB hI
      _ = 3 * (2 ^ N * (t + 1)) ^ 7 := by
          generalize 2 ^ N * (t + 1) = B
          ring
      _ ≤ 3 * (2 ^ N * (t + 1)) ^ 83 := Nat.mul_le_mul_left _ h₇
  have e₂ : s * potSetOf N (potSetCm N s) ≤ 640 * (2 ^ N * (t + 1)) ^ 83 :=
    calc s * potSetOf N (potSetCm N s) ≤ (2 ^ N * (t + 1)) * (640 * (2 ^ N * (t + 1)) ^ 82) :=
          Nat.mul_le_mul hsB hS
      _ = 640 * (2 ^ N * (t + 1)) ^ 83 := by
          generalize 2 ^ N * (t + 1) = B
          ring
  unfold potNode
  omega

/-- **The potential of CL_Object in closed form**: `potObj N X ≤ 645 (2^N (t + 1))^84` for
`t = N + objSize X`. -/
theorem potObj_le_base (X : HFObj N) :
    potObj N X ≤ 645 * (2 ^ N * (N + Keys.objSize X + 1)) ^ 84 := by
  have hN : N ≤ N + Keys.objSize X := Nat.le_add_right _ _
  have hs : Keys.objSize X ≤ N + Keys.objSize X := Nat.le_add_left _ _
  have hsB := (Nat.le_succ _).trans (succ_le_potBase (N := N) hs)
  calc potObj N X ≤ Keys.objSize X * potNode N (Keys.objSize X) := potObj_le_size_mul X
    _ ≤ (2 ^ N * (N + Keys.objSize X + 1)) * (645 * (2 ^ N * (N + Keys.objSize X + 1)) ^ 83) :=
        Nat.mul_le_mul hsB (potNode_le_base hN hs)
    _ = 645 * (2 ^ N * (N + Keys.objSize X + 1)) ^ 84 := by
        generalize 2 ^ N * (N + Keys.objSize X + 1) = B
        ring

/-- **The potential of CL_Object, single exponential in `N`**:
`potObj N X ≤ 2^{84 N} (84 (N + objSize X + 1))^84`. -/
theorem potObj_le_closed (X : HFObj N) :
    potObj N X ≤ 2 ^ (84 * N) * (84 * (N + Keys.objSize X + 1)) ^ 84 := by
  refine (potObj_le_base X).trans ?_
  have h : (645 : ℕ) ≤ 84 ^ 84 :=
    (show (645 : ℕ) ≤ 84 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  calc 645 * (2 ^ N * (N + Keys.objSize X + 1)) ^ 84
      = 645 * (2 ^ (84 * N) * (N + Keys.objSize X + 1) ^ 84) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm N 84]
    _ ≤ 84 ^ 84 * (2 ^ (84 * N) * (N + Keys.objSize X + 1) ^ 84) := Nat.mul_le_mul_right _ h
    _ = 2 ^ (84 * N) * (84 * (N + Keys.objSize X + 1)) ^ 84 := by
        generalize N + Keys.objSize X + 1 = u
        generalize 2 ^ (84 * N) = E
        ring

/-- **The fuel in closed form**: `sw19Fuel N X ≤ 2^{84 N} (84 (N + objSize X + 1))^84 + 1`, and the
call tree below the root request `.obj N X D` has at most `potObj N X` nodes. -/
theorem sw19Fuel_le_closed (X : HFObj N) :
    sw19Fuel N X ≤ 2 ^ (84 * N) * (84 * (N + Keys.objSize X + 1)) ^ 84 + 1 :=
  Nat.succ_le_succ (potObj_le_closed X)

end Obj

end ShortestVectorLIP.Algorithm.SW19
