import ShortestVectorLIP.WordRAM.IQS.CycRepr
import ShortestVectorLIP.WordRAM.LinAlg.GramRealize

/-!
# [IQS18] on the word RAM: rotations in `ℚ(ζ_d)`

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The product of a coordinate vector `v` of `ℚ(ζ_d)` with
a power `ζ_d^t` is the rotation `cycRot v t = Σ_k v_k Z[(k + t) mod d]` of `v` through the table `Z` of the powers of
`ζ_d` (`cycMul_cycZetaPow`, `IQS/CanonCyc.lean`). This module computes it on the word RAM: `RotW` writes the list of
the rows `Z[(k + t) mod d]`, `k < φ(d)`, as a view (pointer copies, `VecListAt`) and runs `LinComb` with the
coefficients `v`. It proves no numbered lemma of the paper.

## Sizes and costs

The entries of the table are integers of absolute value at most `cycZetaBound d ≤ 2^(d² + d)`, so they have at most
`zetaBits d = d² + d + 2` bits (`ratBits_cycZetaPow_le`). For coordinates of at most `β` bits, `LinComb` runs with the
bound `rotBits d β = β + zetaBits d` on bits and digits, and the rotation has at most `4 d rotBits d β + 3` bits
(`ratBits_cycRot_le`). The costs are explicit polynomials (from `LinComb.time_le`, `LinComb.alloc_le`, `φ(d) ≤ d`):

* `RotW.time d β = 11 d + 21 + 41000 (d + 1)⁴ (rotBits d β + 1)³`;
* `RotW.alloc d β = d + 2 + 1000 (d + 1)⁴ (rotBits d β + 1)²`.

## Main results

* `RotW.exec`, `RotW.exec_rename`: the rotation `cycRot v t` (`CycVecAt`) for `t < d`.
* `ratBits_cycZetaPow_le`, `ratBits_cycRot_le`: the sizes.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

/-! ### Sizes -/

section Sizes

/-- The bound `d² + d + 2` on the bits of the entries of the table of the powers of `ζ_d`. -/
def zetaBits (d : ℕ) : ℕ := d ^ 2 + d + 2

/-- An integer of absolute value at most `2 ^ b` has at most `b + 2` bits. -/
theorem ratBits_intCast_le {z : ℤ} {b : ℕ} (hz : |z| ≤ 2 ^ b) : ratBits (z : ℚ) ≤ b + 2 := by
  unfold ratBits
  rw [Rat.num_intCast, Rat.den_intCast, Nat.log_one_right]
  have h1 : z.natAbs ≤ 2 ^ b := by
    have : ((z.natAbs : ℕ) : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact_mod_cast hz
    exact_mod_cast this
  have h2 : Nat.log 2 z.natAbs ≤ b :=
    (Nat.log_mono_right h1).trans (Nat.log_pow (by norm_num) b).le
  omega

/-- **The entries of the table** have at most `zetaBits d` bits. -/
theorem ratBits_cycZetaPow_le (d : ℕ) [NeZero d] (s : ℕ) (i : Fin d.totient) :
    ratBits (cycZetaPow d s i) ≤ zetaBits d := by
  obtain ⟨z, hz, hzb⟩ := isIntLE_cycZetaPow d s i
  rw [hz]
  have h1 : |z| ≤ 2 ^ (d ^ 2 + d) := by
    have := cycZetaBound_le d
    have h2 : ((cycZetaBound d : ℕ) : ℤ) ≤ ((2 ^ (d ^ 2 + d) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2
    omega
  have := ratBits_intCast_le h1
  unfold zetaBits
  omega

/-- The bound `β + zetaBits d` on the bits and digits of the inputs of the linear combination of a rotation. -/
def rotBits (d β : ℕ) : ℕ := β + zetaBits d

/-- **The size of a rotation**: for coordinates of at most `β` bits, the rotation `cycRot v t` has at most
`4 d rotBits d β + 3` bits. -/
theorem ratBits_cycRot_le {d : ℕ} [NeZero d] {β : ℕ} {v : CycVec d} (hv : ∀ i, ratBits (v i) ≤ β) (t : ℕ)
    (i : Fin d.totient) : ratBits (cycRot v t i) ≤ 4 * d * rotBits d β + 3 := by
  have hw : 2 ≤ 2 := le_refl 2
  rw [cycRot_apply]
  obtain ⟨h1, -⟩ := sizes_dot hw (Finset.univ : Finset (Fin d.totient)) v
    (fun k => cycZetaPow d (((k : ℕ) + t) % d) i)
  have h2 : ∑ k : Fin d.totient, (ratBits (v k) + ratBits (cycZetaPow d (((k : ℕ) + t) % d) i)) ≤
      d.totient * rotBits d β := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin d.totient))
      (fun k => ratBits (v k) + ratBits (cycZetaPow d (((k : ℕ) + t) % d) i)) (rotBits d β) fun k _ => by
        have := hv k
        have := ratBits_cycZetaPow_le d (((k : ℕ) + t) % d) i
        unfold rotBits
        omega
    simpa using this
  have h3 : d.totient * rotBits d β ≤ d * rotBits d β := Nat.mul_le_mul_right _ (Nat.totient_le d)
  calc ratBits (∑ k, v k * cycZetaPow d (((k : ℕ) + t) % d) i) ≤ 2 * (d.totient * rotBits d β) + 3 := by omega
    _ ≤ 4 * d * rotBits d β + 3 := by nlinarith

end Sizes

/-! ### The rotation -/

namespace RotW

/-- The list of vectors of `LinComb.program` (bank register `LinComb.pv`). -/
abbrev lPv : Fin 128 := 90
/-- The coefficients of `LinComb.program` (bank register `LinComb.pc`). -/
abbrev lPc : Fin 128 := 91
/-- The radix of `LinComb.program` (bank register `LinComb.beta`). -/
abbrev lBeta : Fin 128 := 92
/-- The half width of `LinComb.program` (bank register `LinComb.half`). -/
abbrev lHalf : Fin 128 := 93
/-- The frontier of `LinComb.program` (bank register `LinComb.frontier`). -/
abbrev lFrontier : Fin 128 := 94
/-- The result of `LinComb.program` (bank register `LinComb.res`). -/
abbrev lRes : Fin 128 := 95
/-- Constant one. -/
abbrev one : Fin 128 := 106
/-- Constant two. -/
abbrev two : Fin 128 := 107
/-- `d`, read from the table. -/
abbrev dd : Fin 128 := 108
/-- `φ(d)`, read from the table. -/
abbrev ph : Fin 128 := 109
/-- The loop index `k`. -/
abbrev kk : Fin 128 := 110
/-- The address of the view of the rows. -/
abbrev vw : Fin 128 := 111
/-- Input: the address of the table (preserved). -/
abbrev pt : Fin 128 := 112
/-- Input: the address of the coordinate vector `v` (preserved). -/
abbrev pv : Fin 128 := 113
/-- Input: the shift `t < d` (preserved). -/
abbrev sh : Fin 128 := 114
/-- The radix (preserved). -/
abbrev beta : Fin 128 := 115
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 128 := 116
/-- The frontier. -/
abbrev frontier : Fin 128 := 117
/-- Output: the address of the rotation. -/
abbrev res : Fin 128 := 118
/-- Scratch. -/
abbrev ta : Fin 128 := 119
/-- Scratch. -/
abbrev sa : Fin 128 := 120

/-- The bank of `LinComb`. -/
theorem h106 : 106 ≤ 128 := by norm_num

/-- One pointer of the view: the pointer to the row `(k + t) mod d` of the table goes into the cell `vw + 2 + k`. -/
def body : Code .standard 128 := ram[
  ta ← kk + sh; ta ← ta % dd; ta ← pt + ta; ta ← ta + two; ta ← *ta;
  sa ← vw + two; sa ← sa + kk; *sa ← ta; kk ← kk + one ]

/-- **The rotation** `cycRot v t = v ζ_d^t`: the view of the rows `Z[(k + t) mod d]`, `k < φ(d)` (the header `φ(d),
φ(d)` and `φ(d)` pointers at the frontier), then `LinComb` with the coefficients `v`. -/
def program : Code .standard 128 := ram[
  one ← #1; two ← #2; dd ← *pt; ta ← pt + one; ph ← *ta;
  vw ← frontier; *vw ← ph; ta ← vw + one; *ta ← ph; ta ← ph + two; frontier ← frontier + ta;
  kk ← #0;
  while kk < ph do [ ⟪body⟫ ];
  lPv ← vw; lPc ← pv; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename (natBank h106)⟫;
  res ← lRes; frontier ← lFrontier ]

/-- The instruction bound, for `d` and coordinates of at most `β` bits. -/
def time (d β : ℕ) : ℕ := 11 * d + 21 + 41000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) ^ 2

/-- The cells allocated: the view and the linear combination. -/
def alloc (d β : ℕ) : ℕ := d + 2 + 1000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1)

/-- `time` is monotone. -/
theorem time_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') : time d β ≤ time d' β' := by
  have h : rotBits d β ≤ rotBits d' β' := by
    unfold rotBits zetaBits
    have := Nat.pow_le_pow_left hd 2
    omega
  unfold time
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') : alloc d β ≤ alloc d' β' := by
  have h : rotBits d β ≤ rotBits d' β' := by
    unfold rotBits zetaBits
    have := Nat.pow_le_pow_left hd 2
    omega
  unfold alloc
  gcongr

/-- The allocation is at most the time. -/
theorem alloc_le_time (d β : ℕ) : alloc d β ≤ time d β := by
  unfold alloc time
  have h1 : 1000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) ≤
      41000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) ^ 2 := by
    have h2 : 1 ≤ rotBits d β + 1 := by omega
    have h3 : 0 ≤ 1000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) := Nat.zero_le _
    calc 1000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1)
        ≤ 1000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) * (rotBits d β + 1) :=
          Nat.le_mul_of_pos_right _ h2
      _ ≤ 41000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) * (rotBits d β + 1) := by
          gcongr
          norm_num
      _ = 41000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) ^ 2 := by ring
  omega

/-- The allocation covers the view and the indices of the loop: `3 d + 4 ≤ alloc d β`. -/
theorem le_alloc (d β : ℕ) : 3 * d + 4 ≤ alloc d β := by
  unfold alloc
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h2 : 1 ≤ rotBits d β + 1 := by omega
  have h3 : d + 1 ≤ (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) := by
    calc d + 1 = (d + 1) * 1 * 1 * 1 := by ring
      _ ≤ (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) := by gcongr
  nlinarith

/-- The invariant of the loop after `k` rounds, for the data `y₀` at its start: the registers `≥ 106` other than
`ta`, `sa`, `kk`; the cells `V₀ + 2 + k'` (`k' < k`) holding the pointers of the rows `(k' + t) mod d`; the other
cells. -/
def Inv (y₀ : Data 128) (V₀ T t d : ℕ) (k : ℕ) (y : Data 128) : Prop :=
  (∀ q : Fin 128, 106 ≤ q.val → q ≠ ta → q ≠ sa → q ≠ kk → y.regs q = y₀.regs q) ∧
    (∀ k' < k, y.mem (V₀ + 2 + k') = y₀.mem (T + 2 + (k' + t) % d)) ∧
    (∀ a, ¬(V₀ + 2 ≤ a ∧ a < V₀ + 2 + k) → y.mem a = y₀.mem a)

/-- **One pointer of the view.** -/
theorem body_exec {w : ℕ} (y₀ : Data 128) {V₀ T t d n : ℕ} (hvw : y₀.regs vw = V₀) (hpt : y₀.regs pt = T)
    (hsh : y₀.regs sh = t) (hdd : y₀.regs dd = d) (htwo : y₀.regs two = 2) (hone : y₀.regs one = 1)
    (hd : 0 < d) (htd : t < d) (hTV : T + 2 + d ≤ V₀) (hfit : Fits w (V₀ + 2 + n + 2 * d))
    (y : Data 128) (hy : Inv y₀ V₀ T t d (y.regs kk) y) (hlt : y.regs kk < n) :
    ∃ z, ExecWithin w body y z 9 ∧ Inv y₀ V₀ T t d (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_vw : y.regs vw = V₀ := by rw [hregs vw (by decide) (by decide) (by decide) (by decide), hvw]
  have r_pt : y.regs pt = T := by rw [hregs pt (by decide) (by decide) (by decide) (by decide), hpt]
  have r_sh : y.regs sh = t := by rw [hregs sh (by decide) (by decide) (by decide) (by decide), hsh]
  have r_dd : y.regs dd = d := by rw [hregs dd (by decide) (by decide) (by decide) (by decide), hdd]
  have r_two : y.regs two = 2 := by rw [hregs two (by decide) (by decide) (by decide) (by decide), htwo]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide), hone]
  have hmod : (k + t) % d < d := Nat.mod_lt _ hd
  have c₁ : y.mem (T + (k + t) % d + 2) = y₀.mem (T + 2 + (k + t) % d) := by
    rw [hrest _ (by omega)]
    congr 1
    omega
  have hf₁ : Fits w (k + t) := hfit.of_le (by omega)
  have hf₂ : Fits w ((k + t) % d) := hfit.of_le (by omega)
  have hf₃ : Fits w (T + (k + t) % d) := hfit.of_le (by omega)
  have hf₄ : Fits w (T + (k + t) % d + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (V₀ + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (V₀ + 2 + k) := hfit.of_le (by omega)
  have hf₇ : Fits w (k + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k' => y₀.mem (T + 2 + (k' + t) % d)) hpre hrest rfl
  unfold body
  wram_exec [hk, r_sh, r_dd, r_pt, r_two, c₁, r_vw, r_one]
  refine ⟨⟨fun q h₀ h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₀ h₁ h₂ h₃

/-- **The rotation.** For `w ≥ 2`, `0 < d`, the table of the powers of `ζ_d` at `T` (`ZTabAt`) and a coordinate
vector `v` at `pv` (`CycVecAt`), both below the frontier `f`, a shift `t < d`, coordinates of at most `β` bits, the
radix in `beta`, `w / 2` in `half` and the largest address `f + alloc d β` fitting a word, the program writes the
rotation `cycRot v t = v ζ_d^t` (`CycVecAt`, its entries above its pointer cells, each with its two pointers above
it) at `res ≥ f` and advances the frontier, at most to `f + alloc d β`, within `time d β` instructions. Memory below
`f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {d t f T β : ℕ} {v : CycVec d} (hd : 0 < d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpt : x.regs pt = T) (hT : ZTabAt w x.mem T d f) (hpv : CycVecAt w x.mem (x.regs pv) v f)
    (hsh : x.regs sh = t) (ht : t < d) (hvb : ∀ i, ratBits (v i) ≤ β) (hfit : Fits w (f + alloc d β)) :
    ∃ y, ExecWithin w program x y (time d β) ∧
      f ≤ y.regs res ∧ CycVecAt w y.mem (y.regs res) (cycRot v t) (y.regs frontier) ∧
      (∀ i : Fin d.totient, f ≤ y.mem (y.regs res + 1 + i) ∧
        y.mem (y.regs res + 1 + i) + 2 ≤ y.mem (y.mem (y.regs res + 1 + i)) ∧
        y.mem (y.regs res + 1 + i) + 2 ≤ y.mem (y.mem (y.regs res + 1 + i) + 1)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pt = T ∧ y.regs pv = x.regs pv ∧
      y.regs sh = t := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hTf, hTd, hTφ, hTZ⟩ := hT
  set φ := d.totient with hφdef
  have hφd : φ ≤ d := Nat.totient_le d
  obtain ⟨P, hP⟩ : ∃ P, x.regs pv = P := ⟨_, rfl⟩
  rw [hP] at hpv ⊢
  have hal : alloc d β = d + 2 + 1000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) := rfl
  have hLA := LinComb.alloc_le φ φ (rotBits d β) (rotBits d β)
  have hLA' : 1000 * (φ + 1) * (φ + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) ≤
      1000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) := by gcongr
  have hle := le_alloc d β
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfT1 : Fits w (T + 1) := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfφ2 : Fits w (φ + 2) := hfit.of_le (by omega)
  have hffφ : Fits w (f + (φ + 2)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpt, hTd, hTφ, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have e_kk : x₀.regs kk = 0 := by subst hx₀; wram_simp
  have e_vw : x₀.regs vw = f := by subst hx₀; wram_simp [hf]
  have e_pt : x₀.regs pt = T := by subst hx₀; wram_simp [hpt]
  have e_sh : x₀.regs sh = t := by subst hx₀; wram_simp [hsh]
  have e_dd : x₀.regs dd = d := by subst hx₀; wram_simp [hpt, hTd]
  have e_ph : x₀.regs ph = φ := by subst hx₀; wram_simp [hpt, hTφ]
  have e_two : x₀.regs two = 2 := by subst hx₀; wram_simp
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_fr : x₀.regs frontier = f + (φ + 2) := by subst hx₀; wram_simp [hf, hpt, hTφ]
  have e_pv : x₀.regs pv = P := by subst hx₀; wram_simp [hP]
  have e_beta : x₀.regs beta = radix w := by subst hx₀; wram_simp [hbeta]
  have e_half : x₀.regs half = w / 2 := by subst hx₀; wram_simp [hhalf]
  have c_f : x₀.mem f = φ := by subst hx₀; wram_simp [hf, hpt, hTφ]
  have c_f1 : x₀.mem (f + 1) = φ := by subst hx₀; wram_simp [hf, hpt, hTφ]
  have c_lo : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  -- the view
  obtain ⟨y, hrun, ⟨q_regs, q_pre, q_out⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := ph) (N := φ)
    (T := 9) (body := body) (Inv x₀ f T t d)
    (fun y hy => by rw [hy.1 ph (by decide) (by decide) (by decide) (by decide), e_ph])
    (body_exec x₀ e_vw e_pt e_sh e_dd e_two e_one hd ht (by omega) (hfit.of_le (by omega)))
    (by omega) ⟨fun _ _ _ _ _ => rfl, fun k hk => by rw [e_kk] at hk; omega, fun a _ => rfl⟩
  rw [e_kk, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have y_vw : y.regs vw = f := by rw [q_regs vw (by decide) (by decide) (by decide) (by decide), e_vw]
  have y_pv : y.regs pv = P := by rw [q_regs pv (by decide) (by decide) (by decide) (by decide), e_pv]
  have y_beta : y.regs beta = radix w := by
    rw [q_regs beta (by decide) (by decide) (by decide) (by decide), e_beta]
  have y_half : y.regs half = w / 2 := by
    rw [q_regs half (by decide) (by decide) (by decide) (by decide), e_half]
  have y_fr : y.regs frontier = f + (φ + 2) := by
    rw [q_regs frontier (by decide) (by decide) (by decide) (by decide), e_fr]
  have y_lo : ∀ a < f, y.mem a = x.mem a := fun a ha => by rw [q_out a (by omega), c_lo a ha]
  -- the view is a list of vectors
  have hview : VecListAt w y.mem f (fun k : Fin φ => cycZetaPow d (((k : ℕ) + t) % d)) (f + (φ + 2)) := by
    refine ⟨by omega, by rw [q_out f (by omega), c_f], by rw [q_out (f + 1) (by omega), c_f1], fun k => ?_⟩
    rw [q_pre k k.2, c_lo _ (by have := Nat.mod_lt ((k : ℕ) + t) hd; omega)]
    exact vecAt_mono ((hTZ _ (Nat.mod_lt _ hd)).mono_mem y_lo) (by omega)
  have hcoef : VecAt w y.mem P v (f + (φ + 2)) := vecAt_mono (hpv.mono_mem y_lo) (by omega)
  have hVb : ∀ (j : Fin φ) (i : Fin φ), ratBits (cycZetaPow d (((j : ℕ) + t) % d) i) ≤ rotBits d β := fun j i => by
    have := ratBits_cycZetaPow_le d (((j : ℕ) + t) % d) i
    unfold rotBits
    omega
  have hVd : ∀ (j : Fin φ) (i : Fin φ), ratDigits w (cycZetaPow d (((j : ℕ) + t) % d) i) ≤ rotBits d β :=
    fun j i => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hVb j i)
  have hcb : ∀ j : Fin φ, ratBits (v j) ≤ rotBits d β := fun j => by
    have := hvb j
    unfold rotBits
    omega
  have hcd : ∀ j : Fin φ, ratDigits w (v j) ≤ rotBits d β :=
    fun j => (GramRealizeW.ratDigits_le_ratBits hw _).trans (hcb j)
  wram_exec [y_vw, y_pv, y_beta, y_half, y_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g_pv : x₁.regs lPv = f := by subst hx₁; wram_simp [y_vw]
  have g_pc : x₁.regs lPc = P := by subst hx₁; wram_simp [y_pv]
  have g_beta : x₁.regs lBeta = radix w := by subst hx₁; wram_simp [y_beta]
  have g_half : x₁.regs lHalf = w / 2 := by subst hx₁; wram_simp [y_half]
  have g_fr : x₁.regs lFrontier = f + (φ + 2) := by subst hx₁; wram_simp [y_fr]
  have g_keep : ∀ q : Fin 128, 106 ≤ q.val → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ lPv := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ lPc := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ lBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ lHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ lFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (LinComb.exec hw (x₁.comap (natBank h106)) (k := φ) (n := φ)
    (V := fun k : Fin φ => cycZetaPow d (((k : ℕ) + t) % d)) (c := v) (f := f + (φ + 2))
    (β := rotBits d β) (ℓ := rotBits d β) g_beta g_half g_fr
    (by show VecListAt w x₁.mem (x₁.regs lPv) _ _; rw [g_pv, em₁]; exact hview)
    (by show VecAt w x₁.mem (x₁.regs lPc) _ _; rw [g_pc, em₁]; exact hcoef)
    hVb hVd hcb hcd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hvec₁, hptr₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs lRes = f + (φ + 2) := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs lFrontier = F := ⟨_, rfl⟩
  have hvec₁' : VecAt w y₁.mem (f + (φ + 2)) (∑ j, v j • cycZetaPow d (((j : ℕ) + t) % d)) F₁ := hF₁ ▸ hvec₁
  have hhi₁' : F₁ ≤ f + (φ + 2) + LinComb.alloc φ φ (rotBits d β) (rotBits d β) := hF₁ ▸ hhi₁
  have k_keep : ∀ q : Fin 128, 106 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ hq), g_keep q hq]
  have hlo₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [hmem₁ a (by omega), em₁, y_lo a ha]
  have hF₁lo : f + (φ + 2) ≤ F₁ := by have := hvec₁'.1; omega
  wram_exec [hres₁', hF₁]
  refine ⟨?_, ?_, ?_, fun i => ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time
    have hLT := LinComb.time_le φ φ (rotBits d β) (rotBits d β)
    have hLT' : 41000 * (φ + 1) * (φ + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) ^ 2 ≤
        41000 * (d + 1) * (d + 1) ^ 3 * (rotBits d β + 1) * (rotBits d β + 1) ^ 2 := by gcongr
    omega
  · wram_simp; omega
  · wram_simp
    exact hvec₁'
  · wram_simp
    have := (hptr₁ i)
    refine ⟨by omega, this.2.1, this.2.2⟩
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; exact hlo₁ a ha
  · wram_simp; rw [k_keep beta (by decide), y_beta]
  · wram_simp; rw [k_keep half (by decide), y_half]
  · wram_simp; rw [k_keep pt (by decide), q_regs pt (by decide) (by decide) (by decide) (by decide), e_pt]
  · wram_simp; rw [k_keep pv (by decide), y_pv]
  · wram_simp; rw [k_keep sh (by decide), q_regs sh (by decide) (by decide) (by decide) (by decide), e_sh]

/-- **The rotation on renamed registers.** `RotW.exec` for the program run on the registers chosen by an injective
`g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 128 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {d t f T β : ℕ} {v : CycVec d} (hd : 0 < d)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hpt : x.regs (g pt) = T) (hT : ZTabAt w x.mem T d f) (hpv : CycVecAt w x.mem (x.regs (g pv)) v f)
    (hsh : x.regs (g sh) = t) (ht : t < d) (hvb : ∀ i, ratBits (v i) ≤ β) (hfit : Fits w (f + alloc d β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d β) ∧
      f ≤ y.regs (g res) ∧ CycVecAt w y.mem (y.regs (g res)) (cycRot v t) (y.regs (g frontier)) ∧
      (∀ i : Fin d.totient, f ≤ y.mem (y.regs (g res) + 1 + i) ∧
        y.mem (y.regs (g res) + 1 + i) + 2 ≤ y.mem (y.mem (y.regs (g res) + 1 + i)) ∧
        y.mem (y.regs (g res) + 1 + i) + 2 ≤ y.mem (y.mem (y.regs (g res) + 1 + i) + 1)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pt) = T ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g sh) = t ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd hbeta hhalf hf hpt hT hpv hsh ht hvb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end RotW

end ShortestVectorLIP.WordRAM.IqsW
