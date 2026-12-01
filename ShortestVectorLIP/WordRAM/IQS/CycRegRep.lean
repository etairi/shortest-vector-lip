import ShortestVectorLIP.WordRAM.IQS.CycRot

/-!
# [IQS18] on the word RAM: the block regular representation

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The rank tests of [IQS17] Algorithm 1 compute the rank
over `ℚ(ζ_d)` of a matrix `E` as the rank over `ℚ` of its block regular representation ([IQS17] §4.4.1,
`rank_blockRegRep`), whose block `(r, c)` is the matrix of multiplication by `E r c`: its column `j` is the rotation
`E r c · ζ_d^j = cycRot (E r c) j` (`blockRegRep_apply`). This module computes the flat block regular representation
`flatRegRep E` (rows `r φ(d) + i`, columns `c φ(d) + j`; `IQS/CycRepr.lean`) on the word RAM. It proves no numbered
lemma of the paper.

## The program

`RegRepW` writes the header `R φ(d), C φ(d)` and reserves the `R φ(d) · C φ(d)` pointer cells of the result at the
frontier `f`, then runs one round per triple `(r, c, j)` in the order `e = (r C + c) φ(d) + j` (`outIdx`): the
rotation `cycRot (E r c) j` (`RotW`), whose `φ(d)` entry pointers are copied into the cells of the column
`c φ(d) + j` and the rows `r φ(d) + i` (`copy`). The entries are shared with the rotations.

## Costs

* `RegRepW.time R C d β = R C d (RotW.time d β + 14 d + 23) + R d + C d + 22`;
* `RegRepW.alloc R C d β = R C d² + R d + C d + 2 + R C d · RotW.alloc d β`;

for entries of `E` of at most `β` bits. `alloc ≤ time` (`alloc_le_time`).

## Main results

* `RegRepW.exec`, `RegRepW.exec_rename`: `MatAt (flatRegRep E)` at `f`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace RegRepW

/-- The table of `RotW` (bank register `RotW.pt`). -/
abbrev rPt : Fin 160 := 112
/-- The vector of `RotW` (bank register `RotW.pv`). -/
abbrev rPv : Fin 160 := 113
/-- The shift of `RotW` (bank register `RotW.sh`). -/
abbrev rSh : Fin 160 := 114
/-- The radix of `RotW` (bank register `RotW.beta`). -/
abbrev rBeta : Fin 160 := 115
/-- The half width of `RotW` (bank register `RotW.half`). -/
abbrev rHalf : Fin 160 := 116
/-- The frontier of `RotW` (bank register `RotW.frontier`). -/
abbrev rFrontier : Fin 160 := 117
/-- The result of `RotW` (bank register `RotW.res`). -/
abbrev rRes : Fin 160 := 118
/-- Constant one. -/
abbrev one : Fin 160 := 128
/-- Constant two. -/
abbrev two : Fin 160 := 129
/-- Constant three. -/
abbrev three : Fin 160 := 130
/-- The number `R` of rows of `E`. -/
abbrev nR : Fin 160 := 131
/-- The number `C` of columns of `E`. -/
abbrev nC : Fin 160 := 132
/-- `φ(d)`. -/
abbrev ph : Fin 160 := 133
/-- `R φ(d)`. -/
abbrev RR : Fin 160 := 134
/-- `C φ(d)`. -/
abbrev CC : Fin 160 := 135
/-- `R C φ(d)`, the number of rounds. -/
abbrev tot : Fin 160 := 136
/-- The round `e`. -/
abbrev ee : Fin 160 := 137
/-- The row `r = e / φ(d) / C`. -/
abbrev rr : Fin 160 := 138
/-- The column `c = e / φ(d) mod C`. -/
abbrev cc : Fin 160 := 139
/-- The shift `j = e mod φ(d)`. -/
abbrev jj : Fin 160 := 140
/-- The coordinate `i` of the inner loop. -/
abbrev ii : Fin 160 := 141
/-- The address of the rotation. -/
abbrev vres : Fin 160 := 142
/-- The address `f + 2` of the pointer cells of the result. -/
abbrev base : Fin 160 := 143
/-- Input: the address of the table (preserved). -/
abbrev pt : Fin 160 := 144
/-- Input: the address of the matrix `E` (preserved). -/
abbrev pe : Fin 160 := 145
/-- The radix (preserved). -/
abbrev beta : Fin 160 := 146
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 160 := 147
/-- The frontier. -/
abbrev frontier : Fin 160 := 148
/-- Output: the address of the result, the initial frontier. -/
abbrev res : Fin 160 := 149
/-- Scratch. -/
abbrev ta : Fin 160 := 150
/-- Scratch. -/
abbrev sa : Fin 160 := 151
/-- Scratch. -/
abbrev ua : Fin 160 := 152

/-- The bank of `RotW`. -/
theorem h128 : 128 ≤ 160 := by norm_num

/-- Copy one pointer: the entry `i` of the rotation goes into the cell of the row `r φ(d) + i` and the column
`c φ(d) + j`. -/
def copy : Code .standard 160 := ram[
  ta ← vres + one; ta ← ta + ii; ta ← *ta;
  sa ← rr * ph; sa ← sa + ii; sa ← sa * CC;
  ua ← cc * ph; ua ← ua + jj; sa ← sa + ua;
  sa ← base + sa; *sa ← ta; ii ← ii + one ]

/-- One round `e = (r C + c) φ(d) + j`: decode `r, c, j`, compute the rotation `cycRot (E r c) j` (`RotW`) and copy
its entry pointers into the result. -/
def outer : Code .standard 160 := ram[
  jj ← ee % ph; ta ← ee / ph; cc ← ta % nC; rr ← ta / nC;
  ta ← rr * nC; ta ← ta + cc; ta ← ta + three; ta ← pe + ta; ta ← *ta;
  rPt ← pt; rPv ← ta; rSh ← jj; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RotW.program.rename (natBank h128)⟫;
  vres ← rRes; frontier ← rFrontier; ii ← #0;
  while ii < ph do [ ⟪copy⟫ ];
  ee ← ee + one ]

/-- **The flat block regular representation** of `E`: the header and the pointer cells of the result at the
frontier, then one `outer` round per triple `(r, c, j)`. -/
def program : Code .standard 160 := ram[
  one ← #1; two ← #2; three ← #3;
  nR ← *pe; ta ← pe + one; nC ← *ta; ta ← pe + two; ph ← *ta;
  RR ← nR * ph; CC ← nC * ph; tot ← nR * nC; tot ← tot * ph;
  res ← frontier; *res ← RR; ta ← res + one; *ta ← CC; base ← res + two;
  ta ← RR * CC; frontier ← base + ta; ee ← #0;
  while ee < tot do [ ⟪outer⟫ ] ]

/-- The instruction bound, for an `R × C` matrix over `ℚ(ζ_d)` with entries of at most `β` bits. -/
def time (R C d β : ℕ) : ℕ := R * C * d * (RotW.time d β + 14 * d + 23) + R * d + C * d + 22

/-- The cells allocated: the result and the rotations. -/
def alloc (R C d β : ℕ) : ℕ := R * C * (d * d) + R * d + C * d + 2 + R * C * d * RotW.alloc d β

/-- `time` is monotone. -/
theorem time_mono {R R' C C' d d' β β' : ℕ} (hR : R ≤ R') (hC : C ≤ C') (hd : d ≤ d') (hβ : β ≤ β') :
    time R C d β ≤ time R' C' d' β' := by
  have := RotW.time_mono hd hβ
  unfold time
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono {R R' C C' d d' β β' : ℕ} (hR : R ≤ R') (hC : C ≤ C') (hd : d ≤ d') (hβ : β ≤ β') :
    alloc R C d β ≤ alloc R' C' d' β' := by
  have := RotW.alloc_mono hd hβ
  unfold alloc
  gcongr

/-- The allocation is at most the time. -/
theorem alloc_le_time (R C d β : ℕ) : alloc R C d β ≤ time R C d β := by
  unfold alloc time
  have h1 := RotW.alloc_le_time d β
  have h2 : R * C * (d * d) ≤ R * C * d * (14 * d) := by
    calc R * C * (d * d) = R * C * d * d := by ring
      _ ≤ R * C * d * (14 * d) := Nat.mul_le_mul_left _ (by omega)
  have h3 : R * C * d * RotW.alloc d β ≤ R * C * d * RotW.time d β := Nat.mul_le_mul_left _ h1
  have h4 : R * C * d * (RotW.time d β + 14 * d + 23) =
      R * C * d * RotW.time d β + R * C * d * (14 * d) + R * C * d * 23 := by ring
  omega

/-! ### The order of the rounds -/

/-- The round `(a / φ C + b / φ) φ + b mod φ` that writes the entry `(a, b)` of the result. -/
def outIdx (C φ a b : ℕ) : ℕ := (a / φ * C + b / φ) * φ + b % φ

/-- Decoding the round of the entry `(r φ + i, c φ + j)`. -/
theorem outIdx_eq {C φ r c i j : ℕ} (hi : i < φ) (hj : j < φ) :
    outIdx C φ (r * φ + i) (c * φ + j) = (r * C + c) * φ + j := by
  have hφ : 0 < φ := by omega
  unfold outIdx
  rw [show r * φ + i = i + φ * r by ring, Nat.add_mul_div_left _ _ hφ, Nat.div_eq_of_lt hi,
    show c * φ + j = j + φ * c by ring, Nat.add_mul_div_left _ _ hφ, Nat.div_eq_of_lt hj, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj]
  ring

/-- An entry `(a, b)` decomposes as `(r φ + i, c φ + j)` with the round `e = (r C + c) φ + j` read off `e` by
`r = e / φ / C`, `c = e / φ mod C`, `j = e mod φ`. -/
theorem decode_outIdx {C φ a b : ℕ} (hb : b < C * φ) (hφ : 0 < φ) :
    outIdx C φ a b % φ = b % φ ∧ outIdx C φ a b / φ % C = b / φ ∧ outIdx C φ a b / φ / C = a / φ := by
  have hbC : b / φ < C := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
  have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) hbC
  have hbφ : b % φ < φ := Nat.mod_lt _ hφ
  have e0 : outIdx C φ a b = b % φ + (b / φ + a / φ * C) * φ := by unfold outIdx; ring
  have e1 : outIdx C φ a b % φ = b % φ := by rw [e0, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have e2 : outIdx C φ a b / φ = b / φ + a / φ * C := by
    rw [e0, Nat.add_mul_div_right _ _ hφ, Nat.div_eq_of_lt hbφ, Nat.zero_add]
  refine ⟨e1, ?_, ?_⟩
  · rw [e2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbC]
  · rw [e2, Nat.add_mul_div_right _ _ hC, Nat.div_eq_of_lt hbC, Nat.zero_add]

/-! ### Copying the pointers of one rotation -/

/-- The invariant of the copy loop after `i` rounds, from the data `z₀` at its start: the registers `≥ 128` other
than the scratch and `ii`; the cells of the rows `r φ + i'` (`i' < i`) in the column `c φ + j`; the other cells. -/
def CInv (z₀ : Data 160) (Bs Vr φ CCv r c j : ℕ) (i : ℕ) (z : Data 160) : Prop :=
  (∀ q : Fin 160, 128 ≤ q.val → q ≠ ta → q ≠ sa → q ≠ ua → q ≠ ii → z.regs q = z₀.regs q) ∧
    (∀ i' < i, z.mem (Bs + ((r * φ + i') * CCv + (c * φ + j))) = z₀.mem (Vr + 1 + i')) ∧
    (∀ a, (∀ i' < i, a ≠ Bs + ((r * φ + i') * CCv + (c * φ + j))) → z.mem a = z₀.mem a)

/-- **One pointer.** -/
theorem copy_exec {w : ℕ} (z₀ : Data 160) {Bs Vr φ CCv r c j N : ℕ} (hvres : z₀.regs vres = Vr)
    (hone : z₀.regs one = 1) (hrr : z₀.regs rr = r) (hph : z₀.regs ph = φ) (hCC : z₀.regs CC = CCv)
    (hcc : z₀.regs cc = c) (hjj : z₀.regs jj = j) (hbase : z₀.regs base = Bs) (hcol : c * φ + j < CCv)
    (hVB : Vr + 1 + φ ≤ N) (hfitA : Fits w (Bs + (r * φ + φ) * CCv)) (hfitN : Fits w N) (z : Data 160)
    (hz : CInv z₀ Bs Vr φ CCv r c j (z.regs ii) z) (hlt : z.regs ii < φ)
    (hdisj : ∀ i' < φ, Vr + 1 + i' < Bs ∨ Bs + (r * φ + φ) * CCv ≤ Vr + 1 + i') :
    ∃ z', ExecWithin w copy z z' 12 ∧ CInv z₀ Bs Vr φ CCv r c j (z.regs ii + 1) z' ∧
      z'.regs ii = z.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, z.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hz hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hz
  have r_vres : z.regs vres = Vr := by rw [hregs vres (by decide) (by decide) (by decide) (by decide) (by decide), hvres]
  have r_one : z.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_rr : z.regs rr = r := by rw [hregs rr (by decide) (by decide) (by decide) (by decide) (by decide), hrr]
  have r_ph : z.regs ph = φ := by rw [hregs ph (by decide) (by decide) (by decide) (by decide) (by decide), hph]
  have r_CC : z.regs CC = CCv := by rw [hregs CC (by decide) (by decide) (by decide) (by decide) (by decide), hCC]
  have r_cc : z.regs cc = c := by rw [hregs cc (by decide) (by decide) (by decide) (by decide) (by decide), hcc]
  have r_jj : z.regs jj = j := by rw [hregs jj (by decide) (by decide) (by decide) (by decide) (by decide), hjj]
  have r_base : z.regs base = Bs := by
    rw [hregs base (by decide) (by decide) (by decide) (by decide) (by decide), hbase]
  -- the read cell `Vr + 1 + i` is not one of the written cells
  have c₁ : z.mem (Vr + 1 + i) = z₀.mem (Vr + 1 + i) := by
    refine hrest _ fun i' hi' => ?_
    have hrow : (r * φ + i') * CCv + (c * φ + j) < (r * φ + φ) * CCv := by
      have : (r * φ + i' + 1) * CCv ≤ (r * φ + φ) * CCv := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      omega
    rcases hdisj i hlt with h | h <;> omega
  have hrow : (r * φ + i) * CCv + (c * φ + j) < (r * φ + φ) * CCv := by
    have : (r * φ + i + 1) * CCv ≤ (r * φ + φ) * CCv := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    omega
  have hf₁ : Fits w (Vr + 1) := hfitN.of_le (by omega)
  have hf₂ : Fits w (Vr + 1 + i) := hfitN.of_le (by omega)
  have hrφ : r * φ + φ ≤ (r * φ + φ) * CCv := by
    calc r * φ + φ = (r * φ + φ) * 1 := by ring
      _ ≤ (r * φ + φ) * CCv := Nat.mul_le_mul_left _ (by omega)
  have hf₃ : Fits w (r * φ) := hfitA.of_le (by omega)
  have hf₄ : Fits w (r * φ + i) := hfitA.of_le (by omega)
  have hf₅ : Fits w ((r * φ + i) * CCv) := hfitA.of_le (by omega)
  have hf₆ : Fits w (c * φ) := hfitA.of_le (by omega)
  have hf₇ : Fits w (c * φ + j) := hfitA.of_le (by omega)
  have hf₈ : Fits w ((r * φ + i) * CCv + (c * φ + j)) := hfitA.of_le (by omega)
  have hf₉ : Fits w (Bs + ((r * φ + i) * CCv + (c * φ + j))) := hfitA.of_le (by omega)
  have hf₁₀ : Fits w (i + 1) := hfitN.of_le (by omega)
  unfold copy
  wram_exec [r_vres, r_one, hi, c₁, r_rr, r_ph, r_CC, r_cc, r_jj, r_base]
  refine ⟨⟨fun q h₀ h₁ h₂ h₃ h₄ => ?_, fun i' hi' => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hregs q h₀ h₁ h₂ h₃ h₄
  · simp only [Data.set_mem, Data.write_mem]
    by_cases h : i' = i
    · subst h
      rw [Function.update_self]
    · have hne : Bs + ((r * φ + i') * CCv + (c * φ + j)) ≠ Bs + ((r * φ + i) * CCv + (c * φ + j)) := by
        intro heq
        have h' : (r * φ + i') * CCv = (r * φ + i) * CCv := by omega
        have h'' : r * φ + i' = r * φ + i := Nat.eq_of_mul_eq_mul_right (by omega) h'
        omega
      rw [Function.update_of_ne hne]
      exact hpre i' (by omega)
  · simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (ha i (by omega))]
    exact hrest a fun i' hi' => ha i' (by omega)

/-! ### One round -/

/-- **A rational above `L` stays valid when memory is unchanged from `L` to `f`.** -/
theorem ratAbove_frame {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {q : ℚ} {L f : ℕ} (h : RatAbove w m p q L f)
    (hm : ∀ a, L ≤ a → a < f → m' a = m a) : RatAbove w m' p q L f := by
  obtain ⟨h₁, h₂, h₃, hp, hnum, hden⟩ := h
  have e₁ : m' p = m p := hm p h₁ (by omega)
  have e₂ : m' (p + 1) = m (p + 1) := hm (p + 1) (by omega) hp
  refine ⟨h₁, by rw [e₁]; exact h₂, by rw [e₂]; exact h₃, hp, ?_, ?_⟩
  · rw [e₁]
    exact hnum.frame fun a ha hb => hm a (by omega) hb
  · rw [e₂]
    exact ⟨hden.1.of_eqOn fun a ha hb => hm a (by omega) (lt_of_lt_of_le hb hden.2), hden.2⟩

/-- The invariant of the rounds after `e` rounds, for the data `x₀` at their start, the initial frontier `f` and the
cells `A` allocated by a round: the registers `≥ 128` other than the scratch, the frontier, the memory below `f + 2`,
and the entries `(a, b)` written by the rounds before `e`, each above the pointer cells of the result. -/
def OInv (w : ℕ) (x₀ : Data 160) {d R C : ℕ} (E : Matrix (Fin R) (Fin C) (CycVec d)) (f A : ℕ) (e : ℕ)
    (y : Data 160) : Prop :=
  (∀ q : Fin 160, 128 ≤ q.val → q ≠ ee → q ≠ rr → q ≠ cc → q ≠ jj → q ≠ ii → q ≠ vres → q ≠ ta → q ≠ sa →
      q ≠ ua → q ≠ frontier → y.regs q = x₀.regs q) ∧
    f + 2 + R * d.totient * (C * d.totient) ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 2 + R * d.totient * (C * d.totient) + e * A ∧
    (∀ a < f + 2, y.mem a = x₀.mem a) ∧
    ∀ (a : Fin (R * d.totient)) (b : Fin (C * d.totient)), outIdx C d.totient a b < e →
      RatAbove w y.mem (y.mem (f + 2 + (a * (C * d.totient) + b))) (flatRegRep E a b)
        (f + 2 + R * d.totient * (C * d.totient)) (y.regs frontier)

/-- Uniqueness of the division with remainder: `a n + b = a' n + b'` with `b, b' < n` gives `a = a'` and `b = b'`. -/
theorem eq_of_mul_add_eq {a b a' b' n : ℕ} (hb : b < n) (hb' : b' < n) (h : a * n + b = a' * n + b') :
    a = a' ∧ b = b' := by
  have hn : 0 < n := by omega
  have h1 : (a * n + b) / n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (a' * n + b') / n = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb', Nat.zero_add]
  have ha : a = a' := by rw [← h1, ← h2, h]
  subst ha
  exact ⟨rfl, by omega⟩

set_option maxHeartbeats 1000000 in
/-- **One round.** From the invariant after `e < R C φ(d)` rounds, `outer` reaches the invariant after `e + 1`
rounds within `RotW.time d β + 14 d + 21` instructions. -/
theorem outer_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 160) {d R C f T P β : ℕ}
    {E : Matrix (Fin R) (Fin C) (CycVec d)} (hd : 0 < d)
    (x0_ph : x₀.regs ph = d.totient) (x0_nC : x₀.regs nC = C) (x0_pe : x₀.regs pe = P)
    (x0_pt : x₀.regs pt = T) (x0_beta : x₀.regs beta = radix w) (x0_half : x₀.regs half = w / 2)
    (x0_three : x₀.regs three = 3) (x0_one : x₀.regs one = 1) (x0_base : x₀.regs base = f + 2)
    (x0_CC : x₀.regs CC = C * d.totient)
    (hT : ZTabAt w x₀.mem T d f) (hE : CycMatAt w x₀.mem P E f)
    (hEb : ∀ r c i, ratBits (E r c i) ≤ β) (hfit : Fits w (f + alloc R C d β)) (y : Data 160)
    (hy : OInv w x₀ E f (RotW.alloc d β) (y.regs ee) y) (hlt : y.regs ee < R * C * d.totient) :
    ∃ z, ExecWithin w outer y z (RotW.time d β + 14 * d + 21) ∧
      OInv w x₀ E f (RotW.alloc d β) (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hFlo, hFhi, hlow, hcells⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hFlo hFhi hcells
  obtain ⟨hPf, hPR, hPC, hPφ, hPE⟩ := hE
  set φ := d.totient with hφdef
  have hφpos : 0 < φ := Nat.totient_pos.2 hd
  have hφd : φ ≤ d := Nat.totient_le d
  set A := RotW.alloc d β with hAdef
  set L := f + 2 + R * φ * (C * φ) with hL
  -- the registers
  have hk : ∀ q : Fin 160, 128 ≤ q.val → q ≠ ee → q ≠ rr → q ≠ cc → q ≠ jj → q ≠ ii → q ≠ vres → q ≠ ta →
      q ≠ sa → q ≠ ua → q ≠ frontier → y.regs q = x₀.regs q := hregs
  have r_ph : y.regs ph = φ := by
    rw [hk ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_ph]
  have r_nC : y.regs nC = C := by
    rw [hk nC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_nC]
  have r_pe : y.regs pe = P := by
    rw [hk pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_pe]
  have r_pt : y.regs pt = T := by
    rw [hk pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_pt]
  have r_beta : y.regs beta = radix w := by
    rw [hk beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_beta]
  have r_half : y.regs half = w / 2 := by
    rw [hk half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_half]
  have r_three : y.regs three = 3 := by
    rw [hk three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_three]
  have r_one : y.regs one = 1 := by
    rw [hk one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_one]
  have r_base : y.regs base = f + 2 := by
    rw [hk base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_base]
  have r_CC : y.regs CC = C * φ := by
    rw [hk CC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_CC]
  -- decoding the round
  have hRC : 0 < R * C := by
    rcases Nat.eq_zero_or_pos (R * C) with h | h
    · rw [h, Nat.zero_mul] at hlt; omega
    · exact h
  have hCpos : 0 < C := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hRC; omega
  obtain ⟨j, hjdef⟩ : ∃ j, e % φ = j := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, e / φ = q := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, q % C = c := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, q / C = r := ⟨_, rfl⟩
  have hrc : q < R * C := by rw [← hqdef]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
  have hj : j < φ := by rw [← hjdef]; exact Nat.mod_lt _ hφpos
  have hc : c < C := by rw [← hcdef]; exact Nat.mod_lt _ hCpos
  have hr : r < R := by rw [← hrdef]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrc)
  have hqe : q ≤ e := by rw [← hqdef]; exact Nat.div_le_self e φ
  have he_eq : e = (r * C + c) * φ + j := by
    have h1 : φ * (e / φ) + e % φ = e := Nat.div_add_mod e φ
    have h2 : C * (q / C) + q % C = q := Nat.div_add_mod q C
    rw [hqdef, hjdef] at h1
    rw [hcdef, hrdef] at h2
    rw [← h2] at h1
    rw [← h1]
    ring
  -- sizes and addresses
  have hidx : r * C + c < R * C := flat_index_lt (⟨r, hr⟩ : Fin R) ⟨c, hc⟩
  have c_E : y.mem (P + (r * C + c + 3)) = x₀.mem (P + 3 + (r * C + c)) := by
    rw [hlow _ (by omega)]
    congr 1
    omega
  have hEnt : CycVecAt w x₀.mem (x₀.mem (P + 3 + (r * C + c))) (E ⟨r, hr⟩ ⟨c, hc⟩) f := hPE ⟨r, hr⟩ ⟨c, hc⟩
  have hal : alloc R C d β = R * C * (d * d) + R * d + C * d + 2 + R * C * d * A := rfl
  have hRφCφ : R * φ * (C * φ) ≤ R * C * (d * d) := by
    have : φ * φ ≤ d * d := Nat.mul_le_mul hφd hφd
    calc R * φ * (C * φ) = R * C * (φ * φ) := by ring
      _ ≤ R * C * (d * d) := Nat.mul_le_mul_left _ this
  have hA1 : 1 ≤ A := by have := RotW.le_alloc d β; omega
  have hRCd : R * C * φ ≤ R * C * d := Nat.mul_le_mul_left _ hφd
  have heA : (e + 1) * A ≤ R * C * d * A := Nat.mul_le_mul_right _ (by omega)
  have hsA : (e + 1) * A = e * A + A := Nat.succ_mul _ _
  have hRCdA : R * C * d ≤ R * C * d * A := Nat.le_mul_of_pos_right _ hA1
  have hLle : L ≤ f + 2 + R * C * (d * d) := by rw [hL]; omega
  have hFA : F + A ≤ f + alloc R C d β := by
    calc F + A ≤ L + (e + 1) * A := by rw [hsA]; omega
      _ ≤ (f + 2 + R * C * (d * d)) + R * C * d * A := Nat.add_le_add hLle heA
      _ ≤ f + alloc R C d β := by rw [hal]; omega
  have hfF : Fits w (F + A) := hfit.of_le hFA
  have hef : e + 1 ≤ f + alloc R C d β := by
    calc e + 1 ≤ R * C * φ := hlt
      _ ≤ R * C * d := hRCd
      _ ≤ R * C * d * A := hRCdA
      _ ≤ f + alloc R C d β := by rw [hal]; omega
  have hrq : r ≤ q := by rw [← hrdef]; exact Nat.div_le_self q C
  have hcq : c ≤ q := by rw [← hcdef]; exact Nat.mod_le q C
  have hje : j ≤ e := by rw [← hjdef]; exact Nat.mod_le e φ
  have hRC1 : R * C ≤ R * C * φ := Nat.le_mul_of_pos_right _ hφpos
  have hRCA : R * C * d * A + 2 ≤ alloc R C d β := by rw [hal]; omega
  have hf₁ : Fits w j := hfit.of_le (by omega)
  have hf₂ : Fits w q := hfit.of_le (by omega)
  have hf₃ : Fits w c := hfit.of_le (by omega)
  have hf₄ : Fits w r := hfit.of_le (by omega)
  have hf₅ : Fits w (r * C) := hfit.of_le (by omega)
  have hf₆ : Fits w (r * C + c) := hfit.of_le (by omega)
  have hf₇ : Fits w (r * C + c + 3) := hfit.of_le (by omega)
  have hf₈ : Fits w (P + (r * C + c + 3)) := hfit.of_le (by omega)
  unfold outer
  wram_exec [he, r_ph, hjdef, hqdef, r_nC, hcdef, hrdef, r_pe, r_three, c_E, r_pt, r_beta, r_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g_pt : x₁.regs rPt = T := by subst hx₁; wram_simp [r_pt]
  have g_pv : x₁.regs rPv = x₀.mem (P + 3 + (r * C + c)) := by
    subst hx₁; wram_simp [he, r_ph, hjdef, hqdef, r_nC, hcdef, hrdef, r_pe, r_three, c_E]
  have g_sh : x₁.regs rSh = j := by subst hx₁; wram_simp [he, r_ph, hjdef]
  have g_beta : x₁.regs rBeta = radix w := by subst hx₁; wram_simp [r_beta]
  have g_half : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp [r_half]
  have g_fr : x₁.regs rFrontier = F := by subst hx₁; wram_simp [hF]
  have g_rr : x₁.regs rr = r := by subst hx₁; wram_simp [he, r_ph, hqdef, r_nC, hrdef]
  have g_cc : x₁.regs cc = c := by subst hx₁; wram_simp [he, r_ph, hqdef, r_nC, hcdef]
  have g_jj : x₁.regs jj = j := by subst hx₁; wram_simp [he, r_ph, hjdef]
  have g_ee : x₁.regs ee = e := by subst hx₁; wram_simp [he]
  have g_keep : ∀ q' : Fin 160, 128 ≤ q'.val → q' ≠ jj → q' ≠ ta → q' ≠ cc → q' ≠ rr →
      x₁.regs q' = y.regs q' := by
    intro q' hq h₁ h₂ h₃ h₄
    have n₁ : q' ≠ rPt := fin_ne_of_lt hq (by decide)
    have n₂ : q' ≠ rPv := fin_ne_of_lt hq (by decide)
    have n₃ : q' ≠ rSh := fin_ne_of_lt hq (by decide)
    have n₄ : q' ≠ rBeta := fin_ne_of_lt hq (by decide)
    have n₅ : q' ≠ rHalf := fin_ne_of_lt hq (by decide)
    have n₆ : q' ≠ rFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hlowF : ∀ a < f, x₁.mem a = x₀.mem a := fun a ha => by rw [em₁, hlow a (by omega)]
  have hTF : ZTabAt w x₁.mem T d F := (hT.mono_mem hlowF).mono (by omega)
  have hEF : CycVecAt w x₁.mem (x₀.mem (P + 3 + (r * C + c))) (E ⟨r, hr⟩ ⟨c, hc⟩) F :=
    RatVec.vecAt_mono (hEnt.mono_mem hlowF) (by omega)
  wram_call (RotW.exec hw (x₁.comap (natBank h128)) (d := d) (t := j) (f := F) (T := T) (β := β)
    (v := E ⟨r, hr⟩ ⟨c, hc⟩) hd g_beta g_half g_fr g_pt hTF
    (by show CycVecAt w x₁.mem (x₁.regs rPv) _ _; rw [g_pv]; exact hEF) g_sh (by omega)
    (fun i => hEb ⟨r, hr⟩ ⟨c, hc⟩ i) hfF)
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hvec₁, hptr₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨Vr, hVr⟩ : ∃ V, y₁.regs rRes = V := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hres₁' : F ≤ Vr := by rw [← hVr]; exact hres₁
  have hvec₁' : CycVecAt w y₁.mem Vr (cycRot (E ⟨r, hr⟩ ⟨c, hc⟩) j) F₁ := by rw [← hVr, ← hF₁]; exact hvec₁
  have hptr₁' : ∀ i : Fin φ, F ≤ y₁.mem (Vr + 1 + i) ∧ y₁.mem (Vr + 1 + i) + 2 ≤ y₁.mem (y₁.mem (Vr + 1 + i)) ∧
      y₁.mem (Vr + 1 + i) + 2 ≤ y₁.mem (y₁.mem (Vr + 1 + i) + 1) := by rw [← hVr]; exact hptr₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + A := by rw [← hF₁]; exact hhi₁
  have k_keep : ∀ q' : Fin 160, 128 ≤ q'.val → q' ≠ jj → q' ≠ ta → q' ≠ cc → q' ≠ rr →
      y₁.regs q' = y.regs q' :=
    fun q' hq h₁ h₂ h₃ h₄ => by rw [hout₁ q' (natBank_ne _ hq), g_keep q' hq h₁ h₂ h₃ h₄]
  have k_rr : y₁.regs rr = r := by rw [hout₁ rr (natBank_ne _ (by decide)), g_rr]
  have k_cc : y₁.regs cc = c := by rw [hout₁ cc (natBank_ne _ (by decide)), g_cc]
  have k_jj : y₁.regs jj = j := by rw [hout₁ jj (natBank_ne _ (by decide)), g_jj]
  have k_ee : y₁.regs ee = e := by rw [hout₁ ee (natBank_ne _ (by decide)), g_ee]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hvecLen : Vr + φ < F₁ := hvec₁'.1
  wram_exec [hVr, hF₁]
  refine WP.name fun z₀ hz₀ => ?_
  have z_ii : z₀.regs ii = 0 := by subst hz₀; wram_simp
  have z_vres : z₀.regs vres = Vr := by subst hz₀; wram_simp [hVr]
  have z_fr : z₀.regs frontier = F₁ := by subst hz₀; wram_simp [hF₁]
  have z_mem : z₀.mem = y₁.mem := by subst hz₀; rfl
  have z_keep : ∀ q' : Fin 160, 128 ≤ q'.val → q' ≠ vres → q' ≠ frontier → q' ≠ ii →
      z₀.regs q' = y₁.regs q' := by
    intro q' hq h₁ h₂ h₃; subst hz₀; wram_simp
  have z_one : z₀.regs one = 1 := by
    rw [z_keep one (by decide) (by decide) (by decide) (by decide),
      k_keep one (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have z_rr : z₀.regs rr = r := by rw [z_keep rr (by decide) (by decide) (by decide) (by decide), k_rr]
  have z_ph : z₀.regs ph = φ := by
    rw [z_keep ph (by decide) (by decide) (by decide) (by decide),
      k_keep ph (by decide) (by decide) (by decide) (by decide) (by decide), r_ph]
  have z_CC : z₀.regs CC = C * φ := by
    rw [z_keep CC (by decide) (by decide) (by decide) (by decide),
      k_keep CC (by decide) (by decide) (by decide) (by decide) (by decide), r_CC]
  have z_cc : z₀.regs cc = c := by rw [z_keep cc (by decide) (by decide) (by decide) (by decide), k_cc]
  have z_jj : z₀.regs jj = j := by rw [z_keep jj (by decide) (by decide) (by decide) (by decide), k_jj]
  have z_base : z₀.regs base = f + 2 := by
    rw [z_keep base (by decide) (by decide) (by decide) (by decide),
      k_keep base (by decide) (by decide) (by decide) (by decide) (by decide), r_base]
  have hcol : c * φ + j < C * φ := by
    have : (c + 1) * φ ≤ C * φ := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hrowA : f + 2 + (r * φ + φ) * (C * φ) ≤ L := by
    have : (r * φ + φ) * (C * φ) ≤ R * φ * (C * φ) := by
      apply Nat.mul_le_mul_right
      have : (r + 1) * φ ≤ R * φ := Nat.mul_le_mul_right _ hr
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  have hF₁fit : Fits w F₁ := hfit.of_le (by omega)
  have hAfit : Fits w (f + 2 + (r * φ + φ) * (C * φ)) := hfit.of_le (by omega)
  obtain ⟨y₂, hrun₂, ⟨c_regs, c_pre, c_rest⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := ph) (N := φ)
    (T := 12) (body := copy) (CInv z₀ (f + 2) Vr φ (C * φ) r c j)
    (fun z hz => by rw [hz.1 ph (by decide) (by decide) (by decide) (by decide) (by decide), z_ph])
    (fun z hz hlt' => copy_exec z₀ z_vres z_one z_rr z_ph z_CC z_cc z_jj z_base hcol (N := F₁)
      (by omega) hAfit hF₁fit z hz hlt' (fun i' hi' => Or.inr (by omega)))
    (by omega) ⟨fun _ _ _ _ _ _ => rfl, fun i' hi' => by rw [z_ii] at hi'; omega, fun a _ => rfl⟩
  rw [z_ii, Nat.sub_zero] at hrun₂
  refine WP.of_execWithin hrun₂ ?_
  have y₂_ee : y₂.regs ee = e := by
    rw [c_regs ee (by decide) (by decide) (by decide) (by decide) (by decide),
      z_keep ee (by decide) (by decide) (by decide) (by decide), k_ee]
  have y₂_one : y₂.regs one = 1 := by
    rw [c_regs one (by decide) (by decide) (by decide) (by decide) (by decide), z_one]
  have y₂_fr : y₂.regs frontier = F₁ := by
    rw [c_regs frontier (by decide) (by decide) (by decide) (by decide) (by decide), z_fr]
  have hfe : Fits w (e + 1) := hfit.of_le hef
  wram_exec [y₂_ee, y₂_one]
  -- the memory after the round
  have hwr : ∀ a, (∀ i' < φ, a ≠ f + 2 + ((r * φ + i') * (C * φ) + (c * φ + j))) → y₂.mem a = y₁.mem a :=
    fun a ha => by rw [c_rest a ha, z_mem]
  have hwlo : ∀ a < f + 2, y₂.mem a = y₁.mem a := fun a ha => hwr a fun i' _ => by omega
  have hwhi : ∀ a, L ≤ a → y₂.mem a = y₁.mem a := fun a ha => hwr a fun i' hi' => by
    have : (r * φ + i') * (C * φ) + (c * φ + j) < (r * φ + φ) * (C * φ) := by
      have : (r * φ + i' + 1) * (C * φ) ≤ (r * φ + φ) * (C * φ) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      omega
    omega
  have hFr1 : L ≤ F₁ := by omega
  have hFr2 : F₁ ≤ L + (e + 1) * A := by rw [hsA]; omega
  unfold OInv
  refine ⟨⟨fun q' h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_, ?_, ?_, fun a ha => ?_, fun a b hab => ?_⟩,
    by wram_simp⟩
  · wram_simp
    rw [c_regs q' h₀ h₇ h₈ h₉ h₅, z_keep q' h₀ h₆ h₁₀ h₅, k_keep q' h₀ h₄ h₇ h₃ h₂]
    exact hk q' h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  · wram_simp
    rw [y₂_fr]
    exact hFr1
  · wram_simp
    rw [y₂_fr]
    exact hFr2
  · wram_simp
    rw [hwlo a ha, hm₁ a (by omega), hlow a ha]
  · wram_simp
    rw [y₂_fr]
    have hb : (b : ℕ) < C * φ := b.2
    have ha' : (a : ℕ) < R * φ := a.2
    have hcell : f + 2 + (a * (C * φ) + b) < L := by
      have : (a : ℕ) * (C * φ) + b < R * φ * (C * φ) := flat_index_lt a b
      omega
    rcases Nat.lt_or_ge (outIdx C φ a b) e with hold | hnew
    · -- an entry of an earlier round
      have hold' : RatAbove w y.mem (y.mem (f + 2 + (a * (C * φ) + b))) (flatRegRep E a b) L F := hcells a b hold
      have hcell_eq : y₂.mem (f + 2 + (a * (C * φ) + b)) = y.mem (f + 2 + (a * (C * φ) + b)) := by
        rw [hwr _ fun i' hi' heq => ?_, hm₁ _ (by omega)]
        -- the written cells belong to round `e`
        have hrow : (a : ℕ) * (C * φ) + b = (r * φ + i') * (C * φ) + (c * φ + j) := by omega
        obtain ⟨ha'', hb'⟩ := eq_of_mul_add_eq hb hcol hrow
        have : outIdx C φ a b = e := by rw [ha'', hb', outIdx_eq hi' hj, he_eq]
        omega
      rw [hcell_eq]
      have hA₁ : RatAbove w y₁.mem (y.mem (f + 2 + (a * (C * φ) + b))) (flatRegRep E a b) L F :=
        hold'.mono_mem fun a' ha' => hm₁ a' ha'
      exact (ratAbove_frame hA₁ fun a' ha' _ => hwhi a' ha').mono hlo₁'
    · -- an entry of round `e`
      have hab' : outIdx C φ a b < e + 1 := hab
      have hidxe : outIdx C φ a b = e := by omega
      obtain ⟨d₁, d₂, d₃⟩ := decode_outIdx (a := (a : ℕ)) hb hφpos
      rw [hidxe, hjdef] at d₁
      rw [hidxe, hqdef, hcdef] at d₂
      rw [hidxe, hqdef, hrdef] at d₃
      have hb' : (b : ℕ) = c * φ + j := by
        calc (b : ℕ) = φ * ((b : ℕ) / φ) + (b : ℕ) % φ := (Nat.div_add_mod _ _).symm
          _ = c * φ + j := by rw [← d₂, ← d₁]; ring
      have hi : (a : ℕ) % φ < φ := Nat.mod_lt _ hφpos
      have ha'' : (a : ℕ) = r * φ + (a : ℕ) % φ := by
        calc (a : ℕ) = φ * ((a : ℕ) / φ) + (a : ℕ) % φ := (Nat.div_add_mod _ _).symm
          _ = r * φ + (a : ℕ) % φ := by rw [← d₃]; ring
      have hcellw : f + 2 + (a * (C * φ) + b) = f + 2 + ((r * φ + (a : ℕ) % φ) * (C * φ) + (c * φ + j)) := by
        rw [← ha'', ← hb']
      rw [hcellw, c_pre _ hi, z_mem]
      -- the entry `a mod φ` of the rotation
      have hP : F ≤ y₁.mem (Vr + 1 + (a : ℕ) % φ) ∧
          y₁.mem (Vr + 1 + (a : ℕ) % φ) + 2 ≤ y₁.mem (y₁.mem (Vr + 1 + (a : ℕ) % φ)) ∧
          y₁.mem (Vr + 1 + (a : ℕ) % φ) + 2 ≤ y₁.mem (y₁.mem (Vr + 1 + (a : ℕ) % φ) + 1) :=
        hptr₁' ⟨(a : ℕ) % φ, hi⟩
      have hR := hvec₁'.2.2 ⟨(a : ℕ) % φ, hi⟩
      have hval : flatRegRep E a b = cycRot (E ⟨r, hr⟩ ⟨c, hc⟩) j ⟨(a : ℕ) % φ, hi⟩ := by
        rw [flatRegRep_apply]
        have e1 : a.divNat = ⟨r, hr⟩ := Fin.ext (by rw [Fin.coe_divNat]; exact d₃.symm)
        have e2 : b.divNat = ⟨c, hc⟩ := Fin.ext (by rw [Fin.coe_divNat]; exact d₂.symm)
        have e3 : (b.modNat : ℕ) = j := by rw [Fin.coe_modNat]; exact d₁.symm
        have e4 : a.modNat = ⟨(a : ℕ) % φ, hi⟩ := Fin.ext (by rw [Fin.coe_modNat])
        rw [e1, e2, e3, e4]
      rw [hval]
      have hA : RatAbove w y₁.mem (y₁.mem (Vr + 1 + ((a : ℕ) % φ)))
          (cycRot (E ⟨r, hr⟩ ⟨c, hc⟩) j ⟨(a : ℕ) % φ, hi⟩) L F₁ := ⟨by omega, by omega, by omega, hR⟩
      exact ratAbove_frame hA fun a' ha' _ => hwhi a' ha'

/-- Every entry is written by one of the `R C φ` rounds. -/
theorem outIdx_lt {R C φ a b : ℕ} (ha : a < R * φ) (hb : b < C * φ) : outIdx C φ a b < R * C * φ := by
  have hφ : 0 < φ := by
    rcases Nat.eq_zero_or_pos φ with h | h
    · rw [h, Nat.mul_zero] at hb; omega
    · exact h
  have haR : a / φ < R := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha)
  have hbC : b / φ < C := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
  have h1 : a / φ * C + b / φ < R * C := flat_index_lt (⟨a / φ, haR⟩ : Fin R) ⟨b / φ, hbC⟩
  have h2 : (a / φ * C + b / φ + 1) * φ ≤ R * C * φ := Nat.mul_le_mul_right _ h1
  have h3 : b % φ < φ := Nat.mod_lt _ hφ
  unfold outIdx
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega


/-- **The flat block regular representation.** For `w ≥ 2`, `0 < d`, the table of the powers of `ζ_d` at `T`
(`ZTabAt`) and an `R × C` matrix `E` over `ℚ(ζ_d)` at `P` (`CycMatAt`), both below the frontier `f`, entries of at
most `β` bits, the radix in `beta`, `w / 2` in `half` and the largest address `f + alloc R C d β` fitting a word, the
program writes `flatRegRep E` at `f` (`MatAt`; the entries are shared with the rotations above the pointer cells),
leaves `f` in `res` and advances the frontier, at most to `f + alloc R C d β`, within `time R C d β` instructions.
Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {d R C f T P β : ℕ} {E : Matrix (Fin R) (Fin C) (CycVec d)}
    (hd : 0 < d) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpt : x.regs pt = T) (hT : ZTabAt w x.mem T d f) (hpe : x.regs pe = P) (hE : CycMatAt w x.mem P E f)
    (hEb : ∀ r c i, ratBits (E r c i) ≤ β) (hfit : Fits w (f + alloc R C d β)) :
    ∃ y, ExecWithin w program x y (time R C d β) ∧ y.regs res = f ∧
      MatAt w y.mem f (flatRegRep E) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc R C d β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pt = T ∧ y.regs pe = P := by
  have hE' := hE
  obtain ⟨hPf, hPR, hPC, hPφ, -⟩ := hE'
  have hφpos : 0 < d.totient := Nat.totient_pos.2 hd
  have hφd : d.totient ≤ d := Nat.totient_le d
  have hal : alloc R C d β = R * C * (d * d) + R * d + C * d + 2 + R * C * d * RotW.alloc d β := rfl
  have hA1 : 1 ≤ RotW.alloc d β := by have := RotW.le_alloc d β; omega
  have hRφCφ : R * d.totient * (C * d.totient) ≤ R * C * (d * d) := by
    have : d.totient * d.totient ≤ d * d := Nat.mul_le_mul hφd hφd
    calc R * d.totient * (C * d.totient) = R * C * (d.totient * d.totient) := by ring
      _ ≤ R * C * (d * d) := Nat.mul_le_mul_left _ this
  have hRCφ : R * C * d.totient ≤ R * C * d := Nat.mul_le_mul_left _ hφd
  have hRCdA : R * C * d ≤ R * C * d * RotW.alloc d β := Nat.le_mul_of_pos_right _ hA1
  have hRC1 : R * C ≤ R * C * d.totient := Nat.le_mul_of_pos_right _ hφpos
  have hRφ : R * d.totient ≤ R * d := Nat.mul_le_mul_left _ hφd
  have hCφ : C * d.totient ≤ C * d := Nat.mul_le_mul_left _ hφd
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hfP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hfP2 : Fits w (P + 2) := hfit.of_le (by omega)
  have hfRφ : Fits w (R * d.totient) := hfit.of_le (by omega)
  have hfCφ : Fits w (C * d.totient) := hfit.of_le (by omega)
  have hfRC : Fits w (R * C) := hfit.of_le (by omega)
  have hfRCφ : Fits w (R * C * d.totient) := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hff2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hfRφCφ : Fits w (R * d.totient * (C * d.totient)) := hfit.of_le (by omega)
  have hfL : Fits w (f + 2 + R * d.totient * (C * d.totient)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpe, hPR, hPC, hPφ, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have x0_ee : x₀.regs ee = 0 := by subst hx₀; wram_simp
  have x0_ph : x₀.regs ph = d.totient := by subst hx₀; wram_simp [hpe, hPφ]
  have x0_nC : x₀.regs nC = C := by subst hx₀; wram_simp [hpe, hPC]
  have x0_pe : x₀.regs pe = P := by subst hx₀; wram_simp [hpe]
  have x0_pt : x₀.regs pt = T := by subst hx₀; wram_simp [hpt]
  have x0_beta : x₀.regs beta = radix w := by subst hx₀; wram_simp [hbeta]
  have x0_half : x₀.regs half = w / 2 := by subst hx₀; wram_simp [hhalf]
  have x0_three : x₀.regs three = 3 := by subst hx₀; wram_simp
  have x0_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x0_base : x₀.regs base = f + 2 := by subst hx₀; wram_simp [hf]
  have x0_CC : x₀.regs CC = C * d.totient := by subst hx₀; wram_simp [hpe, hPC, hPφ]
  have x0_tot : x₀.regs tot = R * C * d.totient := by subst hx₀; wram_simp [hpe, hPR, hPC, hPφ]
  have x0_res : x₀.regs res = f := by subst hx₀; wram_simp [hf]
  have x0_fr : x₀.regs frontier = f + 2 + R * d.totient * (C * d.totient) := by
    subst hx₀; wram_simp [hf, hpe, hPR, hPC, hPφ]
  have x0_f : x₀.mem f = R * d.totient := by subst hx₀; wram_simp [hf, hpe, hPR, hPφ]
  have x0_f1 : x₀.mem (f + 1) = C * d.totient := by subst hx₀; wram_simp [hf, hpe, hPC, hPφ]
  have x0_lo : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have hT₀ : ZTabAt w x₀.mem T d f := hT.mono_mem x0_lo
  have hE₀ : CycMatAt w x₀.mem P E f := hE.mono_mem x0_lo
  have hI₀ : OInv w x₀ E f (RotW.alloc d β) (x₀.regs ee) x₀ := by
    rw [x0_ee]
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, by rw [x0_fr], by rw [x0_fr]; omega, fun _ _ => rfl,
      fun a b hab => absurd hab (Nat.not_lt_zero _)⟩
  obtain ⟨y, hrun, ⟨q_regs, q_lo, q_hi, q_mem, q_cells⟩, -⟩ := ExecWithin.loop_count (index := ee) (limit := tot)
    (N := R * C * d.totient) (T := RotW.time d β + 14 * d + 21) (body := outer)
    (OInv w x₀ E f (RotW.alloc d β))
    (fun z hz => by
      rw [hz.1 tot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), x0_tot])
    (outer_exec hw x₀ hd x0_ph x0_nC x0_pe x0_pt x0_beta x0_half x0_three x0_one x0_base x0_CC hT₀ hE₀ hEb hfit)
    (by omega) hI₀
  rw [x0_ee, Nat.sub_zero] at hrun
  have hk : ∀ q : Fin 160, 128 ≤ q.val → q ≠ ee → q ≠ rr → q ≠ cc → q ≠ jj → q ≠ ii → q ≠ vres → q ≠ ta →
      q ≠ sa → q ≠ ua → q ≠ frontier → y.regs q = x₀.regs q := q_regs
  refine WP.of_execWithin hrun ⟨?_, ?_, ⟨by omega, ?_, ?_, fun a b => ?_⟩, by omega, ?_, fun a ha => ?_, ?_, ?_,
    ?_, ?_⟩
  · unfold time
    have hT1 : R * C * d.totient * (RotW.time d β + 14 * d + 21 + 2) ≤
        R * C * d * (RotW.time d β + 14 * d + 23) := by
      calc R * C * d.totient * (RotW.time d β + 14 * d + 21 + 2)
          = R * C * d.totient * (RotW.time d β + 14 * d + 23) := by ring
        _ ≤ R * C * d * (RotW.time d β + 14 * d + 23) := Nat.mul_le_mul_right _ hRCφ
    omega
  · rw [hk res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_res]
  · rw [q_mem f (by omega), x0_f]
  · rw [q_mem (f + 1) (by omega), x0_f1]
  · exact (q_cells a b (outIdx_lt a.2 b.2)).2.2.2
  · have : R * C * d.totient * RotW.alloc d β ≤ R * C * d * RotW.alloc d β := Nat.mul_le_mul_right _ hRCφ
    omega
  · rw [q_mem a (by omega), x0_lo a ha]
  · rw [hk beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_beta]
  · rw [hk half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_half]
  · rw [hk pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_pt]
  · rw [hk pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x0_pe]

/-- **The flat block regular representation on renamed registers.** `RegRepW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 160 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {d R C f T P β : ℕ} {E : Matrix (Fin R) (Fin C) (CycVec d)} (hd : 0 < d)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hpt : x.regs (g pt) = T) (hT : ZTabAt w x.mem T d f) (hpe : x.regs (g pe) = P) (hE : CycMatAt w x.mem P E f)
    (hEb : ∀ r c i, ratBits (E r c i) ≤ β) (hfit : Fits w (f + alloc R C d β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time R C d β) ∧ y.regs (g res) = f ∧
      MatAt w y.mem f (flatRegRep E) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc R C d β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pt) = T ∧ y.regs (g pe) = P ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd hbeta hhalf hf hpt hT hpe hE hEb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end RegRepW

end ShortestVectorLIP.WordRAM.IqsW
