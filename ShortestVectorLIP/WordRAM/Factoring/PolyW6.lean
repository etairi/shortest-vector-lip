import ShortestVectorLIP.WordRAM.Factoring.PolyW5

/-!
# Polynomial tools of [LLL82, §3] on the word RAM, VI: the inverse modulo a monic polynomial

This file implements on residue lists the inverse `invModF g h` of `Factoring/PolyList.lean`
(the half-extended Euclidean algorithm of [vzGG, Algorithm 3.6] with the cofactor reduced modulo
`h`), used by the Hensel lift (`henselLift`, the inverse `t` of `ḡ` modulo `h̄`). The program runs
the `|h| + 1` steps of `invModStep` on the state `((x₁, s₁), (x₂, s₂))`: a test of
`trim x₂ = []` (`TrimRes`), and otherwise `(x₂, s₂)` and `((x₁ mod x₂), (s₁ − (x₁ div x₂) s₂) mod h)`
(`DivModFRes`, `MulRes`, `AxpyRes` with the scalar `−1`, `ModMonicRes`; `invModStep_eq`); then
`smul (lead x₁)⁻¹ s₁` (`invModF_eq`).

For a monic `h`, every list of the state has at most `|h|` entries (`InvLen`, `invLen_iterate`),
which gives the closed-form bounds `stepTime |h| p` and `stepAlloc |h|` of one step. The program
computes the Level-F function on every input; the monicity of `h` is used only for these bounds.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace PolyW

variable {K : Type*} [Field K] [DecidableEq K]

/-- A step of the half-extended Euclidean algorithm by the trimmed length and the linear
operation. -/
theorem invModStep_eq (h : List K) (st : (List K × List K) × (List K × List K)) :
    invModStep h st = if (trim st.2.1).length = 0 then st
      else (st.2, ((divModF st.1.1 st.2.1).2,
        modMonic (axpyL st.1.2 (-1) (mul (divModF st.1.1 st.2.1).1 st.2.2) 0) h)) := by
  unfold invModStep
  simp only [List.length_eq_zero_iff, sub_eq_axpyL]

/-- `invModF` through the linear operation. -/
theorem invModF_eq (g h : List K) :
    invModF g h = axpyL [] (lead ((invModStep h)^[h.length + 1]
        ((h, []), (modMonic g h, modMonic [1] h))).1.1)⁻¹
      ((invModStep h)^[h.length + 1] ((h, []), (modMonic g h, modMonic [1] h))).1.2 0 := by
  rw [invModF, ← smul_eq_axpyL]

/-- The lists of the state have at most `L` entries. -/
def InvLen (L : ℕ) (st : (List K × List K) × (List K × List K)) : Prop :=
  st.1.1.length ≤ L ∧ st.1.2.length ≤ L ∧ st.2.1.length ≤ L ∧ st.2.2.length ≤ L

/-- The degree is below the length. -/
theorem deg_le_length (l : List K) : deg l ≤ l.length := by
  have := length_trim_le l
  unfold deg
  omega

/-- The start of the algorithm, for a monic `h`. -/
theorem invLen_init {g h : List K} (hh : (toPoly h).Monic) :
    InvLen h.length ((h, []), (modMonic g h, modMonic [1] h)) := by
  have h1 := length_modMonic_le (f := g) hh
  have h2 := length_modMonic_le (f := [1]) hh
  have h3 := deg_le_length h
  exact ⟨le_rfl, by simp, show (modMonic g h).length ≤ h.length by omega,
    show (modMonic [1] h).length ≤ h.length by omega⟩

/-- A step keeps the lists within `|h|` entries, for a monic `h`. -/
theorem invLen_step {h : List K} (hh : (toPoly h).Monic)
    {st : (List K × List K) × (List K × List K)} (hI : InvLen h.length st) :
    InvLen h.length (invModStep h st) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  unfold invModStep
  split_ifs
  · exact ⟨h1, h2, h3, h4⟩
  · have h5 := length_divModF_snd_le st.1.1 st.2.1
    have h6 := length_modMonic_le
      (f := sub st.1.2 (mul (divModF st.1.1 st.2.1).1 st.2.2)) hh
    have h7 := deg_le_length h
    exact ⟨h3, h4, by simp only; omega, by simp only; omega⟩

/-- The lists stay within `|h|` entries along the algorithm, for a monic `h`. -/
theorem invLen_iterate {g h : List K} (hh : (toPoly h).Monic) (t : ℕ) :
    InvLen h.length ((invModStep h)^[t] ((h, []), (modMonic g h, modMonic [1] h))) := by
  induction t with
  | zero => exact invLen_init hh
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact invLen_step hh ih

end PolyW

/-- The cost of the product is monotone in the lengths. -/
theorem MulRes.time_mono {La Lb Na Nb : ℕ} (ha : La ≤ Na) (hb : Lb ≤ Nb) :
    MulRes.time La Lb ≤ MulRes.time Na Nb := by
  unfold MulRes.time MulRes.stepTime
  have := Nat.mul_le_mul ha (show 58 * (La + Lb) + 112 + 2 ≤ 58 * (Na + Nb) + 112 + 2 by omega)
  omega

/-- The allocation of the product is monotone in the lengths. -/
theorem MulRes.alloc_mono {La Lb Na Nb : ℕ} (ha : La ≤ Na) (hb : Lb ≤ Nb) :
    MulRes.alloc La Lb ≤ MulRes.alloc Na Nb := by
  unfold MulRes.alloc MulRes.stepAlloc
  have := Nat.mul_le_mul ha (show 2 * (La + Lb) + 3 ≤ 2 * (Na + Nb) + 3 by omega)
  omega

/-- The cost of the remainder is monotone in the lengths. -/
theorem ModMonicRes.time_mono {La Lb Na Nb : ℕ} (ha : La ≤ Na) (hb : Lb ≤ Nb) :
    ModMonicRes.time La Lb ≤ ModMonicRes.time Na Nb := by
  unfold ModMonicRes.time DivModMonicRes.time DivModMonicRes.stepTime TrimRes.time
  have := Nat.mul_le_mul ha (show 70 * La + 110 + 2 ≤ 70 * Na + 110 + 2 by omega)
  omega

/-- The allocation of the remainder is monotone in the length. -/
theorem ModMonicRes.alloc_mono {La Na : ℕ} (ha : La ≤ Na) :
    ModMonicRes.alloc La ≤ ModMonicRes.alloc Na := by
  unfold ModMonicRes.alloc DivModMonicRes.alloc DivModMonicRes.stepAlloc
  have := Nat.mul_le_mul ha (show 2 * La + 2 ≤ 2 * Na + 2 by omega)
  omega

/-! ### The inverse modulo `h` -/

namespace InvModFRes

/-- Input: the list `g` (a view; preserved). -/
abbrev pg : Fin 101 := 65
/-- Input: the length of `g` (preserved). -/
abbrev lg : Fin 101 := 66
/-- Input: the modulus `h` (a view; preserved). -/
abbrev ph : Fin 101 := 67
/-- Input: the length of `h` (preserved). -/
abbrev lh : Fin 101 := 68
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 101 := 69
/-- The frontier. -/
abbrev frontier : Fin 101 := 70
/-- Output: the address of `invModF g h`. -/
abbrev res : Fin 101 := 71
/-- Constant one. -/
abbrev one : Fin 101 := 72
/-- Constant zero. -/
abbrev zero : Fin 101 := 73
/-- The step counter. -/
abbrev tt : Fin 101 := 74
/-- The number `|h| + 1` of steps. -/
abbrev nn : Fin 101 := 75
/-- The remainder `x₁`. -/
abbrev x1 : Fin 101 := 76
/-- Its length. -/
abbrev lx1 : Fin 101 := 77
/-- The cofactor `s₁`. -/
abbrev s1 : Fin 101 := 78
/-- Its length. -/
abbrev ls1 : Fin 101 := 79
/-- The remainder `x₂`. -/
abbrev x2 : Fin 101 := 80
/-- Its length. -/
abbrev lx2 : Fin 101 := 81
/-- The cofactor `s₂`. -/
abbrev s2 : Fin 101 := 82
/-- Its length. -/
abbrev ls2 : Fin 101 := 83
/-- A trimmed length. -/
abbrev tl : Fin 101 := 84
/-- A leading coefficient. -/
abbrev ld : Fin 101 := 85
/-- A degree (unused). -/
abbrev dg : Fin 101 := 86
/-- The quotient `x₁ div x₂`. -/
abbrev rq : Fin 101 := 87
/-- The remainder `x₁ mod x₂`. -/
abbrev rr : Fin 101 := 88
/-- The product `(x₁ div x₂) s₂`. -/
abbrev pm : Fin 101 := 89
/-- Its length. -/
abbrev lpm : Fin 101 := 90
/-- The difference `s₁ − (x₁ div x₂) s₂`. -/
abbrev pd : Fin 101 := 91
/-- Its length. -/
abbrev lpd : Fin 101 := 92
/-- The new cofactor. -/
abbrev pn : Fin 101 := 93
/-- The inverse of the leading coefficient. -/
abbrev iv : Fin 101 := 94
/-- The indicator of a step that is not finished. -/
abbrev go : Fin 101 := 95
/-- The list `[1]`. -/
abbrev pO : Fin 101 := 96
/-- Its length `1`. -/
abbrev lO : Fin 101 := 97
/-- The representative `p − 1` of `−1`. -/
abbrev neg1 : Fin 101 := 98
/-- The length of the quotient. -/
abbrev lq : Fin 101 := 99
/-- Address scratch. -/
abbrev addr : Fin 101 := 100

theorem h8 : 8 ≤ 101 := by norm_num
theorem h11 : 11 ≤ 101 := by norm_num
theorem h18 : 18 ≤ 101 := by norm_num
theorem h35 : 35 ≤ 101 := by norm_num
theorem h62 : 62 ≤ 101 := by norm_num
theorem h65 : 65 ≤ 101 := by norm_num

/-- A register of the program outside the banks. -/
theorem nb8 (j : Fin 101) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h8 i ≠ j :=
  fun i => natBank_ne h8 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb11 (j : Fin 101) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb18 (j : Fin 101) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb35 (j : Fin 101) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h35 i ≠ j :=
  fun i => natBank_ne h35 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb62 (j : Fin 101) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb65 (j : Fin 101) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h65 i ≠ j :=
  fun i => natBank_ne h65 hj i

/-- One step of the half-extended Euclidean algorithm. -/
def step : Code .standard 101 := ram[
  ⟪TrimRes.call h11 x2 lx2 tl ld dg⟫;
  go ← one - tl; go ← one - go;
  if zero < go then [
    ⟪DivModFRes.call h65 x1 lx1 x2 lx2 pp frontier rq rr⟫; lq ← *rq;
    ⟪MulRes.call h35 rq lq s2 ls2 pp frontier pm⟫; lpm ← *pm;
    ⟪AxpyRes.call h18 s1 ls1 pm lpm neg1 zero pp frontier pd⟫; lpd ← *pd;
    ⟪ModMonicRes.call h62 pd lpd ph lh pp frontier pn⟫;
    x1 ← x2; lx1 ← lx2; s1 ← s2; ls1 ← ls2; x2 ← rr; lx2 ← *rr; s2 ← pn; ls2 ← *pn ]
    else [ go ← go ];
  tt ← tt + one ]

/-- **The inverse modulo `h`** `invModF g h`: the lists `[1]` and `[]`, the start
`((h, []), (g mod h, 1 mod h))`, `|h| + 1` steps, and the cofactor `s₁` scaled by the inverse of
the leading coefficient of `x₁`. -/
def program : Code .standard 101 := ram[
  one ← #1; zero ← #0;
  pO ← frontier; *pO ← one; addr ← pO + one; *addr ← one; frontier ← addr + one; lO ← #1;
  s1 ← frontier; *s1 ← zero; frontier ← frontier + one; ls1 ← #0;
  x1 ← ph; lx1 ← lh;
  ⟪ModMonicRes.call h62 pg lg ph lh pp frontier x2⟫; lx2 ← *x2;
  ⟪ModMonicRes.call h62 pO lO ph lh pp frontier s2⟫; ls2 ← *s2;
  neg1 ← pp - one; nn ← lh + one; tt ← #0;
  while tt < nn do [ ⟪step⟫ ];
  ⟪TrimRes.call h11 x1 lx1 tl ld dg⟫;
  ⟪InvRes.call h8 ld pp iv⟫;
  ⟪AxpyRes.call h18 s1 zero s1 ls1 iv zero pp frontier res⟫ ]

/-- The instruction bound of one step, for `|h| ≤ L`. -/
def stepTime (L p : ℕ) : ℕ :=
  DivModFRes.time L L p + MulRes.time L L + ModMonicRes.time (2 * L) L + 70 * L + 90

/-- The cells allocated by one step, for `|h| ≤ L`. -/
def stepAlloc (L : ℕ) : ℕ :=
  DivModFRes.alloc L L + MulRes.alloc L L + (2 * L + 1) + ModMonicRes.alloc (2 * L)

/-- The instruction bound, for `|g| = Lg` and `|h| = L`. -/
def time (Lg L p : ℕ) : ℕ :=
  ModMonicRes.time Lg L + ModMonicRes.time 1 L + (L + 1) * (stepTime L p + 2) + 41 * L + 5 * p +
    100

/-- The cells allocated, for `|g| = Lg` and `|h| = L`. -/
def alloc (Lg L : ℕ) : ℕ :=
  3 + ModMonicRes.alloc Lg + ModMonicRes.alloc 1 + (L + 1) * stepAlloc L + L + 1

/-- The state after `t` steps. -/
def st {p : ℕ} [Fact p.Prime] (g h : List (ZMod p)) (t : ℕ) :
    (List (ZMod p) × List (ZMod p)) × (List (ZMod p) × List (ZMod p)) :=
  (invModStep h)^[t] ((h, []), (modMonic g h, modMonic [1] h))

/-- The loop invariant after `t` steps. -/
def Inv {p : ℕ} [Fact p.Prime] (G H F₀ E : ℕ) (M : ℕ → ℕ) (g h : List (ZMod p)) (t : ℕ)
    (y : Data 101) : Prop :=
  y.regs pg = G ∧ y.regs lg = g.length ∧ y.regs ph = H ∧ y.regs lh = h.length ∧
    y.regs pp = p ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs nn = h.length + 1 ∧
    y.regs neg1 = p - 1 ∧
    ResView y.mem (y.regs x1) (st g h t).1.1 (y.regs frontier) ∧
    y.regs lx1 = (st g h t).1.1.length ∧
    ResView y.mem (y.regs s1) (st g h t).1.2 (y.regs frontier) ∧
    y.regs ls1 = (st g h t).1.2.length ∧
    ResView y.mem (y.regs x2) (st g h t).2.1 (y.regs frontier) ∧
    y.regs lx2 = (st g h t).2.1.length ∧
    ResView y.mem (y.regs s2) (st g h t).2.2 (y.regs frontier) ∧
    y.regs ls2 = (st g h t).2.2.length ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + t * E ∧ ∀ q < F₀, y.mem q = M q

/-- The representative of `−1` is `p − 1`. -/
theorem val_neg_one_eq {p : ℕ} (hp1 : 1 < p) : ((-1 : ZMod p)).val = p - 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [ZMod.neg_val', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 2000000 in
/-- **One step** keeps the invariant. -/
theorem step_exec {w p : ℕ} [hpr : Fact p.Prime] (hp : p < radix w) {g h : List (ZMod p)}
    (hmon : (toPoly h).Monic) {G H F₀ : ℕ} {M : ℕ → ℕ} (hh : ResView M H h F₀)
    (hfit : Fits w (F₀ + (h.length + 1) * stepAlloc h.length)) (y : Data 101)
    (hy : Inv G H F₀ (stepAlloc h.length) M g h (y.regs tt) y)
    (hn : y.regs tt < h.length + 1) :
    ∃ z, ExecWithin w step y z (stepTime h.length p) ∧
      Inv G H F₀ (stepAlloc h.length) M g h (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpg, hlg, hph, hlh, hpp, hone, hzero, hnn, hneg1, hx1, hlx1, hs1, hls1, hx2, hlx2,
    hs2, hls2, hF0, hFE, hM⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at hx1 hlx1 hs1 hls1 hx2 hlx2 hs2 hls2 hFE hn ⊢
  obtain ⟨X1, hX1⟩ : ∃ P, y.regs x1 = P := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ P, y.regs s1 = P := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ P, y.regs x2 = P := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ P, y.regs s2 = P := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hX1, hF] at hx1
  rw [hS1, hF] at hs1
  rw [hX2, hF] at hx2
  rw [hS2, hF] at hs2
  rw [hF] at hF0 hFE
  have hp1 : 1 < p := hpr.out.one_lt
  have : NeZero p := ⟨by omega⟩
  set L := h.length with hL
  set E := stepAlloc L with hE
  set a1 := (st g h t).1.1 with ha1
  set b1 := (st g h t).1.2 with hb1
  set a2 := (st g h t).2.1 with ha2
  set b2 := (st g h t).2.2 with hb2
  obtain ⟨la1, lb1, la2, lb2⟩ := PolyW.invLen_iterate (g := g) hmon t
  have la1' : a1.length ≤ L := la1
  have lb1' : b1.length ≤ L := lb1
  have la2' : a2.length ≤ L := la2
  have lb2' : b2.length ≤ L := lb2
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hstepE : (t + 1) * E = t * E + E := by ring
  have htE : (t + 1) * E ≤ (L + 1) * E := Nat.mul_le_mul_right E hn
  have hE1 : 1 ≤ E := by
    unfold E stepAlloc DivModFRes.alloc
    omega
  have hfF : Fits w F := hfit.of_le (by omega)
  have hfn : Fits w (t + 1) := hfit.of_le (by
    have : L + 1 ≤ (L + 1) * E := Nat.le_mul_of_pos_right _ hE1
    omega)
  refine WP.exists_execWithin ?_
  unfold step
  refine WP.seq ?_
  wram_call (TrimRes.call_exec h11 (nb11 lx2) (nb11 tl) (nb11 ld) (by decide) (by decide)
    (by decide) hp y (l := a2) (f := F) (by rw [hX2]; exact hx2) hlx2 hfF)
    with y₁ ⟨h₁tl, -, -, h₁m, h₁r⟩
  have g₁ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ tl → j ≠ ld → j ≠ dg → y₁.regs j = y.regs j :=
    fun j hj b₁ b₂ b₃ => h₁r j (nb11 j hj) b₁ b₂ b₃
  have hst := PolyW.invModStep_eq h (st g h t)
  have k₁one : y₁.regs one = 1 := by
    rw [g₁ one (by decide) (by decide) (by decide) (by decide)]; exact hone
  have k₁zero : y₁.regs zero = 0 := by
    rw [g₁ zero (by decide) (by decide) (by decide) (by decide)]; exact hzero
  have k₁tt : y₁.regs tt = t := by
    rw [g₁ tt (by decide) (by decide) (by decide) (by decide)]; exact htv
  have k₁x1 : y₁.regs x1 = X1 := by
    rw [g₁ x1 (by decide) (by decide) (by decide) (by decide)]; exact hX1
  have k₁lx1 : y₁.regs lx1 = a1.length := by
    rw [g₁ lx1 (by decide) (by decide) (by decide) (by decide)]; exact hlx1
  have k₁x2 : y₁.regs x2 = X2 := by
    rw [g₁ x2 (by decide) (by decide) (by decide) (by decide)]; exact hX2
  have k₁lx2 : y₁.regs lx2 = a2.length := by
    rw [g₁ lx2 (by decide) (by decide) (by decide) (by decide)]; exact hlx2
  have k₁s1 : y₁.regs s1 = S1 := by
    rw [g₁ s1 (by decide) (by decide) (by decide) (by decide)]; exact hS1
  have k₁ls1 : y₁.regs ls1 = b1.length := by
    rw [g₁ ls1 (by decide) (by decide) (by decide) (by decide)]; exact hls1
  have k₁s2 : y₁.regs s2 = S2 := by
    rw [g₁ s2 (by decide) (by decide) (by decide) (by decide)]; exact hS2
  have k₁ls2 : y₁.regs ls2 = b2.length := by
    rw [g₁ ls2 (by decide) (by decide) (by decide) (by decide)]; exact hls2
  have k₁pp : y₁.regs pp = p := by
    rw [g₁ pp (by decide) (by decide) (by decide) (by decide)]; exact hpp
  have k₁frontier : y₁.regs frontier = F := by
    rw [g₁ frontier (by decide) (by decide) (by decide) (by decide)]; exact hF
  have k₁neg1 : y₁.regs neg1 = p - 1 := by
    rw [g₁ neg1 (by decide) (by decide) (by decide) (by decide)]; exact hneg1
  have k₁ph : y₁.regs ph = H := by
    rw [g₁ ph (by decide) (by decide) (by decide) (by decide)]; exact hph
  have k₁lh : y₁.regs lh = L := by
    rw [g₁ lh (by decide) (by decide) (by decide) (by decide)]; exact hlh
  have k₁pg : y₁.regs pg = G := by
    rw [g₁ pg (by decide) (by decide) (by decide) (by decide)]; exact hpg
  have k₁lg : y₁.regs lg = g.length := by
    rw [g₁ lg (by decide) (by decide) (by decide) (by decide)]; exact hlg
  have k₁nn : y₁.regs nn = L + 1 := by
    rw [g₁ nn (by decide) (by decide) (by decide) (by decide)]; exact hnn
  by_cases hd : (trim a2).length = 0
  · -- the algorithm has stopped: nothing changes
    rw [← ha2, ite_eq_left hd] at hst
    have hst' : st g h (t + 1) = st g h t := by
      rw [st, Function.iterate_succ_apply', ← st, hst]
    have hgo : 1 - (1 - (trim a2).length) = 0 := by omega
    wram_exec [h₁tl, k₁one, k₁zero, hgo, k₁tt]
    refine ⟨?_, ?_, by wram_simp [k₁tt]⟩
    · unfold TrimRes.time stepTime
      omega
    unfold Inv
    rw [hst']
    wram_simp [k₁pg, k₁lg, k₁ph, k₁lh, k₁pp, k₁one, k₁zero, k₁nn, k₁neg1, k₁x1, k₁lx1, k₁s1,
      k₁ls1, k₁x2, k₁lx2, k₁s2, k₁ls2, k₁frontier, h₁m]
    exact ⟨rfl, rfl, hx1, rfl, hs1, rfl, hx2, rfl, hs2, rfl, hF0, by omega, hM⟩
  · -- a step of the algorithm
    rw [← ha2, ite_eq_right hd] at hst
    set Q := (divModF a1 a2).1 with hQ
    set R := (divModF a1 a2).2 with hR
    set P := mul Q b2 with hP
    set D := PolyW.axpyL b1 (-1) P 0 with hD
    set Nn := modMonic D h with hNn
    have hst' : st g h (t + 1) = ((a2, b2), (R, Nn)) := by
      rw [st, Function.iterate_succ_apply', ← st, hst]
    have hQlen : Q.length ≤ L := (length_divModF_fst_le a1 a2).trans la1'
    have hRlen : R.length ≤ L := (length_divModF_snd_le a1 a2).trans la1'
    have hPlen : P.length ≤ 2 * L := by
      have : P.length ≤ Q.length + b2.length := length_mul_le Q b2
      omega
    have hDlen : D.length ≤ 2 * L := by
      rw [hD, PolyW.length_axpyL]
      omega
    have hgo : 1 - (1 - (trim a2).length) = 1 := by omega
    have ta1 := DivModFRes.time_mono (p := p) la1' la2'
    have aa1 := DivModFRes.alloc_mono la1' la2'
    have ta2 := MulRes.time_mono hQlen lb2'
    have aa2 := MulRes.alloc_mono hQlen lb2'
    have ta3 := ModMonicRes.time_mono (Lb := L) (Nb := L) hDlen le_rfl
    have aa3 := ModMonicRes.alloc_mono hDlen
    have hEv : E = DivModFRes.alloc L L + MulRes.alloc L L + (2 * L + 1) +
        ModMonicRes.alloc (2 * L) := rfl
    wram_exec [h₁tl, k₁one, k₁zero, hgo]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y.mem := by subst hy₂; exact h₁m
    have l₂ : y₂.regs x1 = X1 ∧ y₂.regs lx1 = a1.length ∧ y₂.regs x2 = X2 ∧
        y₂.regs lx2 = a2.length ∧ y₂.regs pp = p ∧ y₂.regs frontier = F := by
      subst hy₂
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [k₁x1, k₁lx1, k₁x2, k₁lx2, k₁pp, k₁frontier]
    obtain ⟨l₂x1, l₂lx1, l₂x2, l₂lx2, l₂pp, l₂F⟩ := l₂
    wram_call (DivModFRes.call_exec h65 (nb65 lx1) (nb65 x2) (nb65 lx2) (nb65 pp)
      (nb65 frontier) (nb65 rq) (nb65 rr) (by decide) (by decide) (by decide) hp y₂ (a := a1)
      (b := a2) (f := F) l₂F l₂pp (by rw [l₂x1, em₂]; exact hx1) l₂lx1
      (by rw [l₂x2, em₂]; exact hx2) l₂lx2 (hfit.of_le (by omega)))
      with y₃ ⟨h₃q, h₃Q, h₃r, h₃R, h₃F, h₃m, h₃fr⟩
    have g₃ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ rq → j ≠ rr → j ≠ frontier →
        y₃.regs j = y₂.regs j := fun j hj b₁ b₂ b₃ => h₃fr j (nb65 j hj) b₁ b₂ b₃
    obtain ⟨Qp, hQp⟩ : ∃ q, y₃.regs rq = q := ⟨_, rfl⟩
    obtain ⟨Rp, hRp⟩ : ∃ q, y₃.regs rr = q := ⟨_, rfl⟩
    obtain ⟨F₃, hF₃⟩ : ∃ q, y₃.regs frontier = q := ⟨_, rfl⟩
    rw [hQp, hF₃] at h₃Q
    rw [hRp, hF₃] at h₃R
    rw [hQp] at h₃q
    rw [hRp] at h₃r
    rw [hF₃] at h₃F
    have hlQ : y₃.mem Qp = Q.length := h₃Q.2.1
    wram_exec [hQp, hlQ]
    refine WP.name fun y₄ hy₄ => ?_
    have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
    have l₄ : y₄.regs rq = Qp ∧ y₄.regs lq = Q.length ∧ y₄.regs s2 = S2 ∧
        y₄.regs ls2 = b2.length ∧ y₄.regs pp = p ∧ y₄.regs frontier = F₃ := by
      subst hy₄
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hQp, hlQ, hF₃]
      · rw [g₃ s2 (by decide) (by decide) (by decide) (by decide)]; subst hy₂
        wram_simp [k₁s2]
      · rw [g₃ ls2 (by decide) (by decide) (by decide) (by decide)]; subst hy₂
        wram_simp [k₁ls2]
      · rw [g₃ pp (by decide) (by decide) (by decide) (by decide), l₂pp]
    obtain ⟨l₄rq, l₄lq, l₄s2, l₄ls2, l₄pp, l₄F⟩ := l₄
    have hm₃ : ∀ q < F, y₃.mem q = y.mem q := fun q hq => by rw [h₃m q hq, em₂]
    have hF₃F : F ≤ F₃ := by have := h₃Q.1; omega
    wram_call (MulRes.call_exec h35 (nb35 lq) (nb35 s2) (nb35 ls2) (nb35 pp) (nb35 frontier)
      (nb35 pm) (by decide) hp hp1 y₄ (a := Q) (b := b2) (f := F₃) l₄F l₄pp
      (by rw [l₄rq, em₄]; exact h₃Q.toView) l₄lq
      (by rw [l₄s2, em₄]; exact (hs2.mono_mem fun q hq => hm₃ q hq).mono hF₃F) l₄ls2
      (hfit.of_le (by omega)))
      with y₅ ⟨h₅pm, h₅P, h₅F, h₅m, h₅fr⟩
    have g₅ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ pm → j ≠ frontier → y₅.regs j = y₄.regs j :=
      fun j hj b₁ b₂ => h₅fr j (nb35 j hj) b₁ b₂
    obtain ⟨Pp, hPp⟩ : ∃ q, y₅.regs pm = q := ⟨_, rfl⟩
    obtain ⟨F₅, hF₅⟩ : ∃ q, y₅.regs frontier = q := ⟨_, rfl⟩
    rw [hPp, hF₅] at h₅P
    rw [hPp] at h₅pm
    rw [hF₅] at h₅F
    have hlP : y₅.mem Pp = P.length := h₅P.2.1
    wram_exec [hPp, hlP]
    refine WP.name fun y₆ hy₆ => ?_
    have em₆ : y₆.mem = y₅.mem := by subst hy₆; rfl
    have hm₅ : ∀ q < F, y₅.mem q = y.mem q := fun q hq => by
      rw [h₅m q (by omega), em₄, hm₃ q hq]
    have hF₅F₃ : F₃ ≤ F₅ := by have := h₅P.1; omega
    have l₆ : y₆.regs s1 = S1 ∧ y₆.regs ls1 = b1.length ∧ y₆.regs pm = Pp ∧
        y₆.regs lpm = P.length ∧ y₆.regs neg1 = p - 1 ∧ y₆.regs zero = 0 ∧ y₆.regs pp = p ∧
        y₆.regs frontier = F₅ := by
      subst hy₆
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPp, hlP, hF₅]
      · rw [g₅ s1 (by decide) (by decide) (by decide)]; subst hy₄
        wram_simp; rw [g₃ s1 (by decide) (by decide) (by decide) (by decide)]; subst hy₂
        wram_simp [k₁s1]
      · rw [g₅ ls1 (by decide) (by decide) (by decide)]; subst hy₄
        wram_simp; rw [g₃ ls1 (by decide) (by decide) (by decide) (by decide)]; subst hy₂
        wram_simp [k₁ls1]
      · rw [g₅ neg1 (by decide) (by decide) (by decide)]; subst hy₄
        wram_simp; rw [g₃ neg1 (by decide) (by decide) (by decide) (by decide)]; subst hy₂
        wram_simp [k₁neg1]
      · rw [g₅ zero (by decide) (by decide) (by decide)]; subst hy₄
        wram_simp; rw [g₃ zero (by decide) (by decide) (by decide) (by decide)]; subst hy₂
        wram_simp [k₁zero]
      · rw [g₅ pp (by decide) (by decide) (by decide), l₄pp]
    obtain ⟨l₆s1, l₆ls1, l₆pm, l₆lpm, l₆neg1, l₆z, l₆pp, l₆F⟩ := l₆
    have hDlen' : (PolyW.axpyL b1 (-1) P 0).length = D.length := rfl
    wram_call (AxpyRes.call_exec h18 (nb18 ls1) (nb18 pm) (nb18 lpm) (nb18 neg1) (nb18 zero)
      (nb18 pp) (nb18 frontier) (nb18 pd) (by decide) hp y₆ (a := b1) (b := P) (c := -1)
      (k := 0) (f := F₅) l₆F l₆pp (by rw [l₆neg1, val_neg_one_eq hp1]) l₆z
      (by rw [l₆s1, em₆]; exact ((hs1.mono_mem fun q hq => hm₅ q hq).mono (by omega)))
      l₆ls1 (by rw [l₆pm, em₆]; exact h₅P.toView) l₆lpm (hfit.of_le (by omega)))
      with y₇ ⟨h₇pd, h₇D, h₇F, h₇m, h₇fr⟩
    rw [← hD] at h₇D h₇F
    have g₇ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ pd → j ≠ frontier → y₇.regs j = y₆.regs j :=
      fun j hj b₁ b₂ => h₇fr j (nb18 j hj) b₁ b₂
    have hlD : y₇.mem F₅ = D.length := h₇D.2.1
    wram_exec [h₇pd, hlD]
    refine WP.name fun y₈ hy₈ => ?_
    have em₈ : y₈.mem = y₇.mem := by subst hy₈; rfl
    have hm₇ : ∀ q < F, y₇.mem q = y.mem q := fun q hq => by
      rw [h₇m q (by omega), em₆, hm₅ q hq]
    have l₈ : y₈.regs pd = F₅ ∧ y₈.regs lpd = D.length ∧ y₈.regs ph = H ∧ y₈.regs lh = L ∧
        y₈.regs pp = p ∧ y₈.regs frontier = F₅ + D.length + 1 := by
      subst hy₈
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [h₇pd, hlD, h₇F]
      · rw [g₇ ph (by decide) (by decide) (by decide)]; subst hy₆
        wram_simp; rw [g₅ ph (by decide) (by decide) (by decide)]; subst hy₄
        wram_simp; rw [g₃ ph (by decide) (by decide) (by decide) (by decide)]; subst hy₂
        wram_simp [k₁ph]
      · rw [g₇ lh (by decide) (by decide) (by decide)]; subst hy₆
        wram_simp; rw [g₅ lh (by decide) (by decide) (by decide)]; subst hy₄
        wram_simp; rw [g₃ lh (by decide) (by decide) (by decide) (by decide)]; subst hy₂
        wram_simp [k₁lh]
      · rw [g₇ pp (by decide) (by decide) (by decide), l₆pp]
    obtain ⟨l₈pd, l₈lpd, l₈ph, l₈lh, l₈pp, l₈F⟩ := l₈
    have hF₇ : F ≤ F₅ + D.length + 1 := by omega
    wram_call (ModMonicRes.call_exec h62 (nb62 lpd) (nb62 ph) (nb62 lh) (nb62 pp)
      (nb62 frontier) (nb62 pn) (by decide) hp hp1 y₈ (a := D) (b := h)
      (f := F₅ + D.length + 1) l₈F l₈pp (by rw [l₈pd, em₈]; exact h₇D.toView) l₈lpd
      (by
        rw [l₈ph, em₈]
        refine (hh.mono_mem fun q hq => ?_).mono (by omega)
        rw [hm₇ q (by omega), hM q hq])
      l₈lh (hfit.of_le (by omega)))
      with y₉ ⟨h₉pn, h₉N, h₉F, h₉m, h₉fr⟩
    have g₉ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ pn → j ≠ frontier → y₉.regs j = y₈.regs j :=
      fun j hj b₁ b₂ => h₉fr j (nb62 j hj) b₁ b₂
    obtain ⟨Pn, hPn⟩ : ∃ q, y₉.regs pn = q := ⟨_, rfl⟩
    obtain ⟨F₉, hF₉⟩ : ∃ q, y₉.regs frontier = q := ⟨_, rfl⟩
    rw [hPn, hF₉] at h₉N
    rw [hPn] at h₉pn
    rw [hF₉] at h₉F
    have thru : ∀ j : Fin 101, 65 ≤ j.val → j ≠ pn → j ≠ frontier → j ≠ lpd → j ≠ pd →
        j ≠ lpm → j ≠ pm → j ≠ lq → j ≠ rq → j ≠ rr → j ≠ go → j ≠ tl → j ≠ ld → j ≠ dg →
        y₉.regs j = y.regs j := by
      intro j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ b₁₃
      rw [g₉ j hj b₁ b₂]
      subst hy₈
      wram_simp
      rw [g₇ j hj b₄ b₂]
      subst hy₆
      wram_simp
      rw [g₅ j hj b₆ b₂]
      subst hy₄
      wram_simp
      rw [g₃ j hj b₈ b₉ b₂]
      subst hy₂
      wram_simp
      exact g₁ j hj b₁₁ b₁₂ b₁₃
    have hrr : y₉.regs rr = Rp := by
      rw [g₉ rr (by decide) (by decide) (by decide)]
      subst hy₈
      wram_simp
      rw [g₇ rr (by decide) (by decide) (by decide)]
      subst hy₆
      wram_simp
      rw [g₅ rr (by decide) (by decide) (by decide)]
      subst hy₄
      wram_simp [hRp]
    have hm₉ : ∀ q < F₃, y₉.mem q = y₃.mem q := fun q hq => by
      rw [h₉m q (by omega), em₈, h₇m q (by omega), em₆, h₅m q hq, em₄]
    have hlR : y₉.mem Rp = R.length := by
      rw [hm₉ Rp (by have := h₃R.1; omega)]
      exact h₃R.2.1
    have hlN : y₉.mem Pn = Nn.length := h₉N.2.1
    have e_x2 := thru x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have e_lx2 := thru lx2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have e_s2 := thru s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have e_ls2 := thru ls2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have e_tt := thru tt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have e_one := thru one (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    clear hy₂ hy₄ hy₆ hy₈
    have z₁ : F ≤ F₉ := by have := h₉N.1; omega
    have z₂ : F₉ ≤ F₀ + (t + 1) * E := by omega
    have z₃ : F₃ ≤ F₉ := by have := h₉N.1; omega
    wram_exec [e_x2, hX2, e_lx2, hlx2, e_s2, hS2, e_ls2, hls2, hrr, hlR, hPn, hlN, e_tt, htv,
      e_one, hone]
    refine ⟨?_, ?_, by wram_simp [e_tt, htv]⟩
    · have e₁ : (PolyW.axpyL b1 (-1) P 0).length = D.length := rfl
      have e₂ : ((invModStep h)^[t] ((h, []), (modMonic g h, modMonic [1] h))).2.1.length =
          a2.length := rfl
      have e₃ : (st g h t).2.1.length = a2.length := rfl
      have e₄ : ModMonicRes.time D.length h.length = ModMonicRes.time D.length L := rfl
      unfold TrimRes.time AxpyRes.time stepTime
      omega
    unfold Inv
    rw [hst']
    have r_pg := thru pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have r_lg := thru lg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have r_ph := thru ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have r_lh := thru lh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have r_pp := thru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have r_zero := thru zero (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have r_nn := thru nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have r_neg1 := thru neg1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have hmF : ∀ q < F, y₉.mem q = y.mem q := fun q hq => by rw [hm₉ q (by omega), hm₃ q hq]
    wram_simp [r_pg, r_lg, r_ph, r_lh, r_pp, e_one, r_zero, r_nn, r_neg1, hpg, hlg, hph, hlh, hpp,
      hone, hzero, hnn, hneg1, e_x2, hX2, e_lx2, hlx2, e_s2, hS2, e_ls2, hls2, hrr, hlR, hPn,
      hlN, hF₉]
    exact ⟨rfl, rfl, (hx2.mono_mem fun q hq => hmF q hq).mono z₁,
      (hs2.mono_mem fun q hq => hmF q hq).mono z₁,
      (h₃R.toView.mono_mem fun q hq => hm₉ q hq).mono z₃, h₉N.toView, by omega, z₂,
      fun q hq => by rw [hmF q (by omega), hM q hq]⟩

set_option maxHeartbeats 2000000 in
/-- **The inverse modulo a monic polynomial on residue lists.** For a prime `p < radix w` in `pp`,
views of `g` at `pg` and of a monic `h` at `ph` below the frontier `f`, with their lengths in `lg`
and `lh`, the program writes `invModF g h` at an address `≥ f` left in `res`, below the new
frontier, within `time |g| |h| p` instructions and `alloc |g| |h|` cells. Memory below `f` and the
input registers are unchanged. (The program computes the Level-F function on every input; the
monicity of `h` is used for the bounds.) -/
theorem exec {w p : ℕ} [hpr : Fact p.Prime] (hp : p < radix w) (x : Data 101)
    {g h : List (ZMod p)} (hmon : (toPoly h).Monic) {f : ℕ} (hf : x.regs frontier = f)
    (hpp : x.regs pp = p) (hg : ResView x.mem (x.regs pg) g f) (hlg : x.regs lg = g.length)
    (hh : ResView x.mem (x.regs ph) h f) (hlh : x.regs lh = h.length)
    (hfit : Fits w (f + alloc g.length h.length)) :
    ∃ y, ExecWithin w program x y (time g.length h.length p) ∧
      f ≤ y.regs res ∧ ResListAt y.mem (y.regs res) (invModF g h) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc g.length h.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pg = x.regs pg ∧ y.regs lg = g.length ∧ y.regs ph = x.regs ph ∧
      y.regs lh = h.length ∧ y.regs pp = p := by
  have hp1 : 1 < p := hpr.out.one_lt
  have : NeZero p := ⟨by omega⟩
  obtain ⟨G, hG⟩ : ∃ A, x.regs pg = A := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ A, x.regs ph = A := ⟨_, rfl⟩
  rw [hG] at hg ⊢
  rw [hH] at hh ⊢
  set L := h.length with hL
  set E := stepAlloc L with hE
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hGf := hg.1
  have hHf := hh.1
  have hallocv : alloc g.length L =
      3 + ModMonicRes.alloc g.length + ModMonicRes.alloc 1 + (L + 1) * E + L + 1 := rfl
  have hval1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hf, hH, hlh]
  refine WP.name fun x₁ hx₁ => ?_
  have m₁ : (∀ q < f, x₁.mem q = x.mem q) ∧ x₁.mem f = 1 ∧ x₁.mem (f + 1) = 1 ∧
      x₁.mem (f + 2) = 0 := by
    subst hx₁
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨fun q hq => ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [show f + 2 = f + 1 + 1 by omega, Function.update_self]
  obtain ⟨m₁a, m₁f, m₁f1, m₁f2⟩ := m₁
  have k₁ : x₁.regs pg = G ∧ x₁.regs lg = g.length ∧ x₁.regs ph = H ∧ x₁.regs lh = L ∧
      x₁.regs pp = p ∧ x₁.regs frontier = f + 1 + 1 + 1 ∧ x₁.regs pO = f ∧ x₁.regs lO = 1 ∧
      x₁.regs s1 = f + 1 + 1 ∧ x₁.regs x1 = H := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hG, hlg, hH, hlh, hpp, hf]
  obtain ⟨k₁pg, k₁lg, k₁ph, k₁lh, k₁pp, k₁F, k₁pO, k₁lO, k₁s1, k₁x1⟩ := k₁
  have hg₁ : ResView x₁.mem G g (f + 1 + 1 + 1) :=
    (hg.mono_mem fun q hq => m₁a q hq).mono (by omega)
  have hh₁ : ResView x₁.mem H h (f + 1 + 1 + 1) :=
    (hh.mono_mem fun q hq => m₁a q hq).mono (by omega)
  wram_call (ModMonicRes.call_exec h62 (nb62 lg) (nb62 ph) (nb62 lh) (nb62 pp) (nb62 frontier)
    (nb62 x2) (by decide) hp hp1 x₁ (a := g) (b := h) (f := f + 1 + 1 + 1) k₁F k₁pp
    (by rw [k₁pg]; exact hg₁) k₁lg (by rw [k₁ph]; exact hh₁) k₁lh
    (hfit.of_le (by omega)))
    with x₂ ⟨h₂x2, h₂X, h₂F, h₂m, h₂fr⟩
  have g₂ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ x2 → j ≠ frontier → x₂.regs j = x₁.regs j :=
    fun j hj b₁ b₂ => h₂fr j (nb62 j hj) b₁ b₂
  obtain ⟨X2, hX2⟩ : ∃ q, x₂.regs x2 = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ q, x₂.regs frontier = q := ⟨_, rfl⟩
  rw [hX2, hF₂] at h₂X
  rw [hX2] at h₂x2
  rw [hF₂] at h₂F
  have hlX2 : x₂.mem X2 = (modMonic g h).length := h₂X.2.1
  wram_exec [hX2, hlX2]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have hm₂ : ∀ q < f + 1 + 1 + 1, x₂.mem q = x₁.mem q := fun q hq => h₂m q hq
  have hOview : ResView x₃.mem f ([1] : List (ZMod p)) F₂ := by
    refine ⟨by simp; have := h₂X.1; omega, fun i hi => ?_⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    rw [em₃, hm₂ _ (by omega), show f + 1 + 0 = f + 1 by omega, m₁f1]
    simp [hval1]
  have k₃ : x₃.regs pO = f ∧ x₃.regs lO = 1 ∧ x₃.regs ph = H ∧ x₃.regs lh = L ∧
      x₃.regs pp = p ∧ x₃.regs frontier = F₂ := by
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hF₂]
    · rw [g₂ pO (by decide) (by decide) (by decide), k₁pO]
    · rw [g₂ lO (by decide) (by decide) (by decide), k₁lO]
    · rw [g₂ ph (by decide) (by decide) (by decide), k₁ph]
    · rw [g₂ lh (by decide) (by decide) (by decide), k₁lh]
    · rw [g₂ pp (by decide) (by decide) (by decide), k₁pp]
  obtain ⟨k₃pO, k₃lO, k₃ph, k₃lh, k₃pp, k₃F⟩ := k₃
  have hmlen : (modMonic g h).length ≤ L :=
    (length_modMonic_le hmon).trans (PolyW.deg_le_length h)
  have hfit₄ : Fits w (F₂ + ModMonicRes.alloc ([1] : List (ZMod p)).length) :=
    hfit.of_le (by simp only [List.length_singleton]; omega)
  have hF₂lo : f + 1 + 1 + 1 ≤ F₂ := by have := h₂X.1; omega
  wram_call (ModMonicRes.call_exec h62 (nb62 lO) (nb62 ph) (nb62 lh) (nb62 pp) (nb62 frontier)
    (nb62 s2) (by decide) hp hp1 x₃ (a := ([1] : List (ZMod p))) (b := h) (f := F₂) k₃F k₃pp
    (by rw [k₃pO]; exact hOview) k₃lO
    (by rw [k₃ph, em₃]; exact (hh₁.mono_mem fun q hq => hm₂ q hq).mono hF₂lo) k₃lh
    hfit₄)
    with x₄ ⟨h₄s2, h₄S, h₄F, h₄m, h₄fr⟩
  have g₄ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ s2 → j ≠ frontier → x₄.regs j = x₃.regs j :=
    fun j hj b₁ b₂ => h₄fr j (nb62 j hj) b₁ b₂
  obtain ⟨S2, hS2⟩ : ∃ q, x₄.regs s2 = q := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ q, x₄.regs frontier = q := ⟨_, rfl⟩
  rw [hS2, hF₀] at h₄S
  rw [hS2] at h₄s2
  rw [hF₀] at h₄F
  have e_a1 : ModMonicRes.alloc ([1] : List (ZMod p)).length = ModMonicRes.alloc 1 := rfl
  have hlS2 : x₄.mem S2 = (modMonic [1] h).length := h₄S.2.1
  have hlen1 : (modMonic ([1] : List (ZMod p)) h).length ≤ L :=
    (length_modMonic_le hmon).trans (PolyW.deg_le_length h)
  have k₄pp : x₄.regs pp = p := by rw [g₄ pp (by decide) (by decide) (by decide), k₃pp]
  have k₄lh : x₄.regs lh = L := by rw [g₄ lh (by decide) (by decide) (by decide), k₃lh]
  have thru₄ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ s2 → j ≠ frontier → j ≠ x2 → j ≠ lx2 →
      x₄.regs j = x₁.regs j := by
    intro j hj b₁ b₂ b₃ b₄
    rw [g₄ j hj b₁ b₂]
    subst hx₃
    wram_simp
    exact g₂ j hj b₃ b₂
  have k₄one : x₄.regs one = 1 := by
    rw [thru₄ one (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp
  have k₄zero : x₄.regs zero = 0 := by
    rw [thru₄ zero (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp
  have hfp : Fits w p := (radix_fits hw).of_le hp.le
  have hfL : Fits w (L + 1) := hfit.of_le (by
    have : L + 1 ≤ (L + 1) * E := Nat.le_mul_of_pos_right _ (by
      unfold E stepAlloc DivModFRes.alloc; omega)
    omega)
  wram_exec [hS2, hlS2, k₄pp, k₄lh, k₄one]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = x₄.mem := by subst hx₅; rfl
  have hF₀lo : F₂ ≤ F₀ := by have := h₄S.1; omega
  have hm₄ : ∀ q < F₂, x₄.mem q = x₂.mem q := fun q hq => by rw [h₄m q hq, em₃]
  have hI : Inv G H F₀ E x₅.mem g h (x₅.regs tt) x₅ := by
    have ht : x₅.regs tt = 0 := by subst hx₅; wram_simp
    rw [ht]
    have hst0 : st g h 0 = ((h, []), (modMonic g h, modMonic [1] h)) := rfl
    unfold Inv
    rw [hst0]
    have r₅ : x₅.regs pg = G ∧ x₅.regs lg = g.length ∧ x₅.regs ph = H ∧ x₅.regs lh = L ∧
        x₅.regs pp = p ∧ x₅.regs one = 1 ∧ x₅.regs zero = 0 ∧ x₅.regs nn = L + 1 ∧
        x₅.regs neg1 = p - 1 ∧ x₅.regs x1 = H ∧ x₅.regs lx1 = L ∧ x₅.regs s1 = f + 1 + 1 ∧
        x₅.regs ls1 = 0 ∧ x₅.regs x2 = X2 ∧ x₅.regs lx2 = (modMonic g h).length ∧
        x₅.regs s2 = S2 ∧ x₅.regs ls2 = (modMonic [1] h).length ∧ x₅.regs frontier = F₀ := by
      have t₁ := fun j hj b₁ b₂ b₃ b₄ => thru₄ j hj b₁ b₂ b₃ b₄
      subst hx₅
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · wram_simp; rw [t₁ pg (by decide) (by decide) (by decide) (by decide) (by decide), k₁pg]
      · wram_simp; rw [t₁ lg (by decide) (by decide) (by decide) (by decide) (by decide), k₁lg]
      · wram_simp; rw [t₁ ph (by decide) (by decide) (by decide) (by decide) (by decide), k₁ph]
      · wram_simp [k₄lh]
      · wram_simp [k₄pp]
      · wram_simp [k₄one]
      · wram_simp [k₄zero]
      · wram_simp [k₄lh, k₄one]
      · wram_simp [k₄pp, k₄one]
      · wram_simp; rw [t₁ x1 (by decide) (by decide) (by decide) (by decide) (by decide), k₁x1]
      · wram_simp; rw [t₁ lx1 (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hx₁; wram_simp [hlh]
      · wram_simp; rw [t₁ s1 (by decide) (by decide) (by decide) (by decide) (by decide), k₁s1]
      · wram_simp; rw [t₁ ls1 (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hx₁; wram_simp
      · wram_simp; rw [g₄ x2 (by decide) (by decide) (by decide)]; subst hx₃; wram_simp [hX2]
      · wram_simp; rw [g₄ lx2 (by decide) (by decide) (by decide)]; subst hx₃
        wram_simp [hX2, hlX2]
      · wram_simp [hS2]
      · wram_simp [hS2, hlS2]
      · wram_simp [hF₀]
    obtain ⟨r₁, r₂, r₃, r₄, r₅', r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅, r₁₆, r₁₇, r₁₈⟩ := r₅
    rw [r₁, r₂, r₃, r₄, r₅', r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄, r₁₅, r₁₆, r₁₇, r₁₈, em₅]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl,
      le_rfl, by omega, fun q _ => rfl⟩
    · refine (hh.mono_mem fun q hq => ?_).mono (by omega)
      rw [h₄m q (by omega), em₃, hm₂ q (by omega), m₁a q hq]
    · refine ⟨by simp; omega, fun i hi => by simp at hi⟩
    · refine (h₂X.toView.mono_mem fun q hq => ?_).mono hF₀lo
      rw [hm₄ q hq]
    · exact h₄S.toView
  have ht₀ : x₅.regs tt = 0 := by subst hx₅; wram_simp
  have hh₅ : ResView x₅.mem H h F₀ := by
    refine (hh.mono_mem fun q hq => ?_).mono (by omega)
    rw [em₅, h₄m q (by omega), em₃, hm₂ q (by omega), m₁a q hq]
  have hfitS : Fits w (F₀ + (L + 1) * E) := hfit.of_le (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := nn) (N := L + 1)
    (T := stepTime L p) (body := step) (fun t y => Inv G H F₀ E x₅.mem g h t y)
    (fun y hy => hy.2.2.2.2.2.2.2.1) (fun y hy hn => step_exec hp hmon hh₅ hfitS y hy hn)
    (by omega) hI
  rw [ht₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpg', hlg', hph', hlh', hpp', hone', hzero', -, -, hx1v, hlx1, hs1v, hls1, -, -, -, -,
    hF0', hFE', hM'⟩ := hyI
  set X := st g h (L + 1) with hX
  obtain ⟨lX1, lX2, -, -⟩ := PolyW.invLen_iterate (g := g) hmon (L + 1)
  have lX1' : X.1.1.length ≤ L := lX1
  have lX2' : X.1.2.length ≤ L := lX2
  have hinv : invModF g h = PolyW.axpyL [] (lead X.1.1)⁻¹ X.1.2 0 := PolyW.invModF_eq g h
  obtain ⟨P1, hP1⟩ : ∃ P, y.regs x1 = P := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ P, y.regs s1 = P := ⟨_, rfl⟩
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hP1, hFy] at hx1v
  rw [hQ1, hFy] at hs1v
  rw [hFy] at hF0' hFE'
  have hFyf : Fits w Fy := hfit.of_le (by omega)
  refine WP.seq ?_
  wram_call (TrimRes.call_exec h11 (nb11 lx1) (nb11 tl) (nb11 ld) (by decide) (by decide)
    (by decide) hp y (l := X.1.1) (f := Fy) (by rw [hP1]; exact hx1v) hlx1 hFyf)
    with y₁ ⟨-, h₁ld, -, h₁m, h₁r⟩
  have g₁ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ tl → j ≠ ld → j ≠ dg → y₁.regs j = y.regs j :=
    fun j hj b₁ b₂ b₃ => h₁r j (nb11 j hj) b₁ b₂ b₃
  have k₁pp' : y₁.regs pp = p := by
    rw [g₁ pp (by decide) (by decide) (by decide) (by decide)]; exact hpp'
  refine WP.seq ?_
  wram_call (InvRes.call_exec h8 (nb8 pp) hp y₁ (c := lead X.1.1) h₁ld k₁pp')
    with y₂ ⟨h₂iv, h₂m, h₂r⟩
  have g₂' : ∀ j : Fin 101, 65 ≤ j.val → j ≠ iv → j ≠ tl → j ≠ ld → j ≠ dg →
      y₂.regs j = y.regs j := fun j hj b₁ b₂ b₃ b₄ => by
    rw [h₂r j (nb8 j hj) b₁, g₁ j hj b₂ b₃ b₄]
  have l₂ : y₂.regs s1 = Q1 ∧ y₂.regs ls1 = X.1.2.length ∧ y₂.regs zero = 0 ∧
      y₂.regs pp = p ∧ y₂.regs frontier = Fy := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [g₂' s1 (by decide) (by decide) (by decide) (by decide) (by decide), hQ1]
    · rw [g₂' ls1 (by decide) (by decide) (by decide) (by decide) (by decide), hls1]
    · rw [g₂' zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero']
    · rw [g₂' pp (by decide) (by decide) (by decide) (by decide) (by decide), hpp']
    · rw [g₂' frontier (by decide) (by decide) (by decide) (by decide) (by decide), hFy]
  obtain ⟨l₂s1, l₂ls1, l₂z, l₂pp, l₂F⟩ := l₂
  have em₂' : y₂.mem = y.mem := by rw [h₂m, h₁m]
  have hlen : (PolyW.axpyL ([] : List (ZMod p)) (lead X.1.1)⁻¹ X.1.2 0).length =
      X.1.2.length := by
    rw [PolyW.length_axpyL]
    simp
  wram_call (AxpyRes.call_exec h18 (nb18 zero) (nb18 s1) (nb18 ls1) (nb18 iv) (nb18 zero)
    (nb18 pp) (nb18 frontier) (nb18 res) (by decide) hp y₂ (a := ([] : List (ZMod p)))
    (b := X.1.2) (c := (lead X.1.1)⁻¹) (k := 0) (f := Fy) l₂F l₂pp h₂iv l₂z
    (by rw [l₂s1, em₂']; exact ResView.nil (by have := hs1v.1; omega)) (by rw [l₂z]; rfl)
    (by rw [l₂s1, em₂']; exact hs1v) l₂ls1 (hfit.of_le (by rw [hlen]; omega)))
    with y₃ ⟨h₃res, h₃list, h₃F, h₃m, h₃r⟩
  rw [← hinv] at h₃list h₃F
  have g₃ : ∀ j : Fin 101, 65 ≤ j.val → j ≠ res → j ≠ frontier → j ≠ iv → j ≠ tl → j ≠ ld →
      j ≠ dg → y₃.regs j = y.regs j := fun j hj b₁ b₂ b₃ b₄ b₅ b₆ => by
    rw [h₃r j (nb18 j hj) b₁ b₂, g₂' j hj b₃ b₄ b₅ b₆]
  have hilen : (invModF g h).length ≤ L := by rw [hinv, hlen]; exact lX2'
  have hF₀f : f ≤ F₀ := by omega
  refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e₁ : (PolyW.axpyL ([] : List (ZMod p)) (lead X.1.1)⁻¹ X.1.2 0).length =
        (invModF g h).length := by rw [hinv]
    have e₂ : ModMonicRes.time ([1] : List (ZMod p)).length h.length =
        ModMonicRes.time 1 L := rfl
    have e₃ : (st g h (L + 1)).1.1.length = X.1.1.length := rfl
    have e₄ : ModMonicRes.time g.length h.length = ModMonicRes.time g.length L := rfl
    unfold time TrimRes.time InvRes.time AxpyRes.time
    omega
  · rw [h₃res]; omega
  · rw [h₃res, h₃F]; exact h₃list
  · rw [h₃F]; omega
  · rw [h₃m q (by omega), em₂', hM' q (by omega), em₅, h₄m q (by omega), em₃,
      hm₂ q (by omega), m₁a q hq]
  · rw [g₃ pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpg']
  · rw [g₃ lg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hlg']
  · rw [g₃ ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hph']
  · rw [g₃ lh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hlh']
  · rw [g₃ pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpp']

/-- Call `InvModFRes.program` in the bank `0, …, 100` of a file of `n ≥ 101` registers. -/
def call {n : ℕ} (h : 101 ≤ n) (rpg rlg rph rlh rp rfr rres : Fin n) : Code .standard n :=
  let gg := natBank h
  let bpg := gg pg; let blg := gg lg; let bph := gg ph; let blh := gg lh; let bp := gg pp
  let bfr := gg frontier; let bres := gg res
  ram[ bpg ← rpg; blg ← rlg; bph ← rph; blh ← rlh; bp ← rp; bfr ← rfr;
    ⟪program.rename gg⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the inverse modulo `h`.** `InvModFRes.exec` through `call`, for caller registers
outside the bank: the address of `invModF g h` (at least `f`) in `rres`, the new frontier in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [Fact p.Prime] (hn : 101 ≤ n) {rpg rlg rph rlh rp rfr rres : Fin n}
    (hrlg : ∀ i, natBank hn i ≠ rlg) (hrph : ∀ i, natBank hn i ≠ rph)
    (hrlh : ∀ i, natBank hn i ≠ rlh) (hrp : ∀ i, natBank hn i ≠ rp)
    (hrfr : ∀ i, natBank hn i ≠ rfr) (hrres : ∀ i, natBank hn i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data n) {g h : List (ZMod p)} (hmon : (Polynomial.Monic (toPoly h)))
    {f : ℕ} (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (hg : ResView x.mem (x.regs rpg) g f) (hlg : x.regs rlg = g.length)
    (hh : ResView x.mem (x.regs rph) h f) (hlh : x.regs rlh = h.length)
    (hfit : Fits w (f + alloc g.length h.length)) :
    ∃ y, ExecWithin w (call hn rpg rlg rph rlh rp rfr rres) x y (time g.length h.length p + 8) ∧
      f ≤ y.regs rres ∧ ResListAt y.mem (y.regs rres) (invModF g h) (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc g.length h.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank hn i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank hn frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank hn pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank hn pg) = x.regs rpg := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank hn lg) = g.length := by subst hx₁; wram_simp [hlg]
  have e₅ : x₁.regs (natBank hn ph) = x.regs rph := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank hn lh) = h.length := by subst hx₁; wram_simp [hlh]
  have ex : ∀ j, (∀ i, natBank hn i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (InvModFRes.exec hp (x₁.comap (natBank hn)) (g := g) (h := h) hmon (f := f) e₁ e₂
    (by show ResView x₁.mem (x₁.regs (natBank hn pg)) g f; rw [em₁, e₃]; exact hg) e₄
    (by show ResView x₁.mem (x₁.regs (natBank hn ph)) h f; rw [em₁, e₅]; exact hh) e₆ hfit)
    renamed (natBank_injective hn) with y ⟨⟨hres, hlist, hfr, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hlist, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj h1 h2 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end InvModFRes

end ShortestVectorLIP.WordRAM
