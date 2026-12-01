import ShortestVectorLIP.WordRAM.Factoring.PolyW4

/-!
# Polynomial tools of [LLL82, §3] on the word RAM, V: the monic gcd over `𝔽ₚ`

This file implements on residue lists the monic gcd `gcdF a b` of `Factoring/PolyList.lean`
(Euclid's algorithm, [vzGG, Algorithm 3.5]), used by the splitting of Berlekamp's algorithm
(`berlekampSplitOne`): `|b| + 1` steps of `gcdStep` (a test of `trim s.2 = []` by the trimmed
length, `TrimRes`, and otherwise `(s.2, (divModF s.1 s.2).2)`, `DivModFRes`), then
`smul (lead X)⁻¹ (trim X)` for the first component `X` (`TrimRes`, `InvRes`, `AxpyRes` on the view
`X.take (trim X).length`).

With `N = max |a| |b|`, every list in the loop has at most `N` entries
(`length_gcdStep_iterate_le`), so one step costs at most `gstepTime N p` instructions and
`DivModFRes.alloc N N` cells.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace PolyW

variable {K : Type*} [Field K] [DecidableEq K]

/-- The lists of Euclid's algorithm stay within `max |a| |b|` entries. -/
theorem length_gcdStep_iterate_le (a b : List K) (t : ℕ) :
    (gcdStep^[t] (a, b)).1.length ≤ max a.length b.length ∧
      (gcdStep^[t] (a, b)).2.length ≤ max a.length b.length := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    unfold gcdStep
    split_ifs
    · exact ih
    · exact ⟨ih.2, (length_divModF_snd_le _ _).trans ih.1⟩

/-- A step of Euclid's algorithm by the trimmed length. -/
theorem gcdStep_eq (s : List K × List K) :
    gcdStep s = if (trim s.2).length = 0 then s else (s.2, (divModF s.1 s.2).2) := by
  unfold gcdStep
  simp only [List.length_eq_zero_iff]

/-- `gcdF` through the linear operation. -/
theorem gcdF_eq (a b : List K) :
    gcdF a b = axpyL [] (lead (gcdStep^[b.length + 1] (a, b)).1)⁻¹
      ((gcdStep^[b.length + 1] (a, b)).1.take
        (trim (gcdStep^[b.length + 1] (a, b)).1).length) 0 := by
  rw [gcdF, ← smul_eq_axpyL, lead_trim, ← trim_eq_take]

end PolyW

/-- The cost of the division over `𝔽ₚ` is monotone in the lengths. -/
theorem DivModFRes.time_mono {La Lb N p : ℕ} (ha : La ≤ N) (hb : Lb ≤ N) :
    DivModFRes.time La Lb p ≤ DivModFRes.time N N p := by
  unfold DivModFRes.time DivModMonicRes.time DivModMonicRes.stepTime TrimRes.time
  have := Nat.mul_le_mul ha (show 70 * La + 110 + 2 ≤ 70 * N + 110 + 2 by omega)
  omega

/-- The allocation of the division over `𝔽ₚ` is monotone in the lengths. -/
theorem DivModFRes.alloc_mono {La Lb N : ℕ} (ha : La ≤ N) (hb : Lb ≤ N) :
    DivModFRes.alloc La Lb ≤ DivModFRes.alloc N N := by
  unfold DivModFRes.alloc DivModMonicRes.alloc DivModMonicRes.stepAlloc
  have := Nat.mul_le_mul ha (show 2 * La + 2 ≤ 2 * N + 2 by omega)
  omega

/-! ### The monic gcd -/

namespace GcdFRes

/-- Input: the list `a` (a view; preserved). -/
abbrev pa : Fin 87 := 65
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 87 := 66
/-- Input: the list `b` (a view; preserved). -/
abbrev pb : Fin 87 := 67
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 87 := 68
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 87 := 69
/-- The frontier. -/
abbrev frontier : Fin 87 := 70
/-- Output: the address of `gcdF a b`. -/
abbrev res : Fin 87 := 71
/-- Constant one. -/
abbrev one : Fin 87 := 72
/-- Constant zero. -/
abbrev zero : Fin 87 := 73
/-- The step counter. -/
abbrev tt : Fin 87 := 74
/-- The number `|b| + 1` of steps. -/
abbrev nn : Fin 87 := 75
/-- The first list of the state. -/
abbrev p1 : Fin 87 := 76
/-- Its length. -/
abbrev l1 : Fin 87 := 77
/-- The second list of the state. -/
abbrev p2 : Fin 87 := 78
/-- Its length. -/
abbrev l2 : Fin 87 := 79
/-- A trimmed length. -/
abbrev tl : Fin 87 := 80
/-- A leading coefficient. -/
abbrev ld : Fin 87 := 81
/-- A degree (unused). -/
abbrev dg : Fin 87 := 82
/-- The quotient of a division (unused). -/
abbrev rq : Fin 87 := 83
/-- The remainder of a division. -/
abbrev rr : Fin 87 := 84
/-- The inverse of the leading coefficient. -/
abbrev iv : Fin 87 := 85
/-- The indicator of a step that is not finished. -/
abbrev go : Fin 87 := 86

theorem h8 : 8 ≤ 87 := by norm_num
theorem h11 : 11 ≤ 87 := by norm_num
theorem h18 : 18 ≤ 87 := by norm_num
theorem h65 : 65 ≤ 87 := by norm_num

/-- A register of the program outside the banks. -/
theorem nb8 (j : Fin 87) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h8 i ≠ j :=
  fun i => natBank_ne h8 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb11 (j : Fin 87) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb18 (j : Fin 87) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb65 (j : Fin 87) (hj : 65 ≤ j.val := by decide) : ∀ i, natBank h65 i ≠ j :=
  fun i => natBank_ne h65 hj i

/-- One step of Euclid's algorithm. -/
def step : Code .standard 87 := ram[
  ⟪TrimRes.call h11 p2 l2 tl ld dg⟫;
  go ← one - tl; go ← one - go;
  if zero < go then [
    ⟪DivModFRes.call h65 p1 l1 p2 l2 pp frontier rq rr⟫;
    p1 ← p2; l1 ← l2; p2 ← rr; l2 ← *rr ] else [ go ← go ];
  tt ← tt + one ]

/-- **The monic gcd** `gcdF a b`: `|b| + 1` steps of Euclid's algorithm, then the first list,
trimmed and scaled by the inverse of its leading coefficient. -/
def program : Code .standard 87 := ram[
  one ← #1; zero ← #0; p1 ← pa; l1 ← la; p2 ← pb; l2 ← lb; nn ← lb + one; tt ← #0;
  while tt < nn do [ ⟪step⟫ ];
  ⟪TrimRes.call h11 p1 l1 tl ld dg⟫;
  ⟪InvRes.call h8 ld pp iv⟫;
  ⟪AxpyRes.call h18 p1 zero p1 tl iv zero pp frontier res⟫ ]

/-- The instruction bound of one step, for lists of at most `N` entries. -/
def stepTime (N p : ℕ) : ℕ := DivModFRes.time N N p + 12 * N + 40

/-- The instruction bound. -/
def time (La Lb p : ℕ) : ℕ :=
  (Lb + 1) * (stepTime (max La Lb) p + 2) + 41 * max La Lb + 5 * p + 70

/-- The cells allocated. -/
def alloc (La Lb : ℕ) : ℕ :=
  (Lb + 1) * DivModFRes.alloc (max La Lb) (max La Lb) + max La Lb + 1

/-- The state of Euclid's algorithm after `t` steps. -/
def st {p : ℕ} [Fact p.Prime] (a b : List (ZMod p)) (t : ℕ) :
    List (ZMod p) × List (ZMod p) :=
  gcdStep^[t] (a, b)

/-- The loop invariant after `t` steps. -/
def Inv {p : ℕ} [Fact p.Prime] (A B f E : ℕ) (M : ℕ → ℕ) (a b : List (ZMod p)) (t : ℕ)
    (y : Data 87) : Prop :=
  y.regs pa = A ∧ y.regs la = a.length ∧ y.regs pb = B ∧ y.regs lb = b.length ∧
    y.regs pp = p ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs nn = b.length + 1 ∧
    ResView y.mem (y.regs p1) (st a b t).1 (y.regs frontier) ∧
    y.regs l1 = (st a b t).1.length ∧
    ResView y.mem (y.regs p2) (st a b t).2 (y.regs frontier) ∧
    y.regs l2 = (st a b t).2.length ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + t * E ∧ ∀ q < f, y.mem q = M q

set_option maxHeartbeats 1000000 in
/-- **One step** keeps the invariant. -/
theorem step_exec {w p : ℕ} [hpr : Fact p.Prime] (hp : p < radix w) {a b : List (ZMod p)}
    {A B f : ℕ} {M : ℕ → ℕ}
    (hfit : Fits w (f + (b.length + 1) *
      DivModFRes.alloc (max a.length b.length) (max a.length b.length))) (y : Data 87)
    (hy : Inv A B f (DivModFRes.alloc (max a.length b.length) (max a.length b.length)) M a b
      (y.regs tt) y)
    (hn : y.regs tt < b.length + 1) :
    ∃ z, ExecWithin w step y z (stepTime (max a.length b.length) p) ∧
      Inv A B f (DivModFRes.alloc (max a.length b.length) (max a.length b.length)) M a b
        (y.regs tt + 1) z ∧ z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpa, hla, hpb, hlb, hpp, hone, hzero, hnn, h1v, hl1, h2v, hl2, hfF, hFE, hM⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at h1v hl1 h2v hl2 hFE hn ⊢
  obtain ⟨P1, hP1⟩ : ∃ P, y.regs p1 = P := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P, y.regs p2 = P := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hP1, hF] at h1v
  rw [hP2, hF] at h2v
  rw [hF] at hfF hFE
  have hp1 : 1 < p := hpr.out.one_lt
  have : NeZero p := ⟨by omega⟩
  set N := max a.length b.length with hN
  set E := DivModFRes.alloc N N with hE
  set s1 := (st a b t).1 with hs1
  set s2 := (st a b t).2 with hs2
  have hlens := PolyW.length_gcdStep_iterate_le a b t
  have hs1N : s1.length ≤ N := hlens.1
  have hs2N : s2.length ≤ N := hlens.2
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hstepE : (t + 1) * E = t * E + E := by ring
  have htE : (t + 1) * E ≤ (b.length + 1) * E := Nat.mul_le_mul_right E hn
  have hfF' : Fits w F := hfit.of_le (by omega)
  have hfn : Fits w (t + 1) := hfit.of_le (by
    have : b.length + 1 ≤ (b.length + 1) * E :=
      Nat.le_mul_of_pos_right _ (by unfold E DivModFRes.alloc; omega)
    omega)
  refine WP.exists_execWithin ?_
  unfold step
  refine WP.seq ?_
  wram_call (TrimRes.call_exec h11 (nb11 l2) (nb11 tl) (nb11 ld) (by decide) (by decide)
    (by decide) hp y (l := s2) (f := F) (by rw [hP2]; exact h2v) hl2 hfF')
    with y₁ ⟨h₁tl, -, -, h₁m, h₁r⟩
  have g₁ : ∀ j : Fin 87, 65 ≤ j.val → j ≠ tl → j ≠ ld → j ≠ dg → y₁.regs j = y.regs j :=
    fun j hj b₁ b₂ b₃ => h₁r j (nb11 j hj) b₁ b₂ b₃
  have k₁one : y₁.regs one = 1 := by
    rw [g₁ one (by decide) (by decide) (by decide) (by decide)]; exact hone
  have k₁zero : y₁.regs zero = 0 := by
    rw [g₁ zero (by decide) (by decide) (by decide) (by decide)]; exact hzero
  have k₁tt : y₁.regs tt = t := by
    rw [g₁ tt (by decide) (by decide) (by decide) (by decide)]; exact htv
  have k₁p1 : y₁.regs p1 = P1 := by
    rw [g₁ p1 (by decide) (by decide) (by decide) (by decide)]; exact hP1
  have k₁l1 : y₁.regs l1 = s1.length := by
    rw [g₁ l1 (by decide) (by decide) (by decide) (by decide)]; exact hl1
  have k₁p2 : y₁.regs p2 = P2 := by
    rw [g₁ p2 (by decide) (by decide) (by decide) (by decide)]; exact hP2
  have k₁l2 : y₁.regs l2 = s2.length := by
    rw [g₁ l2 (by decide) (by decide) (by decide) (by decide)]; exact hl2
  have k₁pp : y₁.regs pp = p := by
    rw [g₁ pp (by decide) (by decide) (by decide) (by decide)]; exact hpp
  have k₁F : y₁.regs frontier = F := by
    rw [g₁ frontier (by decide) (by decide) (by decide) (by decide)]; exact hF
  have k₁pa : y₁.regs pa = A := by
    rw [g₁ pa (by decide) (by decide) (by decide) (by decide)]; exact hpa
  have k₁la : y₁.regs la = a.length := by
    rw [g₁ la (by decide) (by decide) (by decide) (by decide)]; exact hla
  have k₁pb : y₁.regs pb = B := by
    rw [g₁ pb (by decide) (by decide) (by decide) (by decide)]; exact hpb
  have k₁lb : y₁.regs lb = b.length := by
    rw [g₁ lb (by decide) (by decide) (by decide) (by decide)]; exact hlb
  have k₁nn : y₁.regs nn = b.length + 1 := by
    rw [g₁ nn (by decide) (by decide) (by decide) (by decide)]; exact hnn
  have hst := PolyW.gcdStep_eq (st a b t)
  by_cases hd : (trim s2).length = 0
  · -- the algorithm has stopped: nothing changes
    rw [← hs2, ite_eq_left hd] at hst
    have hst' : st a b (t + 1) = st a b t := by
      rw [st, Function.iterate_succ_apply', ← st, hst]
    have hgo : 1 - (1 - (trim s2).length) = 0 := by omega
    wram_exec [h₁tl, k₁one, k₁zero, hgo, k₁tt]
    refine ⟨?_, ?_, by wram_simp [k₁tt]⟩
    · unfold TrimRes.time stepTime
      omega
    unfold Inv
    rw [hst']
    wram_simp [k₁pa, k₁la, k₁pb, k₁lb, k₁pp, k₁one, k₁zero, k₁nn, k₁p1, k₁l1, k₁p2, k₁l2, k₁F,
      h₁m]
    exact ⟨h1v, rfl, h2v, rfl, hfF, by omega, hM⟩
  · -- a step of Euclid's algorithm
    rw [← hs2, ite_eq_right hd] at hst
    set D2 := (divModF s1 s2).2 with hD2
    have hst' : st a b (t + 1) = (s2, D2) := by
      rw [st, Function.iterate_succ_apply', ← st, hst]
    have hgo : 1 - (1 - (trim s2).length) = 1 := by omega
    have hD2len : D2.length ≤ s1.length := length_divModF_snd_le s1 s2
    have htm := DivModFRes.time_mono (p := p) hs1N hs2N
    have ham := DivModFRes.alloc_mono hs1N hs2N
    wram_exec [h₁tl, k₁one, k₁zero, hgo]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y.mem := by subst hy₂; exact h₁m
    have l₂ : y₂.regs p1 = P1 ∧ y₂.regs l1 = s1.length ∧ y₂.regs p2 = P2 ∧
        y₂.regs l2 = s2.length ∧ y₂.regs pp = p ∧ y₂.regs frontier = F := by
      subst hy₂
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [k₁p1, k₁l1, k₁p2, k₁l2, k₁pp, k₁F]
    obtain ⟨l₂p1, l₂l1, l₂p2, l₂l2, l₂pp, l₂F⟩ := l₂
    have hfit₃ : Fits w (F + DivModFRes.alloc s1.length s2.length) := hfit.of_le (by omega)
    wram_call (DivModFRes.call_exec h65 (nb65 l1) (nb65 p2) (nb65 l2) (nb65 pp) (nb65 frontier)
      (nb65 rq) (nb65 rr) (by decide) (by decide) (by decide) hp y₂ (a := s1) (b := s2)
      (f := F) l₂F l₂pp (by rw [l₂p1, em₂]; exact h1v) l₂l1 (by rw [l₂p2, em₂]; exact h2v) l₂l2
      hfit₃)
      with y₃ ⟨-, -, h₃r, h₃R, h₃F, h₃m, h₃fr⟩
    have g₃ : ∀ j : Fin 87, 65 ≤ j.val → j ≠ rq → j ≠ rr → j ≠ frontier →
        y₃.regs j = y₂.regs j := fun j hj b₁ b₂ b₃ => h₃fr j (nb65 j hj) b₁ b₂ b₃
    obtain ⟨R0, hR0⟩ : ∃ q, y₃.regs rr = q := ⟨_, rfl⟩
    obtain ⟨F₃, hF₃⟩ : ∃ q, y₃.regs frontier = q := ⟨_, rfl⟩
    rw [hR0, hF₃] at h₃R
    rw [hR0] at h₃r
    rw [hF₃] at h₃F
    have hlD : y₃.mem R0 = D2.length := h₃R.2.1
    have k₃ : y₃.regs p2 = P2 ∧ y₃.regs l2 = s2.length ∧ y₃.regs tt = t ∧ y₃.regs one = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide) (by decide) (by decide) (by decide)] <;>
        subst hy₂ <;> wram_simp [k₁p2, k₁l2, k₁tt, k₁one]
    obtain ⟨k₃p2, k₃l2, k₃tt, k₃one⟩ := k₃
    have thru : ∀ j : Fin 87, 65 ≤ j.val → j ≠ rq → j ≠ rr → j ≠ frontier → j ≠ go →
        j ≠ tl → j ≠ ld → j ≠ dg → y₃.regs j = y.regs j := by
      intro j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇
      rw [g₃ j hj b₁ b₂ b₃]
      subst hy₂
      wram_simp
      exact g₁ j hj b₅ b₆ b₇
    have hm₃ : ∀ q < F, y₃.mem q = y.mem q := fun q hq => by rw [h₃m q hq, em₂]
    have z₁ : F ≤ F₃ := by have := h₃R.1; omega
    have z₂ : F₃ ≤ f + (t + 1) * E := by omega
    wram_exec [k₃p2, k₃l2, hR0, hlD, k₃tt, k₃one]
    refine ⟨?_, ?_, by wram_simp [k₃tt]⟩
    · unfold TrimRes.time stepTime
      omega
    unfold Inv
    rw [hst']
    have r_pa := thru pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have r_la := thru la (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have r_pb := thru pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have r_lb := thru lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have r_pp := thru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have r_zero := thru zero (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have r_nn := thru nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    wram_simp [r_pa, r_la, r_pb, r_lb, r_pp, k₃one, r_zero, r_nn, hpa, hla, hpb, hlb, hpp, hzero,
      hnn, k₃p2, k₃l2, hR0, hlD, hF₃]
    exact ⟨(h2v.mono_mem fun q hq => hm₃ q hq).mono z₁, h₃R.toView, by omega, z₂,
      fun q hq => by rw [hm₃ q (by omega), hM q hq]⟩

set_option maxHeartbeats 1000000 in
/-- **The monic gcd on residue lists.** For a prime `p < radix w` in `pp` and views of `a` at
`pa` and `b` at `pb` below the frontier `f`, with their lengths in `la` and `lb`, the program
writes `gcdF a b` at an address `≥ f` left in `res`, below the new frontier, within
`time |a| |b| p` instructions and `alloc |a| |b|` cells. Memory below `f` and the input registers
are unchanged. -/
theorem exec {w p : ℕ} [hpr : Fact p.Prime] (hp : p < radix w) (x : Data 87)
    {a b : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (ha : ResView x.mem (x.regs pa) a f) (hla : x.regs la = a.length)
    (hb : ResView x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w program x y (time a.length b.length p) ∧
      f ≤ y.regs res ∧ ResListAt y.mem (y.regs res) (gcdF a b) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc a.length b.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pp = p := by
  have hp1 : 1 < p := hpr.out.one_lt
  have : NeZero p := ⟨by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pb = B := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hB] at hb ⊢
  set N := max a.length b.length with hN
  set E := DivModFRes.alloc N N with hE
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := ha.1
  have hBf := hb.1
  have hallocv : alloc a.length b.length = (b.length + 1) * E + N + 1 := rfl
  have hfL : Fits w (b.length + 1) := hfit.of_le (by
    have : b.length + 1 ≤ (b.length + 1) * E :=
      Nat.le_mul_of_pos_right _ (by unfold E DivModFRes.alloc; omega)
    omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hA, hla, hB, hlb, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A B f E x.mem a b (x₀.regs tt) x₀ := by
    have ht : x₀.regs tt = 0 := by subst hx₀; wram_simp
    rw [ht]
    have hst0 : st a b 0 = (a, b) := rfl
    unfold Inv
    rw [hst0]
    subst hx₀
    wram_simp [hA, hla, hB, hlb, hpp, hf]
    exact ⟨ha.mono (by omega), hb.mono (by omega), le_rfl, by omega, fun q _ => trivial⟩
  have ht₀ : x₀.regs tt = 0 := by subst hx₀; wram_simp
  have hfitS : Fits w (f + (b.length + 1) * E) := hfit.of_le (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := nn)
    (N := b.length + 1) (T := stepTime N p) (body := step)
    (fun t y => Inv A B f E x.mem a b t y)
    (fun y hy => hy.2.2.2.2.2.2.2.1) (fun y hy hn => step_exec hp hfitS y hy hn) (by omega) hI
  rw [ht₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hpb', hlb', hpp', hone', hzero', -, h1v, hl1, -, -, hfF, hFE, hM'⟩ := hyI
  set X := (st a b (b.length + 1)).1 with hX
  have hXN : X.length ≤ N := (PolyW.length_gcdStep_iterate_le a b (b.length + 1)).1
  have hgcd : gcdF a b = PolyW.axpyL [] (lead X)⁻¹ (X.take (trim X).length) 0 :=
    PolyW.gcdF_eq a b
  have hTX : (trim X).length ≤ X.length := length_trim_le X
  obtain ⟨P1, hP1⟩ : ∃ P, y.regs p1 = P := ⟨_, rfl⟩
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hP1, hFy] at h1v
  rw [hFy] at hfF hFE
  have hFyf : Fits w Fy := hfit.of_le (by omega)
  refine WP.seq ?_
  wram_call (TrimRes.call_exec h11 (nb11 l1) (nb11 tl) (nb11 ld) (by decide) (by decide)
    (by decide) hp y (l := X) (f := Fy) (by rw [hP1]; exact h1v) hl1 hFyf)
    with y₁ ⟨h₁tl, h₁ld, -, h₁m, h₁r⟩
  have g₁ : ∀ j : Fin 87, 65 ≤ j.val → j ≠ tl → j ≠ ld → j ≠ dg → y₁.regs j = y.regs j :=
    fun j hj b₁ b₂ b₃ => h₁r j (nb11 j hj) b₁ b₂ b₃
  have k₁pp : y₁.regs pp = p := by
    rw [g₁ pp (by decide) (by decide) (by decide) (by decide)]; exact hpp'
  refine WP.seq ?_
  wram_call (InvRes.call_exec h8 (nb8 pp) hp y₁ (c := lead X) h₁ld k₁pp)
    with y₂ ⟨h₂iv, h₂m, h₂r⟩
  have g₂ : ∀ j : Fin 87, 65 ≤ j.val → j ≠ iv → j ≠ tl → j ≠ ld → j ≠ dg →
      y₂.regs j = y.regs j := fun j hj b₁ b₂ b₃ b₄ => by
    rw [h₂r j (nb8 j hj) b₁, g₁ j hj b₂ b₃ b₄]
  have k₂ : y₂.regs p1 = P1 ∧ y₂.regs zero = 0 ∧ y₂.regs pp = p ∧ y₂.regs frontier = Fy ∧
      y₂.regs tl = (trim X).length := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [g₂ p1 (by decide) (by decide) (by decide) (by decide) (by decide), hP1]
    · rw [g₂ zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero']
    · rw [g₂ pp (by decide) (by decide) (by decide) (by decide) (by decide), hpp']
    · rw [g₂ frontier (by decide) (by decide) (by decide) (by decide) (by decide), hFy]
    · rw [h₂r tl (nb8 tl) (by decide), h₁tl]
  obtain ⟨k₂p1, k₂z, k₂pp, k₂F, k₂tl⟩ := k₂
  have em₂ : y₂.mem = y.mem := by rw [h₂m, h₁m]
  have hlen : (PolyW.axpyL ([] : List (ZMod p)) (lead X)⁻¹ (X.take (trim X).length) 0).length =
      (trim X).length := by
    rw [PolyW.length_axpyL, List.length_take, min_eq_left hTX]
    simp
  wram_call (AxpyRes.call_exec h18 (nb18 zero) (nb18 p1) (nb18 tl) (nb18 iv) (nb18 zero)
    (nb18 pp) (nb18 frontier) (nb18 res) (by decide) hp y₂ (a := ([] : List (ZMod p)))
    (b := X.take (trim X).length) (c := (lead X)⁻¹) (k := 0) (f := Fy) k₂F k₂pp h₂iv k₂z
    (by rw [k₂p1, em₂]; exact ResView.nil (by have := h1v.1; omega)) (by rw [k₂z]; rfl)
    (by rw [k₂p1, em₂]; exact h1v.take _)
    (by rw [k₂tl, List.length_take, min_eq_left hTX])
    (hfit.of_le (by rw [hlen]; omega)))
    with y₃ ⟨h₃res, h₃list, h₃F, h₃m, h₃r⟩
  rw [← hgcd] at h₃list h₃F
  have g₃ : ∀ j : Fin 87, 65 ≤ j.val → j ≠ res → j ≠ frontier → j ≠ iv → j ≠ tl → j ≠ ld →
      j ≠ dg → y₃.regs j = y.regs j := fun j hj b₁ b₂ b₃ b₄ b₅ b₆ => by
    rw [h₃r j (nb18 j hj) b₁ b₂, g₂ j hj b₃ b₄ b₅ b₆]
  have hglen : (gcdF a b).length ≤ N := by rw [hgcd, hlen]; omega
  refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e₁ : (PolyW.axpyL ([] : List (ZMod p)) (lead X)⁻¹ (X.take (trim X).length) 0).length
        = (gcdF a b).length := by rw [hgcd]
    have e₂ : (b.length + 1) * (stepTime (max a.length b.length) p + 2) =
        (b.length + 1) * (stepTime N p + 2) := rfl
    have e₃ : max a.length b.length = N := rfl
    unfold time TrimRes.time InvRes.time AxpyRes.time
    omega
  · rw [h₃res]; omega
  · rw [h₃res, h₃F]; exact h₃list
  · rw [h₃F]; omega
  · rw [h₃m q (by omega), em₂, hM' q hq]
  · rw [g₃ pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpa']
  · rw [g₃ la (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hla']
  · rw [g₃ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpb']
  · rw [g₃ lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hlb']
  · rw [g₃ pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpp']

/-- Call `GcdFRes.program` in the bank `0, …, 86` of a file of `n ≥ 87` registers. -/
def call {n : ℕ} (h : 87 ≤ n) (rpa rla rpb rlb rp rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpb := g pb; let blb := g lb; let bp := g pp
  let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bpb ← rpb; blb ← rlb; bp ← rp; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the monic gcd.** `GcdFRes.exec` through `call`, for caller registers outside the
bank: the address of `gcdF a b` (at least `f`) in `rres`, the new frontier in `rfr`; every
register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [Fact p.Prime] (h : 87 ≤ n) {rpa rla rpb rlb rp rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrpb : ∀ i, natBank h i ≠ rpb)
    (hrlb : ∀ i, natBank h i ≠ rlb) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data n) {a b : List (ZMod p)} {f : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (ha : ResView x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hb : ResView x.mem (x.regs rpb) b f) (hlb : x.regs rlb = b.length)
    (hfit : Fits w (f + alloc a.length b.length)) :
    ∃ y, ExecWithin w (call h rpa rla rpb rlb rp rfr rres) x y (time a.length b.length p + 8) ∧
      f ≤ y.regs rres ∧ ResListAt y.mem (y.regs rres) (gcdF a b) (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc a.length b.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h la) = a.length := by subst hx₁; wram_simp [hla]
  have e₅ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h lb) = b.length := by subst hx₁; wram_simp [hlb]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (GcdFRes.exec hp (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁ e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₃]; exact ha) e₄
    (by show ResView x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₅]; exact hb) e₆ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hlist, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj h1 h2 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end GcdFRes

end ShortestVectorLIP.WordRAM
