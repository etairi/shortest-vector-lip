import ShortestVectorLIP.WordRAM.Factoring.PolyW2

/-!
# Polynomial tools of [LLL82, §3] on the word RAM, III: long division by a monic polynomial

This file implements on residue lists (`ResListAt`, `ResView`) the long division
`divModMonic f g = (divStep (trim g))^[|f|] ([], f)` of `Factoring/PolyList.lean` ([vzGG,
Algorithm 2.5]) and the remainder `modMonic f g = trim (divModMonic f g).2`, used over `ZMod p` by
Berlekamp's algorithm (`berlekampXPowMod`, `berlekampRows`), by the Hensel lift (`henselA`,
`henselB`, `henselCofactor`) and by the divisibility test `dvdMonicTest` of algorithm (3.5).

A step that is not finished (`DivDone`) is two linear operations (`divStep_eq_axpyL`):
`q ← axpyL q (lead r) [1] k` and `r ← axpyL r (−lead r) (trim g) k` with
`k = deg r − deg g`; `trim g` is the view `g.take (trim g).length`. The test `DivDone` is the
indicator product `[(trim r).length ≠ 0] · [deg g ≤ deg r]` (`go_val`). The program runs exactly
`|f|` steps, as the Level-F function does, whatever `g` is (no monicity is assumed: the program
computes the Level-F function on every input).

## Costs

With `L = |f|`: one step costs at most `stepTime L = 70 L + 110` instructions and
`stepAlloc L = 2 L + 2` cells; the division `time L Lg = TrimRes.time Lg + L (stepTime L + 2) +
29 L + 70` instructions and `alloc L = L stepAlloc L + L + 4` cells.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace PolyW

variable {R : Type*} [CommRing R] [DecidableEq R]

omit [DecidableEq R] in
/-- `smul c [1] = [c]`. -/
theorem smul_singleton_one (c : R) : smul c [1] = [c] := by
  simp [smul]

/-- **A step of long division** as two linear operations. -/
theorem divStep_eq_axpyL (g : List R) (s : List R × List R) (h : ¬ DivDone (trim g) s.2) :
    divStep (trim g) s = (axpyL s.1 (lead s.2) [1] (deg s.2 - deg g),
      axpyL s.2 (-lead s.2) (g.take (trim g).length) (deg s.2 - deg g)) := by
  rw [divStep, ite_eq_right h, deg_trim, axpyL, smul_singleton_one,
    ← sub_shift_smul_eq_axpyL, ← trim_eq_take]

/-- The test `DivDone` by the trimmed length and the degrees. -/
theorem divDone_iff (g r : List R) :
    DivDone (trim g) r ↔ (trim r).length = 0 ∨ deg r < deg g := by
  rw [DivDone, deg_trim, List.length_eq_zero_iff]

/-- The indicator of a step that is not finished. -/
theorem go_val (g r : List R) :
    (1 - (1 - (trim r).length)) * (1 - (deg g - deg r)) =
      if DivDone (trim g) r then 0 else 1 := by
  split_ifs with h
  · rcases (divDone_iff g r).1 h with h | h
    · rw [h, Nat.sub_zero, Nat.sub_self, zero_mul]
    · rw [show 1 - (deg g - deg r) = 0 by omega, mul_zero]
  · rw [divDone_iff] at h
    push Not at h
    rw [show 1 - (1 - (trim r).length) = 1 by omega, show 1 - (deg g - deg r) = 1 by omega]

/-- The lengths along long division stay at most `|f|`. -/
theorem length_iterate_divStep_le (f g : List R) (t : ℕ) :
    ((divStep (trim g))^[t] ([], f)).2.length ≤ f.length ∧
      ((divStep (trim g))^[t] ([], f)).1.length ≤ f.length := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 := length_divStep_trim_snd_le g ((divStep (trim g))^[t] ([], f))
    have h2 := length_divStep_trim_fst_le g ((divStep (trim g))^[t] ([], f))
    omega

/-- In a step that is not finished, the shift plus the length of `trim g` is at most `|r|`. -/
theorem shift_add_length_le (g r : List R) (h : ¬ DivDone (trim g) r) :
    deg r - deg g + 1 ≤ r.length ∧ deg r - deg g + (trim g).length ≤ r.length := by
  rw [divDone_iff] at h
  push Not at h
  have h1 := length_trim_le r
  have h2 : (trim g).length ≤ deg g + 1 := length_trim_le_deg_succ g
  have h3 : deg r + 1 = (trim r).length := by
    unfold deg
    omega
  omega

omit [DecidableEq R] in
/-- Copying through the linear operation: `axpyL [] 1 b 0 = b`. -/
theorem axpyL_nil_one_zero (b : List R) : axpyL [] 1 b 0 = b := by
  rw [← smul_eq_axpyL]
  simp [smul]

end PolyW

/-- A prefix of a residue view is a view. -/
theorem ResView.take {p : ℕ} {m : ℕ → ℕ} {q f : ℕ} {l : List (ZMod p)} (h : ResView m q l f)
    (n : ℕ) : ResView m q (l.take n) f := by
  refine ⟨by rw [List.length_take]; have := h.1; omega, fun i hi => ?_⟩
  rw [List.length_take] at hi
  rw [h.2 i (by omega), PolyW.getD_take, ite_eq_left (by omega)]

/-- The empty residue list is a view at any address below `f`. -/
theorem ResView.nil {p : ℕ} {m : ℕ → ℕ} {q f : ℕ} (h : q < f) : ResView m q ([] : List (ZMod p)) f :=
  ⟨by simpa using h, fun i hi => absurd hi (by simp)⟩

/-! ### Long division by a monic polynomial -/

namespace DivModMonicRes

/-- Input: the dividend `a` (a view; preserved). -/
abbrev pf : Fin 47 := 18
/-- Input: the length of `a` (preserved). -/
abbrev lf : Fin 47 := 19
/-- Input: the divisor `b` (a view; preserved). -/
abbrev pg : Fin 47 := 20
/-- Input: the length of `b` (preserved). -/
abbrev lg : Fin 47 := 21
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 47 := 22
/-- The frontier. -/
abbrev frontier : Fin 47 := 23
/-- Output: the address of the quotient. -/
abbrev rq : Fin 47 := 24
/-- Output: the address of the remainder. -/
abbrev rr : Fin 47 := 25
/-- Constant one. -/
abbrev one : Fin 47 := 26
/-- Constant zero. -/
abbrev zero : Fin 47 := 27
/-- The step counter. -/
abbrev tt : Fin 47 := 28
/-- The trimmed length of the divisor. -/
abbrev tg : Fin 47 := 29
/-- The leading coefficient of the divisor (unused). -/
abbrev ldg : Fin 47 := 30
/-- The degree of the divisor. -/
abbrev dgg : Fin 47 := 31
/-- The quotient so far. -/
abbrev pQ : Fin 47 := 32
/-- Its length. -/
abbrev lQ : Fin 47 := 33
/-- The remainder so far. -/
abbrev pR : Fin 47 := 34
/-- Its length. -/
abbrev lR : Fin 47 := 35
/-- The trimmed length of the remainder. -/
abbrev tr : Fin 47 := 36
/-- Its leading coefficient. -/
abbrev ldr : Fin 47 := 37
/-- Its degree. -/
abbrev dgr : Fin 47 := 38
/-- The indicator of a step that is not finished. -/
abbrev go : Fin 47 := 39
/-- The shift `k = deg r − deg b`. -/
abbrev kk : Fin 47 := 40
/-- The negated leading coefficient. -/
abbrev nc : Fin 47 := 41
/-- The list `[1]`. -/
abbrev pO : Fin 47 := 42
/-- Its length `1`. -/
abbrev lO : Fin 47 := 43
/-- Scratch. -/
abbrev s1 : Fin 47 := 44
/-- Scratch. -/
abbrev s2 : Fin 47 := 45
/-- The new list of a call. -/
abbrev pT : Fin 47 := 46

/-- The bank of `TrimRes`. -/
theorem h11 : 11 ≤ 47 := by norm_num
/-- The bank of `AxpyRes`. -/
theorem h18 : 18 ≤ 47 := by norm_num

/-- A register of the program outside the bank of `AxpyRes`. -/
theorem nb (j : Fin 47) (hj : 18 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 hj i

/-- A register of the program outside the bank of `TrimRes`. -/
theorem nb' (j : Fin 47) (hj : 18 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i

/-- One step of long division. -/
def step : Code .standard 47 := ram[
  ⟪TrimRes.call h11 pR lR tr ldr dgr⟫;
  s1 ← one - tr; s1 ← one - s1; s2 ← dgg - dgr; s2 ← one - s2; go ← s1 * s2;
  if zero < go then [
    kk ← dgr - dgg;
    ⟪AxpyRes.call h18 pQ lQ pO lO ldr kk pp frontier pT⟫;
    pQ ← pT; lQ ← *pQ;
    nc ← pp - ldr; nc ← nc % pp;
    ⟪AxpyRes.call h18 pR lR pg tg nc kk pp frontier pT⟫;
    pR ← pT; lR ← *pR ] else [ go ← go ];
  tt ← tt + one ]

/-- **Long division** `divModMonic a b`: the trimmed length and degree of `b`, the lists `[]` and
`[1]` at the frontier, `|a|` steps, and a copy of the remainder. -/
def program : Code .standard 47 := ram[
  one ← #1; zero ← #0;
  ⟪TrimRes.call h11 pg lg tg ldg dgg⟫;
  pQ ← frontier; *pQ ← zero; frontier ← frontier + one;
  pO ← frontier; *pO ← one; s1 ← pO + one; *s1 ← one; frontier ← s1 + one;
  lQ ← #0; lO ← #1; pR ← pf; lR ← lf; tt ← #0;
  while tt < lf do [ ⟪step⟫ ];
  rq ← pQ;
  ⟪AxpyRes.call h18 pR zero pR lR one zero pp frontier rr⟫ ]

/-- The instruction bound of one step, for a dividend of length `L`. -/
def stepTime (L : ℕ) : ℕ := 70 * L + 110

/-- The cells allocated by one step. -/
def stepAlloc (L : ℕ) : ℕ := 2 * L + 2

/-- The instruction bound, for a dividend of length `L` and a divisor of length `Lb`. -/
def time (L Lb : ℕ) : ℕ := TrimRes.time Lb + L * (stepTime L + 2) + 29 * L + 50

/-- The cells allocated. -/
def alloc (L : ℕ) : ℕ := L * stepAlloc L + L + 4

/-- The state of the division after `t` steps. -/
def st {p : ℕ} (a b : List (ZMod p)) (t : ℕ) : List (ZMod p) × List (ZMod p) :=
  (divStep (trim b))^[t] ([], a)

/-- The loop invariant after `t` steps. -/
def Inv {p : ℕ} (A La B Lb f E : ℕ) (M : ℕ → ℕ) (a b : List (ZMod p)) (t : ℕ)
    (y : Data 47) : Prop :=
  y.regs pf = A ∧ y.regs lf = La ∧ y.regs pg = B ∧ y.regs lg = Lb ∧ y.regs pp = p ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs tg = (trim b).length ∧ y.regs dgg = deg b ∧
    y.regs pO = f + 1 ∧ y.regs lO = 1 ∧
    ResListAt y.mem (y.regs pQ) (st a b t).1 (y.regs frontier) ∧ y.regs lQ = (st a b t).1.length ∧
    ResView y.mem (y.regs pR) (st a b t).2 (y.regs frontier) ∧ y.regs lR = (st a b t).2.length ∧
    f ≤ y.regs pQ ∧ f + 3 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 3 + t * E ∧
    ∀ q < f + 3, y.mem q = M q

/-- The representative of `−c` is `(p − c.val) % p`. -/
theorem neg_val_eq {p : ℕ} [NeZero p] (c : ZMod p) : (-c).val = (p - c.val) % p :=
  ZMod.neg_val' c

set_option maxHeartbeats 1000000 in
/-- **One step** keeps the invariant. -/
theorem step_exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) {a b : List (ZMod p)}
    {A B f : ℕ} {M : ℕ → ℕ} (ha : ResView M A a f) (hb : ResView M B b f)
    (hO : M (f + 1) = 1 ∧ M (f + 2) = 1)
    (hfit : Fits w (f + 3 + a.length * stepAlloc a.length)) (y : Data 47)
    (hy : Inv A a.length B b.length f (stepAlloc a.length) M a b (y.regs tt) y)
    (hn : y.regs tt < a.length) :
    ∃ z, ExecWithin w step y z (stepTime a.length) ∧
      Inv A a.length B b.length f (stepAlloc a.length) M a b (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpf, hlf, hpg, hlg, hpp, hone, hzero, htg, hdgg, hpO, hlO, hQ, hlQ, hR, hlR, hfQ, hF3,
    hFE, hM⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at hQ hlQ hR hlR hFE hn ⊢
  obtain ⟨PQ, hPQ⟩ : ∃ P, y.regs pQ = P := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ P, y.regs pR = P := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hPQ, hF] at hQ
  rw [hPR, hF] at hR
  rw [hPQ] at hfQ
  rw [hF] at hF3 hFE
  set L := a.length with hL
  set E := stepAlloc L with hE
  set q := (st a b t).1 with hq
  set r := (st a b t).2 with hr
  have hlens := PolyW.length_iterate_divStep_le a b t
  have hrL : r.length ≤ L := hlens.1
  have hqL : q.length ≤ L := hlens.2
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hstepE : (t + 1) * E = t * E + E := by ring
  have htE : (t + 1) * E ≤ L * E := Nat.mul_le_mul_right E hn
  have hEv : E = 2 * L + 2 := rfl
  have hfF : Fits w F := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold step
  refine WP.seq ?_
  wram_call (TrimRes.call_exec h11 (nb' lR) (nb' tr) (nb' ldr) (by decide) (by decide)
    (by decide) hp y (l := r) (f := F) (by rw [hPR]; exact hR) hlR hfF)
    with y₁ ⟨h₁tl, h₁ld, h₁dg, h₁m, h₁r⟩
  have g₁ : ∀ j : Fin 47, 18 ≤ j.val → j ≠ tr → j ≠ ldr → j ≠ dgr → y₁.regs j = y.regs j :=
    fun j hj b₁ b₂ b₃ => h₁r j (nb' j hj) b₁ b₂ b₃
  have k₁one : y₁.regs one = 1 := by
    rw [g₁ one (by decide) (by decide) (by decide) (by decide)]; exact hone
  have k₁dgg : y₁.regs dgg = deg b := by
    rw [g₁ dgg (by decide) (by decide) (by decide) (by decide)]; exact hdgg
  have k₁zero : y₁.regs zero = 0 := by
    rw [g₁ zero (by decide) (by decide) (by decide) (by decide)]; exact hzero
  have k₁tt : y₁.regs tt = t := by
    rw [g₁ tt (by decide) (by decide) (by decide) (by decide)]; exact htv
  have k₁pQ : y₁.regs pQ = PQ := by
    rw [g₁ pQ (by decide) (by decide) (by decide) (by decide)]; exact hPQ
  have k₁lQ : y₁.regs lQ = q.length := by
    rw [g₁ lQ (by decide) (by decide) (by decide) (by decide)]; exact hlQ
  have k₁pO : y₁.regs pO = f + 1 := by
    rw [g₁ pO (by decide) (by decide) (by decide) (by decide)]; exact hpO
  have k₁lO : y₁.regs lO = 1 := by
    rw [g₁ lO (by decide) (by decide) (by decide) (by decide)]; exact hlO
  have k₁pp : y₁.regs pp = p := by
    rw [g₁ pp (by decide) (by decide) (by decide) (by decide)]; exact hpp
  have k₁frontier : y₁.regs frontier = F := by
    rw [g₁ frontier (by decide) (by decide) (by decide) (by decide)]; exact hF
  have k₁pR : y₁.regs pR = PR := by
    rw [g₁ pR (by decide) (by decide) (by decide) (by decide)]; exact hPR
  have k₁lR : y₁.regs lR = r.length := by
    rw [g₁ lR (by decide) (by decide) (by decide) (by decide)]; exact hlR
  have k₁pg : y₁.regs pg = B := by
    rw [g₁ pg (by decide) (by decide) (by decide) (by decide)]; exact hpg
  have k₁tg : y₁.regs tg = (trim b).length := by
    rw [g₁ tg (by decide) (by decide) (by decide) (by decide)]; exact htg
  have k₁pf : y₁.regs pf = A := by
    rw [g₁ pf (by decide) (by decide) (by decide) (by decide)]; exact hpf
  have k₁lf : y₁.regs lf = L := by
    rw [g₁ lf (by decide) (by decide) (by decide) (by decide)]; exact hlf
  have k₁lg : y₁.regs lg = b.length := by
    rw [g₁ lg (by decide) (by decide) (by decide) (by decide)]; exact hlg
  have hgo := PolyW.go_val b r
  have hLE : L ≤ L * E := Nat.le_mul_of_pos_right _ (by omega)
  have hfn : Fits w (t + 1) := hfit.of_le (by omega)
  have hdegb : deg b ≤ b.length := by
    have := length_trim_le b
    unfold deg
    omega
  have hBf := hb.1
  have hfdb : Fits w (deg b - deg r) := hfF.of_le (by omega)
  have hfdr : Fits w (deg r - deg b) := hfF.of_le (by
    have := length_trim_le r
    have : r.length ≤ L := hrL
    unfold deg
    have hAf := ha.1
    omega)
  by_cases hd : DivDone (trim b) r
  · -- the division is finished: nothing changes
    rw [ite_eq_left hd] at hgo
    have hst : st a b (t + 1) = st a b t := by
      rw [st, Function.iterate_succ_apply', ← st, divStep_of_done hd]
    wram_exec [h₁tl, h₁dg, k₁one, k₁dgg, k₁zero, hgo, k₁tt]
    refine ⟨?_, ?_, by wram_simp [k₁tt]⟩
    · unfold TrimRes.time stepTime
      omega
    unfold Inv
    rw [hst]
    wram_simp [k₁pf, k₁lf, k₁pg, k₁lg, k₁pp, k₁one, k₁zero, k₁tg, k₁dgg, k₁pO, k₁lO,
      k₁pQ, k₁lQ, k₁pR, k₁lR, k₁frontier, h₁m]
    exact ⟨hQ, rfl, hR, rfl, hfQ, hF3, by omega, hM⟩
  · -- a step of the division
    rw [ite_eq_right hd] at hgo
    have hst : st a b (t + 1) = (PolyW.axpyL q (lead r) [1] (deg r - deg b),
        PolyW.axpyL r (-lead r) (b.take (trim b).length) (deg r - deg b)) := by
      rw [st, Function.iterate_succ_apply', ← st, PolyW.divStep_eq_axpyL b _ hd]
    have hlen2 := PolyW.shift_add_length_le b r hd
    have htrimb : (trim b).length ≤ b.length := length_trim_le b
    set k := deg r - deg b with hk
    set q' := PolyW.axpyL q (lead r) [1] k with hq'
    set r' := PolyW.axpyL r (-lead r) (b.take (trim b).length) k with hr'
    have hq'len : q'.length ≤ L := by
      rw [hq', PolyW.length_axpyL, List.length_singleton]
      omega
    have hr'len : r'.length ≤ L := by
      rw [hr', PolyW.length_axpyL, List.length_take, min_eq_left htrimb]
      omega
    have hval1 : (1 : ZMod p).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
    wram_exec [h₁tl, h₁dg, k₁one, k₁dgg, k₁zero, hgo, k₁tt]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y.mem := by subst hy₂; exact h₁m
    have l₂ : y₂.regs pQ = PQ ∧ y₂.regs lQ = q.length ∧ y₂.regs pO = f + 1 ∧ y₂.regs lO = 1 ∧
        y₂.regs ldr = (lead r).val ∧ y₂.regs kk = k ∧ y₂.regs pp = p ∧
        y₂.regs frontier = F := by
      subst hy₂
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        wram_simp [k₁pQ, k₁lQ, k₁pO, k₁lO, h₁ld, h₁dg, k₁dgg, k₁pp, k₁frontier]
      rfl
    obtain ⟨l₂pQ, l₂lQ, l₂pO, l₂lO, l₂ldr, l₂kk, l₂pp, l₂F⟩ := l₂
    have hOview : ResView y₂.mem (f + 1) ([1] : List (ZMod p)) F := by
      refine ⟨by simp; omega, fun i hi => ?_⟩
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      rw [em₂, hM _ (by omega), show f + 1 + 1 + 0 = f + 2 by omega, hO.2]
      simp [hval1]
    have hq'fit : F + q'.length + 1 ≤ f + 3 + L * E := by omega
    wram_call (AxpyRes.call_exec h18 (nb lQ) (nb pO) (nb lO) (nb ldr) (nb kk) (nb pp)
      (nb frontier) (nb pT) (by decide) hp y₂ (a := q) (b := [1]) (c := lead r) (k := k)
      (f := F) l₂F l₂pp l₂ldr l₂kk (by rw [l₂pQ, em₂]; exact hQ.toView) l₂lQ
      (by rw [l₂pO]; exact hOview) (by rw [l₂lO]; rfl) (hfit.of_le hq'fit))
      with y₃ ⟨h₃T, h₃list, h₃F, h₃m, h₃r⟩
    have g₃ : ∀ j : Fin 47, 18 ≤ j.val → j ≠ pT → j ≠ frontier → y₃.regs j = y₂.regs j :=
      fun j hj b₁ b₂ => h₃r j (nb j hj) b₁ b₂
    have hfp : Fits w p := (radix_fits hw).of_le hp.le
    have hlq' : y₃.mem F = q'.length := h₃list.2.1
    have m₃ : ∀ q < F, y₃.mem q = y.mem q := fun q hq => by rw [h₃m q hq, em₂]
    have l₃ : y₃.regs pp = p ∧ y₃.regs ldr = (lead r).val := by
      constructor <;> rw [g₃ _ (by decide) (by decide) (by decide)]
      exacts [l₂pp, l₂ldr]
    have hnc : (p - (lead r).val) % p = (-lead r).val := (neg_val_eq _).symm
    have hfnc : Fits w ((-lead r).val) := fits_of_lt_radix hp (ZMod.val_lt _)
    have hfnc' : Fits w (p - (lead r).val) := hfp.of_le (by omega)
    wram_exec [h₃T, hlq', l₃.1, l₃.2, hnc]
    refine WP.name fun y₄ hy₄ => ?_
    have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
    have l₄ : y₄.regs pR = PR ∧ y₄.regs lR = r.length ∧ y₄.regs pg = B ∧
        y₄.regs tg = (trim b).length ∧ y₄.regs nc = (-lead r).val ∧ y₄.regs kk = k ∧
        y₄.regs pp = p ∧ y₄.regs frontier = F + q'.length + 1 ∧ y₄.regs pQ = F ∧
        y₄.regs lQ = q'.length := by
      subst hy₄
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · wram_simp
        rw [g₃ pR (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [k₁pR]
      · wram_simp
        rw [g₃ lR (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [k₁lR]
      · wram_simp
        rw [g₃ pg (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [k₁pg]
      · wram_simp
        rw [g₃ tg (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [k₁tg]
      · wram_simp [hnc]
      · wram_simp
        rw [g₃ kk (by decide) (by decide) (by decide)]; exact l₂kk
      · wram_simp [l₃.1]
      · wram_simp [h₃F]
        rfl
      · wram_simp [h₃T]
      · wram_simp [h₃T, hlq']
    obtain ⟨l₄pR, l₄lR, l₄pg, l₄tg, l₄nc, l₄kk, l₄pp, l₄F, l₄pQ, l₄lQ⟩ := l₄
    have hr'fit : F + q'.length + 1 + r'.length + 1 ≤ f + 3 + L * E := by omega
    wram_call (AxpyRes.call_exec h18 (nb lR) (nb pg) (nb tg) (nb nc) (nb kk) (nb pp)
      (nb frontier) (nb pT) (by decide) hp y₄ (a := r) (b := b.take (trim b).length)
      (c := -lead r) (k := k) (f := F + q'.length + 1) l₄F l₄pp l₄nc l₄kk
      (by rw [l₄pR, em₄]; exact (hR.mono_mem fun q hq => m₃ q hq).mono (by omega)) l₄lR
      (by
        rw [l₄pg, em₄]
        refine ((hb.mono_mem fun q hq => ?_).take _).mono (by omega)
        rw [m₃ q (by omega), hM q (by omega)])
      (by rw [l₄tg, List.length_take, min_eq_left htrimb]) (hfit.of_le hr'fit))
      with y₅ ⟨h₅T, h₅list, h₅F, h₅m, h₅r⟩
    have g₅ : ∀ j : Fin 47, 18 ≤ j.val → j ≠ pT → j ≠ frontier → y₅.regs j = y₄.regs j :=
      fun j hj b₁ b₂ => h₅r j (nb j hj) b₁ b₂
    have thru : ∀ j : Fin 47, 18 ≤ j.val → j ≠ pT → j ≠ frontier → j ≠ pQ → j ≠ lQ →
        j ≠ nc → j ≠ s1 → j ≠ s2 → j ≠ go → j ≠ kk → j ≠ tr → j ≠ ldr → j ≠ dgr →
        y₅.regs j = y.regs j := by
      intro j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂
      rw [g₅ j hj b₁ b₂]
      subst hy₄
      wram_simp
      rw [g₃ j hj b₁ b₂]
      subst hy₂
      wram_simp
      exact g₁ j hj b₁₀ b₁₁ b₁₂
    clear hy₂ hy₄
    have hlr' : y₅.mem (F + q'.length + 1) = r'.length := h₅list.2.1
    have z₁ : f + 3 ≤ F + q'.length + 1 := by omega
    have z₂ : f + 3 ≤ F + q'.length + 1 + r'.length + 1 := by omega
    have z₃ : F + q'.length + 1 + r'.length + 1 ≤ f + 3 + (t + 1) * E := by omega
    have z₄ : F + q'.length + 1 ≤ F + q'.length + 1 + r'.length + 1 := by omega
    have z₅ : f + 2 ≤ F + q'.length + 1 + r'.length := by omega
    have z₆ : f ≤ F := by omega
    have r₁ : y₅.regs tt = t := by
      rw [thru tt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        htv]
    have r₂ : y₅.regs one = 1 := by
      rw [thru one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hone]
    have r₃ : y₅.regs pQ = F ∧ y₅.regs lQ = q'.length := by
      constructor <;> rw [g₅ _ (by decide) (by decide) (by decide)]
      exacts [l₄pQ, l₄lQ]
    wram_exec [h₅T, hlr', r₁, r₂]
    refine ⟨?_, ?_, by wram_simp [r₁]⟩
    · have e₁ : (PolyW.axpyL q (lead r) [1] k).length = q'.length := rfl
      have e₂ : (PolyW.axpyL r (-lead r) (List.take (trim b).length b) k).length =
          r'.length := rfl
      have e₃ : ((divStep (trim b))^[t] ([], a)).2.length = r.length := rfl
      unfold TrimRes.time AxpyRes.time stepTime
      omega
    unfold Inv
    rw [hst]
    have rr : ∀ j : Fin 47, 18 ≤ j.val → j ≠ pT → j ≠ frontier → j ≠ pQ → j ≠ lQ →
        j ≠ nc → j ≠ s1 → j ≠ s2 → j ≠ go → j ≠ kk → j ≠ tr → j ≠ ldr → j ≠ dgr →
        j ≠ pR → j ≠ lR → j ≠ tt → y₅.regs j = y.regs j :=
      fun j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ _ _ _ =>
        thru j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂
    have e_pf := rr pf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e_lf := rr lf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e_pg := rr pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e_lg := rr lg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e_pp := rr pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e_zero := rr zero (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have e_tg := rr tg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e_dgg := rr dgg (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have e_pO := rr pO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have e_lO := rr lO (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have hm₅ : ∀ q < f + 3, y₅.mem q = M q := fun q hq => by
      rw [h₅m q (lt_of_lt_of_le hq z₁), em₄, m₃ q (lt_of_lt_of_le hq hF3), hM q hq]
    wram_simp [e_pf, e_lf, e_pg, e_lg, e_pp, r₂, e_zero, e_tg, e_dgg, e_pO, e_lO, hpf, hlf, hpg,
      hlg, hpp, hzero, htg, hdgg, hpO, hlO, r₃.1, r₃.2, h₅F, hlr']
    refine ⟨?_, h₅list.toView, z₆, z₅, z₃, hm₅⟩
    refine (h₃list.mono_mem fun q hq => ?_).mono z₄
    rw [h₅m q hq, em₄]

set_option maxHeartbeats 1000000 in
/-- **Long division on residue lists.** For views of residue lists `a` at `pf` and `b` at `pg`
below the frontier `f`, with their lengths in `lf` and `lg`, and the modulus `1 < p < radix w` in
`pp`, the program writes the quotient `(divModMonic a b).1` and the remainder
`(divModMonic a b).2` as residue lists at addresses `≥ f` left in `rq` and `rr`, below the new
frontier, within `time |a| |b|` instructions and `alloc |a|` cells. Memory below `f` and the input
registers are unchanged. No hypothesis on `b` is needed: the program computes the Level-F
function on every input. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 47)
    {a b : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (ha : ResView x.mem (x.regs pf) a f) (hla : x.regs lf = a.length)
    (hb : ResView x.mem (x.regs pg) b f) (hlb : x.regs lg = b.length)
    (hfit : Fits w (f + alloc a.length)) :
    ∃ y, ExecWithin w program x y (time a.length b.length) ∧
      f ≤ y.regs rq ∧ ResListAt y.mem (y.regs rq) (divModMonic a b).1 (y.regs frontier) ∧
      f ≤ y.regs rr ∧ ResListAt y.mem (y.regs rr) (divModMonic a b).2 (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc a.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pf = x.regs pf ∧ y.regs lf = a.length ∧ y.regs pg = x.regs pg ∧
      y.regs lg = b.length ∧ y.regs pp = p := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pf = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pg = B := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hB] at hb ⊢
  set L := a.length with hL
  set E := stepAlloc L with hE
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := ha.1
  have hBf := hb.1
  have hallocv : alloc L = L * E + L + 4 := rfl
  have hEv : E = 2 * L + 2 := rfl
  have hff : Fits w f := hfit.of_le (by omega)
  have hf3 : Fits w (f + 3) := hfit.of_le (by omega)
  have hval1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (TrimRes.call_exec h11 (nb' lg) (nb' tg) (nb' ldg) (by decide) (by decide)
    (by decide) hp x₁ (l := b) (f := f) (by subst hx₁; wram_simp [hB]; exact hb)
    (by subst hx₁; wram_simp [hlb]) hff)
    with x₂ ⟨h₂tg, -, h₂dg, h₂m, h₂r⟩
  have g₂ : ∀ j : Fin 47, 18 ≤ j.val → j ≠ tg → j ≠ ldg → j ≠ dgg → x₂.regs j = x₁.regs j :=
    fun j hj b₁ b₂ b₃ => h₂r j (nb' j hj) b₁ b₂ b₃
  have k₂ : x₂.regs frontier = f ∧ x₂.regs zero = 0 ∧ x₂.regs one = 1 ∧ x₂.regs pf = A ∧
      x₂.regs lf = L ∧ x₂.regs pg = B ∧ x₂.regs lg = b.length ∧ x₂.regs pp = p := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g₂ frontier (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hf]
    · rw [g₂ zero (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
    · rw [g₂ one (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
    · rw [g₂ pf (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hA]
    · rw [g₂ lf (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hla]
    · rw [g₂ pg (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hB]
    · rw [g₂ lg (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hlb]
    · rw [g₂ pp (by decide) (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hpp]
  obtain ⟨k₂F, k₂z, k₂one, k₂pf, k₂lf, k₂pg, k₂lg, k₂pp⟩ := k₂
  have em₂ : x₂.mem = x.mem := by rw [h₂m]; subst hx₁; rfl
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  wram_exec [k₂F, k₂z, k₂one, k₂pf, k₂lf]
  refine WP.name fun x₀ hx₀ => ?_
  have m₀ : (∀ q < f, x₀.mem q = x.mem q) ∧ x₀.mem f = 0 ∧ x₀.mem (f + 1) = 1 ∧
      x₀.mem (f + 2) = 1 := by
    subst hx₀
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨fun q hq => ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), em₂]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [show f + 2 = f + 1 + 1 by omega, Function.update_self]
  obtain ⟨m₀a, m₀f, m₀f1, m₀f2⟩ := m₀
  have r₀ : x₀.regs pf = A ∧ x₀.regs lf = L ∧ x₀.regs pg = B ∧ x₀.regs lg = b.length ∧
      x₀.regs pp = p ∧ x₀.regs one = 1 ∧ x₀.regs zero = 0 ∧ x₀.regs tg = (trim b).length ∧
      x₀.regs dgg = deg b ∧ x₀.regs pO = f + 1 ∧ x₀.regs lO = 1 ∧ x₀.regs pQ = f ∧
      x₀.regs lQ = 0 ∧ x₀.regs pR = A ∧ x₀.regs lR = L ∧ x₀.regs frontier = f + 1 + 1 + 1 ∧
      x₀.regs tt = 0 := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [k₂pf, k₂lf, k₂pg, k₂lg, k₂pp, k₂one, k₂z, h₂tg, h₂dg, k₂F]
  obtain ⟨r₀pf, r₀lf, r₀pg, r₀lg, r₀pp, r₀one, r₀z, r₀tg, r₀dg, r₀pO, r₀lO, r₀pQ, r₀lQ, r₀pR,
    r₀lR, r₀F, r₀tt⟩ := r₀
  have hI : Inv A L B b.length f E x₀.mem a b (x₀.regs tt) x₀ := by
    rw [r₀tt]
    have hst0 : st a b 0 = ([], a) := rfl
    unfold Inv
    rw [hst0, r₀pf, r₀lf, r₀pg, r₀lg, r₀pp, r₀one, r₀z, r₀tg, r₀dg, r₀pO, r₀lO, r₀pQ, r₀lQ,
      r₀pR, r₀lR, r₀F]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨by simp; omega, by rw [m₀f]; rfl, fun i hi => by simp at hi⟩, rfl,
      (ha.mono_mem fun q hq => m₀a q hq).mono (by omega), rfl, le_rfl, by omega, by omega,
      fun q _ => rfl⟩
  have hM₀a : ResView x₀.mem A a f := ha.mono_mem fun q hq => m₀a q hq
  have hfitS : Fits w (f + 3 + L * E) := hfit.of_le (by omega)
  have hM₀b : ResView x₀.mem B b f := hb.mono_mem fun q hq => m₀a q hq
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := lf) (N := L)
    (T := stepTime L) (body := step)
    (fun t y => Inv A L B b.length f E x₀.mem a b t y)
    (fun y hy => hy.2.1) (fun y hy hn => step_exec hp hp1 hM₀a hM₀b ⟨m₀f1, m₀f2⟩
      hfitS y hy hn) (by omega) hI
  rw [r₀tt, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpf', hlf', hpg', hlg', hpp', hone', hzero', -, -, -, -, hQ', hlQ', hR', hlR', hfQ',
    hF3', hFE', hM'⟩ := hyI
  have hdm : st a b L = divModMonic a b := rfl
  rw [hdm] at hQ' hlQ' hR' hlR'
  have hlens : (divModMonic a b).2.length ≤ L := length_divModMonic_snd_le a b
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hQ' hR' hF3' hFE'
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have l₁ : y₁.regs zero = 0 ∧ y₁.regs pR = y.regs pR ∧ y₁.regs lR = (divModMonic a b).2.length ∧
      y₁.regs one = 1 ∧ y₁.regs pp = p ∧ y₁.regs frontier = Fy ∧ y₁.mem = y.mem := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hzero', hlR', hone', hpp', hFy]
  obtain ⟨l₁z, l₁pR, l₁lR, l₁one, l₁pp, l₁F, l₁m⟩ := l₁
  have hcopy : PolyW.axpyL ([] : List (ZMod p)) 1 (divModMonic a b).2 0 = (divModMonic a b).2 :=
    PolyW.axpyL_nil_one_zero _
  have hclen : (PolyW.axpyL ([] : List (ZMod p)) 1 (divModMonic a b).2 0).length =
      (divModMonic a b).2.length := by rw [hcopy]
  wram_call (AxpyRes.call_exec h18 (nb zero) (nb pR) (nb lR) (nb one) (nb zero) (nb pp)
    (nb frontier) (nb rr) (by decide) hp y₁ (a := ([] : List (ZMod p)))
    (b := (divModMonic a b).2) (c := 1) (k := 0) (f := Fy) l₁F l₁pp (by rw [l₁one, hval1]) l₁z
    (by rw [l₁pR, l₁m]; exact ResView.nil (by have := hR'.1; omega)) (by rw [l₁z]; rfl)
    (by rw [l₁pR, l₁m]; exact hR') l₁lR (hfit.of_le (by rw [hclen]; omega)))
    with y₂ ⟨h₂rr, h₂list, h₂F, h₂m, h₂r⟩
  rw [hcopy] at h₂list h₂F
  have g₂' : ∀ j : Fin 47, 18 ≤ j.val → j ≠ rr → j ≠ frontier → y₂.regs j = y₁.regs j :=
    fun j hj b₁ b₂ => h₂r j (nb j hj) b₁ b₂
  have l₂ : y₂.regs rq = y.regs pQ ∧ y₂.regs pf = A ∧ y₂.regs lf = L ∧ y₂.regs pg = B ∧
      y₂.regs lg = b.length ∧ y₂.regs pp = p := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂' _ (by decide) (by decide) (by decide)] <;>
      subst hy₁ <;> wram_simp [hpf', hlf', hpg', hlg', hpp']
  obtain ⟨l₂rq, l₂pf, l₂lf, l₂pg, l₂lg, l₂pp⟩ := l₂
  have hm₂ : ∀ q < Fy, y₂.mem q = y.mem q := fun q hq => by rw [h₂m q hq, l₁m]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, l₂pf, l₂lf, l₂pg, l₂lg, l₂pp⟩
  · unfold time TrimRes.time AxpyRes.time
    have := Nat.mul_le_mul_right (stepTime L + 2) (le_refl L)
    omega
  · rw [l₂rq]; exact hfQ'
  · rw [l₂rq, h₂F]
    exact (hQ'.mono_mem fun q hq => hm₂ q hq).mono (by omega)
  · rw [h₂rr]; omega
  · rw [h₂rr, h₂F]; exact h₂list
  · rw [h₂F]; omega
  · intro q hq
    rw [hm₂ q (by omega), hM' q (by omega), m₀a q hq]

/-- Call `DivModMonicRes.program` in the bank `0, …, 46` of a file of `n ≥ 47` registers. -/
def call {n : ℕ} (h : 47 ≤ n) (rpf rlf rpg rlg rp rfr rrq rrr : Fin n) : Code .standard n :=
  let g := natBank h
  let bpf := g pf; let blf := g lf; let bpg := g pg; let blg := g lg; let bp := g pp
  let bfr := g frontier; let brq := g rq; let brr := g rr
  ram[ bpf ← rpf; blf ← rlf; bpg ← rpg; blg ← rlg; bp ← rp; bfr ← rfr;
    ⟪program.rename g⟫; rrq ← brq; rrr ← brr; rfr ← bfr ]

/-- **Calling long division.** `DivModMonicRes.exec` through `call`, for caller registers outside
the bank: the quotient and the remainder at addresses `≥ f` in `rrq` and `rrr`, the new frontier
in `rfr`; every register outside the bank other than `rrq`, `rrr`, `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 47 ≤ n) {rpf rlf rpg rlg rp rfr rrq rrr : Fin n}
    (hrlf : ∀ i, natBank h i ≠ rlf) (hrpg : ∀ i, natBank h i ≠ rpg)
    (hrlg : ∀ i, natBank h i ≠ rlg) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrrq : ∀ i, natBank h i ≠ rrq)
    (hrrr : ∀ i, natBank h i ≠ rrr) (h₁ : rrq ≠ rrr) (h₂ : rrq ≠ rfr) (h₃ : rrr ≠ rfr)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {a b : List (ZMod p)} {f : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (ha : ResView x.mem (x.regs rpf) a f) (hla : x.regs rlf = a.length)
    (hb : ResView x.mem (x.regs rpg) b f) (hlb : x.regs rlg = b.length)
    (hfit : Fits w (f + alloc a.length)) :
    ∃ y, ExecWithin w (call h rpf rlf rpg rlg rp rfr rrq rrr) x y (time a.length b.length + 9) ∧
      f ≤ y.regs rrq ∧ ResListAt y.mem (y.regs rrq) (divModMonic a b).1 (y.regs rfr) ∧
      f ≤ y.regs rrr ∧ ResListAt y.mem (y.regs rrr) (divModMonic a b).2 (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc a.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rrq → j ≠ rrr → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank h pf) = x.regs rpf := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h lf) = a.length := by subst hx₁; wram_simp [hla]
  have e₅ : x₁.regs (natBank h pg) = x.regs rpg := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h lg) = b.length := by subst hx₁; wram_simp [hlb]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (DivModMonicRes.exec hp hp1 (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁ e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pf)) a f; rw [em₁, e₃]; exact ha) e₄
    (by show ResView x₁.mem (x₁.regs (natBank h pg)) b f; rw [em₁, e₅]; exact hb) e₆ hfit)
    renamed (natBank_injective h) with y ⟨⟨hq, hQ, hr, hR, hfr, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hq, by wram_simp; exact hQ, by wram_simp; exact hr,
    by wram_simp; exact hR, by wram_simp; exact hfr,
    fun q hq => by wram_simp; rw [hmem q hq, em₁], fun j hj b₁ b₂ b₃ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end DivModMonicRes

end ShortestVectorLIP.WordRAM
