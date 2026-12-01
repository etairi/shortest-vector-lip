import ShortestVectorLIP.WordRAM.Factoring.HenselW4

/-!
# The Hensel lift of [LLL82, (3.3)] on the word RAM, V: one step of the lift

This file defines the word-RAM program of the Hensel lift `henselLift p f h g k`
(`Factoring/Hensel.lean`; `HenselLiftW`) and proves that one pass of its loop computes one step
`henselStep` of the Level-F lift: the error `ē` (`HenselEW`), the corrections `a`, `b`
(`HenselABW`) and the update (`HenselUpdW`), on the state `(p^j, h_j, g_j)` kept as integers.

Under the hypotheses of the lift (`h` monic, `f ≡ h g (mod p)`, `h̄` and `ḡ` coprime), the state
satisfies `HenselInv` (`henselInv_iterate`): `p^j` is the first component, the entries of `h_j`,
`g_j` lie in `[0, p^j)`, and every list of the step has at most `2 N` entries for
`N = |f| + |h| + |g|` (`henselStep_lengths`). So every integer of the state is below `2^K` for
`K = k ⌈log₂ (p + 1)⌉` (`Kp = ⌊log₂ p⌋ + 1`, `K = k Kp`), and one step costs at most
`stepTime |f| N Kf K Kp` instructions and `stepAlloc |f| N Kf K Kp` cells.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

/-! ### Level-F facts -/

namespace HenselW

/-- Entries in `[0, q)` with `q ≤ 2^K` are below `2^K`. -/
theorem bound_of_pow {l : List ℤ} {q : ℤ} {K : ℕ} (h : ∀ i, 0 ≤ l.getD i 0 ∧ l.getD i 0 < q)
    (hq : q ≤ 2 ^ K) : IntListBound l K := by
  apply IntListBound.of_getD
  intro i _
  obtain ⟨h1, h2⟩ := h i
  have h3 : ((l.getD i 0).natAbs : ℤ) < 2 ^ K := by
    rw [Int.natCast_natAbs, abs_of_nonneg h1]
    exact lt_of_lt_of_le h2 hq
  exact_mod_cast h3

/-- `p^j < 2^{k Kp}` for `1 ≤ j ≤ k` and `p < 2^{Kp}`. -/
theorem pow_lt_two_pow {p Kp j k : ℕ} (hp : p < 2 ^ Kp) (hj : 1 ≤ j) (hjk : j ≤ k) :
    p ^ j < 2 ^ (k * Kp) :=
  calc p ^ j < (2 ^ Kp) ^ j := Nat.pow_lt_pow_left hp (by omega)
    _ = 2 ^ (Kp * j) := by rw [← pow_mul]
    _ ≤ 2 ^ (k * Kp) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- The integer `p^j` is below `2^{k Kp}` for `1 ≤ j ≤ k` and `p < 2^{Kp}`. -/
theorem intPow_lt_two_pow {p Kp j k : ℕ} (hp : p < 2 ^ Kp) (hj : 1 ≤ j) (hjk : j ≤ k) :
    ((p : ℤ) ^ j) < 2 ^ (k * Kp) := by
  exact_mod_cast pow_lt_two_pow hp hj hjk

/-- A list bounded by `K` has bounded prefixes. -/
theorem intListBound_take {l : List ℤ} {K : ℕ} (h : IntListBound l K) (n : ℕ) :
    IntListBound (l.take n) K :=
  fun x hx => h x (List.mem_of_mem_take hx)

end HenselW

/-- The cost of the inverse modulo `h` is monotone in the length of `h`. -/
theorem InvModFRes.time_mono {Lg L L' p : ℕ} (h : L ≤ L') :
    InvModFRes.time Lg L p ≤ InvModFRes.time Lg L' p := by
  unfold InvModFRes.time InvModFRes.stepTime
  have h1 := ModMonicRes.time_mono (le_refl Lg) h
  have h2 := ModMonicRes.time_mono (le_refl 1) h
  have h3 := DivModFRes.time_mono (p := p) h h
  have h5 := MulRes.time_mono h h
  have h6 := ModMonicRes.time_mono (show 2 * L ≤ 2 * L' by omega) h
  have := Nat.mul_le_mul (show L + 1 ≤ L' + 1 by omega)
    (show DivModFRes.time L L p + MulRes.time L L + ModMonicRes.time (2 * L) L + 70 * L + 90 + 2 ≤
      DivModFRes.time L' L' p + MulRes.time L' L' + ModMonicRes.time (2 * L') L' + 70 * L' + 90 +
        2 by omega)
  omega

/-- The allocation of the inverse modulo `h` is monotone in the lengths. -/
theorem InvModFRes.alloc_mono {Lg L L' : ℕ} (h : L ≤ L') :
    InvModFRes.alloc Lg L ≤ InvModFRes.alloc Lg L' := by
  unfold InvModFRes.alloc InvModFRes.stepAlloc
  have h1 := DivModFRes.alloc_mono (La := L) (Lb := L) (N := L') h h
  have h2 := MulRes.alloc_mono h h
  have h3 := ModMonicRes.alloc_mono (show 2 * L ≤ 2 * L' by omega)
  have := Nat.mul_le_mul (show L + 1 ≤ L' + 1 by omega)
    (show DivModFRes.alloc L L + MulRes.alloc L L + (2 * L + 1) + ModMonicRes.alloc (2 * L) ≤
      DivModFRes.alloc L' L' + MulRes.alloc L' L' + (2 * L' + 1) + ModMonicRes.alloc (2 * L')
      by omega)
  omega

/-! ### The program -/

namespace HenselLiftW

/-- Input: the polynomial `f` (an integer view; preserved). -/
abbrev pf : Fin 145 := 101
/-- Input: the length of `f` (preserved). -/
abbrev lf : Fin 145 := 102
/-- Input: the factor `h` (an integer view; preserved). -/
abbrev ph : Fin 145 := 103
/-- Input: the length of `h` (preserved). -/
abbrev lh : Fin 145 := 104
/-- Input: the cofactor `g` (an integer view; preserved). -/
abbrev pg : Fin 145 := 105
/-- Input: the length of `g` (preserved). -/
abbrev lg : Fin 145 := 106
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 145 := 107
/-- Input: the exponent `k` (preserved). -/
abbrev kk : Fin 145 := 108
/-- The radix (preserved). -/
abbrev beta : Fin 145 := 109
/-- The half width (preserved). -/
abbrev half : Fin 145 := 110
/-- The frontier. -/
abbrev frontier : Fin 145 := 111
/-- Output: `h_k`. -/
abbrev rh : Fin 145 := 112
/-- Output: `g_k`. -/
abbrev rg : Fin 145 := 113
/-- Constant one. -/
abbrev one : Fin 145 := 114
/-- Constant zero. -/
abbrev zero : Fin 145 := 115
/-- The integer `p`. -/
abbrev pint : Fin 145 := 116
/-- The integer `−1`. -/
abbrev pm1 : Fin 145 := 117
/-- The trimmed length of `h`. -/
abbrev th : Fin 145 := 118
/-- The leading coefficient of `h` (unused). -/
abbrev tld : Fin 145 := 119
/-- The degree of `h` (unused). -/
abbrev tdg : Fin 145 := 120
/-- The residue list `h̄`. -/
abbrev phb : Fin 145 := 121
/-- Its length. -/
abbrev lhb : Fin 145 := 122
/-- The residue list `ḡ`. -/
abbrev pgb : Fin 145 := 123
/-- Its length. -/
abbrev lgb : Fin 145 := 124
/-- The inverse `t` of `ḡ` modulo `h̄`. -/
abbrev pt : Fin 145 := 125
/-- Its length. -/
abbrev lt : Fin 145 := 126
/-- The current `h_j`. -/
abbrev pH : Fin 145 := 127
/-- Its length. -/
abbrev lH : Fin 145 := 128
/-- The current `g_j`. -/
abbrev pG : Fin 145 := 129
/-- Its length. -/
abbrev lG : Fin 145 := 130
/-- The current `p^j`. -/
abbrev pP : Fin 145 := 131
/-- The error `ē`. -/
abbrev pe : Fin 145 := 132
/-- Its length. -/
abbrev le : Fin 145 := 133
/-- The correction `a`. -/
abbrev pa : Fin 145 := 134
/-- Its length. -/
abbrev la : Fin 145 := 135
/-- The correction `b`. -/
abbrev pb : Fin 145 := 136
/-- Its length. -/
abbrev lb : Fin 145 := 137
/-- The new `h_{j+1}`. -/
abbrev nH : Fin 145 := 138
/-- The new `g_{j+1}`. -/
abbrev nG : Fin 145 := 139
/-- The new `p^{j+1}`. -/
abbrev nP : Fin 145 := 140
/-- The step counter. -/
abbrev tt : Fin 145 := 141
/-- The number `k − 1` of steps. -/
abbrev nn : Fin 145 := 142
/-- Address scratch. -/
abbrev addr : Fin 145 := 143
/-- Scratch (unused). -/
abbrev tmp : Fin 145 := 144

theorem h13 : 13 ≤ 145 := by norm_num
theorem h62 : 62 ≤ 145 := by norm_num
theorem h75 : 75 ≤ 145 := by norm_num
theorem h86 : 86 ≤ 145 := by norm_num
theorem h96 : 96 ≤ 145 := by norm_num
theorem h101 : 101 ≤ 145 := by norm_num

/-- A register of the program outside the banks. -/
theorem nb13 (j : Fin 145) (hj : 101 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb62 (j : Fin 145) (hj : 101 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb75 (j : Fin 145) (hj : 101 ≤ j.val := by decide) : ∀ i, natBank h75 i ≠ j :=
  fun i => natBank_ne h75 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb86 (j : Fin 145) (hj : 101 ≤ j.val := by decide) : ∀ i, natBank h86 i ≠ j :=
  fun i => natBank_ne h86 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb96 (j : Fin 145) (hj : 101 ≤ j.val := by decide) : ∀ i, natBank h96 i ≠ j :=
  fun i => natBank_ne h96 (by omega) i
/-- A register of the program outside the banks. -/
theorem nb101 (j : Fin 145) (hj : 101 ≤ j.val := by decide) : ∀ i, natBank h101 i ≠ j :=
  fun i => natBank_ne h101 hj i

/-- One step of the lift: the error, the corrections and the update. -/
def step : Code .standard 145 := ram[
  ⟪HenselEW.call h96 pf lf pH lH pG lG pP pm1 pp beta half frontier pe⟫; le ← *pe;
  ⟪HenselABW.call h86 pe le pt lt phb lhb pgb lgb pp frontier pa pb⟫; la ← *pa; lb ← *pb;
  ⟪HenselUpdW.call h75 pH lH pG lG pP pa la pb lb pint beta frontier nH nG nP⟫;
  pH ← nH; lH ← *pH; pG ← nG; lG ← *pG; pP ← nP;
  tt ← tt + one ]

/-- The setup of the lift: the integers `p` and `−1`, the residue lists `h̄ = (trim h) mod p` and
`ḡ = g mod p`, the inverse `t` of `ḡ` modulo `h̄`, the start `(p, ofZMod h̄, ofZMod ḡ)`, and the
loop counter. -/
def setup : Code .standard 145 := ram[
  one ← #1; zero ← #0;
  pint ← frontier; *pint ← zero; addr ← pint + one; *addr ← one; addr ← addr + one;
  *addr ← pp; frontier ← addr + one;
  pm1 ← frontier; *pm1 ← one; addr ← pm1 + one; *addr ← one; addr ← addr + one;
  *addr ← one; frontier ← addr + one;
  ⟪TrimZ.call h13 ph lh frontier th tld tdg⟫;
  ⟪IntToRes.call h62 ph th pp beta half frontier phb⟫; lhb ← *phb;
  ⟪IntToRes.call h62 pg lg pp beta half frontier pgb⟫; lgb ← *pgb;
  ⟪InvModFRes.call h101 pgb lgb phb lhb pp frontier pt⟫; lt ← *pt;
  ⟪OfRes.call h13 phb lhb frontier pH⟫; lH ← *pH;
  ⟪OfRes.call h13 pgb lgb frontier pG⟫; lG ← *pG;
  pP ← pint; nn ← kk - one; tt ← #0 ]

/-- **The Hensel lift** `henselLift p f h g k`: the setup and `k − 1` steps. -/
def program : Code .standard 145 := ram[
  ⟪setup⟫;
  while tt < nn do [ ⟪step⟫ ];
  rh ← pH; rg ← pG ]

/-- The instruction bound of one step, for `N ≥ |f| + |h| + |g|`. -/
def stepTime (Lf N Kf K Kp : ℕ) : ℕ :=
  HenselEW.time Lf N N Kf K + HenselABW.time (2 * N) N N N + HenselUpdW.time N N N N K Kp + 60

/-- The cells allocated by one step. -/
def stepAlloc (Lf N Kf K Kp : ℕ) : ℕ :=
  HenselEW.alloc Lf N N Kf K + HenselABW.alloc (2 * N) N N + HenselUpdW.alloc N N N N K Kp

/-- The state `(p^{t+1}, h_{t+1}, g_{t+1})` after `t` steps of the lift. -/
def st (p : ℕ) [Fact p.Prime] (f h g : List ℤ) (t : ℕ) : ℤ × List ℤ × List ℤ :=
  (henselStep p f (toZMod p (trim h)) (toZMod p g)
    (invModF (toZMod p g) (toZMod p (trim h))))^[t] (henselInit p h g)

/-- The loop invariant after `t` steps: the fixed registers, the state `st t` below the frontier
(its lists at addresses at least `L₀`), the frontier at most `t E` above `F₀`, and the memory
below `F₀` equal to `M`. -/
def Inv (p : ℕ) [Fact p.Prime] (w : ℕ) (f h g : List ℤ) (k PF PHB PGB PT PI PM1 L₀ F₀ E : ℕ)
    (M : ℕ → ℕ) (t : ℕ) (y : Data 145) : Prop :=
  y.regs pf = PF ∧ y.regs lf = f.length ∧ y.regs pp = p ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs nn = k - 1 ∧ y.regs phb = PHB ∧
    y.regs lhb = (toZMod p (trim h)).length ∧ y.regs pgb = PGB ∧
    y.regs lgb = (toZMod p g).length ∧ y.regs pt = PT ∧
    y.regs lt = (invModF (toZMod p g) (toZMod p (trim h))).length ∧ y.regs pint = PI ∧
    y.regs pm1 = PM1 ∧ L₀ ≤ y.regs pH ∧ L₀ ≤ y.regs pG ∧
    IntListAt w y.mem (y.regs pH) (st p f h g t).2.1 (y.regs frontier) ∧
    y.regs lH = (st p f h g t).2.1.length ∧
    IntListAt w y.mem (y.regs pG) (st p f h g t).2.2 (y.regs frontier) ∧
    y.regs lG = (st p f h g t).2.2.length ∧
    IntAt w y.mem (y.regs pP) (st p f h g t).1 (y.regs frontier) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + t * E ∧ ∀ q < F₀, y.mem q = M q

set_option maxHeartbeats 4000000 in
/-- **One step** keeps the invariant: from the state `st t` (level `t + 1 < k`), the error, the
corrections and the update write `st (t + 1)` above the frontier. -/
theorem step_exec {w p : ℕ} [hpr : Fact p.Prime] (hp : p < radix w) {f h g : List ℤ}
    {k Kf Kp : ℕ} (hmon : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly g)
    (hcop : IsCoprime ((toPoly h).map (Int.castRingHom (ZMod p)))
      ((toPoly g).map (Int.castRingHom (ZMod p))))
    (hKf : IntListBound f Kf) (hKp : p < 2 ^ Kp)
    {PF PHB PGB PT PI PM1 L₀ F₀ : ℕ} {M : ℕ → ℕ} (hL₀ : L₀ ≤ F₀)
    (hfM : IntView w M PF f F₀) (hhbM : ResView M PHB (toZMod p (trim h)) F₀)
    (hgbM : ResView M PGB (toZMod p g) F₀)
    (htM : ResView M PT (invModF (toZMod p g) (toZMod p (trim h))) F₀)
    (hpM : IntAt w M PI (p : ℤ) F₀) (hm1M : IntAt w M PM1 (-1) F₀)
    (hfit : Fits w (F₀ + (k - 1) *
      stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp))
    (y : Data 145)
    (hy : Inv p w f h g k PF PHB PGB PT PI PM1 L₀ F₀
      (stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp) M (y.regs tt) y)
    (hn : y.regs tt < k - 1) :
    ∃ z, ExecWithin w step y z
        (stepTime f.length (f.length + h.length + g.length) Kf (k * Kp) Kp) ∧
      Inv p w f h g k PF PHB PGB PT PI PM1 L₀ F₀
        (stepAlloc f.length (f.length + h.length + g.length) Kf (k * Kp) Kp) M
        (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpf, hlf, hpp, hbeta, hhalf, hone, hnn, hphb, hlhb, hpgb, hlgb, hpt, hlt, hpint, hpm1,
    -, -, hH, hlH, hG, hlG, hP, hF0, hFE, hM⟩ := hy
  obtain ⟨t, htv⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [htv] at hH hlH hG hlG hP hFE hn ⊢
  obtain ⟨XH, hXH⟩ : ∃ q, y.regs pH = q := ⟨_, rfl⟩
  obtain ⟨XG, hXG⟩ : ∃ q, y.regs pG = q := ⟨_, rfl⟩
  obtain ⟨XP, hXP⟩ : ∃ q, y.regs pP = q := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ q, y.regs frontier = q := ⟨_, rfl⟩
  rw [hXH, hF] at hH
  rw [hXG, hF] at hG
  rw [hXP, hF] at hP
  rw [hF] at hF0 hFE
  have hp1 : 1 < p := hpr.out.one_lt
  have : NeZero p := ⟨by omega⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  set N := f.length + h.length + g.length with hN
  set K := k * Kp with hK
  set E := stepAlloc f.length N Kf K Kp with hE
  set s := st p f h g t with hs
  have hI : HenselInv p f h g (t + 1) s := henselInv_iterate hmon hfac hcop t
  obtain ⟨zH, zG, zhb, zgb, zti, -, -, ze, -, zA, -, -, zB⟩ :=
    henselStep_lengths hmon hcop hI (le_refl N)
  set hb := toZMod p (trim h) with hhb
  set gb := toZMod p g with hgb
  set ti := invModF gb hb with hti
  have hjk : t + 1 ≤ k := by omega
  have hPv : s.1 = (p : ℤ) ^ (t + 1) := hI.pow_eq
  have hPlt : ((p : ℤ) ^ (t + 1)) < 2 ^ K := HenselW.intPow_lt_two_pow hKp (by omega) hjk
  have hKH : IntListBound s.2.1 K := HenselW.bound_of_pow hI.bound_fst hPlt.le
  have hKG : IntListBound s.2.2 K := HenselW.bound_of_pow hI.bound_snd hPlt.le
  have hKP : s.1.natAbs < 2 ^ K := by
    rw [hPv, Int.natAbs_pow, Int.natAbs_natCast]
    exact HenselW.pow_lt_two_pow hKp (by omega) hjk
  have hP0 : s.1 ≠ 0 := by
    rw [hPv]
    exact pow_ne_zero _ (by exact_mod_cast hpr.out.ne_zero)
  have hEv : E = HenselEW.alloc f.length N N Kf K + HenselABW.alloc (2 * N) N N +
      HenselUpdW.alloc N N N N K Kp := rfl
  have htE : (t + 1) * E ≤ (k - 1) * E := Nat.mul_le_mul_right E (by omega)
  have hstepE : (t + 1) * E = t * E + E := by ring
  have aEW := HenselEW.alloc_mono (Lf := f.length) (Kf := Kf) (K := K) zH zG
  have hfitEW : Fits w (F + HenselEW.alloc f.length s.2.1.length s.2.2.length Kf K) :=
    hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold step
  refine WP.seq ?_
  wram_call (HenselEW.call_exec h96 (nb96 lf) (nb96 pH) (nb96 lH) (nb96 pG) (nb96 lG)
    (nb96 pP) (nb96 pm1) (nb96 pp) (nb96 beta) (nb96 half) (nb96 frontier) (nb96 pe)
    (by decide) hp y (f := f) (H := s.2.1) (G := s.2.2) (P := s.1) (F := F) (Kf := Kf) (K := K)
    hbeta hhalf hF hpp (by rw [hpf]; exact (hfM.mono_mem hM).mono hF0) hlf
    (by rw [hXH]; exact hH.toView) hlH (by rw [hXG]; exact hG.toView) hlG
    (by rw [hXP]; exact hP) hP0 hKP (by rw [hpm1]; exact (hm1M.mono_mem hM).mono hF0)
    hKf hKH hKG hfitEW)
    with y₁ ⟨h₁r, h₁L, h₁F, h₁m, h₁fr⟩
  rw [← HenselW.henselE_eq] at h₁L
  set e := henselE p f s with he
  have g₁ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ pe → j ≠ frontier → y₁.regs j = y.regs j :=
    fun j hj b₁ b₂ => h₁fr j (nb96 j hj) b₁ b₂
  obtain ⟨Pe, hPe⟩ : ∃ q, y₁.regs pe = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₁.regs frontier = q := ⟨_, rfl⟩
  rw [hPe, hF₁] at h₁L
  rw [hPe] at h₁r
  rw [hF₁] at h₁F
  have hle : y₁.mem Pe = e.length := h₁L.2.1
  have hFF₁ : F ≤ F₁ := by have := h₁L.1; omega
  have hm₁ : ∀ q < F₀, y₁.mem q = M q := fun q hq => by rw [h₁m q (by omega), hM q hq]
  wram_exec [hPe, hle]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have k₂ : y₂.regs pe = Pe ∧ y₂.regs le = e.length ∧ y₂.regs pt = PT ∧
      y₂.regs lt = ti.length ∧ y₂.regs phb = PHB ∧ y₂.regs lhb = hb.length ∧
      y₂.regs pgb = PGB ∧ y₂.regs lgb = gb.length ∧ y₂.regs pp = p ∧ y₂.regs frontier = F₁ := by
    subst hy₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPe, hle, hF₁] <;>
      rw [g₁ _ (by decide) (by decide) (by decide)] <;> assumption
  obtain ⟨k₂pe, k₂le, k₂pt, k₂lt, k₂phb, k₂lhb, k₂pgb, k₂lgb, k₂pp, k₂F⟩ := k₂
  have hm₂ : ∀ q < F₀, y₂.mem q = M q := fun q hq => by rw [em₂, hm₁ q hq]
  have hF₀F₁ : F₀ ≤ F₁ := by omega
  have aAB := HenselABW.alloc_mono ze zti zgb
  have hfitAB : Fits w (F₁ + HenselABW.alloc e.length ti.length gb.length) :=
    hfit.of_le (by omega)
  wram_call (HenselABW.call_exec h86 (nb86 le) (nb86 pt) (nb86 lt) (nb86 phb) (nb86 lhb)
    (nb86 pgb) (nb86 lgb) (nb86 pp) (nb86 frontier) (nb86 pa) (nb86 pb) (by decide) (by decide)
    (by decide) hp hp1 y₂ (e := e) (t := ti) (hb := hb) (gb := gb) (f := F₁) k₂F k₂pp
    (by rw [k₂pe, em₂]; exact h₁L.toView) k₂le
    (by rw [k₂pt]; exact (htM.mono_mem hm₂).mono hF₀F₁) k₂lt
    (by rw [k₂phb]; exact (hhbM.mono_mem hm₂).mono hF₀F₁) k₂lhb
    (by rw [k₂pgb]; exact (hgbM.mono_mem hm₂).mono hF₀F₁) k₂lgb hfitAB)
    with y₃ ⟨h₃ra, h₃A, h₃rb, h₃B, h₃F, h₃m, h₃fr⟩
  have g₃ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ pa → j ≠ pb → j ≠ frontier →
      y₃.regs j = y₂.regs j := fun j hj b₁ b₂ b₃ => h₃fr j (nb86 j hj) b₁ b₂ b₃
  set A := HenselW.henselAOf hb ti e with hA
  set B := HenselW.henselBOf hb gb ti e with hB
  have zA' : A.length ≤ N := zA
  have zB' : B.length ≤ N := zB
  obtain ⟨Pa, hPa⟩ : ∃ q, y₃.regs pa = q := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ q, y₃.regs pb = q := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ q, y₃.regs frontier = q := ⟨_, rfl⟩
  rw [hPa, hF₃] at h₃A
  rw [hPb, hF₃] at h₃B
  rw [hPa] at h₃ra
  rw [hPb] at h₃rb
  rw [hF₃] at h₃F
  have hla : y₃.mem Pa = A.length := h₃A.2.1
  have hlb : y₃.mem Pb = B.length := h₃B.2.1
  have hF₁F₃ : F₁ ≤ F₃ := by have := h₃A.1; omega
  have thru₃ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ pa → j ≠ pb → j ≠ frontier → j ≠ pe →
      j ≠ le → y₃.regs j = y.regs j := fun j hj b₁ b₂ b₃ b₄ b₅ => by
    rw [g₃ j hj b₁ b₂ b₃]
    subst hy₂
    wram_simp
    exact g₁ j hj b₄ b₃
  wram_exec [hPa, hla, hPb, hlb]
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
  have k₄ : y₄.regs pH = XH ∧ y₄.regs lH = s.2.1.length ∧ y₄.regs pG = XG ∧
      y₄.regs lG = s.2.2.length ∧ y₄.regs pP = XP ∧ y₄.regs pa = Pa ∧ y₄.regs la = A.length ∧
      y₄.regs pb = Pb ∧ y₄.regs lb = B.length ∧ y₄.regs pint = PI ∧ y₄.regs beta = radix w ∧
      y₄.regs frontier = F₃ := by
    subst hy₄
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hPa, hla, hPb, hlb, hF₃] <;>
      rw [thru₃ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] <;>
      assumption
  obtain ⟨k₄pH, k₄lH, k₄pG, k₄lG, k₄pP, k₄pa, k₄la, k₄pb, k₄lb, k₄pint, k₄beta, k₄F⟩ := k₄
  have hm₄ : ∀ q < F, y₄.mem q = y.mem q := fun q hq => by
    rw [em₄, h₃m q (by omega), em₂, h₁m q hq]
  have hm₄' : ∀ q < F₀, y₄.mem q = M q := fun q hq => by rw [hm₄ q (by omega), hM q hq]
  have hFF₃ : F ≤ F₃ := by omega
  have aUp := HenselUpdW.alloc_mono (K := K) (Kp := Kp) zH zG zA' zB'
  have hfitUp : Fits w (F₃ + HenselUpdW.alloc s.2.1.length s.2.2.length A.length B.length K Kp) :=
    hfit.of_le (by omega)
  wram_call (HenselUpdW.call_exec h75 (nb75 lH) (nb75 pG) (nb75 lG) (nb75 pP) (nb75 pa)
    (nb75 la) (nb75 pb) (nb75 lb) (nb75 pint) (nb75 beta) (nb75 frontier) (nb75 nH) (nb75 nG)
    (nb75 nP) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp y₄
    (H := s.2.1) (G := s.2.2) (P := s.1) (a := A) (b := B) (F := F₃) (K := K) (Kp := Kp)
    k₄beta k₄F (by rw [k₄pH]; exact (hH.toView.mono_mem hm₄).mono hFF₃) k₄lH
    (by rw [k₄pG]; exact (hG.toView.mono_mem hm₄).mono hFF₃) k₄lG
    (by rw [k₄pP]; exact (hP.mono_mem hm₄).mono hFF₃)
    (by rw [k₄pa, em₄]; exact h₃A.toView) k₄la (by rw [k₄pb, em₄]; exact h₃B.toView) k₄lb
    (by rw [k₄pint]; exact (hpM.mono_mem hm₄').mono (by omega)) hKH hKG hKP hKp hfitUp)
    with y₅ ⟨h₅rh, h₅H, h₅rg, h₅G, h₅rP, h₅P, h₅F, h₅m, h₅fr⟩
  have g₅ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ nH → j ≠ nG → j ≠ nP → j ≠ frontier →
      y₅.regs j = y₄.regs j := fun j hj b₁ b₂ b₃ b₄ => h₅fr j (nb75 j hj) b₁ b₂ b₃ b₄
  set H' := PolyW.axpyL s.2.1 s.1 (ofZMod A) 0 with hH'
  set G' := PolyW.axpyL s.2.2 s.1 (ofZMod B) 0 with hG'
  obtain ⟨QH, hQH⟩ : ∃ q, y₅.regs nH = q := ⟨_, rfl⟩
  obtain ⟨QG, hQG⟩ : ∃ q, y₅.regs nG = q := ⟨_, rfl⟩
  obtain ⟨QP, hQP⟩ : ∃ q, y₅.regs nP = q := ⟨_, rfl⟩
  obtain ⟨F₅, hF₅⟩ : ∃ q, y₅.regs frontier = q := ⟨_, rfl⟩
  rw [hQH, hF₅] at h₅H
  rw [hQG, hF₅] at h₅G
  rw [hQP, hF₅] at h₅P
  rw [hQH] at h₅rh
  rw [hQG] at h₅rg
  rw [hQP] at h₅rP
  rw [hF₅] at h₅F
  have hlH' : y₅.mem QH = H'.length := h₅H.2.1
  have hlG' : y₅.mem QG = G'.length := h₅G.2.1
  have hF₃F₅ : F₃ ≤ F₅ := by have := h₅P.lt; omega
  have thru₅ : ∀ j : Fin 145, 101 ≤ j.val → j ≠ nH → j ≠ nG → j ≠ nP → j ≠ frontier →
      j ≠ pa → j ≠ pb → j ≠ la → j ≠ lb → j ≠ pe → j ≠ le → y₅.regs j = y.regs j :=
    fun j hj b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ => by
      rw [g₅ j hj b₁ b₂ b₃ b₄]
      subst hy₄
      wram_simp
      exact thru₃ j hj b₅ b₆ b₄ b₉ b₁₀
  have k₅ : y₅.regs pf = PF ∧ y₅.regs lf = f.length ∧ y₅.regs pp = p ∧
      y₅.regs beta = radix w ∧ y₅.regs half = w / 2 ∧ y₅.regs one = 1 ∧ y₅.regs nn = k - 1 ∧
      y₅.regs phb = PHB ∧ y₅.regs lhb = hb.length ∧ y₅.regs pgb = PGB ∧
      y₅.regs lgb = gb.length ∧ y₅.regs pt = PT ∧ y₅.regs lt = ti.length ∧
      y₅.regs pint = PI ∧ y₅.regs pm1 = PM1 ∧ y₅.regs tt = t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [thru₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)] <;> assumption
  obtain ⟨k₅pf, k₅lf, k₅pp, k₅beta, k₅half, k₅one, k₅nn, k₅phb, k₅lhb, k₅pgb, k₅lgb, k₅pt,
    k₅lt, k₅pint, k₅pm1, k₅tt⟩ := k₅
  have hm₅ : ∀ q < F₀, y₅.mem q = M q := fun q hq => by rw [h₅m q (by omega), hm₄' q hq]
  have hst' : st p f h g (t + 1) = (s.1 * p, H', G') :=
    (Function.iterate_succ_apply' (henselStep p f hb gb ti) t (henselInit p h g)).trans
      (HenselW.henselStep_eq_axpyL p f hb gb ti s)
  have tEW := HenselEW.time_mono (Lf := f.length) (Kf := Kf) (K := K) zH zG
  have tAB := HenselABW.time_mono ze zti zhb zgb
  have tUp := HenselUpdW.time_mono (K := K) (Kp := Kp) zH zG zA' zB'
  have hE1 : 1 ≤ E := by
    rw [hEv]
    unfold HenselUpdW.alloc OfRes.alloc
    omega
  have hfn : Fits w (t + 1) := hfit.of_le (by
    have : k - 1 ≤ (k - 1) * E := Nat.le_mul_of_pos_right _ hE1
    omega)
  wram_exec [hQH, hlH', hQG, hlG', hQP, k₅one, k₅tt]
  refine ⟨?_, ?_, by wram_simp [k₅tt]⟩
  · unfold stepTime
    omega
  · unfold Inv
    rw [hst']
    wram_simp [k₅pf, k₅lf, k₅pp, k₅beta, k₅half, k₅one, k₅nn, k₅phb, k₅lhb, k₅pgb, k₅lgb, k₅pt,
      k₅lt, k₅pint, k₅pm1, k₅tt, hQH, hlH', hQG, hlG', hQP, hF₅]
    exact ⟨rfl, rfl, rfl, by omega, by omega, h₅H, h₅G, h₅P, by omega, by omega, hm₅⟩

end HenselLiftW

end ShortestVectorLIP.WordRAM
