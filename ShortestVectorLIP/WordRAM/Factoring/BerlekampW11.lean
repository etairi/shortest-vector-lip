import ShortestVectorLIP.WordRAM.Factoring.BerlekampW10

/-!
# Berlekamp's algorithm on the word RAM, XI: the loop over the kernel vectors

This file continues `BerlekampW10.lean` with the outer loop of the splitting phase of
Berlekamp's algorithm ([LLL82, §3], `Factoring/Berlekamp.lean`):
`berlekampSplitAll (berlekampElts p) V G`, the loops `G ← berlekampSplitVec (berlekampElts p) v G`
over the kernel vectors `v ∈ V` (`BerlekampSplitVecW.call`).

With the degree invariant `SplitDeg n G` (kept by every pass, `splitDeg_splitAll`) and all lists
of at most `L ≥ 1` entries (`berlekampSplitAll_length_le`), the loop costs
`time |V| n L p = |V| (BerlekampSplitVecW.time n L p + 14) + 7` instructions and
`alloc |V| n L p = |V| · BerlekampSplitVecW.alloc n L p` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampSplitAllW

/-- Input: the kernel vectors `V` (preserved). -/
abbrev pV : Fin 148 := 136
/-- Input: the factors `G` (preserved). -/
abbrev pG0 : Fin 148 := 137
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 148 := 138
/-- Constant one. -/
abbrev one : Fin 148 := 139
/-- The number of kernel vectors. -/
abbrev nV : Fin 148 := 140
/-- Output: the address of the final table of factors. -/
abbrev res : Fin 148 := 141
/-- The frontier. -/
abbrev frontier : Fin 148 := 142
/-- The loop index `k`. -/
abbrev kk : Fin 148 := 143
/-- The current table of factors. -/
abbrev pGc : Fin 148 := 144
/-- The pointer to the current kernel vector. -/
abbrev cur : Fin 148 := 145
/-- Its length. -/
abbrev lcur : Fin 148 := 146
/-- Address scratch. -/
abbrev addr : Fin 148 := 147

/-- The bank of `BerlekampSplitVecW`. -/
theorem h136 : 136 ≤ 148 := by norm_num

/-- A register outside the bank of `BerlekampSplitVecW`. -/
theorem nb (j : Fin 148) (hj : 136 ≤ j.val := by decide) : ∀ i, natBank h136 i ≠ j :=
  fun i => natBank_ne h136 hj i

/-- Load the current kernel vector. -/
def load : Code .standard 148 := ram[ addr ← pV + kk; addr ← addr + one; cur ← *addr; lcur ← *cur ]

/-- The next kernel vector. -/
def incr : Code .standard 148 := ram[ kk ← kk + one ]

/-- One kernel vector. -/
def body : Code .standard 148 := ram[
  ⟪load⟫; ⟪BerlekampSplitVecW.call h136 cur lcur pGc pp frontier pGc⟫; ⟪incr⟫ ]

/-- **The loop over the kernel vectors** `berlekampSplitAll (berlekampElts p) V G`. -/
def program : Code .standard 148 := ram[
  one ← #1; nV ← *pV; pGc ← pG0; kk ← #0;
  while kk < nV do [ ⟪body⟫ ];
  res ← pGc ]

/-- The instruction bound for `NV` kernel vectors, at most `n` factors, lists of at most `L`
entries and the prime `p`. -/
def time (NV n L p : ℕ) : ℕ := NV * (BerlekampSplitVecW.time n L p + 14) + 7

/-- The cells allocated. -/
def alloc (NV n L p : ℕ) : ℕ := NV * BerlekampSplitVecW.alloc n L p

/-- **Loading the current kernel vector.** -/
theorem load_exec {w : ℕ} (y : Data 148) {PV k P : ℕ} (hpV : y.regs pV = PV)
    (hkk : y.regs kk = k) (hone : y.regs one = 1) (hP : y.mem (PV + 1 + k) = P)
    (hfit : Fits w (PV + k + 1)) :
    ∃ z, ExecWithin w load y z 4 ∧ z.regs cur = P ∧ z.regs lcur = y.mem P ∧ z.mem = y.mem ∧
      ∀ r : Fin 148, r ≠ addr → r ≠ cur → r ≠ lcur → z.regs r = y.regs r := by
  have hP' : y.mem (PV + k + 1) = P := by rw [show PV + k + 1 = PV + 1 + k by omega, hP]
  unfold load
  wram_exec [hpV, hkk, hone, hP']
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r h1 h2 h3 => by wram_simp⟩

/-- **The next kernel vector.** -/
theorem incr_exec {w : ℕ} (y : Data 148) {k : ℕ} (hkk : y.regs kk = k) (hone : y.regs one = 1)
    (hfit : Fits w (k + 1)) :
    ∃ z, ExecWithin w incr y z 1 ∧ z.regs kk = k + 1 ∧ z.mem = y.mem ∧
      ∀ r : Fin 148, r ≠ kk → z.regs r = y.regs r := by
  unfold incr
  wram_exec [hkk, hone]
  exact ⟨by wram_simp, by wram_simp, fun r h1 => by wram_simp⟩

/-- The registers that keep their values through the loop. -/
def Fixed (PV PG0 p N : ℕ) (y : Data 148) : Prop :=
  y.regs pV = PV ∧ y.regs pG0 = PG0 ∧ y.regs pp = p ∧ y.regs one = 1 ∧ y.regs nV = N

/-- The fixed registers are those numbered `136, …, 140`. -/
theorem Fixed.frame {PV PG0 p N : ℕ} {y z : Data 148} (h : Fixed PV PG0 p N y)
    (hz : ∀ r : Fin 148, 136 ≤ r.val → r.val < 141 → z.regs r = y.regs r) :
    Fixed PV PG0 p N z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hz pV (by decide) (by decide)).trans h1, (hz pG0 (by decide) (by decide)).trans h2,
    (hz pp (by decide) (by decide)).trans h3, (hz one (by decide) (by decide)).trans h4,
    (hz nV (by decide) (by decide)).trans h5⟩

/-- A register numbered below `k` is not a register numbered at least `k`. -/
theorem ne_of_val_lt {r s : Fin 148} {k : ℕ} (hr : r.val < k) (hs : k ≤ s.val := by decide) :
    r ≠ s := by
  intro h
  rw [h] at hr
  omega

/-- The loop invariant after `k` kernel vectors. -/
def Inv {p : ℕ} [Fact p.Prime] (PV PG0 f E : ℕ) (M₀ : ℕ → ℕ) (V G : List (List (ZMod p)))
    (k : ℕ) (y : Data 148) : Prop :=
  Fixed PV PG0 p V.length y ∧
    ResListListAt y.mem (y.regs pGc) (berlekampSplitAll (berlekampElts p) (V.take k) G)
      (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + k * E ∧ (∀ a < f, y.mem a = M₀ a)

set_option maxHeartbeats 1000000 in
/-- **One kernel vector** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {PV PG0 f n L : ℕ}
    {M₀ : ℕ → ℕ} {V G : List (List (ZMod p))} (hV : ResListListAt M₀ PV V f)
    (hVL : ∀ v ∈ V, v.length ≤ L) (hGL : ∀ g ∈ G, g.length ≤ L) (hGn : BerlekampW.SplitDeg n G)
    (hL : 1 ≤ L) (hfit : Fits w (f + alloc V.length n L p)) (y : Data 148)
    (hy : Inv PV PG0 f (BerlekampSplitVecW.alloc n L p) M₀ V G (y.regs kk) y)
    (hk : y.regs kk < V.length) :
    ∃ z, ExecWithin w body y z (BerlekampSplitVecW.time n L p + 12) ∧
      Inv PV PG0 f (BerlekampSplitVecW.alloc n L p) M₀ V G (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨hfix, hGk, hF1, hF2, hM⟩ := hy
  have hfix' := hfix
  obtain ⟨hpV, hpG0, hpp, hone, hnV⟩ := hfix'
  obtain ⟨k, hkv⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hkv] at hk hGk hF2 ⊢
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hGk hF1 hF2
  set E := BerlekampSplitVecW.alloc n L p with hE
  set Gk := berlekampSplitAll (berlekampElts p) (V.take k) G with hGkdef
  have hallocv : alloc V.length n L p = V.length * E := rfl
  have hkE : (k + 1) * E ≤ V.length * E := Nat.mul_le_mul_right _ hk
  have hsucc : (k + 1) * E = k * E + E := by ring
  have hVf := hV.1
  obtain ⟨Pv, hPv⟩ : ∃ P, M₀ (PV + 1 + k) = P := ⟨_, rfl⟩
  have hrowM : ResListAt M₀ Pv (V.getD k []) f := by
    have := BerlekampW.resListListAt_getD hV hk
    rwa [hPv] at this
  have hrow : ResListAt y.mem Pv (V.getD k []) F :=
    (hrowM.mono_mem fun a ha => hM a ha).mono hF1
  have hvL : (V.getD k []).length ≤ L := by
    rw [List.getD_eq_getElem _ _ hk]
    exact hVL _ (List.getElem_mem hk)
  have hGkn : BerlekampW.SplitDeg n Gk := BerlekampW.splitDeg_splitAll _ _ hGn
  have hGkL : ∀ g ∈ Gk, g.length ≤ L :=
    berlekampSplitAll_length_le hL _ (V.take k)
      (fun v hv => hVL v (List.mem_of_mem_take hv)) G hGL
  have hfE : f + V.length * E ≤ f + alloc V.length n L p := le_of_eq rfl
  have hE1 : 1 ≤ E := by
    rw [hE]
    unfold BerlekampSplitVecW.alloc
    omega
  have hVE : V.length ≤ V.length * E := Nat.le_mul_of_pos_right _ hE1
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (load_exec y hpV hkv hone (by rw [hM _ (by omega), hPv]) (hfit.of_le (by omega)))
    with y₁ ⟨h₁cur, h₁lcur, h₁m, h₁r⟩
  rw [hrow.2.1] at h₁lcur
  have g₁ : ∀ r : Fin 148, r.val < 145 → y₁.regs r = y.regs r := fun r hr =>
    h₁r r (ne_of_val_lt hr) (ne_of_val_lt hr) (ne_of_val_lt hr)
  refine WP.seq ?_
  wram_call (BerlekampSplitVecW.call_exec h136 (nb lcur) (nb pGc) (nb pp) (nb frontier) (nb pGc)
    (by decide) hp y₁ (v := V.getD k []) (G := Gk) (f := F) (n := n) (L := L)
    (by rw [g₁ frontier (by decide), hF]) (by rw [g₁ pp (by decide), hpp])
    (by rw [h₁cur, h₁m]; exact hrow.toView) h₁lcur hvL
    (by rw [g₁ pGc (by decide), h₁m]; exact hGk) hGkL hGkn hL (hfit.of_le (by omega)))
    with y₂ ⟨h₂list, h₂F1, h₂F2, h₂m, h₂r⟩
  have g₂ : ∀ r : Fin 148, 136 ≤ r.val → r ≠ pGc → r ≠ frontier → y₂.regs r = y₁.regs r :=
    fun r hr b₁ b₂ => h₂r r (nb r hr) b₁ b₂
  rw [← BerlekampW.splitAll_take_succ _ V G hk] at h₂list
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  wram_call (incr_exec y₂ (k := k)
    (by rw [g₂ kk (by decide) (by decide) (by decide), g₁ kk (by decide), hkv])
    (by rw [g₂ one (by decide) (by decide) (by decide), g₁ one (by decide), hone]) hfk)
    with z ⟨hzk, hzm, hzr⟩
  have hthru : ∀ r : Fin 148, 136 ≤ r.val → r.val < 141 → z.regs r = y.regs r := by
    intro r hr h2
    rw [hzr r (ne_of_val_lt h2), g₂ r hr (ne_of_val_lt h2) (ne_of_val_lt h2), g₁ r (by omega)]
  have hzG : z.regs pGc = y₂.regs pGc := hzr pGc (by decide)
  have hzF : z.regs frontier = y₂.regs frontier := hzr frontier (by decide)
  refine ⟨?_, ⟨hfix.frame hthru, ?_, ?_, ?_, fun a ha => ?_⟩, hzk⟩
  · omega
  · rw [hzG, hzF, hzm]
    exact h₂list
  · rw [hzF]
    omega
  · rw [hzF]
    omega
  · rw [hzm, h₂m a (by omega), h₁m, hM a ha]

set_option maxHeartbeats 1000000 in
/-- **The loop over the kernel vectors on the word RAM.** For kernel vectors `V` at `pV` and
factors `G` at `pG0` (lists of residue lists below the frontier `f`, all lists of at most
`L ≥ 1` entries, `G` with the degree invariant `SplitDeg n G`) and a prime `p < radix w` in `pp`,
the program writes `berlekampSplitAll (berlekampElts p) V G` (a `ResListListAt`) at the address
left in `res`, moving the frontier by at most `alloc |V| n L p`, within `time |V| n L p`
instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 148)
    {V G : List (List (ZMod p))} {f n L : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hV : ResListListAt x.mem (x.regs pV) V f) (hVL : ∀ v ∈ V, v.length ≤ L)
    (hG : ResListListAt x.mem (x.regs pG0) G f) (hGL : ∀ g ∈ G, g.length ≤ L)
    (hGn : BerlekampW.SplitDeg n G) (hL : 1 ≤ L)
    (hfit : Fits w (f + alloc V.length n L p)) :
    ∃ y, ExecWithin w program x y (time V.length n L p) ∧
      ResListListAt y.mem (y.regs res) (berlekampSplitAll (berlekampElts p) V G)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc V.length n L p ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pV = x.regs pV ∧ y.regs pG0 = x.regs pG0 ∧
      y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PV, hPV⟩ : ∃ P, x.regs pV = P := ⟨_, rfl⟩
  obtain ⟨PG0, hPG0⟩ : ∃ P, x.regs pG0 = P := ⟨_, rfl⟩
  rw [hPV] at hV ⊢
  rw [hPG0] at hG ⊢
  have hnV : x.mem PV = V.length := hV.2.1
  unfold program
  wram_exec [hPV, hnV]
  refine WP.name fun x₀ hx₀ => ?_
  have e₁ : Fixed PV PG0 p V.length x₀ := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPV, hPG0, hpp, hnV]
  have e₂ : x₀.regs pGc = PG0 := by subst hx₀; wram_simp [hPG0]
  have e₃ : x₀.regs frontier = f := by subst hx₀; wram_simp [hf]
  have e₄ : x₀.mem = x.mem := by subst hx₀; rfl
  have hk₀ : x₀.regs kk = 0 := by subst hx₀; wram_simp
  have hI : Inv PV PG0 f (BerlekampSplitVecW.alloc n L p) x.mem V G (x₀.regs kk) x₀ := by
    rw [hk₀]
    refine ⟨e₁, ?_, by rw [e₃], by rw [e₃]; omega, fun a _ => by rw [e₄]⟩
    rw [e₂, e₃, e₄]
    exact hG
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := kk) (limit := nV) (N := V.length)
    (T := BerlekampSplitVecW.time n L p + 12) (body := body)
    (fun k y => Inv PV PG0 f (BerlekampSplitVecW.alloc n L p) x.mem V G k y)
    (fun y hy => hy.1.2.2.2.2) (fun y hy hk => body_step hp hV hVL hGL hGn hL hfit y hy hk)
    (by omega) hI
  rw [hk₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfix, hGy, hF1, hF2, hM⟩ := hyI
  obtain ⟨hpV', hpG0', hpp', -, -⟩ := hfix
  rw [List.take_length] at hGy
  have ht : V.length * (BerlekampSplitVecW.time n L p + 12 + 2) =
      V.length * (BerlekampSplitVecW.time n L p + 14) := by ring
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hGy, by wram_simp; omega,
    by wram_simp; unfold alloc; omega, fun a ha => by wram_simp; exact hM a ha,
    by wram_simp [hpV'], by wram_simp [hpG0'], by wram_simp [hpp']⟩

/-- Call `BerlekampSplitAllW.program` in the bank `0, …, 147` of a file of `m ≥ 148` registers:
copy the arguments from `rV, rG, rp, rfr`, run, copy the address of the factors to `rres` and the
new frontier to `rfr`. -/
def call {m : ℕ} (h : 148 ≤ m) (rV rG rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bV := g pV; let bG := g pG0; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bV ← rV; bG ← rG; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the loop over the kernel vectors.** `BerlekampSplitAllW.exec` through `call`, for
caller registers outside the bank: the factors `berlekampSplitAll (berlekampElts p) V G` at the
address in `rres`, the new frontier in `rfr`; every register outside the bank other than `rres`
and `rfr` is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 148 ≤ m) {rV rG rp rfr rres : Fin m}
    (hrG : ∀ i, natBank h i ≠ rG) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {V G : List (List (ZMod p))} {f n L : ℕ}
    (hf : x.regs rfr = f) (hpp : x.regs rp = p) (hV : ResListListAt x.mem (x.regs rV) V f)
    (hVL : ∀ v ∈ V, v.length ≤ L) (hG : ResListListAt x.mem (x.regs rG) G f)
    (hGL : ∀ g ∈ G, g.length ≤ L) (hGn : BerlekampW.SplitDeg n G) (hL : 1 ≤ L)
    (hfit : Fits w (f + alloc V.length n L p)) :
    ∃ y, ExecWithin w (call h rV rG rp rfr rres) x y (time V.length n L p + 6) ∧
      ResListListAt y.mem (y.regs rres) (berlekampSplitAll (berlekampElts p) V G)
        (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc V.length n L p ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pV) = x.regs rV := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h pG0) = x.regs rG := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₄ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (V := V) (G := G) (f := f) (n := n) (L := L) e₄ e₃
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pV)) V f; rw [em₁, e₁]; exact hV) hVL
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pG0)) G f; rw [em₁, e₂]; exact hG) hGL
    hGn hL hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hF1, hF2, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hF1, by wram_simp; exact hF2,
    fun a ha => by wram_simp; rw [hmem a ha, em₁], fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end BerlekampSplitAllW

end ShortestVectorLIP.WordRAM
