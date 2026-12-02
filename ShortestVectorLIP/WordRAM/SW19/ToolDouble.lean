import ShortestVectorLIP.WordRAM.SW19.ToolBasic

/-!
# [SW19] on the word RAM: the doubled labeling coset `double` (M9, W1)

`Algorithm.SW19.double O T D` (`Algorithm/SW19/Toolkit.lean`) is the labeling coset `Δ_Uρ_U` of
the proof of [SW19, Lemma 8] on the doubled ground set `Fin (N + N)`: the representative
`sumPerm (ρ, τ)` and the pruned generators `sumPerm (s, 1)` (`s` a generator of `Δ`) and
`sumPerm (1, t)` (`t` a generator of `Θ`). This file refines it on the word RAM. It proves no
numbered statement of [SW19] or of the paper.

* `SumMapW` (30 registers; `SumPermW` of `WordRAM/Groups/TupleTransporter.lean` in the bank
  `16 + j`): from a fixed permutation `e`, a list `X` and a mode word `md`, the list
  `X.map (sumMapF md e)`: `sumPerm s e` if `md = 0` and `sumPerm e s` otherwise.
  `time N n = n (SumPermW.time N N + 18) + 12`, `alloc N n = 1 + n + n (2 N + 1)`.
* `DoubleW` (`46 + (9 + (C.r + 16))` registers; `PermOne`, `SumPermW`, `SumMapW`,
  `PermListAppendW` share the bank `16 + j`, `PruneNodeW` is in the bank `46 + j`): the identity of
  `Fin N`, the representative, the two generator lists, their concatenation `doubleGens T D`, then
  `PruneNodeW` on `Fin (N + N)`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

/-! ### `SumMapW` -/

namespace SumMapW

open Equiv

/-- The image of `s` under the mode `md`: `sumPerm s e` if `md = 0` and `sumPerm e s`
otherwise. -/
def sumMapF {N : ℕ} (md : ℕ) (e s : Perm (Fin N)) : Perm (Fin (N + N)) :=
  if md = 0 then Algorithm.sumPerm s e else Algorithm.sumPerm e s

/-- Input: the address of the fixed permutation `e` (`PermAt`; preserved). -/
abbrev pe : Fin 30 := 0
/-- Input: the address of the list `X` (`PermListAt`; preserved). -/
abbrev px : Fin 30 := 1
/-- Input: the mode (preserved). -/
abbrev mode : Fin 30 := 2
/-- The frontier. -/
abbrev frontier : Fin 30 := 3
/-- Output: the address of the list (the initial frontier). -/
abbrev res : Fin 30 := 4
/-- Loop index. -/
abbrev r : Fin 30 := 5
/-- The length of `X`. -/
abbrev len : Fin 30 := 6
/-- Scratch. -/
abbrev t : Fin 30 := 7
/-- Scratch. -/
abbrev u : Fin 30 := 8
/-- Constant one. -/
abbrev one : Fin 30 := 9
/-- The address of the first pointer of the output. -/
abbrev dst : Fin 30 := 10
/-- Constant zero. -/
abbrev zero : Fin 30 := 11

/-- The bank of `SumPermW`: register `j` is register `16 + j`. -/
def sbank (j : Fin 14) : Fin 30 := ⟨16 + j.val, by have := j.2; omega⟩

/-- Bank register `SumPermW.pa`. -/
abbrev sPa : Fin 30 := sbank SumPermW.pa
/-- Bank register `SumPermW.pb`. -/
abbrev sPb : Fin 30 := sbank SumPermW.pb
/-- Bank register `SumPermW.frontier`. -/
abbrev sFr : Fin 30 := sbank SumPermW.frontier
/-- Bank register `SumPermW.res`. -/
abbrev sRes : Fin 30 := sbank SumPermW.res

/-- `SumPermW` in its bank. -/
def sumCode : Code .standard 30 := SumPermW.program.rename sbank

theorem sbank_injective : sbank.Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [sbank] at this
  exact Fin.ext (by omega)

theorem sbank_ne (j : Fin 14) (i : Fin 30) (hi : i.val < 16) : sbank j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [sbank] at this
  omega

/-- One element, first part: the address of `X[r]`, and the operands by the mode. -/
def head : Code .standard 30 := ram[
  t ← px + one; t ← t + r; t ← *t;
  if mode = zero then [ sPa ← t; sPb ← pe ] else [ sPa ← pe; sPb ← t ] ]

/-- One element, second part: `SumPermW` and the pointer to its result. -/
def tail : Code .standard 30 := ram[
  sFr ← frontier; ⟪sumCode⟫; u ← sRes; frontier ← sFr;
  t ← dst + r; *t ← u; r ← r + one ]

/-- One element: `sumPerm X[r] e` or `sumPerm e X[r]` (`SumPermW`), and its pointer. -/
def body : Code .standard 30 := ram[ ⟪head⟫; ⟪tail⟫ ]

/-- All elements. -/
def loop : Code .standard 30 := .loop (.lt r len) body

/-- Reserve the length and the pointers at the frontier, then map every element. -/
def program : Code .standard 30 := ram[
  one ← #1; zero ← #0; res ← frontier; len ← *px; *res ← len; dst ← res + one; t ← dst + len;
  frontier ← t; r ← #0; ⟪loop⟫ ]

/-- The instruction bound for `n` elements of degree `N`. -/
def time (N n : ℕ) : ℕ := n * (SumPermW.time N N + 18) + 12

/-- The cells allocated for `n` elements of degree `N`. -/
def alloc (N n : ℕ) : ℕ := 1 + n + n * (2 * N + 1)

/-- The loop invariant after `k` elements. -/
def Inv (w : ℕ) (x : Data 30) {N : ℕ} (X : List (Perm (Fin N))) (md : ℕ) (e : Perm (Fin N))
    (f : ℕ) (k : ℕ) (y : Data 30) : Prop :=
  y.regs pe = x.regs pe ∧ y.regs px = x.regs px ∧ y.regs mode = md ∧ y.regs one = 1 ∧
    y.regs zero = 0 ∧ y.regs dst = f + 1 ∧ y.regs len = X.length ∧ y.regs res = f ∧
    y.regs frontier = f + 1 + X.length + k * (2 * N + 1) ∧ y.mem f = X.length ∧
    (∀ a < f, y.mem a = x.mem a) ∧
    ∀ k' (hk : k' < k) (hk' : k' < X.length),
      y.mem (f + 1 + k') = f + 1 + X.length + k' * (2 * N + 1) ∧
      PermAt w y.mem (f + 1 + X.length + k' * (2 * N + 1)) (sumMapF md e X[k'])
        (y.regs frontier)

/-- The first part of an element: the operands chosen by the mode. -/
theorem head_exec {w : ℕ} (y : Data 30) {P k md pX pE : ℕ} (hpx : y.regs px = P)
    (hone : y.regs one = 1) (hr : y.regs r = k) (hmode : y.regs mode = md)
    (hzero : y.regs zero = 0) (hpe : y.regs pe = pE) (hread : y.mem (P + 1 + k) = pX)
    (hfit : Fits w (P + 1 + k)) :
    ∃ y', ExecWithin w head y y' 8 ∧ y'.mem = y.mem ∧
      y'.regs sPa = (if md = 0 then pX else pE) ∧ y'.regs sPb = (if md = 0 then pE else pX) ∧
      ∀ i : Fin 30, i ≠ t → i ≠ sPa → i ≠ sPb → y'.regs i = y.regs i := by
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  unfold head
  by_cases hmd : md = 0
  · wram_exec [hpx, hone, hr, hread, hmode, hzero, hmd, hpe]
    refine ⟨rfl, by wram_simp [hmd], by wram_simp [hmd], fun i h₁ h₂ h₃ => ?_⟩
    simp only [Data.set_regs_of_ne h₁, Data.set_regs_of_ne h₂, Data.set_regs_of_ne h₃]
  · wram_exec [hpx, hone, hr, hread, hmode, hzero, hmd, hpe]
    refine ⟨rfl, by wram_simp [hmd], by wram_simp [hmd], fun i h₁ h₂ h₃ => ?_⟩
    simp only [Data.set_regs_of_ne h₁, Data.set_regs_of_ne h₂, Data.set_regs_of_ne h₃]

set_option maxHeartbeats 1000000 in
theorem body_step {w : ℕ} {x : Data 30} {N : ℕ} {X : List (Perm (Fin N))} {md : ℕ}
    {e : Perm (Fin N)} {f : ℕ} (he : PermAt w x.mem (x.regs pe) e f)
    (hX : PermListAt w x.mem (x.regs px) X f) (hfit : Fits w (f + alloc N X.length))
    (y : Data 30) (hy : Inv w x X md e f (y.regs r) y) (hlt : y.regs r < X.length) :
    ∃ z, ExecWithin w body y z (SumPermW.time N N + 16) ∧ Inv w x X md e f (y.regs r + 1) z ∧
      z.regs r = y.regs r + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs r = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ype, ypx, ymode, yone, yzero, ydst, ylen, yres, yfr, ymf, ymem, ycells⟩ := hy
  obtain ⟨F, hFdef⟩ : ∃ F, f + 1 + X.length + k * (2 * N + 1) = F := ⟨_, rfl⟩
  rw [hFdef] at yfr
  rw [yfr] at ycells
  have hal : alloc N X.length = 1 + X.length + X.length * (2 * N + 1) := rfl
  have hSA : SumPermW.alloc N N = 2 * N + 1 := by unfold SumPermW.alloc; omega
  have hkF : (k + 1) * (2 * N + 1) ≤ X.length * (2 * N + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hk1 : (k + 1) * (2 * N + 1) = k * (2 * N + 1) + (2 * N + 1) := Nat.succ_mul _ _
  have hFe : F + (2 * N + 1) = f + 1 + X.length + (k + 1) * (2 * N + 1) := by omega
  have hXf := hX.1
  have hXlen := hX.2.1
  have hpk : y.mem (x.regs px + 1 + k) = x.mem (x.regs px + 1 + k) := ymem _ (by omega)
  have hXk : PermAt w y.mem (x.mem (x.regs px + 1 + k)) X[k] F :=
    ((hX.2.2 k hlt).mono_mem ymem).mono (by omega)
  have heF : PermAt w y.mem (x.regs pe) e F := (he.mono_mem ymem).mono (by omega)
  have f2 : Fits w (x.regs px + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (F + SumPermW.alloc N N) := hfit.of_le (by omega)
  have f5 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f6 : Fits w (k + 1) := hfit.of_le (by omega)
  -- the operands, by the mode
  obtain ⟨y₁, hy₁, em₁, hsa₁, hsb₁, hk₁⟩ := head_exec (w := w) y ypx yone hk ymode yzero ype hpk f2
  obtain ⟨σ, τ, hσ, hτ, hst⟩ : ∃ σ τ : Perm (Fin N),
      PermAt w y₁.mem (y₁.regs sPa) σ F ∧ PermAt w y₁.mem (y₁.regs sPb) τ F ∧
        Algorithm.sumPerm σ τ = sumMapF md e X[k] := by
    by_cases hmd : md = 0
    · rw [ite_eq_left hmd] at hsa₁ hsb₁
      exact ⟨X[k], e, by rw [hsa₁, em₁]; exact hXk, by rw [hsb₁, em₁]; exact heF, by
        rw [sumMapF, ite_eq_left hmd]⟩
    · rw [ite_eq_right hmd] at hsa₁ hsb₁
      exact ⟨e, X[k], by rw [hsa₁, em₁]; exact heF, by rw [hsb₁, em₁]; exact hXk, by
        rw [sumMapF, ite_eq_right hmd]⟩
  have y₁fr : y₁.regs frontier = F := by rw [hk₁ _ (by decide) (by decide) (by decide), yfr]
  have y₁dst : y₁.regs dst = f + 1 := by rw [hk₁ _ (by decide) (by decide) (by decide), ydst]
  have y₁one : y₁.regs one = 1 := by rw [hk₁ _ (by decide) (by decide) (by decide), yone]
  have y₁r : y₁.regs r = k := by rw [hk₁ _ (by decide) (by decide) (by decide), hk]
  -- the call
  have htail : ∃ z, ExecWithin w tail y₁ z (SumPermW.time N N + 8) ∧
      Inv w x X md e f (k + 1) z ∧ z.regs r = k + 1 := by
    unfold tail
    wram_exec [y₁fr]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y.mem := by subst hy₂; rw [← em₁]; rfl
    wram_call (SumPermW.exec (y₂.comap sbank) (σ := σ) (τ := τ) (f := F)
        (by show y₂.regs sFr = F; subst hy₂; wram_simp)
        (by show PermAt w y₂.mem (y₂.regs sPa) σ F; subst hy₂; wram_simp; exact hσ)
        (by show PermAt w y₂.mem (y₂.regs sPb) τ F; subst hy₂; wram_simp; exact hτ)
        f3)
      renamed sbank_injective with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
    have hfr₁e : z₁.regs sFr = F + (2 * N + 1) := by rw [hfr₁, hSA]
    have hP₁' : PermAt w z₁.mem F (sumMapF md e X[k]) (F + (2 * N + 1)) := by
      rw [← hfr₁e, ← hst]; exact hP₁
    have k₁ : ∀ i : Fin 30, i.val < 16 → z₁.regs i = y₂.regs i :=
      fun i hi => hframe₁ i fun j => sbank_ne j i hi
    have keep : ∀ i : Fin 30, i.val < 16 → i ≠ t → z₁.regs i = y.regs i := by
      intro i hi h₁
      rw [k₁ i hi]; subst hy₂; wram_simp
      exact hk₁ i h₁ (sbank_ne _ i hi).symm (sbank_ne _ i hi).symm
    have z₁dst : z₁.regs dst = f + 1 := (keep dst (by decide) (by decide)).trans ydst
    have z₁one : z₁.regs one = 1 := (keep one (by decide) (by decide)).trans yone
    have z₁r : z₁.regs r = k := (keep r (by decide) (by decide)).trans hk
    have z₁pe : z₁.regs pe = x.regs pe := (keep pe (by decide) (by decide)).trans ype
    have z₁px : z₁.regs px = x.regs px := (keep px (by decide) (by decide)).trans ypx
    have z₁mode : z₁.regs mode = md := (keep mode (by decide) (by decide)).trans ymode
    have z₁zero : z₁.regs zero = 0 := (keep zero (by decide) (by decide)).trans yzero
    have z₁len : z₁.regs len = X.length := (keep len (by decide) (by decide)).trans ylen
    have z₁res : z₁.regs res = f := (keep res (by decide) (by decide)).trans yres
    have m₁ : ∀ a < F, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₂]
    clear hframe₁ hmem₁ hP₁ hfr₁ k₁ keep
    wram_exec [hres₁, hfr₁e, z₁dst, z₁one, z₁r]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [z₁pe], by wram_simp [z₁px], by wram_simp [z₁mode],
      by wram_simp [z₁one], by wram_simp [z₁zero], by wram_simp [z₁dst], by wram_simp [z₁len],
      by wram_simp [z₁res], by wram_simp; exact hFe, by wram_simp; rw [m₁ f (by omega)]; exact ymf,
      fun a ha => by wram_simp; rw [m₁ a (by omega)]; exact ymem a ha, fun k' hk' hk'' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
    · obtain ⟨c1, c2⟩ := ycells k' hk' hk''
      have hA2 : f + 1 + X.length + k' * (2 * N + 1) + 1 + (N + N) ≤ F := by
        have : (k' + 1) * (2 * N + 1) ≤ k * (2 * N + 1) := Nat.mul_le_mul_right _ hk'
        rw [Nat.succ_mul] at this
        omega
      refine ⟨?_, ?_⟩
      · wram_simp; rw [m₁ _ (by omega)]; exact c1
      · wram_simp
        refine (c2.frame fun a ha₁ ha₂ => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega), m₁ a (by omega)]
    · refine ⟨by wram_simp; omega, ?_⟩
      wram_simp
      rw [hFdef]
      refine PermAt.mono (f := F + (2 * N + 1)) (hP₁'.frame fun a ha₁ ha₂ => ?_) ?_
      · rw [Function.update_of_ne (by omega)]
      · omega
  obtain ⟨z, hz, hIz, hzr⟩ := htail
  exact ⟨z, (hy₁.seq hz).mono (by omega), hIz, hzr⟩

/-- **A list mapped through `sumPerm`.** With a fixed permutation `e` at `pe`, a list `X` at `px`
(`PermListAt`), all of degree `N` below the frontier `f`, the mode `md` in `mode`, and
`f + alloc N |X|` fitting a word, the program writes `X.map (sumMapF md e)` at `f`
(`PermListAt`), leaves `f` in `res`, and advances the frontier to `f + alloc N |X|`, within
`time N |X|` instructions. Memory below `f` and the registers `pe`, `px`, `mode` are unchanged. -/
theorem exec {w : ℕ} (x : Data 30) {N f md : ℕ} {X : List (Perm (Fin N))} {e : Perm (Fin N)}
    (hf : x.regs frontier = f) (hmode : x.regs mode = md)
    (he : PermAt w x.mem (x.regs pe) e f) (hX : PermListAt w x.mem (x.regs px) X f)
    (hfit : Fits w (f + alloc N X.length)) :
    ∃ y, ExecWithin w program x y (time N X.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (X.map (sumMapF md e)) (y.regs frontier) ∧
      y.regs frontier = f + alloc N X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pe = x.regs pe ∧ y.regs px = x.regs px ∧ y.regs mode = md := by
  have hal : alloc N X.length = 1 + X.length + X.length * (2 * N + 1) := rfl
  have hXf := hX.1
  have hXlen := hX.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hffn : Fits w (f + 1 + X.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hXlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁r : y₁.regs r = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x X md e f (y₁.regs r) y₁ := by
    rw [hy₁r]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hmode], by wram_simp, by wram_simp,
      by wram_simp [hf], by wram_simp, by wram_simp [hf], by wram_simp [hf]; omega,
      by wram_simp [hf], fun a ha => by wram_simp, fun k' hk' => absurd hk' (by simp)⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := r) (limit := len) (body := body)
    (Inv w x X md e f) (fun y hy => hy.2.2.2.2.2.2.1) (body_step he hX hfit) (by omega) hI₁
  rw [hy₁r, Nat.sub_zero] at hy₂
  have e18 : SumPermW.time N N + 16 + 2 = SumPermW.time N N + 18 := by omega
  rw [e18] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨ype, ypx, ymode, -, -, -, -, yres, yfr, ymf, ymem, ycells⟩ := hI₂
  refine ⟨by unfold time; omega, yres, ⟨?_, ?_, fun k hk => ?_⟩, by rw [yfr, hal]; omega,
    ymem, ype, ypx, ymode⟩
  · rw [yfr, List.length_map]; omega
  · rw [List.length_map]; exact ymf
  · rw [List.length_map] at hk
    obtain ⟨c1, c2⟩ := ycells k hk hk
    rw [c1]
    simp only [List.getElem_map]
    exact c2

/-- `SumMapW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 30 → Fin r') (hg : g.Injective) (x : Data r')
    {N f md : ℕ} {X : List (Perm (Fin N))} {e : Perm (Fin N)} (hf : x.regs (g frontier) = f)
    (hmode : x.regs (g mode) = md) (he : PermAt w x.mem (x.regs (g pe)) e f)
    (hX : PermListAt w x.mem (x.regs (g px)) X f) (hfit : Fits w (f + alloc N X.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N X.length) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (X.map (sumMapF md e)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc N X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g px) = x.regs (g px) ∧ y.regs (g mode) = md ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hmode he hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

theorem time_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') : time N n ≤ time N' n' := by
  unfold time SumPermW.time
  gcongr

theorem alloc_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') : alloc N n ≤ alloc N' n' := by
  unfold alloc
  gcongr

end SumMapW

/-! ### `DoubleW` -/

namespace DoubleW

open Algorithm.PermGroup SumMapW

variable {O : MembershipOracle}

/-- The size of the bank of `PruneNodeW`. -/
abbrev bk (C : MembershipCode O) : ℕ := 9 + PruneNodeW.bk C

/-- Input: the address of `T` (`LCosetAt`; preserved). -/
abbrev pT {M : ℕ} : Fin (46 + M) := ⟨0, by omega⟩
/-- Input: the address of `D` (`LCosetAt`; preserved). -/
abbrev pD {M : ℕ} : Fin (46 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (46 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (46 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (46 + M) := ⟨4, by omega⟩
/-- Output: the address of the coset node of `double O T D`. -/
abbrev res {M : ℕ} : Fin (46 + M) := ⟨5, by omega⟩
/-- The address of the identity of `Fin N`. -/
abbrev e {M : ℕ} : Fin (46 + M) := ⟨6, by omega⟩
/-- The address of the representative. -/
abbrev rep {M : ℕ} : Fin (46 + M) := ⟨7, by omega⟩
/-- The address of the first generator list. -/
abbrev l1 {M : ℕ} : Fin (46 + M) := ⟨8, by omega⟩
/-- The address of the second generator list. -/
abbrev l2 {M : ℕ} : Fin (46 + M) := ⟨9, by omega⟩
/-- The address of `doubleGens T D`. -/
abbrev gl {M : ℕ} : Fin (46 + M) := ⟨10, by omega⟩
/-- The degree `N`. -/
abbrev nreg {M : ℕ} : Fin (46 + M) := ⟨11, by omega⟩
/-- Scratch. -/
abbrev t {M : ℕ} : Fin (46 + M) := ⟨12, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (46 + M) := ⟨13, by omega⟩
/-- Constant two. -/
abbrev two {M : ℕ} : Fin (46 + M) := ⟨14, by omega⟩

/-- The shared bank of `PermOne`, `SumPermW`, `SumMapW`, `PermListAppendW`: register `j` is
register `16 + j`. -/
def abank {M k : ℕ} (hk : k ≤ 30) (j : Fin k) : Fin (46 + M) :=
  ⟨16 + j.val, by have := j.2; omega⟩

/-- The bank of `PruneNodeW`: register `j` is register `46 + j`. -/
def nbank (C : MembershipCode O) (j : Fin (9 + PruneNodeW.bk C)) : Fin (46 + bk C) :=
  ⟨46 + j.val, by have := j.2; unfold bk; omega⟩

/-- `PermOne` in the shared bank. -/
abbrev obank {M : ℕ} : Fin 12 → Fin (46 + M) := abank (by norm_num)
/-- `SumPermW` in the shared bank. -/
abbrev pbank {M : ℕ} : Fin 14 → Fin (46 + M) := abank (by norm_num)
/-- `SumMapW` in the shared bank. -/
abbrev mbank {M : ℕ} : Fin 30 → Fin (46 + M) := abank le_rfl
/-- `PermListAppendW` in the shared bank. -/
abbrev cbank {M : ℕ} : Fin 12 → Fin (46 + M) := abank (by norm_num)

/-- Bank register `PermOne.n`. -/
abbrev oN {M : ℕ} : Fin (46 + M) := obank PermOne.n
/-- Bank register `PermOne.frontier`. -/
abbrev oFr {M : ℕ} : Fin (46 + M) := obank PermOne.frontier
/-- Bank register `PermOne.res`. -/
abbrev oRes {M : ℕ} : Fin (46 + M) := obank PermOne.res
/-- Bank register `SumPermW.pa`. -/
abbrev sPa {M : ℕ} : Fin (46 + M) := pbank SumPermW.pa
/-- Bank register `SumPermW.pb`. -/
abbrev sPb {M : ℕ} : Fin (46 + M) := pbank SumPermW.pb
/-- Bank register `SumPermW.frontier`. -/
abbrev sFr {M : ℕ} : Fin (46 + M) := pbank SumPermW.frontier
/-- Bank register `SumPermW.res`. -/
abbrev sRes {M : ℕ} : Fin (46 + M) := pbank SumPermW.res
/-- Bank register `SumMapW.pe`. -/
abbrev mPe {M : ℕ} : Fin (46 + M) := mbank SumMapW.pe
/-- Bank register `SumMapW.px`. -/
abbrev mPx {M : ℕ} : Fin (46 + M) := mbank SumMapW.px
/-- Bank register `SumMapW.mode`. -/
abbrev mMode {M : ℕ} : Fin (46 + M) := mbank SumMapW.mode
/-- Bank register `SumMapW.frontier`. -/
abbrev mFr {M : ℕ} : Fin (46 + M) := mbank SumMapW.frontier
/-- Bank register `SumMapW.res`. -/
abbrev mRes {M : ℕ} : Fin (46 + M) := mbank SumMapW.res
/-- Bank register `PermListAppendW.pa`. -/
abbrev aPa {M : ℕ} : Fin (46 + M) := cbank PermListAppendW.pa
/-- Bank register `PermListAppendW.pb`. -/
abbrev aPb {M : ℕ} : Fin (46 + M) := cbank PermListAppendW.pb
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aFr {M : ℕ} : Fin (46 + M) := cbank PermListAppendW.frontier
/-- Bank register `PermListAppendW.res`. -/
abbrev aRes {M : ℕ} : Fin (46 + M) := cbank PermListAppendW.res

section Roles

variable {C : MembershipCode O}

/-- Bank register `PruneNodeW.prep`. -/
abbrev qPrep : Fin (46 + bk C) := nbank C PruneNodeW.prep
/-- Bank register `PruneNodeW.plist`. -/
abbrev qPlist : Fin (46 + bk C) := nbank C PruneNodeW.plist
/-- Bank register `PruneNodeW.beta`. -/
abbrev qBeta : Fin (46 + bk C) := nbank C PruneNodeW.beta
/-- Bank register `PruneNodeW.half`. -/
abbrev qHalf : Fin (46 + bk C) := nbank C PruneNodeW.half
/-- Bank register `PruneNodeW.frontier`. -/
abbrev qFr : Fin (46 + bk C) := nbank C PruneNodeW.frontier
/-- Bank register `PruneNodeW.res`. -/
abbrev qRes : Fin (46 + bk C) := nbank C PruneNodeW.res

end Roles

/-- `PermOne` in its bank. -/
def oneCode {M : ℕ} : Code .standard (46 + M) := PermOne.program.rename obank
/-- `SumPermW` in its bank. -/
def sumCode {M : ℕ} : Code .standard (46 + M) := SumPermW.program.rename pbank
/-- `SumMapW` in its bank. -/
def mapCode {M : ℕ} : Code .standard (46 + M) := SumMapW.program.rename mbank
/-- `PermListAppendW` in its bank. -/
def appendCode {M : ℕ} : Code .standard (46 + M) := PermListAppendW.program.rename cbank
/-- `PruneNodeW` in its bank. -/
def nodeCode (C : MembershipCode O) : Code .standard (46 + bk C) :=
  (PruneNodeW.program C).rename (nbank C)

/-- **`double O T D`**: the identity of `Fin N`, the representative `sumPerm (D.1, T.1)`, the
lists `D.2.map (sumPerm (·, 1))` and `T.2.map (sumPerm (1, ·))`, their concatenation, then the
pruned generators and the coset node. -/
def program (C : MembershipCode O) : Code .standard (46 + bk C) := ram[
  one ← #1; two ← #2; t ← pT + one; t ← *t; nreg ← *t;
  oN ← nreg; oFr ← frontier; ⟪oneCode⟫; e ← oRes; frontier ← oFr;
  t ← pD + one; t ← *t; sPa ← t; t ← pT + one; t ← *t; sPb ← t; sFr ← frontier; ⟪sumCode⟫;
  rep ← sRes; frontier ← sFr;
  t ← pD + two; t ← *t; mPe ← e; mPx ← t; mMode ← #0; mFr ← frontier; ⟪mapCode⟫;
  l1 ← mRes; frontier ← mFr;
  t ← pT + two; t ← *t; mPe ← e; mPx ← t; mMode ← #1; mFr ← frontier; ⟪mapCode⟫;
  l2 ← mRes; frontier ← mFr;
  aPa ← l1; aPb ← l2; aFr ← frontier; ⟪appendCode⟫; gl ← aRes; frontier ← aFr;
  qPrep ← rep; qPlist ← gl; qBeta ← beta; qHalf ← half; qFr ← frontier; ⟪nodeCode C⟫;
  res ← qRes; frontier ← qFr ]

/-- The instruction bound for degree `N` and `s₁`, `s₂` generators of `D`, `T`. -/
def time (C : MembershipCode O) (N s₁ s₂ : ℕ) : ℕ :=
  PermOne.time N + SumPermW.time N N + SumMapW.time N s₁ + SumMapW.time N s₂ +
    PermListAppendW.time s₁ s₂ + PruneNodeW.time C (N + N) (s₁ + s₂) + 60

/-- The cells used above the frontier for degree `N` and `s₁`, `s₂` generators of `D`, `T`. -/
def alloc (C : MembershipCode O) (N s₁ s₂ : ℕ) : ℕ :=
  PermOne.alloc N + SumPermW.alloc N N + SumMapW.alloc N s₁ + SumMapW.alloc N s₂ +
    (1 + s₁ + s₂) + PruneNodeW.alloc C (N + N) (s₁ + s₂)

theorem abank_injective {M k : ℕ} (hk : k ≤ 30) : (abank (M := M) hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

theorem abank_ne {M k : ℕ} (hk : k ≤ 30) (j : Fin k) (i : Fin (46 + M))
    (hi : i.val < 16 ∨ 46 ≤ i.val) : abank hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [abank] at h₁
  omega

theorem nbank_injective (C : MembershipCode O) : (nbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [nbank] at this
  exact Fin.ext (by omega)

theorem nbank_ne (C : MembershipCode O) (j : Fin (9 + PruneNodeW.bk C)) (i : Fin (46 + bk C))
    (hi : i.val < 46) : nbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [nbank] at this
  omega

/-- The input roles of `PruneNodeW` are distinct registers. -/
theorem qroles (C : MembershipCode O) :
    (qPrep (C := C)) ≠ qPlist ∧ (qPrep (C := C)) ≠ qBeta ∧ (qPrep (C := C)) ≠ qHalf ∧
      (qPrep (C := C)) ≠ qFr ∧ (qPlist (C := C)) ≠ qBeta ∧ (qPlist (C := C)) ≠ qHalf ∧
      (qPlist (C := C)) ≠ qFr ∧ (qBeta (C := C)) ≠ qHalf ∧ (qBeta (C := C)) ≠ qFr ∧
      (qHalf (C := C)) ≠ qFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [nbank] at h

/-- The generators computed: `doubleGens` through `sumMapF`. -/
theorem doubleGens_eq {N : ℕ} (T D : LCoset N) :
    D.2.map (sumMapF 0 1) ++ T.2.map (sumMapF 1 1) = doubleGens T D := by
  rw [doubleGens]
  congr 1

set_option maxHeartbeats 2000000 in
/-- **The doubled labeling coset on the word RAM** (refines `double`). With labeling cosets `T` at
`pT` and `D` at `pD` (`LCosetAt`, degree `N`, `|D.2| = s₁`, `|T.2| = s₂`) below the frontier `f`,
`radix w` in `beta`, `w / 2` in `half`, and `f + alloc C N s₁ s₂` fitting a word, the program writes
the coset node of `double O T D` (`LCosetAt`, degree `N + N`) at the address in `res` (at least
`f`), within `time C N s₁ s₂` instructions. The frontier ends in `[f, f + alloc C N s₁ s₂]`;
memory below `f` and the input registers are unchanged. -/
theorem exec (CM : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (46 + bk CM)) {N f : ℕ}
    {T D : LCoset N} (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hT : LCosetAt w x.mem (x.regs pT) T f)
    (hD : LCosetAt w x.mem (x.regs pD) D f)
    (hfit : Fits w (f + alloc CM N D.2.length T.2.length)) :
    ∃ y, ExecWithin w (program CM) x y (time CM N D.2.length T.2.length) ∧ f ≤ y.regs res ∧
      LCosetAt w y.mem (y.regs res) (double O T D) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc CM N D.2.length T.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pT = x.regs pT ∧ y.regs pD = x.regs pD ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Pt, hPt⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ p, x.regs pD = p := ⟨_, rfl⟩
  rw [hPt] at hT
  rw [hPd] at hD
  obtain ⟨hTf, -, hTρ, hTS⟩ := hT
  obtain ⟨hDf, -, hDρ, hDS⟩ := hD
  have hal : alloc CM N D.2.length T.2.length = PermOne.alloc N + SumPermW.alloc N N + SumMapW.alloc N D.2.length +
      SumMapW.alloc N T.2.length + (1 + D.2.length + T.2.length) + PruneNodeW.alloc CM (N + N) (D.2.length + T.2.length) := rfl
  have hOA : PermOne.alloc N = N + 1 := rfl
  have hSA : SumPermW.alloc N N = N + N + 1 := rfl
  have hM1 : SumMapW.alloc N D.2.length = 1 + D.2.length + D.2.length * (2 * N + 1) := rfl
  have hM2 : SumMapW.alloc N T.2.length = 1 + T.2.length + T.2.length * (2 * N + 1) := rfl
  have hTN : x.mem (x.mem (Pt + 1)) = N := hTρ.2.1
  have hlen : (doubleGens T D).length = D.2.length + T.2.length := length_doubleGens T D
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := qroles CM
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have fT1 : Fits w (Pt + 1) := hfit.of_le (by omega)
  have fT2 : Fits w (Pt + 2) := hfit.of_le (by omega)
  have fD1 : Fits w (Pd + 1) := hfit.of_le (by omega)
  have fD2 : Fits w (Pd + 2) := hfit.of_le (by omega)
  -- the identity
  unfold program
  wram_exec [hPt, hTN, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (PermOne.exec (z₁.comap obank) (N := N) (f := f)
      (by show z₁.regs oFr = f; subst hz₁; wram_simp)
      (by show z₁.regs oN = N; subst hz₁; wram_simp)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₁ ⟨⟨hres₁, hone₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (46 + bk CM), i.val < 16 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => abank_ne _ j i (Or.inl hi)
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁pT : u₁.regs pT = Pt := by rw [k₁ pT (by simp)]; subst hz₁; wram_simp [hPt]
  have u₁pD : u₁.regs pD = Pd := by rw [k₁ pD (by simp)]; subst hz₁; wram_simp [hPd]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp
  have u₁two : u₁.regs two = 2 := by rw [k₁ two (by simp)]; subst hz₁; wram_simp
  have u₁beta : u₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs half = w / 2 := by rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
  have hF₁ : f + 1 + N ≤ u₁.regs oFr := hone₁.1
  have hfr₁r : u₁.regs oFr ≤ f + PermOne.alloc N := hfr₁
  have hres₁r : u₁.regs oRes = f := hres₁
  have hF₁' : u₁.regs oFr = f + (N + 1) := by rw [hOA] at hfr₁r; omega
  have hone₁' : PermAt w u₁.mem f (1 : Equiv.Perm (Fin N)) (f + (N + 1)) := by
    rw [← hF₁']; exact hone₁
  have rD1 : u₁.mem (Pd + 1) = x.mem (Pd + 1) := u₁low _ (by omega)
  have rT1 : u₁.mem (Pt + 1) = x.mem (Pt + 1) := u₁low _ (by omega)
  -- the representative
  wram_exec [hres₁r, hF₁', u₁pT, u₁pD, u₁one, rD1, rT1]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (SumPermW.exec (z₂.comap pbank) (σ := D.1) (τ := T.1) (f := f + (N + 1))
      (by show z₂.regs sFr = f + (N + 1); subst hz₂; wram_simp)
      (by show PermAt w z₂.mem (z₂.regs sPa) D.1 (f + (N + 1))
          rw [em₂]; subst hz₂; wram_simp; exact (hDρ.mono_mem u₁low).mono (by omega))
      (by show PermAt w z₂.mem (z₂.regs sPb) T.1 (f + (N + 1))
          rw [em₂]; subst hz₂; wram_simp; exact (hTρ.mono_mem u₁low).mono (by omega))
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₂ ⟨⟨hres₂, hrep₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ i : Fin (46 + bk CM), i.val < 16 → u₂.regs i = z₂.regs i :=
    fun i hi => hframe₂ i fun j => abank_ne _ j i (Or.inl hi)
  set F₂ := f + (N + 1) + SumPermW.alloc N N with hF₂def
  have u₂low : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [hmem₂ c (by omega), em₂, u₁low c hc]
  have u₂e : u₂.regs e = f := by rw [k₂ e (by simp)]; subst hz₂; wram_simp
  have u₂pT : u₂.regs pT = Pt := by rw [k₂ pT (by simp)]; subst hz₂; wram_simp [u₁pT]
  have u₂pD : u₂.regs pD = Pd := by rw [k₂ pD (by simp)]; subst hz₂; wram_simp [u₁pD]
  have u₂two : u₂.regs two = 2 := by rw [k₂ two (by simp)]; subst hz₂; wram_simp [u₁two]
  have u₂beta : u₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hz₂; wram_simp [u₁beta]
  have u₂half : u₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hz₂; wram_simp [u₁half]
  have hone₂ : PermAt w u₂.mem f (1 : Equiv.Perm (Fin N)) F₂ := by
    refine (hone₁'.mono_mem fun c hc => ?_).mono (by omega)
    rw [hmem₂ c hc, em₂]
  have rD2 : u₂.mem (Pd + 2) = x.mem (Pd + 2) := u₂low _ (by omega)
  -- the first generator list
  wram_exec [hres₂, hfr₂, u₂pD, u₂two, u₂e, rD2]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (SumMapW.exec (z₃.comap mbank) (N := N) (f := F₂) (md := 0) (X := D.2) (e := 1)
      (by show z₃.regs mFr = F₂; subst hz₃; wram_simp)
      (by show z₃.regs mMode = 0; subst hz₃; wram_simp)
      (by show PermAt w z₃.mem (z₃.regs mPe) 1 F₂; rw [em₃]; subst hz₃; wram_simp; exact hone₂)
      (by show PermListAt w z₃.mem (z₃.regs mPx) D.2 F₂
          rw [em₃]; subst hz₃; wram_simp; exact (hDS.mono_mem u₂low).mono (by omega))
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₃ ⟨⟨hres₃, hl₃, hfr₃, hmem₃, -, -, -⟩, hframe₃⟩
  have k₃ : ∀ i : Fin (46 + bk CM), i.val < 16 → u₃.regs i = z₃.regs i :=
    fun i hi => hframe₃ i fun j => abank_ne _ j i (Or.inl hi)
  set F₃ := F₂ + SumMapW.alloc N D.2.length with hF₃def
  have u₃low : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [hmem₃ c (by omega), em₃, u₂low c hc]
  have u₃e : u₃.regs e = f := by rw [k₃ e (by simp)]; subst hz₃; wram_simp [u₂e]
  have u₃rep : u₃.regs rep = f + (N + 1) := by
    rw [k₃ rep (by simp)]; subst hz₃; wram_simp [hres₂]
  have u₃pT : u₃.regs pT = Pt := by rw [k₃ pT (by simp)]; subst hz₃; wram_simp [u₂pT]
  have u₃pD : u₃.regs pD = Pd := by rw [k₃ pD (by simp)]; subst hz₃; wram_simp [u₂pD]
  have u₃two : u₃.regs two = 2 := by rw [k₃ two (by simp)]; subst hz₃; wram_simp [u₂two]
  have u₃beta : u₃.regs beta = radix w := by rw [k₃ beta (by simp)]; subst hz₃; wram_simp [u₂beta]
  have u₃half : u₃.regs half = w / 2 := by rw [k₃ half (by simp)]; subst hz₃; wram_simp [u₂half]
  have hone₃ : PermAt w u₃.mem f (1 : Equiv.Perm (Fin N)) F₃ := by
    refine (hone₂.mono_mem fun c hc => ?_).mono (by omega)
    rw [hmem₃ c hc, em₃]
  have rT2 : u₃.mem (Pt + 2) = x.mem (Pt + 2) := u₃low _ (by omega)
  -- the second generator list
  wram_exec [hres₃, hfr₃, u₃pT, u₃two, u₃e, rT2]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₃.mem := by subst hz₄; rfl
  wram_call (SumMapW.exec (z₄.comap mbank) (N := N) (f := F₃) (md := 1) (X := T.2) (e := 1)
      (by show z₄.regs mFr = F₃; subst hz₄; wram_simp)
      (by show z₄.regs mMode = 1; subst hz₄; wram_simp)
      (by show PermAt w z₄.mem (z₄.regs mPe) 1 F₃; rw [em₄]; subst hz₄; wram_simp; exact hone₃)
      (by show PermListAt w z₄.mem (z₄.regs mPx) T.2 F₃
          rw [em₄]; subst hz₄; wram_simp; exact (hTS.mono_mem u₃low).mono (by omega))
      (hfit.of_le (by rw [hal]; omega)))
    renamed (abank_injective _) with u₄ ⟨⟨hres₄, hl₄, hfr₄, hmem₄, -, -, -⟩, hframe₄⟩
  have k₄ : ∀ i : Fin (46 + bk CM), i.val < 16 → u₄.regs i = z₄.regs i :=
    fun i hi => hframe₄ i fun j => abank_ne _ j i (Or.inl hi)
  set F₄ := F₃ + SumMapW.alloc N T.2.length with hF₄def
  have u₄low : ∀ c < f, u₄.mem c = x.mem c := fun c hc => by
    rw [hmem₄ c (by omega), em₄, u₃low c hc]
  have u₄rep : u₄.regs rep = f + (N + 1) := by
    rw [k₄ rep (by simp)]; subst hz₄; wram_simp [u₃rep]
  have u₄l1 : u₄.regs l1 = F₂ := by rw [k₄ l1 (by simp)]; subst hz₄; wram_simp [hres₃]
  have u₄pT : u₄.regs pT = Pt := by rw [k₄ pT (by simp)]; subst hz₄; wram_simp [u₃pT]
  have u₄pD : u₄.regs pD = Pd := by rw [k₄ pD (by simp)]; subst hz₄; wram_simp [u₃pD]
  have u₄beta : u₄.regs beta = radix w := by rw [k₄ beta (by simp)]; subst hz₄; wram_simp [u₃beta]
  have u₄half : u₄.regs half = w / 2 := by rw [k₄ half (by simp)]; subst hz₄; wram_simp [u₃half]
  have hl₃' : PermListAt w u₄.mem F₂ (D.2.map (sumMapF 0 1)) F₄ := by
    rw [hfr₃] at hl₃
    refine (hl₃.mono_mem fun c hc => ?_).mono (by omega)
    rw [hmem₄ c hc, em₄]
  -- the concatenation
  wram_exec [hres₄, hfr₄, u₄l1]
  refine WP.name fun z₅ hz₅ => ?_
  have em₅ : z₅.mem = u₄.mem := by subst hz₅; rfl
  wram_call (PermListAppendW.exec (z₅.comap cbank) (N := N + N) (f := F₄)
      (l₁ := D.2.map (sumMapF 0 1)) (l₂ := T.2.map (sumMapF 1 1))
      (by show z₅.regs aFr = F₄; subst hz₅; wram_simp)
      (by show PermListAt w z₅.mem (z₅.regs aPa) _ F₄; rw [em₅]; subst hz₅; wram_simp;
          exact hl₃')
      (by show PermListAt w z₅.mem (z₅.regs aPb) _ F₄; rw [em₅]; subst hz₅; wram_simp;
          rw [← hfr₄]; exact hl₄)
      (hfit.of_le (by rw [hal, List.length_map, List.length_map]; omega)))
    renamed (abank_injective _) with u₅ ⟨⟨hres₅, hgl₅, hfr₅, hmem₅, -, -⟩, hframe₅⟩
  rw [List.length_map, List.length_map] at hfr₅
  rw [doubleGens_eq] at hgl₅
  have k₅ : ∀ i : Fin (46 + bk CM), i.val < 16 → u₅.regs i = z₅.regs i :=
    fun i hi => hframe₅ i fun j => abank_ne _ j i (Or.inl hi)
  set F₅ := F₄ + 1 + D.2.length + T.2.length with hF₅def
  have u₅low : ∀ c < f, u₅.mem c = x.mem c := fun c hc => by
    rw [hmem₅ c (by omega), em₅, u₄low c hc]
  have u₅rep : u₅.regs rep = f + (N + 1) := by
    rw [k₅ rep (by simp)]; subst hz₅; wram_simp [u₄rep]
  have u₅pT : u₅.regs pT = Pt := by rw [k₅ pT (by simp)]; subst hz₅; wram_simp [u₄pT]
  have u₅pD : u₅.regs pD = Pd := by rw [k₅ pD (by simp)]; subst hz₅; wram_simp [u₄pD]
  have u₅beta : u₅.regs beta = radix w := by rw [k₅ beta (by simp)]; subst hz₅; wram_simp [u₄beta]
  have u₅half : u₅.regs half = w / 2 := by rw [k₅ half (by simp)]; subst hz₅; wram_simp [u₄half]
  have hrep₅ : PermAt w u₅.mem (f + (N + 1)) (PermGroup.sumPerm N N (D.1, T.1)) F₅ := by
    rw [sumPerm_eq_sumPerm, hres₂] at *
    rw [hfr₂] at hrep₂
    refine (hrep₂.mono_mem fun c hc => ?_).mono (by omega)
    rw [hmem₅ c (by omega), em₅, hmem₄ c (by omega), em₄, hmem₃ c (by omega), em₃]
  -- the pruned generators and the coset node
  wram_exec [hres₅, hfr₅, u₅rep, u₅beta, u₅half]
  refine WP.name fun z₆ hz₆ => ?_
  have em₆ : z₆.mem = u₅.mem := by subst hz₆; rfl
  wram_call (PruneNodeW.exec CM hw (z₆.comap (nbank CM)) (N := N + N) (f := F₅)
      (ρ := PermGroup.sumPerm N N (D.1, T.1)) (L := doubleGens T D)
      (by show z₆.regs qFr = F₅; subst hz₆; wram_simp)
      (by show z₆.regs qBeta = radix w; subst hz₆; wram_simp)
      (by show z₆.regs qHalf = w / 2; subst hz₆; wram_simp)
      (by show PermAt w z₆.mem (z₆.regs qPrep) _ F₅; rw [em₆]; subst hz₆; wram_simp; exact hrep₅)
      (by show PermListAt w z₆.mem (z₆.regs qPlist) _ F₅; rw [em₆]; subst hz₆; wram_simp;
          rw [← hfr₅]; exact hgl₅)
      (hfit.of_le (by rw [hal, hlen]; omega)))
    renamed (nbank_injective CM) with u₆ ⟨⟨hres₆, hnode₆, hfr₆, hmem₆, -, -, -, -⟩, hframe₆⟩
  have k₆ : ∀ i : Fin (46 + bk CM), i.val < 46 → u₆.regs i = z₆.regs i :=
    fun i hi => hframe₆ i fun j => nbank_ne CM j i hi
  have u₆pT : u₆.regs pT = Pt := by rw [k₆ pT (by simp)]; subst hz₆; wram_simp [u₅pT]
  have u₆pD : u₆.regs pD = Pd := by rw [k₆ pD (by simp)]; subst hz₆; wram_simp [u₅pD]
  have u₆beta : u₆.regs beta = radix w := by rw [k₆ beta (by simp)]; subst hz₆; wram_simp [u₅beta]
  have u₆half : u₆.regs half = w / 2 := by rw [k₆ half (by simp)]; subst hz₆; wram_simp [u₅half]
  have hT0 : PermListAppendW.time D.2.length T.2.length = 7 * (D.2.length + T.2.length) + 18 :=
    rfl
  have hT1 : PermListAppendW.time (D.2.map (sumMapF 0 1)).length (T.2.map (sumMapF 1 1)).length =
      7 * (D.2.length + T.2.length) + 18 := by
    rw [List.length_map, List.length_map]; rfl
  have hres₆r : u₆.regs qRes = F₅ + 2 + 2 * (D.2.length + T.2.length) := by
    rw [← hlen]; exact hres₆
  have hfr₆r : u₆.regs qFr = F₅ + 5 + 2 * (D.2.length + T.2.length) := by
    rw [← hlen]; exact hfr₆
  have hnode₆r : LCosetAt w u₆.mem (u₆.regs qRes) (double O T D) (u₆.regs qFr) := hnode₆
  rw [hres₆r, hfr₆r] at hnode₆r
  have hPA : PruneNodeW.alloc CM (N + N) (D.2.length + T.2.length) =
      2 + 2 * (D.2.length + T.2.length) +
        citedPolyBound CM.c (N + N + (D.2.length + T.2.length)) + 3 := rfl
  have hF₅f : f + (N + 1) ≤ F₅ := by omega
  have hF₅a : F₅ + 5 + 2 * (D.2.length + T.2.length) ≤
      f + alloc CM N D.2.length T.2.length := by rw [hal]; omega
  have hlow₆ : ∀ c < f, u₆.mem c = x.mem c := fun c hc => by
    rw [hmem₆ c (by omega), em₆, u₅low c hc]
  have hPT : PruneNodeW.time CM (N + N) (doubleGens T D).length =
      PruneNodeW.time CM (N + N) (D.2.length + T.2.length) := by rw [hlen]
  wram_exec [hres₆r, hfr₆r]
  refine ⟨by unfold time; omega, by wram_simp; omega, by wram_simp; exact hnode₆r,
    by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; exact hlow₆ c hc,
    by wram_simp [u₆pT]; exact hPt.symm, by wram_simp [u₆pD]; exact hPd.symm,
    by wram_simp [u₆beta], by wram_simp [u₆half]⟩

/-- `DoubleW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename (CM : MembershipCode O) {r' w : ℕ} (g : Fin (46 + bk CM) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {T D : LCoset N}
    (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hT : LCosetAt w x.mem (x.regs (g pT)) T f)
    (hD : LCosetAt w x.mem (x.regs (g pD)) D f)
    (hfit : Fits w (f + alloc CM N D.2.length T.2.length)) :
    ∃ y, ExecWithin w ((program CM).rename g) x y (time CM N D.2.length T.2.length) ∧
      f ≤ y.regs (g res) ∧ LCosetAt w y.mem (y.regs (g res)) (double O T D) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc CM N D.2.length T.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pT) = x.regs (g pT) ∧
      y.regs (g pD) = x.regs (g pD) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CM hw (x.comap g) hf hbeta hhalf hT hD hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- `time` is monotone. -/
theorem time_mono (CM : MembershipCode O) {N N' a a' b b' : ℕ} (hN : N ≤ N') (ha : a ≤ a')
    (hb : b ≤ b') : time CM N a b ≤ time CM N' a' b' := by
  unfold time
  have := SumMapW.time_mono hN ha
  have := SumMapW.time_mono hN hb
  have := PruneNodeW.time_mono CM (Nat.add_le_add hN hN) (Nat.add_le_add ha hb)
  have : PermOne.time N ≤ PermOne.time N' := by unfold PermOne.time; omega
  have : SumPermW.time N N ≤ SumPermW.time N' N' := by unfold SumPermW.time; omega
  have : PermListAppendW.time a b ≤ PermListAppendW.time a' b' := by
    unfold PermListAppendW.time; omega
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono (CM : MembershipCode O) {N N' a a' b b' : ℕ} (hN : N ≤ N') (ha : a ≤ a')
    (hb : b ≤ b') : alloc CM N a b ≤ alloc CM N' a' b' := by
  unfold alloc
  have := SumMapW.alloc_mono hN ha
  have := SumMapW.alloc_mono hN hb
  have := PruneNodeW.alloc_mono CM (Nat.add_le_add hN hN) (Nat.add_le_add ha hb)
  have : PermOne.alloc N ≤ PermOne.alloc N' := by unfold PermOne.alloc; omega
  have : SumPermW.alloc N N ≤ SumPermW.alloc N' N' := by unfold SumPermW.alloc; omega
  omega

end DoubleW

end ShortestVectorLIP.WordRAM.SW19W
