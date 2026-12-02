import ShortestVectorLIP.WordRAM.SW19.CoSetTrans2

/-!
# [SW19, Lemma 15] on the word RAM: loops of the first transition of CL_Set (M9, W5)

The first transition of CL_Set (`setCoStart`, `WordRAM/SW19/CoSet.lean`) computes, for every entry
of a list, a structure at the frontier (a key, a list of branches, a coset, a set of vertices), by
routines that may call the membership oracle. Following the frame conventions of the W-API
(`WordRAM/SW19/CoApiLayout.lean`: no reserved, unfilled region while an oracle routine runs), the
results are pushed on a chain at the frontier and the chain is then reversed into an array. This
file provides the generic machinery; it proves no numbered statement of [SW19] or of the paper.

* `CoSet.loop_count_sum`: a counting loop whose body may take a different number of instructions in
  each iteration (`ExecWithin.loop_count` with a per-index bound).
* `CoSet.IdxChainAt P m q n f`: a chain of `n` two-cell nodes `[→res, →next]` at `q`, the node of
  index `n - 1` first, the result of index `k` satisfying `P k`.
* `CoSet.MapChainW G` (`16 + R'` registers): the loop `k = 0, …, n - 1` running the body `G` (an
  arbitrary code with a contract, `exec`), pushing the result of each iteration on the chain.
  Registers `0–6` belong to the loop, `7–15` are inputs of the body (kept), the body works in
  registers `16, …`.
* `CoSet.ChainRevW` (12 registers): the chain reversed into an array `[n, →res₀, …, →res_{n-1}]`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

/-! ### Counting loops with variable bodies -/

/-- **A counting loop with a per-index bound**: from index `i` to `N`, the iteration at index `j`
within `T j` instructions. -/
theorem loop_count_sum {r w N : ℕ} {index limit : Fin r} {body : Code .standard r}
    (P : ℕ → Data r → Prop) (T : ℕ → ℕ)
    (hlimit : ∀ y, P (y.regs index) y → y.regs limit = N)
    (hbody : ∀ y, P (y.regs index) y → y.regs index < N →
      ∃ z, ExecWithin w body y z (T (y.regs index)) ∧ P (y.regs index + 1) z ∧
        z.regs index = y.regs index + 1) :
    ∀ (d : ℕ) {x : Data r}, x.regs index + d = N → P (x.regs index) x →
      ∃ y, ExecWithin w (.loop (.lt index limit) body) x y
          ((∑ j ∈ Finset.range d, (T (x.regs index + j) + 2)) + 2) ∧ P N y ∧
        y.regs index = N := by
  intro d
  induction d with
  | zero =>
    intro x hx hP
    have hl := hlimit x hP
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by simp), by rw [← hx]; simpa using hP,
      by omega⟩
    rw [Cond.holds_lt, hl]
    omega
  | succ d ih =>
    intro x hx hP
    obtain ⟨z, hz, hPz, hzi⟩ := hbody x hP (by omega)
    obtain ⟨y, hy, hPy, hyi⟩ := ih (x := z) (by omega) (by rw [hzi]; exact hPz)
    refine ⟨y, (ExecWithin.loop_iter ?_ hz hy).mono ?_, hPy, hyi⟩
    · rw [Cond.holds_lt, hlimit x hP]
      omega
    · have e : ∑ j ∈ Finset.range d, (T (z.regs index + j) + 2) =
          ∑ j ∈ Finset.range d, (T (x.regs index + (j + 1)) + 2) :=
        Finset.sum_congr rfl fun j _ => by
          rw [hzi, show x.regs index + 1 + j = x.regs index + (j + 1) by omega]
      rw [Finset.sum_range_succ', e]
      simp only [Nat.add_zero]
      omega

/-- The partial sums of a bound are monotone. -/
theorem sum_range_mono (A : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) :
    ∑ j ∈ Finset.range k, A j ≤ ∑ j ∈ Finset.range n, A j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-! ### Indexed chains -/

/-- **An indexed chain** of `n` results at `q`: two-cell nodes `[→res, →next]`, the node of index
`n - 1` first; the result of index `k` satisfies `P k`. -/
def IdxChainAt (P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop) (m : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | _, 0, _ => True
  | q, k + 1, f => q + 1 < f ∧ P k m (m q) f ∧ IdxChainAt P m (m (q + 1)) k f

section IdxChain

variable {P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop} {m m' : ℕ → ℕ}

/-- **Frame** of an indexed chain. -/
theorem IdxChainAt.mono_mem
    (hPmm : ∀ k (m m' : ℕ → ℕ) p f, P k m p f → (∀ a < f, m' a = m a) → P k m' p f) :
    ∀ {n q f : ℕ}, IdxChainAt P m q n f → (∀ a < f, m' a = m a) → IdxChainAt P m' q n f
  | 0, _, _, _, _ => trivial
  | n + 1, q, f, ⟨hq, hP, hr⟩, hm => by
    refine ⟨hq, ?_, ?_⟩
    · rw [hm q (by omega)]
      exact hPmm n m m' _ f hP hm
    · rw [hm (q + 1) hq]
      exact IdxChainAt.mono_mem hPmm hr hm

/-- Raising the bound keeps an indexed chain valid. -/
theorem IdxChainAt.mono (hPmono : ∀ k (m : ℕ → ℕ) p f f', P k m p f → f ≤ f' → P k m p f') :
    ∀ {n q f f' : ℕ}, IdxChainAt P m q n f → f ≤ f' → IdxChainAt P m q n f'
  | 0, _, _, _, _, _ => trivial
  | n + 1, _, _, _, ⟨hq, hP, hr⟩, hf =>
    ⟨by omega, hPmono n m _ _ _ hP hf, IdxChainAt.mono hPmono hr hf⟩

/-- **The nodes of an indexed chain**: node `j` (from the head) holds the result of index
`n - 1 - j`. -/
theorem IdxChainAt.cell : ∀ {n q f : ℕ}, IdxChainAt P m q n f → ∀ j < n,
    chainCell m q j + 1 < f ∧ P (n - 1 - j) m (m (chainCell m q j)) f
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, q, f, ⟨hq, hP, hr⟩, j, hj => by
    cases j with
    | zero => exact ⟨hq, by simpa [chainCell] using hP⟩
    | succ j =>
      have h := IdxChainAt.cell hr j (by omega)
      have e : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [e, chainCell_succ_eq]
      exact h

end IdxChain

/-! ### `MapChainW`: one result per index -/

namespace MapChainW

variable {R' : ℕ}

/-- The index `k`. -/
abbrev mK : Fin (16 + R') := ⟨0, by omega⟩
/-- Input: the number `n` of iterations (kept). -/
abbrev mN : Fin (16 + R') := ⟨1, by omega⟩
/-- Constant one. -/
abbrev mOne : Fin (16 + R') := ⟨2, by omega⟩
/-- Output: the head of the chain. -/
abbrev mHd : Fin (16 + R') := ⟨3, by omega⟩
/-- The frontier. -/
abbrev mFr : Fin (16 + R') := ⟨4, by omega⟩
/-- The result of the body. -/
abbrev mOut : Fin (16 + R') := ⟨5, by omega⟩
/-- Address scratch. -/
abbrev mT : Fin (16 + R') := ⟨6, by omega⟩
/-- Input of the body (kept): the source list. -/
abbrev mE0 : Fin (16 + R') := ⟨7, by omega⟩
/-- Input of the body (kept): the first set of vertices. -/
abbrev mE1 : Fin (16 + R') := ⟨8, by omega⟩
/-- Input of the body (kept): the second set of vertices. -/
abbrev mE2 : Fin (16 + R') := ⟨9, by omega⟩
/-- Input of the body (kept): `radix w`. -/
abbrev mBeta : Fin (16 + R') := ⟨10, by omega⟩
/-- Input of the body (kept): `w / 2`. -/
abbrev mHalf : Fin (16 + R') := ⟨11, by omega⟩

/-- One iteration: the body, then the node `[→res, →head]` at the frontier. -/
def body (G : Code .standard (16 + R')) : Code .standard (16 + R') := ram[
  ⟪G⟫; mT ← mFr; *mT ← mOut; mT ← mT + mOne; *mT ← mHd; mHd ← mFr; mFr ← mT + mOne;
  mK ← mK + mOne ]

/-- **The map loop** over the indices `k < n`. -/
def program (G : Code .standard (16 + R')) : Code .standard (16 + R') := ram[
  mOne ← #1; mK ← #0; while mK < mN do [ ⟪body G⟫ ] ]

/-- The instruction bound for `n` iterations, the iteration `k` running the body within `T k`. -/
def time (T : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (T k + 10 + 2) + 6

/-- The cells for `n` iterations, the iteration `k` allocating `A k` cells in the body. -/
def alloc (A : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (A k + 2)

/-- The registers kept by the loop and passed to the body. -/
def Kept (x y : Data (16 + R')) : Prop :=
  y.regs mN = x.regs mN ∧ ∀ j : Fin (16 + R'), 7 ≤ j.val → j.val < 16 → y.regs j = x.regs j

/-- The invariant after `k` iterations. -/
def Inv (P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop) (A : ℕ → ℕ) (x₀ : Data (16 + R')) (f₀ : ℕ) (k : ℕ)
    (y : Data (16 + R')) : Prop :=
  y.regs mK = k ∧ y.regs mOne = 1 ∧ Kept x₀ y ∧ (∀ c < f₀, y.mem c = x₀.mem c) ∧
    f₀ ≤ y.regs mFr ∧ y.regs mFr ≤ f₀ + alloc A k ∧ IdxChainAt P y.mem (y.regs mHd) k (y.regs mFr)

set_option maxHeartbeats 4000000 in
/-- One iteration of the map loop. -/
theorem step {w n f₀ : ℕ} (G : Code .standard (16 + R')) (x₀ : Data (16 + R'))
    (P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop) (T A : ℕ → ℕ)
    (hPmm : ∀ k (m m' : ℕ → ℕ) p f, P k m p f → (∀ a < f, m' a = m a) → P k m' p f)
    (hPmono : ∀ k (m : ℕ → ℕ) p f f', P k m p f → f ≤ f' → P k m p f')
    (hG : ∀ k < n, ∀ y : Data (16 + R'), y.regs mK = k → y.regs mOne = 1 → Kept x₀ y →
      (∀ c < f₀, y.mem c = x₀.mem c) → f₀ ≤ y.regs mFr → Fits w (y.regs mFr + A k) →
      ∃ z, ExecWithin w G y z (T k) ∧ P k z.mem (z.regs mOut) (z.regs mFr) ∧
        y.regs mFr ≤ z.regs mFr ∧ z.regs mFr ≤ y.regs mFr + A k ∧
        (∀ c < y.regs mFr, z.mem c = y.mem c) ∧
        ∀ j : Fin (16 + R'), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j)
    (hfit : Fits w (f₀ + alloc A n))
    (y : Data (16 + R')) (hy : Inv P A x₀ f₀ (y.regs mK) y) (hlt : y.regs mK < n) :
    ∃ z, ExecWithin w (body G) y z (T (y.regs mK) + 10) ∧ Inv P A x₀ f₀ (y.regs mK + 1) z ∧
      z.regs mK = y.regs mK + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs mK = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨-, yone, ykept, ylow, ylo, yhi, ych⟩ := hy
  have hsucc : alloc A (k + 1) = alloc A k + (A k + 2) := Finset.sum_range_succ _ _
  have hmono : alloc A (k + 1) ≤ alloc A n := sum_range_mono _ (by omega)
  have hfitk : Fits w (y.regs mFr + A k) := hfit.of_le (by omega)
  unfold body
  wram_exec
  wram_call (hG k hlt y hk yone ykept ylow ylo hfitk) with z ⟨hPz, hzlo, hzhi, hzmem, hzregs⟩
  obtain ⟨F, hF⟩ : ∃ v, z.regs mFr = v := ⟨_, rfl⟩
  rw [hF] at hPz hzlo hzhi
  have zone : z.regs mOne = 1 := by rw [hzregs mOne (by simp) (by simp) (by simp), yone]
  have zk : z.regs mK = k := by rw [hzregs mK (by simp) (by simp) (by simp), hk]
  have zhd : z.regs mHd = y.regs mHd := hzregs mHd (by simp) (by simp) (by simp)
  obtain ⟨Hd, hHd⟩ : ∃ v, y.regs mHd = v := ⟨_, rfl⟩
  obtain ⟨Ou, hOu⟩ : ∃ v, z.regs mOut = v := ⟨_, rfl⟩
  rw [hHd] at zhd ych
  rw [hOu] at hPz
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := by
    have : k ≤ alloc A k := by
      unfold alloc
      calc k = ∑ _j ∈ Finset.range k, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range k, (A j + 2) := Finset.sum_le_sum fun j _ => by omega
    exact hfit.of_le (by omega)
  have hch' : IdxChainAt P z.mem Hd k F :=
    (ych.mono_mem hPmm fun a ha => hzmem a ha).mono hPmono hzlo
  wram_exec [hF, hOu, zone, zhd, zk]
  refine ⟨⟨by wram_simp, by wram_simp [zone], ⟨?_, fun j h1 h2 => ?_⟩, fun c hc => ?_,
    by wram_simp; omega, by wram_simp; omega, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hzregs mN (by simp) (by simp) (by simp)]
    exact ykept.1
  · have e1 : j ≠ mOut := fun e => by subst e; simp at h1
    have e2 : j ≠ mFr := fun e => by subst e; simp at h1
    have e3 : j ≠ mT := fun e => by subst e; simp at h1
    have e4 : j ≠ mHd := fun e => by subst e; simp at h1
    have e5 : j ≠ mK := fun e => by subst e; simp at h1
    wram_simp [e3, e4, e5, e2]
    rw [hzregs j h2 e1 e2]
    exact ykept.2 j h1 h2
  · wram_simp
    rw [hzmem c (by omega)]
    exact ylow c hc
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact hPmono k _ _ _ _ (hPmm k _ _ _ _ hPz fun a ha => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) (by omega)
    · rw [Function.update_self]
      exact (hch'.mono_mem hPmm fun a ha => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).mono hPmono
        (by omega)

set_option maxHeartbeats 4000000 in
/-- **The map loop on the word RAM.** If the body `G` writes, in the iteration `k < n`, a result
`P k` at the frontier (below `A k` new cells, within `T k` instructions, keeping memory below the
frontier and the registers `0–15` other than `mOut`, `mFr`), then the loop leaves the chain of
the `n` results at `mHd`, within `time T n` instructions and `alloc A n` cells. -/
theorem exec {w n f₀ : ℕ} (G : Code .standard (16 + R')) (x : Data (16 + R'))
    (P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop) (T A : ℕ → ℕ)
    (hPmm : ∀ k (m m' : ℕ → ℕ) p f, P k m p f → (∀ a < f, m' a = m a) → P k m' p f)
    (hPmono : ∀ k (m : ℕ → ℕ) p f f', P k m p f → f ≤ f' → P k m p f')
    (hG : ∀ k < n, ∀ y : Data (16 + R'), y.regs mK = k → y.regs mOne = 1 → Kept x y →
      (∀ c < f₀, y.mem c = x.mem c) → f₀ ≤ y.regs mFr → Fits w (y.regs mFr + A k) →
      ∃ z, ExecWithin w G y z (T k) ∧ P k z.mem (z.regs mOut) (z.regs mFr) ∧
        y.regs mFr ≤ z.regs mFr ∧ z.regs mFr ≤ y.regs mFr + A k ∧
        (∀ c < y.regs mFr, z.mem c = y.mem c) ∧
        ∀ j : Fin (16 + R'), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j)
    (hf : x.regs mFr = f₀) (hn : x.regs mN = n) (hfit : Fits w (f₀ + alloc A n + 1)) :
    ∃ y, ExecWithin w (program G) x y (time T n) ∧
      IdxChainAt P y.mem (y.regs mHd) n (y.regs mFr) ∧ f₀ ≤ y.regs mFr ∧
      y.regs mFr ≤ f₀ + alloc A n ∧ (∀ c < f₀, y.mem c = x.mem c) ∧ Kept x y := by
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have htm : time T n = ∑ k ∈ Finset.range n, (T k + 10 + 2) + 6 := rfl
  unfold program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have y₁k : y₁.regs mK = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv P A x f₀ (y₁.regs mK) y₁ := by
    rw [y₁k]
    refine ⟨y₁k, by subst hy₁; wram_simp, ⟨by subst hy₁; wram_simp, fun j h1 h2 => ?_⟩,
      fun c hc => by subst hy₁; rfl, by subst hy₁; wram_simp; omega,
      by subst hy₁; wram_simp; simp [alloc, hf], trivial⟩
    have e1 : j ≠ mOne := fun e => by subst e; simp at h1
    have e2 : j ≠ mK := fun e => by subst e; simp at h1
    subst hy₁
    wram_simp [e1, e2]
  obtain ⟨y₂, hy₂, ⟨-, -, hk₂, hlow₂, hlo₂, hhi₂, hch₂⟩, -⟩ :=
    loop_count_sum (index := mK) (limit := mN) (body := body G) (N := n) (Inv P A x f₀)
      (fun k => T k + 10) (fun y hy => by rw [hy.2.2.1.1, hn])
      (step G x P T A hPmm hPmono hG (hfit.of_le (by omega))) n (by omega) hI₁
  rw [y₁k] at hy₂
  simp only [Nat.zero_add] at hy₂
  exact WP.of_execWithin hy₂ ⟨by omega, hch₂, hlo₂, hhi₂, hlow₂, hk₂⟩

/-- `MapChainW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w n f₀ : ℕ} (G : Code .standard (16 + R')) (g : Fin (16 + R') → Fin r')
    (hg : g.Injective) (x : Data r') (P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop) (T A : ℕ → ℕ)
    (hPmm : ∀ k (m m' : ℕ → ℕ) p f, P k m p f → (∀ a < f, m' a = m a) → P k m' p f)
    (hPmono : ∀ k (m : ℕ → ℕ) p f f', P k m p f → f ≤ f' → P k m p f')
    (hG : ∀ k < n, ∀ y : Data (16 + R'), y.regs mK = k → y.regs mOne = 1 → Kept (x.comap g) y →
      (∀ c < f₀, y.mem c = x.mem c) → f₀ ≤ y.regs mFr → Fits w (y.regs mFr + A k) →
      ∃ z, ExecWithin w G y z (T k) ∧ P k z.mem (z.regs mOut) (z.regs mFr) ∧
        y.regs mFr ≤ z.regs mFr ∧ z.regs mFr ≤ y.regs mFr + A k ∧
        (∀ c < y.regs mFr, z.mem c = y.mem c) ∧
        ∀ j : Fin (16 + R'), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j)
    (hf : x.regs (g mFr) = f₀) (hn : x.regs (g mN) = n) (hfit : Fits w (f₀ + alloc A n + 1)) :
    ∃ y, ExecWithin w ((program G).rename g) x y (time T n) ∧
      IdxChainAt P y.mem (y.regs (g mHd)) n (y.regs (g mFr)) ∧ f₀ ≤ y.regs (g mFr) ∧
      y.regs (g mFr) ≤ f₀ + alloc A n ∧ (∀ c < f₀, y.mem c = x.mem c) ∧
      Kept (x.comap g) (y.comap g) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec G (x.comap g) P T A hPmm hPmono hG hf hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end MapChainW

/-! ### `ChainRevW`: the chain into an array -/

namespace ChainRevW

/-- Input: the head of the chain (kept). -/
abbrev hd : Fin 12 := 0
/-- Input: the length `n` of the chain (kept). -/
abbrev nn : Fin 12 := 1
/-- The frontier. -/
abbrev frontier : Fin 12 := 2
/-- Output: the array. -/
abbrev res : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- The number of nodes read. -/
abbrev k : Fin 12 := 5
/-- The current node. -/
abbrev cur : Fin 12 := 6
/-- The array cell written next (going down). -/
abbrev dst : Fin 12 := 7
/-- Scratch. -/
abbrev t : Fin 12 := 8

/-- One node: its result pointer into the array, then the next node. -/
def body : Code .standard 12 := ram[
  t ← *cur; *dst ← t; dst ← dst - one; t ← cur + one; cur ← *t; k ← k + one ]

/-- **The chain reversed into the array** `[n, →res₀, …, →res_{n-1}]` at the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; *res ← nn; dst ← res + nn; t ← dst + one; frontier ← t; cur ← hd;
  k ← #0; while k < nn do [ ⟪body⟫ ] ]

/-- The instruction bound for `n` nodes. -/
def time (n : ℕ) : ℕ := n * (6 + 2) + 12

/-- The cells written for `n` nodes. -/
def alloc (n : ℕ) : ℕ := n + 1

/-- The invariant after `j` nodes. -/
def Inv (x₀ : Data 12) (F Ch Nc : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs dst = F + Nc - j ∧ y.regs cur = chainCell m₀ Ch j ∧
    (∀ j' < j, y.mem (F + Nc - j') = m₀ (chainCell m₀ Ch j')) ∧
    (∀ c, (c ≤ F + Nc - j ∨ F + Nc < c) → y.mem c = m₀ c) ∧
    ∀ r : Fin 12, r ≠ t → r ≠ dst → r ≠ cur → r ≠ k → y.regs r = x₀.regs r

/-- One node of the reversal. -/
theorem step {w : ℕ} {P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop} {x₀ : Data 12} {F Ch Nc : ℕ}
    {m₀ : ℕ → ℕ} (hch : IdxChainAt P m₀ Ch Nc F) (hone : x₀.regs one = 1)
    (hfit : Fits w (F + Nc + 1)) (y : Data 12) (hy : Inv x₀ F Ch Nc m₀ (y.regs k) y)
    (hlt : y.regs k < Nc) :
    ∃ z, ExecWithin w body y z 6 ∧ Inv x₀ F Ch Nc m₀ (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ydst, ycur, ywr, yfr, yregs⟩ := hy
  have hcell := IdxChainAt.cell hch j (by omega)
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have r1 : y.mem (chainCell m₀ Ch j) = m₀ (chainCell m₀ Ch j) := yfr _ (Or.inl (by omega))
  have f1 : Fits w (F + Nc - j) := hfit.of_le (by omega)
  have f2 : Fits w (chainCell m₀ Ch j + 1) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [ycur, r1, ydst, yone, hj]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    omega
  · wram_simp
    rw [yfr _ (Or.inl (by omega))]
    rfl
  · intro j' hj'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · wram_simp
      exact ywr j' hj'
    · wram_simp
  · intro c hc
    wram_simp
    exact yfr c (by omega)
  · intro r h₁ h₂ h₃ h₄
    wram_simp
    exact yregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 4000000 in
/-- **The chain reversed into an array on the word RAM**: from the indexed chain of `n` results
at `hd` below the frontier `f`, the array `[n, →res₀, …, →res_{n-1}]` at `f`, ending at
`f + n + 1`, within `time n` instructions. -/
theorem exec {w : ℕ} (x : Data 12) {P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop} {n f : ℕ}
    (hPmm : ∀ k (m m' : ℕ → ℕ) p f, P k m p f → (∀ a < f, m' a = m a) → P k m' p f)
    (hPmono : ∀ k (m : ℕ → ℕ) p f f', P k m p f → f ≤ f' → P k m p f')
    (hF : x.regs frontier = f) (hn : x.regs nn = n)
    (hch : IdxChainAt P x.mem (x.regs hd) n f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧ y.mem f = n ∧
      (∀ i < n, P i y.mem (y.mem (f + 1 + i)) (f + n + 1)) ∧ y.regs frontier = f + n + 1 ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs hd = x.regs hd ∧ y.regs nn = x.regs nn := by
  obtain ⟨Ch, hCh⟩ : ∃ v, x.regs hd = v := ⟨_, rfl⟩
  rw [hCh] at hch ⊢
  have hal : alloc n = n + 1 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fN : Fits w (f + n + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hF, hn, hCh]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁k : z₁.regs k = 0 := by subst hz₁; wram_simp
  have z₁one : z₁.regs one = 1 := by subst hz₁; wram_simp
  have z₁nn : z₁.regs nn = n := by subst hz₁; wram_simp [hn]
  have z₁F : z₁.mem f = n := by subst hz₁; wram_simp [hn]
  have z₁low : ∀ c < f, z₁.mem c = x.mem c := fun c hc => by subst hz₁; wram_simp
  have hch₁ : IdxChainAt P z₁.mem Ch n f := hch.mono_mem hPmm z₁low
  have hI₀ : Inv z₁ f Ch n z₁.mem (z₁.regs k) z₁ := by
    rw [z₁k]
    refine ⟨by subst hz₁; wram_simp [hn], by subst hz₁; wram_simp [hCh]; rfl,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun c _ => rfl, fun r _ _ _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨-, -, z₂wr, z₂fr, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := nn) (body := body) (N := n) (T := 6)
      (Inv z₁ f Ch n z₁.mem)
      (fun y hy => by rw [hy.2.2.2.2 nn (by decide) (by decide) (by decide) (by decide), z₁nn])
      (step hch₁ z₁one fN) (by omega) hI₀
  rw [z₁k, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ⟨by unfold time; omega, ?_, ?_, fun i hi => ?_, ?_,
    fun c hc => ?_, ?_, ?_⟩
  · rw [z₂regs res (by decide) (by decide) (by decide) (by decide)]; subst hz₁; wram_simp
  · rw [z₂fr f (Or.inl (by omega)), z₁F]
  · have hj' : n - 1 - i < n := by omega
    have e : f + 1 + i = f + n - (n - 1 - i) := by omega
    rw [e, z₂wr (n - 1 - i) hj']
    have hcell := IdxChainAt.cell hch₁ (n - 1 - i) (by omega)
    have e2 : n - 1 - (n - 1 - i) = i := by omega
    rw [e2] at hcell
    exact hPmono i _ _ _ _ (hPmm i _ _ _ _ hcell.2 fun c hc => z₂fr c (Or.inl (by omega)))
      (by omega)
  · rw [z₂regs frontier (by decide) (by decide) (by decide) (by decide)]; subst hz₁; wram_simp
  · rw [z₂fr c (Or.inl (by omega)), z₁low c hc]
  · rw [z₂regs hd (by decide) (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [hCh]
  · rw [z₂regs nn (by decide) (by decide) (by decide) (by decide)]; subst hz₁; wram_simp

/-- `ChainRevW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 12 → Fin r') (hg : g.Injective) (x : Data r')
    {P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop} {n f : ℕ}
    (hPmm : ∀ k (m m' : ℕ → ℕ) p f, P k m p f → (∀ a < f, m' a = m a) → P k m' p f)
    (hPmono : ∀ k (m : ℕ → ℕ) p f f', P k m p f → f ≤ f' → P k m p f')
    (hF : x.regs (g frontier) = f) (hn : x.regs (g nn) = n)
    (hch : IdxChainAt P x.mem (x.regs (g hd)) n f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ y.regs (g res) = f ∧ y.mem f = n ∧
      (∀ i < n, P i y.mem (y.mem (f + 1 + i)) (f + n + 1)) ∧
      y.regs (g frontier) = f + n + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g hd) = x.regs (g hd) ∧ y.regs (g nn) = x.regs (g nn) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hPmm hPmono hF hn hch hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ChainRevW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
