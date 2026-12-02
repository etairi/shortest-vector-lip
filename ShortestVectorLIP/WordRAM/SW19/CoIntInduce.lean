import ShortestVectorLIP.WordRAM.SW19.CoInt

/-!
# [SW19, Lemma 8] on the word RAM: the induced labeling `σ↓V` (M9, W3)

CL_Int returns the induced labeling coset `Λ↓V = (Λ.1↓V, Λ.2.map (·↓V))` of the answer `Λ` of
CL_Diag over `Fin (N + N)` (`CLInt.inducedV`). This file computes `σ↓V` on the word RAM, by the
counting formula `σ↓V (a) = #{b < N | σ(v_b) < σ(v_a)}` (`val_induceV_eq_card`), and maps it over a
list of permutations. It proves no numbered statement of [SW19] or of the paper.

* `InduceVW` (16 registers): from a permutation `σ` of `Fin (N + N)` at `q` (`PermAt`) and `N` in
  `nn`, the permutation `σ↓V` of `Fin N` at the frontier (a double loop, no scratch).
  `time N = N (8 N + 12) + 10`, `alloc N = N + 1` (exactly).
* `InduceMapW` (32 registers; `InduceVW` in the bank `16 + j`): from a list `X` of permutations of
  `Fin (N + N)` at `px` (`PermListAt`), the list `X.map induceV` at the frontier (the layout of
  `SumMapW`: the length and the pointers first, then one `InduceVW` per element).
  `time N n = n (InduceVW.time N + 16) + 12`, `alloc N n = 1 + n + n (N + 1)` (exactly).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### `InduceVW` -/

namespace InduceVW

open Equiv

/-- Input: the address of `σ` (`PermAt`, degree `N + N`; kept). -/
abbrev q : Fin 16 := 0
/-- Input: `N` (kept). -/
abbrev nn : Fin 16 := 1
/-- The frontier. -/
abbrev frontier : Fin 16 := 2
/-- Output: the address of `σ↓V` (the initial frontier). -/
abbrev res : Fin 16 := 3
/-- The outer index `a`. -/
abbrev a : Fin 16 := 4
/-- The inner index `b`. -/
abbrev b : Fin 16 := 5
/-- The count. -/
abbrev c : Fin 16 := 6
/-- `σ(v_a)`. -/
abbrev sa : Fin 16 := 7
/-- `σ(v_b)`. -/
abbrev sb : Fin 16 := 8
/-- Address scratch. -/
abbrev addr : Fin 16 := 9
/-- Constant one. -/
abbrev one : Fin 16 := 10
/-- The address of the first entry of `σ`. -/
abbrev q1 : Fin 16 := 11
/-- The address of the first entry of the output. -/
abbrev dst : Fin 16 := 12

/-- One comparison: count `b` if `σ(v_b) < σ(v_a)`. -/
def inner : Code .standard 16 := ram[
  addr ← q1 + b; sb ← *addr; if sb < sa then [ c ← c + one ] else [ c ← c ]; b ← b + one ]

/-- All `b < N`. -/
def innerLoop : Code .standard 16 := .loop (.lt b nn) inner

/-- One entry: `σ↓V (a)`, the number of `b < N` with `σ(v_b) < σ(v_a)`. -/
def outer : Code .standard 16 := ram[
  addr ← q1 + a; sa ← *addr; c ← #0; b ← #0; ⟪innerLoop⟫; addr ← dst + a; *addr ← c;
  a ← a + one ]

/-- All `a < N`. -/
def outerLoop : Code .standard 16 := .loop (.lt a nn) outer

/-- **`σ↓V`**: write `N` at the frontier, then the entries, and advance the frontier. -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; *res ← nn; dst ← res + one; q1 ← q + one; a ← #0; ⟪outerLoop⟫;
  frontier ← dst + nn ]

/-- The instruction bound for `N`. -/
def time (N : ℕ) : ℕ := N * (N * 8 + 12) + 10

/-- The cells written above the frontier for `N`. -/
def alloc (N : ℕ) : ℕ := N + 1

theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by
  unfold time
  gcongr

theorem alloc_mono {N N' : ℕ} (h : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc
  omega

/-- The value of entry `i`: the number of `j < N` whose cell is below that of `i`. -/
def cntE (m : ℕ → ℕ) (Q N i : ℕ) : ℕ :=
  ((Finset.range N).filter (fun j => m (Q + 1 + j) < m (Q + 1 + i))).card

/-- The invariant of the inner loop after `j` comparisons. -/
def InnerInv (x₀ : Data 16) (Q SA : ℕ) (j : ℕ) (y : Data 16) : Prop :=
  y.mem = x₀.mem ∧ y.regs c = ((Finset.range j).filter (fun i => x₀.mem (Q + 1 + i) < SA)).card ∧
    ∀ r : Fin 16, r ≠ b → r ≠ c → r ≠ sb → r ≠ addr → y.regs r = x₀.regs r

theorem inner_step {w N Q SA : ℕ} {x₀ : Data 16} (hq1 : x₀.regs q1 = Q + 1)
    (hsa : x₀.regs sa = SA) (hone : x₀.regs one = 1) (hfit : Fits w (Q + 1 + N)) (y : Data 16)
    (hy : InnerInv x₀ Q SA (y.regs b) y) (hlt : y.regs b < N) :
    ∃ z, ExecWithin w inner y z 6 ∧ InnerInv x₀ Q SA (y.regs b + 1) z ∧
      z.regs b = y.regs b + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs b = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ymem, yc, yregs⟩ := hy
  have yq1 : y.regs q1 = Q + 1 := by
    rw [yregs q1 (by decide) (by decide) (by decide) (by decide), hq1]
  have ysa : y.regs sa = SA := by
    rw [yregs sa (by decide) (by decide) (by decide) (by decide), hsa]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have hcnt : ((Finset.range j).filter (fun i => x₀.mem (Q + 1 + i) < SA)).card ≤ j :=
    (Finset.card_filter_le _ _).trans (Finset.card_range j).le
  have f1 : Fits w (Q + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by omega)
  have f3 : Fits w (((Finset.range j).filter (fun i => x₀.mem (Q + 1 + i) < SA)).card + 1) :=
    hfit.of_le (by omega)
  obtain ⟨V, hV⟩ : ∃ v, x₀.mem (Q + 1 + j) = v := ⟨_, rfl⟩
  have hrd : y.mem (Q + 1 + j) = V := by rw [ymem, hV]
  have hstep := int_card_filter_range_succ (fun i => x₀.mem (Q + 1 + i) < SA) j
  unfold inner
  by_cases hcmp : V < SA
  · wram_exec [hj, yq1, hrd, ysa, hcmp, yc, yone]
    refine ⟨⟨by wram_simp [ymem], ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
    · wram_simp
      have h' := hstep
      rw [ite_eq_left (show x₀.mem (Q + 1 + j) < SA by rw [hV]; exact hcmp)] at h'
      omega
    · wram_simp
      exact yregs r h₁ h₂ h₃ h₄
  · wram_exec [hj, yq1, hrd, ysa, hcmp, yc, yone]
    refine ⟨⟨by wram_simp [ymem], ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
    · wram_simp
      have h' := hstep
      rw [ite_eq_right (show ¬x₀.mem (Q + 1 + j) < SA by rw [hV]; exact hcmp)] at h'
      omega
    · wram_simp
      exact yregs r h₁ h₂ h₃ h₄

/-- The invariant of the outer loop after `k` entries (`y₀` the state before the loop). -/
def OuterInv (x y₀ : Data 16) (f Q N : ℕ) (k : ℕ) (y : Data 16) : Prop :=
  (∀ r : Fin 16, r ≠ a → r ≠ b → r ≠ c → r ≠ sa → r ≠ sb → r ≠ addr → y.regs r = y₀.regs r) ∧
    (∀ i < k, y.mem (f + 1 + i) = cntE x.mem Q N i) ∧
    ∀ a', ¬(f + 1 ≤ a' ∧ a' < f + 1 + k) → y.mem a' = Function.update x.mem f N a'

set_option maxHeartbeats 1000000 in
theorem outer_step {w N Q f : ℕ} {x y₀ : Data 16} (hQf : Q + 1 + (N + N) ≤ f)
    (hq1 : y₀.regs q1 = Q + 1) (hdst : y₀.regs dst = f + 1) (hnn : y₀.regs nn = N)
    (hone : y₀.regs one = 1) (hfit : Fits w (f + 1 + N)) (y : Data 16)
    (hy : OuterInv x y₀ f Q N (y.regs a) y) (hlt : y.regs a < N) :
    ∃ z, ExecWithin w outer y z (N * 8 + 10) ∧ OuterInv x y₀ f Q N (y.regs a + 1) z ∧
      z.regs a = y.regs a + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs a = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yregs, ypre, yrest⟩ := hy
  have yq1 : y.regs q1 = Q + 1 := by
    rw [yregs q1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hq1]
  have ydst : y.regs dst = f + 1 := by
    rw [yregs dst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hdst]
  have ynn : y.regs nn = N := by
    rw [yregs nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnn]
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have ylow : ∀ j < N + N, y.mem (Q + 1 + j) = x.mem (Q + 1 + j) := fun j hj => by
    rw [yrest _ (by omega), Function.update_of_ne (by omega)]
  obtain ⟨SA, hSA⟩ : ∃ v, x.mem (Q + 1 + k) = v := ⟨_, rfl⟩
  have hrd : y.mem (Q + 1 + k) = SA := by rw [ylow k (by omega), hSA]
  have f1 : Fits w (Q + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (k + 1) := hfit.of_le (by omega)
  have fQ : Fits w (Q + 1 + N) := hfit.of_le (by omega)
  unfold outer
  wram_exec [hk, yq1, hrd]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁b : z₁.regs b = 0 := by subst hz₁; wram_simp
  have z₁mem : z₁.mem = y.mem := by subst hz₁; rfl
  have hI : InnerInv z₁ Q SA (z₁.regs b) z₁ := by
    rw [z₁b]
    refine ⟨rfl, ?_, fun r _ _ _ _ => rfl⟩
    rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    subst hz₁; wram_simp
  obtain ⟨z₂, hz₂, ⟨z₂mem, z₂c, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := b) (limit := nn) (body := inner) (N := N) (T := 6)
      (InnerInv z₁ Q SA)
      (fun y' hy' => by
        rw [hy'.2.2 nn (by decide) (by decide) (by decide) (by decide)]
        subst hz₁; wram_simp [ynn])
      (inner_step (by subst hz₁; wram_simp [yq1]) (by subst hz₁; wram_simp)
        (by subst hz₁; wram_simp [yone]) fQ)
      (by rw [z₁b]; omega) hI
  rw [z₁b] at hz₂
  have hcnt : ((Finset.range N).filter (fun i => z₁.mem (Q + 1 + i) < SA)).card =
      cntE x.mem Q N k := by
    unfold cntE
    rw [hSA]
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    rw [z₁mem, ylow i (by have := Finset.mem_range.1 hi; omega)]
  rw [hcnt] at z₂c
  have hle : cntE x.mem Q N k ≤ N := by
    unfold cntE
    exact (Finset.card_filter_le _ _).trans (Finset.card_range N).le
  have z₂dst : z₂.regs dst = f + 1 := by
    rw [z₂regs dst (by decide) (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [ydst]
  have z₂a : z₂.regs a = k := by
    rw [z₂regs a (by decide) (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [hk]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by decide) (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [yone]
  have z₂ym : z₂.mem = y.mem := by rw [z₂mem, z₁mem]
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂dst, z₂a, z₂c, z₂one]
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => cntE x.mem Q N i) (m₀ := Function.update
    x.mem f N) (m := z₂.mem) (d := f + 1) (j := k) (fun i hi => by rw [z₂ym]; exact ypre i hi)
    (fun a' ha' => by rw [z₂ym]; exact yrest a' ha') rfl
  refine ⟨⟨fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_, fun i hi => ?_, fun a' ha' => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [z₂regs r h₂ h₃ h₅ h₆]
    subst hz₁
    wram_simp
    exact yregs r h₁ h₂ h₃ h₄ h₅ h₆
  · wram_simp
    exact hc' i hi
  · have h := hr' a' ha'
    rw [Function.update_of_ne (by omega)] at h
    wram_simp
    exact h

set_option maxHeartbeats 1000000 in
/-- **The induced labeling on the word RAM** (refines `CLInt.induceV`). With a permutation `σ` of
`Fin (N + N)` at `q` (`PermAt`) below the frontier `f`, `N` in `nn`, and `f + alloc N` fitting a
word, the program writes `σ↓V` at `f` (`PermAt`), leaves `f` in `res`, and advances the frontier
to `f + alloc N`, within `time N` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {N f : ℕ} {σ : Perm (Fin (N + N))} (hf : x.regs frontier = f)
    (hn : x.regs nn = N) (hσ : PermAt w x.mem (x.regs q) σ f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      PermAt w y.mem f (CLInt.induceV σ) (y.regs frontier) ∧ y.regs frontier = f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs q = x.regs q ∧ y.regs nn = N := by
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs q = p := ⟨_, rfl⟩
  rw [hQ] at hσ
  have hQf := hσ.1
  have hal : alloc N = N + 1 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hQ1 : Fits w (Q + 1) := hfit.of_le (by omega)
  have hfit' : Fits w (f + 1 + N) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn, hQ]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀a : y₀.regs a = 0 := by subst hy₀; wram_simp
  have hI₀ : OuterInv x y₀ f Q N (y₀.regs a) y₀ := by
    rw [y₀a]
    refine ⟨fun r _ _ _ _ _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun a' _ => ?_⟩
    subst hy₀
    rfl
  obtain ⟨y₁, hy₁, ⟨y₁regs, y₁pre, y₁rest⟩, -⟩ :=
    ExecWithin.loop_count (index := a) (limit := nn) (body := outer) (N := N) (T := N * 8 + 10)
      (OuterInv x y₀ f Q N)
      (fun y' hy' => by
        rw [hy'.1 nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hy₀; wram_simp [hn])
      (outer_step hQf (by subst hy₀; wram_simp [hQ]) (by subst hy₀; wram_simp [hf])
        (by subst hy₀; wram_simp [hn]) (by subst hy₀; wram_simp) hfit')
      (by rw [y₀a]; omega) hI₀
  rw [y₀a, Nat.sub_zero] at hy₁
  have y₁dst : y₁.regs dst = f + 1 := by
    rw [y₁regs dst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp [hf]
  have y₁nn : y₁.regs nn = N := by
    rw [y₁regs nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp [hn]
  have y₁res : y₁.regs res = f := by
    rw [y₁regs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp [hf]
  have y₁q : y₁.regs q = Q := by
    rw [y₁regs q (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp [hQ]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [y₁dst, y₁nn]
  refine ⟨by unfold time; ring_nf; omega, by wram_simp [y₁res], ⟨by wram_simp; omega, ?_,
    fun i => ?_⟩, by wram_simp; omega,
    fun c' hc' => ?_, by wram_simp [y₁q, hQ], by wram_simp [y₁nn]⟩
  · wram_simp
    rw [y₁rest f (by omega), Function.update_self]
  · wram_simp
    rw [y₁pre i i.2, cntE, val_induceV_eq_card σ (fun j => x.mem (Q + 1 + j)) (fun j hj => ?_) i]
    exact hσ.2.2 (Fin.castAdd N ⟨j, hj⟩)
  · wram_simp
    rw [y₁rest c' (by omega), Function.update_of_ne (by omega)]

/-- `InduceVW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 16 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {σ : Perm (Fin (N + N))} (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hσ : PermAt w x.mem (x.regs (g q)) σ f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      PermAt w y.mem f (CLInt.induceV σ) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g q) = x.regs (g q) ∧ y.regs (g nn) = N ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hσ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end InduceVW

/-! ### `InduceMapW` -/

namespace InduceMapW

open Equiv

/-- Input: the address of the list `X` (`PermListAt`, degree `N + N`; kept). -/
abbrev px : Fin 32 := 0
/-- Input: `N` (kept). -/
abbrev nn : Fin 32 := 1
/-- The frontier. -/
abbrev frontier : Fin 32 := 2
/-- Output: the address of the list (the initial frontier). -/
abbrev res : Fin 32 := 3
/-- Loop index. -/
abbrev r : Fin 32 := 4
/-- The length of `X`. -/
abbrev len : Fin 32 := 5
/-- Scratch. -/
abbrev t : Fin 32 := 6
/-- Scratch. -/
abbrev u : Fin 32 := 7
/-- Constant one. -/
abbrev one : Fin 32 := 8
/-- The address of the first pointer of the output. -/
abbrev dst : Fin 32 := 9

/-- The bank of `InduceVW`: register `j` is register `16 + j`. -/
def vbank (j : Fin 16) : Fin 32 := ⟨16 + j.val, by have := j.2; omega⟩

/-- Bank register `InduceVW.q`. -/
abbrev vQ : Fin 32 := vbank InduceVW.q
/-- Bank register `InduceVW.nn`. -/
abbrev vN : Fin 32 := vbank InduceVW.nn
/-- Bank register `InduceVW.frontier`. -/
abbrev vFr : Fin 32 := vbank InduceVW.frontier
/-- Bank register `InduceVW.res`. -/
abbrev vRes : Fin 32 := vbank InduceVW.res

/-- `InduceVW` in its bank. -/
def induceCode : Code .standard 32 := InduceVW.program.rename vbank

theorem vbank_injective : vbank.Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [vbank] at this
  exact Fin.ext (by omega)

theorem vbank_ne (j : Fin 16) (i : Fin 32) (hi : i.val < 16) : vbank j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [vbank] at this
  omega

/-- One element: `X[r]↓V` (`InduceVW`) at the frontier, and its pointer. -/
def body : Code .standard 32 := ram[
  t ← px + one; t ← t + r; t ← *t; vQ ← t; vN ← nn; vFr ← frontier; ⟪induceCode⟫; u ← vRes;
  frontier ← vFr; t ← dst + r; *t ← u; r ← r + one ]

/-- All elements. -/
def loop : Code .standard 32 := .loop (.lt r len) body

/-- Reserve the length and the pointers at the frontier, then map every element. -/
def program : Code .standard 32 := ram[
  one ← #1; res ← frontier; len ← *px; *res ← len; dst ← res + one; t ← dst + len;
  frontier ← t; r ← #0; ⟪loop⟫ ]

/-- The instruction bound for `n` elements and `N`. -/
def time (N n : ℕ) : ℕ := n * (InduceVW.time N + 14) + 12

/-- The cells written above the frontier for `n` elements and `N`. -/
def alloc (N n : ℕ) : ℕ := 1 + n + n * (N + 1)

theorem time_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') : time N n ≤ time N' n' := by
  unfold time
  have := InduceVW.time_mono hN
  gcongr

theorem alloc_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') : alloc N n ≤ alloc N' n' := by
  unfold alloc
  gcongr

/-- The loop invariant after `k` elements. -/
def Inv (w : ℕ) (x : Data 32) {N : ℕ} (X : List (Perm (Fin (N + N)))) (f : ℕ) (k : ℕ)
    (y : Data 32) : Prop :=
  y.regs px = x.regs px ∧ y.regs nn = N ∧ y.regs one = 1 ∧ y.regs dst = f + 1 ∧
    y.regs len = X.length ∧ y.regs res = f ∧
    y.regs frontier = f + 1 + X.length + k * (N + 1) ∧ y.mem f = X.length ∧
    (∀ a < f, y.mem a = x.mem a) ∧
    ∀ k' (hk : k' < k) (hk' : k' < X.length),
      y.mem (f + 1 + k') = f + 1 + X.length + k' * (N + 1) ∧
      PermAt w y.mem (f + 1 + X.length + k' * (N + 1)) (CLInt.induceV X[k']) (y.regs frontier)

set_option maxHeartbeats 1000000 in
theorem body_step {w : ℕ} {x : Data 32} {N : ℕ} {X : List (Perm (Fin (N + N)))} {f : ℕ}
    (hX : PermListAt w x.mem (x.regs px) X f) (hfit : Fits w (f + alloc N X.length))
    (y : Data 32) (hy : Inv w x X f (y.regs r) y) (hlt : y.regs r < X.length) :
    ∃ z, ExecWithin w body y z (InduceVW.time N + 12) ∧ Inv w x X f (y.regs r + 1) z ∧
      z.regs r = y.regs r + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs r = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ypx, ynn, yone, ydst, ylen, yres, yfr, ymf, ymem, ycells⟩ := hy
  obtain ⟨F, hFdef⟩ : ∃ F, f + 1 + X.length + k * (N + 1) = F := ⟨_, rfl⟩
  rw [hFdef] at yfr
  rw [yfr] at ycells
  obtain ⟨P, hP⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hP] at hX ypx
  have hal : alloc N X.length = 1 + X.length + X.length * (N + 1) := rfl
  have hVA : InduceVW.alloc N = N + 1 := rfl
  have hkF : (k + 1) * (N + 1) ≤ X.length * (N + 1) := Nat.mul_le_mul_right _ (by omega)
  have hk1 : (k + 1) * (N + 1) = k * (N + 1) + (N + 1) := Nat.succ_mul _ _
  have hFe : F + (N + 1) = f + 1 + X.length + (k + 1) * (N + 1) := by omega
  have hXf := hX.1
  have hpk : y.mem (P + 1 + k) = x.mem (P + 1 + k) := ymem _ (by omega)
  obtain ⟨Xp, hXp⟩ : ∃ p, x.mem (P + 1 + k) = p := ⟨_, rfl⟩
  have hXk : PermAt w y.mem Xp X[k] F := by
    rw [← hXp]; exact ((hX.2.2 k hlt).mono_mem ymem).mono (by omega)
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  have f2 : Fits w (P + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (F + InduceVW.alloc N) := hfit.of_le (by omega)
  have f5 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f6 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [ypx, yone, hk, hpk, hXp, ynn, yfr]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y.mem := by subst hy₂; rfl
  have y₂q : y₂.regs vQ = Xp := by subst hy₂; wram_simp
  have y₂n : y₂.regs vN = N := by subst hy₂; wram_simp
  have y₂fr : y₂.regs vFr = F := by subst hy₂; wram_simp
  have hσ₂ : PermAt w y₂.mem (y₂.regs vQ) X[k] F := by rw [y₂q, em₂]; exact hXk
  wram_call (InduceVW.exec (y₂.comap vbank) (σ := X[k]) (N := N) (f := F) y₂fr y₂n hσ₂ f3)
    renamed vbank_injective with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have hfr₁e : z₁.regs vFr = F + (N + 1) := by rw [hfr₁, hVA]
  have hres₁' : z₁.regs vRes = F := hres₁
  have hP₁' : PermAt w z₁.mem F (CLInt.induceV X[k]) (F + (N + 1)) := by
    rw [← hfr₁e]; exact hP₁
  have k₁ : ∀ i : Fin 32, i.val < 16 → z₁.regs i = y₂.regs i :=
    fun i hi => hframe₁ i fun j => vbank_ne j i hi
  have keep : ∀ i : Fin 32, i.val < 16 → i ≠ t → z₁.regs i = y.regs i := by
    intro i hi h₁
    rw [k₁ i hi]; subst hy₂; wram_simp
  have z₁dst : z₁.regs dst = f + 1 := (keep dst (by decide) (by decide)).trans ydst
  have z₁one : z₁.regs one = 1 := (keep one (by decide) (by decide)).trans yone
  have z₁r : z₁.regs r = k := (keep r (by decide) (by decide)).trans hk
  have z₁px : z₁.regs px = P := (keep px (by decide) (by decide)).trans ypx
  have z₁nn : z₁.regs nn = N := (keep nn (by decide) (by decide)).trans ynn
  have z₁len : z₁.regs len = X.length := (keep len (by decide) (by decide)).trans ylen
  have z₁res : z₁.regs res = f := (keep res (by decide) (by decide)).trans yres
  have m₁ : ∀ a < F, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₂]
  clear hframe₁ hmem₁ hP₁ hfr₁ k₁ keep
  wram_exec [hres₁', hfr₁e, z₁dst, z₁one, z₁r]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [z₁px, hP], by wram_simp [z₁nn], by wram_simp [z₁one],
    by wram_simp [z₁dst], by wram_simp [z₁len], by wram_simp [z₁res],
    by wram_simp; exact hFe, by wram_simp; rw [m₁ f (by omega)]; exact ymf,
    fun a ha => by wram_simp; rw [m₁ a (by omega)]; exact ymem a ha, fun k' hk' hk'' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
  · obtain ⟨c1, c2⟩ := ycells k' hk' hk''
    have hA2 : f + 1 + X.length + k' * (N + 1) + 1 + N ≤ F := by
      have : (k' + 1) * (N + 1) ≤ k * (N + 1) := Nat.mul_le_mul_right _ hk'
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
    refine PermAt.mono (f := F + (N + 1)) (hP₁'.frame fun a ha₁ ha₂ => ?_) ?_
    · rw [Function.update_of_ne (by omega)]
    · omega

/-- **The induced labelings of a list on the word RAM** (refines `List.map CLInt.induceV`). With
a list `X` of permutations of `Fin (N + N)` at `px` (`PermListAt`) below the frontier `f`, `N` in
`nn`, and `f + alloc N |X|` fitting a word, the program writes `X.map induceV` at `f`
(`PermListAt`), leaves `f` in `res`, and advances the frontier to `f + alloc N |X|`, within
`time N |X|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {N f : ℕ} {X : List (Perm (Fin (N + N)))}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hX : PermListAt w x.mem (x.regs px) X f)
    (hfit : Fits w (f + alloc N X.length)) :
    ∃ y, ExecWithin w program x y (time N X.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (X.map CLInt.induceV) (y.regs frontier) ∧
      y.regs frontier = f + alloc N X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs px = x.regs px ∧ y.regs nn = N := by
  have hal : alloc N X.length = 1 + X.length + X.length * (N + 1) := rfl
  have hXf := hX.1
  have hXlen := hX.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hffn : Fits w (f + 1 + X.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hXlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁r : y₁.regs r = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x X f (y₁.regs r) y₁ := by
    rw [hy₁r]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp [hn], by wram_simp, by wram_simp [hf], by wram_simp,
      by wram_simp [hf], by wram_simp [hf]; omega, by wram_simp [hf], fun a ha => by wram_simp,
      fun k' hk' => absurd hk' (by simp)⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := r) (limit := len) (body := body)
    (Inv w x X f) (fun y hy => hy.2.2.2.2.1) (body_step hX hfit) (by omega) hI₁
  rw [hy₁r, Nat.sub_zero, show InduceVW.time N + 12 + 2 = InduceVW.time N + 14 by omega] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨ypx, ynn, -, -, -, yres, yfr, ymf, ymem, ycells⟩ := hI₂
  refine ⟨by unfold time; omega, yres, ⟨?_, ?_, fun k hk => ?_⟩, by rw [yfr, hal]; omega,
    ymem, ypx, ynn⟩
  · rw [yfr, List.length_map]; omega
  · rw [List.length_map]; exact ymf
  · rw [List.length_map] at hk
    obtain ⟨c1, c2⟩ := ycells k hk hk
    rw [c1]
    simp only [List.getElem_map]
    exact c2

/-- `InduceMapW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 32 → Fin r') (hg : g.Injective) (x : Data r')
    {N f : ℕ} {X : List (Perm (Fin (N + N)))} (hf : x.regs (g frontier) = f)
    (hn : x.regs (g nn) = N) (hX : PermListAt w x.mem (x.regs (g px)) X f)
    (hfit : Fits w (f + alloc N X.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N X.length) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (X.map CLInt.induceV) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc N X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g px) = x.regs (g px) ∧ y.regs (g nn) = N ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end InduceMapW

end ShortestVectorLIP.WordRAM.SW19W
