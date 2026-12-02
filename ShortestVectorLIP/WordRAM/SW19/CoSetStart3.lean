import ShortestVectorLIP.WordRAM.SW19.CoSetStart2

/-!
# [SW19, Lemma 15] on the word RAM: map loops into arrays, collections of CL_Set (M9, W5)

Pieces of the first transition of CL_Set (`setCoStart`). It proves no numbered statement of [SW19]
or of the paper.

* `CoSet.MapRevW G` (`16 + R'` registers): the map loop `MapChainW G`, then the chain reversed
  into an array (`ChainRevW`, run in the registers `16–27` of the body): the array
  `[n, →res₀, …, →res_{n-1}]` at `mOut`. `time T n = MapChainW.time T n + ChainRevW.time n + 10`.
* `CoSet.wordListListAt_of_arr`, `CoSet.lcosetListAt_of_arr`, `CoSet.vsetListAt_of_arr`: such an
  array of keys, cosets, sets of vertices is a `WordListListAt`, `LCosetListAt`, `VSetListAt`.
* `CoSet.CollStartW kd` (16 registers): the first request of a collection (kinds `4`, `5`): the
  request `[4, N, →bis[0], →D]`, the frame `[4, kd, →r, →bis, 0, 0, →X, →Y]` and the call record.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Arrays of results -/

section Arrays

variable {w : ℕ} {m : ℕ → ℕ} {N : ℕ}

/-- An array of keys is a list of word lists. -/
theorem wordListListAt_of_arr {q f : ℕ} {K : List (List ℕ)} (hq : q + 1 + K.length ≤ f)
    (hlen : m q = K.length) (h : ∀ i < K.length, WordListAt w m (m (q + 1 + i)) (K.getD i []) f) :
    WordListListAt w m q K f :=
  ⟨hq, hlen, fun k hk => by have := h k hk; rwa [List.getD_eq_getElem _ _ hk] at this⟩

/-- An array of cosets is a list of cosets. -/
theorem lcosetListAt_of_arr {q f : ℕ} {l : List (LCoset N)} (hq : q + 1 + l.length ≤ f)
    (hlen : m q = l.length) (h : ∀ i < l.length, LCosetAt w m (m (q + 1 + i)) (l.getD i (1, [])) f) :
    LCosetListAt w m q l f :=
  ⟨hq, hlen, fun k hk => by have := h k hk; rwa [List.getD_eq_getElem _ _ hk] at this⟩

/-- An array of sets of vertices is a list of sets of vertices. -/
theorem vsetListAt_of_arr {q f : ℕ} {l : List (Finset (Fin N))} (hq : q + 1 + l.length ≤ f)
    (hlen : m q = l.length) (h : ∀ i < l.length, VSetAt w m (m (q + 1 + i)) (l.getD i ∅) f) :
    VSetListAt w m q l f :=
  ⟨hq, hlen, fun k hk => by have := h k hk; rwa [List.getD_eq_getElem _ _ hk] at this⟩

end Arrays

/-! ### `MapRevW`: a map loop into an array -/

namespace MapRevW

open MapChainW

variable {R' : ℕ}

/-- The registers of `ChainRevW` (`16 + j`). -/
def crb (j : Fin 12) : Fin (16 + (16 + R')) := ⟨16 + j.val, by have := j.2; omega⟩

theorem crb_injective : (crb (R' := R')).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [crb] at this; exact Fin.ext (by omega)

/-- `ChainRevW.hd`. -/
abbrev rHd : Fin (16 + (16 + R')) := crb ChainRevW.hd
/-- `ChainRevW.nn`. -/
abbrev rNn : Fin (16 + (16 + R')) := crb ChainRevW.nn
/-- `ChainRevW.frontier`. -/
abbrev rFr : Fin (16 + (16 + R')) := crb ChainRevW.frontier
/-- `ChainRevW.res`. -/
abbrev rRes : Fin (16 + (16 + R')) := crb ChainRevW.res

/-- **The map loop into an array**: `MapChainW G`, then `ChainRevW`; the array at `mOut`. -/
def program (G : Code .standard (16 + (16 + R'))) : Code .standard (16 + (16 + R')) := ram[
  ⟪MapChainW.program G⟫; rHd ← mHd; rNn ← mN; rFr ← mFr; ⟪ChainRevW.program.rename crb⟫;
  mOut ← rRes; mFr ← rFr ]

/-- The instruction bound. -/
def time (T : ℕ → ℕ) (n : ℕ) : ℕ := MapChainW.time T n + ChainRevW.time n + 10

/-- The cells allocated. -/
def alloc (A : ℕ → ℕ) (n : ℕ) : ℕ := MapChainW.alloc A n + ChainRevW.alloc n

set_option maxHeartbeats 4000000 in
/-- **The map loop into an array on the word RAM**: under the hypotheses of `MapChainW.exec`, the
array `[n, →res₀, …, →res_{n-1}]` at `mOut`, the result of index `i` satisfying `P i`. -/
theorem exec {w n f₀ : ℕ} (G : Code .standard (16 + (16 + R'))) (x : Data (16 + (16 + R')))
    (P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop) (T A : ℕ → ℕ)
    (hPmm : ∀ k (m m' : ℕ → ℕ) p f, P k m p f → (∀ a < f, m' a = m a) → P k m' p f)
    (hPmono : ∀ k (m : ℕ → ℕ) p f f', P k m p f → f ≤ f' → P k m p f')
    (hG : ∀ k < n, ∀ y : Data (16 + (16 + R')), y.regs mK = k → y.regs mOne = 1 → Kept x y →
      (∀ c < f₀, y.mem c = x.mem c) → f₀ ≤ y.regs mFr → Fits w (y.regs mFr + A k) →
      ∃ z, ExecWithin w G y z (T k) ∧ P k z.mem (z.regs mOut) (z.regs mFr) ∧
        y.regs mFr ≤ z.regs mFr ∧ z.regs mFr ≤ y.regs mFr + A k ∧
        (∀ c < y.regs mFr, z.mem c = y.mem c) ∧
        ∀ j : Fin (16 + (16 + R')), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j)
    (hf : x.regs mFr = f₀) (hn : x.regs mN = n) (hfit : Fits w (f₀ + alloc A n + 1)) :
    ∃ y, ExecWithin w (program G) x y (time T n) ∧ f₀ ≤ y.regs mOut ∧ y.mem (y.regs mOut) = n ∧
      (∀ i < n, P i y.mem (y.mem (y.regs mOut + 1 + i)) (y.regs mFr)) ∧
      y.regs mOut + 1 + n = y.regs mFr ∧ y.regs mFr ≤ f₀ + alloc A n ∧
      (∀ c < f₀, y.mem c = x.mem c) ∧ Kept x y := by
  have hal : alloc A n = MapChainW.alloc A n + (n + 1) := rfl
  unfold program
  wram_exec
  wram_call (MapChainW.exec G x P T A hPmm hPmono hG hf hn (hfit.of_le (by omega)))
    with y₁ ⟨hch₁, hlo₁, hhi₁, hlow₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs mFr = v := ⟨_, rfl⟩
  rw [hF₁] at hch₁ hlo₁ hhi₁
  have y₁n : y₁.regs mN = n := by rw [hk₁.1, hn]
  wram_exec [hF₁, y₁n]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y₁.mem := by subst hz₁; rfl
  wram_call (ChainRevW.exec (z₁.comap crb) (P := P) (n := n) (f := F₁) hPmm hPmono
      (by show z₁.regs rFr = F₁; subst hz₁; wram_simp)
      (by show z₁.regs rNn = n; subst hz₁; wram_simp)
      (by show IdxChainAt P z₁.mem (z₁.regs rHd) n F₁
          rw [em₁]; subst hz₁; wram_simp; exact hch₁)
      (hfit.of_le (by unfold ChainRevW.alloc; omega)))
    renamed crb_injective with u₁ ⟨⟨hres₁, hcnt₁, harr₁, hfr₁, hlow₂, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (16 + (16 + R')), j.val < 16 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l e => by
      have := congrArg Fin.val e; simp only [crb] at this; omega
  have hres₁' : u₁.regs rRes = F₁ := hres₁
  have hfr₁' : u₁.regs rFr = F₁ + n + 1 := hfr₁
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; omega, by wram_simp; rw [hres₁']; exact hcnt₁,
    fun i hi => ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, ⟨?_, fun j h1 h2 => ?_⟩⟩
  · wram_simp
    rw [hres₁', hfr₁']
    exact harr₁ i hi
  · wram_simp
    rw [hlow₂ c (by omega), em₁, hlow₁ c hc]
  · wram_simp
    rw [k₁ mN (by simp)]
    subst hz₁
    wram_simp
    exact hk₁.1
  · have e1 : j ≠ mOut := fun e => by subst e; simp at h1
    have e2 : j ≠ mFr := fun e => by subst e; simp at h1
    wram_simp [e1, e2]
    rw [k₁ j h2]
    subst hz₁
    have e3 : j ≠ rHd := fun e => by subst e; simp [crb] at h2
    have e4 : j ≠ rNn := fun e => by subst e; simp [crb] at h2
    have e5 : j ≠ rFr := fun e => by subst e; simp [crb] at h2
    wram_simp [e3, e4, e5]
    exact hk₁.2 j h1 h2

/-- `MapRevW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w n f₀ : ℕ} (G : Code .standard (16 + (16 + R'))) (g : Fin (16 + (16 + R')) → Fin r')
    (hg : g.Injective) (x : Data r') (P : ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop) (T A : ℕ → ℕ)
    (hPmm : ∀ k (m m' : ℕ → ℕ) p f, P k m p f → (∀ a < f, m' a = m a) → P k m' p f)
    (hPmono : ∀ k (m : ℕ → ℕ) p f f', P k m p f → f ≤ f' → P k m p f')
    (hG : ∀ k < n, ∀ y : Data (16 + (16 + R')), y.regs mK = k → y.regs mOne = 1 → Kept (x.comap g) y →
      (∀ c < f₀, y.mem c = x.mem c) → f₀ ≤ y.regs mFr → Fits w (y.regs mFr + A k) →
      ∃ z, ExecWithin w G y z (T k) ∧ P k z.mem (z.regs mOut) (z.regs mFr) ∧
        y.regs mFr ≤ z.regs mFr ∧ z.regs mFr ≤ y.regs mFr + A k ∧
        (∀ c < y.regs mFr, z.mem c = y.mem c) ∧
        ∀ j : Fin (16 + (16 + R')), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j)
    (hf : x.regs (g mFr) = f₀) (hn : x.regs (g mN) = n) (hfit : Fits w (f₀ + alloc A n + 1)) :
    ∃ y, ExecWithin w ((program G).rename g) x y (time T n) ∧ f₀ ≤ y.regs (g mOut) ∧
      y.mem (y.regs (g mOut)) = n ∧
      (∀ i < n, P i y.mem (y.mem (y.regs (g mOut) + 1 + i)) (y.regs (g mFr))) ∧
      y.regs (g mOut) + 1 + n = y.regs (g mFr) ∧ y.regs (g mFr) ≤ f₀ + alloc A n ∧
      (∀ c < f₀, y.mem c = x.mem c) ∧ Kept (x.comap g) (y.comap g) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec G (x.comap g) P T A hPmm hPmono hG hf hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end MapRevW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
