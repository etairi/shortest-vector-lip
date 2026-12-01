import ShortestVectorLIP.WordRAM.IQS.CycZTab

/-!
# The table of the powers of `ζ_d` on the word RAM, II: the rows and the program

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. This module continues `IQS/CycZTab.lean`: a new row
`cycShiftZeta c Z[s − 1]` (`shiftRow_exec`), the partial tables (`PTab`; one more row in a new table, `PTab.step`), one
round of the loop over the rows (`rowStep_exec`) and the program (`ZTabW.exec`). It proves no numbered lemma of the
paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace ZTabW

/-! ### A new row -/

/-- **A new row.** With the row `Z[t]` at `V` (in `pv`), the array of the coefficients `cᵢ` of `Φ_d` at `C` (in `pc`)
and the rational `0` at `Z0` (in `z0`), all below the frontier `F`, `shiftRow` writes at `F` the row
`Z[t + 1] = cycShiftZeta c Z[t]` (`cycZetaPow_succ_cycListZ`), its address in `nv`. -/
theorem shiftRow_exec {w : ℕ} (hw : 2 ≤ w) {d t : ℕ} [NeZero d] (x : Data 128) {F V C Z0 : ℕ}
    (hF : x.regs frontier = F) (hV : x.regs pv = V) (hC : x.regs pc = C) (hz0 : x.regs z0 = Z0)
    (hphi : x.regs phi = d.totient) (hone : x.regs one = 1) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hv : CycVecAt w x.mem V (cycZetaPow d t) F)
    (hcs : ∀ i < d.totient, RatAt w x.mem (x.mem (C + i)) (cyc d i) F) (hCF : C + d.totient ≤ F)
    (h0 : RatAt w x.mem Z0 0 F) (hfit : Fits w (F + d.totient + 1 + d.totient * shiftAlloc d)) :
    ∃ y, ExecWithin w shiftRow x y (d.totient * (shiftTime d + 2) + 9) ∧ y.regs nv = F ∧
      CycVecAt w y.mem F (cycZetaPow d (t + 1)) (y.regs frontier) ∧ F + d.totient + 1 ≤ y.regs frontier ∧
      y.regs frontier ≤ F + d.totient + 1 + d.totient * shiftAlloc d ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 128, 77 ≤ q.val → q ≠ nv → q ≠ tmp → q ≠ frontier → q ≠ addr → q ≠ top → q ≠ ii → q ≠ prd →
        q ≠ prv → y.regs q = x.regs q := by
  have hvF := hv.1
  have hf1 : Fits w (d.totient + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (F + (d.totient + 1)) := hfit.of_le (by omega)
  have hf3 : Fits w (V + d.totient) := hfit.of_le (by omega)
  unfold shiftRow
  wram_exec [hF, hphi, hone, hV, hf1, hf2, hf3]
  refine WP.name fun y₀ hy₀ => ?_
  have cm : ∀ a < F, y₀.mem a = x.mem a := fun a ha => by subst hy₀; wram_simp [hF]
  have e_N : y₀.regs nv = F := by subst hy₀; wram_simp [hF]
  have e_V : y₀.regs pv = V := by subst hy₀; wram_simp [hV]
  have e_C : y₀.regs pc = C := by subst hy₀; wram_simp [hC]
  have e_z0 : y₀.regs z0 = Z0 := by subst hy₀; wram_simp [hz0]
  have e_top : y₀.regs top = y₀.mem (V + d.totient) := by subst hy₀; wram_simp [hF, hV, hphi]
  have e_one : y₀.regs one = 1 := by subst hy₀; wram_simp [hone]
  have e_beta : y₀.regs beta = radix w := by subst hy₀; wram_simp [hbeta]
  have e_half : y₀.regs half = w / 2 := by subst hy₀; wram_simp [hhalf]
  have e_phi : y₀.regs phi = d.totient := by subst hy₀; wram_simp [hphi]
  have e_ii : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have e_F : y₀.regs frontier = F + (d.totient + 1) := by subst hy₀; wram_simp [hF, hphi, hone]
  have cF : y₀.mem F = d.totient := by subst hy₀; wram_simp [hF, hphi]
  have eregs : ∀ q : Fin 128, q ≠ nv → q ≠ tmp → q ≠ frontier → q ≠ addr → q ≠ top → q ≠ ii →
      y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆
    subst hy₀
    wram_simp
  obtain ⟨y, hrun, ⟨hF0, hFj, hlen, hent, hmem, hreg⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := phi)
    (N := d.totient) (T := shiftTime d) (body := shiftBody) (SInv w d t (shiftAlloc d) y₀)
    (fun y hy => by
      rw [hy.2.2.2.2.2 phi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        e_phi])
    (shiftBody_exec hw y₀ e_N e_V e_C e_z0 e_top e_one e_beta e_half (VecAt.mono_mem hv cm)
      (fun i hi => by rw [cm _ (by omega)]; exact (hcs i hi).mono_mem cm) hCF (h0.mono_mem cm) hfit)
    (by omega)
    ⟨by rw [e_N, e_F]; omega, by rw [e_N, e_F]; omega, by rw [e_N, cF], fun i hi => by rw [e_ii] at hi; omega,
      fun a _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  rw [e_ii, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  rw [e_N] at hF0 hFj hlen hent hmem
  refine ⟨by omega, by
      rw [hreg nv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_N],
    ⟨by omega, hlen, fun i => ?_⟩, hF0, hFj, fun a ha => by rw [hmem a ha, cm a ha],
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
  · rw [cycZetaPow_succ_cycListZ]
    exact (hent i i.isLt).2.2.2
  · rw [hreg q hq h₄ h₂ h₇ h₈ h₆ h₃, eregs q h₁ h₂ h₃ h₄ h₅ h₆]

/-! ### Partial tables -/

/-- **The partial table** at `T`: the cells `T` and `T + 1` hold `d` and `φ(d)`, and the cell `T + 2 + s'` (`s' < s`)
a pointer to the coordinate vector of `ζ_d^{s'}`; all below `f`. For `s = d` it is the table `ZTabAt`
(`PTab.ztabAt`). -/
def PTab (w : ℕ) (m : ℕ → ℕ) (T d s f : ℕ) : Prop :=
  T + 1 + d < f ∧ m T = d ∧ m (T + 1) = d.totient ∧
    ∀ s' < s, CycVecAt w m (m (T + 2 + s')) (cycZetaPow d s') f

/-- The full partial table is the table. -/
theorem PTab.ztabAt {w : ℕ} {m : ℕ → ℕ} {T d f : ℕ} (h : PTab w m T d d f) : ZTabAt w m T d f := h

/-- **Frame.** -/
theorem PTab.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {T d s f : ℕ} (h : PTab w m T d s f) (hs : s ≤ d)
    (hm : ∀ a < f, m' a = m a) : PTab w m' T d s f := by
  obtain ⟨hp, hd, hφ, hZ⟩ := h
  refine ⟨hp, by rw [hm T (by omega), hd], by rw [hm (T + 1) (by omega), hφ], fun s' hs' => ?_⟩
  rw [hm (T + 2 + s') (by omega)]
  exact VecAt.mono_mem (hZ s' hs') hm

/-- Raising the bound keeps the partial table valid. -/
theorem PTab.mono {w : ℕ} {m : ℕ → ℕ} {T d s f f' : ℕ} (h : PTab w m T d s f) (hf : f ≤ f') :
    PTab w m T d s f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun s' hs' => RatVec.vecAt_mono (h.2.2.2 s' hs') hf⟩

/-- **One more row**: the new table of `CycPolyW.tabCopy` at the frontier `F` (a copy of the `d + 2` cells of the
partial table at `T`, with the row `Q` of `ζ_d^s` at `s + 2`) is the partial table of the rows `s' ≤ s`. -/
theorem PTab.step {w : ℕ} {m m' : ℕ → ℕ} {T F d s Q : ℕ} (hs : s < d) (hT : PTab w m T d s F)
    (hQ : CycVecAt w m Q (cycZetaPow d s) F) (hnew : m' (F + (s + 2)) = Q)
    (hcopy : ∀ e ≤ d + 1, e ≠ s + 2 → m' (F + e) = m (T + e)) (hlow : ∀ a < F, m' a = m a) :
    PTab w m' F d (s + 1) (F + (d + 1) + 1) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hT
  have c0 := hcopy 0 (by omega) (by omega)
  have c1 := hcopy 1 (by omega) (by omega)
  simp only [Nat.add_zero] at c0
  refine ⟨by omega, by rw [c0, h₂], by rw [c1, h₃], fun s' hs' => ?_⟩
  rcases Nat.lt_or_ge s' s with h | h
  · have c := hcopy (2 + s') (by omega) (by omega)
    rw [show F + 2 + s' = F + (2 + s') by omega, c, show T + (2 + s') = T + 2 + s' by omega]
    exact RatVec.vecAt_mono (VecAt.mono_mem (h₄ s' h) hlow) (by omega)
  · rw [show s' = s by omega, show F + 2 + s = F + (s + 2) by omega, hnew]
    exact RatVec.vecAt_mono (VecAt.mono_mem hQ hlow) (by omega)

/-! ### The loop over the rows -/

/-- The instruction bound of one row. -/
def rowTime (d : ℕ) : ℕ := d * (shiftTime d + 2) + 7 * d + 35

/-- The cells allocated by one row: the new row and its coordinates, the new table. -/
def rowAlloc (d : ℕ) : ℕ := d + 1 + d * shiftAlloc d + (d + 2)

/-- The invariant of the loop over the rows after the rows `s' < s`, for a lower bound `L` of the tables and the data
`x₀` at its start: the partial table at `tab` and the row `Z[s − 1]` at `pv`, below the frontier; the frontier between
`x₀`'s and `x₀`'s plus `s A`; memory below `x₀`'s frontier unchanged; the constants and the registers `106, …, 127`
other than the frontier unchanged. -/
def RInv (w d L A : ℕ) (x₀ : Data 128) (s : ℕ) (y : Data 128) : Prop :=
  1 ≤ s ∧ PTab w y.mem (y.regs tab) d s (y.regs frontier) ∧
    CycVecAt w y.mem (y.regs pv) (cycZetaPow d (s - 1)) (y.regs frontier) ∧ L ≤ y.regs tab ∧
    x₀.regs frontier ≤ y.regs frontier ∧ y.regs frontier ≤ x₀.regs frontier + s * A ∧
    (∀ a < x₀.regs frontier, y.mem a = x₀.mem a) ∧ y.regs one = x₀.regs one ∧ y.regs two = x₀.regs two ∧
    y.regs z0 = x₀.regs z0 ∧ y.regs pc = x₀.regs pc ∧ y.regs d1 = x₀.regs d1 ∧
    ∀ q : Fin 128, 106 ≤ q.val → q ≠ frontier → y.regs q = x₀.regs q

/-- **One row**: `Z[s] = cycShiftZeta c Z[s − 1]`, then a new table with it at `s + 2`. -/
theorem rowStep_exec {w : ℕ} (hw : 2 ≤ w) {d L : ℕ} [NeZero d] (x₀ : Data 128) {F₀ C Z0 : ℕ}
    (hF₀ : x₀.regs frontier = F₀) (hC : x₀.regs pc = C) (hz0 : x₀.regs z0 = Z0)
    (hphi : x₀.regs phi = d.totient) (hone : x₀.regs one = 1) (htwo : x₀.regs two = 2)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2) (hd1 : x₀.regs d1 = d + 2)
    (hcs : ∀ i < d.totient, RatAt w x₀.mem (x₀.mem (C + i)) (cyc d i) F₀) (hCF : C + d.totient ≤ F₀)
    (h0 : RatAt w x₀.mem Z0 0 F₀) (hfit : Fits w (F₀ + d * rowAlloc d))
    (y : Data 128) (hy : RInv w d L (rowAlloc d) x₀ (y.regs ss) y) (hlt : y.regs ss < d) :
    ∃ z, ExecWithin w rowStep y z (rowTime d) ∧ RInv w d L (rowAlloc d) x₀ (y.regs ss + 1) z ∧
      z.regs ss = y.regs ss + 1 := by
  obtain ⟨s, hs⟩ : ∃ s, y.regs ss = s := ⟨_, rfl⟩
  rw [hs] at hy hlt ⊢
  obtain ⟨hs1, hT, hpv, hLT, hF0, hFs, hmem, r_one, r_two, r_z0, r_pc, r_d1, hreg⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨T, hTab⟩ : ∃ T, y.regs tab = T := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, y.regs pv = V := ⟨_, rfl⟩
  rw [hF, hTab] at hT
  rw [hF, hV] at hpv
  rw [hTab] at hLT
  rw [hF, hF₀] at hF0 hFs
  rw [hF₀] at hmem
  have hφd : d.totient ≤ d := Nat.totient_le d
  have hTF := hT.1
  have y_phi : y.regs phi = d.totient := by rw [hreg phi (by decide) (by decide), hphi]
  have y_beta : y.regs beta = radix w := by rw [hreg beta (by decide) (by decide), hbeta]
  have y_half : y.regs half = w / 2 := by rw [hreg half (by decide) (by decide), hhalf]
  have y_one : y.regs one = 1 := by rw [r_one, hone]
  have y_pc : y.regs pc = C := by rw [r_pc, hC]
  have y_z0 : y.regs z0 = Z0 := by rw [r_z0, hz0]
  have hcs' : ∀ i < d.totient, RatAt w y.mem (y.mem (C + i)) (cyc d i) F := fun i hi => by
    rw [hmem _ (by omega)]
    exact ((hcs i hi).mono_mem hmem).mono hF0
  have h0' : RatAt w y.mem Z0 0 F := (h0.mono_mem hmem).mono hF0
  have hRA : rowAlloc d = d + 1 + d * shiftAlloc d + (d + 2) := rfl
  have hsA : (s + 1) * rowAlloc d ≤ d * rowAlloc d := Nat.mul_le_mul_right _ hlt
  have hsA' : (s + 1) * rowAlloc d = s * rowAlloc d + rowAlloc d := Nat.succ_mul _ _
  have hφA : d.totient * shiftAlloc d ≤ d * shiftAlloc d := Nat.mul_le_mul_right _ hφd
  have hφT : d.totient * (shiftTime d + 2) ≤ d * (shiftTime d + 2) := Nat.mul_le_mul_right _ hφd
  have hdR : d * 2 ≤ d * rowAlloc d := Nat.mul_le_mul_left d (by rw [hRA]; omega)
  have hs' : s - 1 + 1 = s := Nat.sub_add_cancel hs1
  unfold rowStep
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (shiftRow_exec hw y (t := s - 1) hF hV y_pc y_z0 y_phi y_one y_beta y_half hpv hcs' (by omega) h0'
    (hfit.of_le (by omega))) with y₁ ⟨h₁N, h₁v, h₁F0, h₁F1, h₁m, h₁r⟩
  have hr₁ (q : Fin 128) (hq : 77 ≤ q.val := by decide) (b₁ : q ≠ nv := by decide) (b₂ : q ≠ tmp := by decide)
      (b₃ : q ≠ frontier := by decide) (b₄ : q ≠ addr := by decide) (b₅ : q ≠ top := by decide)
      (b₆ : q ≠ ii := by decide) (b₇ : q ≠ prd := by decide) (b₈ : q ≠ prv := by decide) :
      y₁.regs q = y.regs q := h₁r q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at h₁v h₁F0 h₁F1
  rw [hs'] at h₁v
  have y₁ss : y₁.regs ss = s := by rw [hr₁ ss, hs]
  have y₁two : y₁.regs two = 2 := by rw [hr₁ two, r_two, htwo]
  have y₁tab : y₁.regs tab = T := by rw [hr₁ tab, hTab]
  have y₁d1 : y₁.regs d1 = d + 2 := by rw [hr₁ d1, r_d1, hd1]
  have y₁one : y₁.regs one = 1 := by rw [hr₁ one, y_one]
  have hfs : Fits w (s + 2) := hfit.of_le (by omega)
  wram_exec [h₁N, y₁ss, y₁two, hfs]
  refine WP.name fun y₂ hy₂ => ?_
  have e₂m : y₂.mem = y₁.mem := by subst hy₂; rfl
  have e₂tab : y₂.regs tab = T := by subst hy₂; wram_simp [y₁tab]
  have e₂d1 : y₂.regs d1 = d + 2 := by subst hy₂; wram_simp [y₁d1]
  have e₂ee : y₂.regs ee = s + 2 := by subst hy₂; wram_simp [y₁ss, y₁two]
  have e₂pPhi : y₂.regs pPhi = F := by subst hy₂; wram_simp [h₁N]
  have e₂pv : y₂.regs pv = F := by subst hy₂; wram_simp [h₁N]
  have e₂one : y₂.regs one = 1 := by subst hy₂; wram_simp [y₁one]
  have e₂F : y₂.regs frontier = F₁ := by subst hy₂; wram_simp [hF₁]
  have e₂r : ∀ q : Fin 128, q ≠ pv → q ≠ ee → q ≠ pPhi → y₂.regs q = y₁.regs q := by
    intro q h₁ h₂ h₃
    subst hy₂
    wram_simp
  have hT₂ : PTab w y₂.mem T d s F₁ :=
    (hT.mono_mem hlt.le fun a ha => by rw [e₂m, h₁m a ha]).mono (by omega)
  have hQ₂ : CycVecAt w y₂.mem F (cycZetaPow d s) F₁ := by rw [e₂m]; exact h₁v
  wram_call (CycPolyW.tabCopy_exec y₂ (d := d + 1) (E := s + 2) (T := T) (F := F₁) (Q := F) (by omega) e₂tab
    (by omega) e₂ee e₂pPhi e₂one e₂F (by omega) (hfit.of_le (by omega)))
    with z ⟨hztab, hzF, hzE, hze, hzm, hzr⟩
  have hrz (q : Fin 128) (b₁ : q ≠ ntab := by decide) (b₂ : q ≠ frontier := by decide)
      (b₃ : q ≠ ix := by decide) (b₄ : q ≠ addr := by decide) (b₅ : q ≠ tmp := by decide)
      (b₆ : q ≠ tab := by decide) : z.regs q = y₂.regs q := hzr q b₁ b₂ b₃ b₄ b₅ b₆
  have zss : z.regs ss = s := by rw [hrz ss, e₂r ss (by decide) (by decide) (by decide), y₁ss]
  have zone : z.regs one = 1 := by rw [hrz one, e₂one]
  have hfs1 : Fits w (s + 1) := hfit.of_le (by omega)
  have hPT : PTab w z.mem F₁ d (s + 1) (F₁ + (d + 1) + 1) := PTab.step hlt hT₂ hQ₂ hzE hze hzm
  have hmz : ∀ a < F₀, z.mem a = x₀.mem a := fun a ha => by
    rw [hzm a (by omega), e₂m, h₁m a (by omega), hmem a ha]
  have zpv : CycVecAt w z.mem (z.regs pv) (cycZetaPow d s) (z.regs frontier) := by
    rw [hrz pv, e₂pv, hzF]
    exact RatVec.vecAt_mono (VecAt.mono_mem hQ₂ hzm) (by omega)
  have zreg : ∀ q : Fin 128, 106 ≤ q.val → q ≠ frontier → z.regs q = x₀.regs q := by
    intro q hq hqF
    have hne : ∀ j : Fin 128, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
    rw [hrz q (hne ntab (by decide)) hqF (hne ix (by decide)) (hne addr (by decide)) (hne tmp (by decide))
      (hne tab (by decide)), e₂r q (hne pv (by decide)) (hne ee (by decide)) (hne pPhi (by decide)),
      hr₁ q (by omega) (hne nv (by decide)) (hne tmp (by decide)) hqF (hne addr (by decide))
      (hne top (by decide)) (hne ii (by decide)) (hne prd (by decide)) (hne prv (by decide))]
    exact hreg q hq hqF
  have zlow : z.regs one = x₀.regs one ∧ z.regs two = x₀.regs two ∧ z.regs z0 = x₀.regs z0 ∧
      z.regs pc = x₀.regs pc ∧ z.regs d1 = x₀.regs d1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hrz one, e₂r one (by decide) (by decide) (by decide), hr₁ one, r_one]
    · rw [hrz two, e₂r two (by decide) (by decide) (by decide), hr₁ two, r_two]
    · rw [hrz z0, e₂r z0 (by decide) (by decide) (by decide), hr₁ z0, r_z0]
    · rw [hrz pc, e₂r pc (by decide) (by decide) (by decide), hr₁ pc, r_pc]
    · rw [hrz d1, e₂r d1 (by decide) (by decide) (by decide), hr₁ d1, r_d1]
  obtain ⟨zl₁, zl₂, zl₃, zl₄, zl₅⟩ := zlow
  wram_exec [zss, zone, hfs1]
  refine ⟨by unfold rowTime; omega, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hztab, hzF]
    exact hPT
  · wram_simp
    simpa only [Nat.add_sub_cancel] using zpv
  · wram_simp
    rw [hztab]
    omega
  · wram_simp
    rw [hzF, hF₀]
    omega
  · wram_simp
    rw [hzF, hF₀]
    omega
  · intro a ha
    wram_simp
    rw [hF₀] at ha
    exact hmz a ha
  · wram_simp
    exact zl₁
  · wram_simp
    exact zl₂
  · wram_simp
    exact zl₃
  · wram_simp
    exact zl₄
  · wram_simp
    exact zl₅
  · intro q hq hqF
    have b₁ : q ≠ ss := fun h => by rw [h] at hq; simp at hq
    wram_simp
    exact zreg q hq hqF

/-! ### The set-up -/

/-- The instruction bound of `ZTabW.setup`. -/
def setupTime (d : ℕ) : ℕ := d * (coeffTime d + 2) + 13 * d + 77

/-- The cells allocated by `ZTabW.setup`: the constants, the coefficients, the first table, `Z[0]`, the table with
`Z[0]`. -/
def setupAlloc (d : ℕ) : ℕ := 11 + d + d * coeffAlloc d + (d + 2) + (d + 1) + (d + 2)

/-- **The set-up.** With the hypotheses of `ZTabW.exec`, `setup` writes at or above `f` the rationals `0` (at `z0`)
and `1`, the coefficients `cᵢ` of `Φ_d` (an array at `pc`), the row `Z[0]` (at `pv`) and the partial table of the row
`Z[0]` (at `tab`), all below the new frontier; `one`, `two` and `d1` hold `1`, `2` and `d + 2`. -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {d f P : ℕ} (hd : 0 < d)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hdd : x.regs dd = d)
    (hphi : x.regs phi = d.totient) (hP : x.regs pphi = P) (hΦ : IntListAt w x.mem P (cycListZ d) f)
    (hfit : Fits w (f + setupAlloc d)) :
    ∃ y, ExecWithin w setup x y (setupTime d) ∧ f ≤ y.regs tab ∧
      PTab w y.mem (y.regs tab) d 1 (y.regs frontier) ∧
      CycVecAt w y.mem (y.regs pv) (cycZetaPow d 0) (y.regs frontier) ∧
      y.regs pc + d.totient ≤ y.regs frontier ∧
      (∀ i < d.totient, RatAt w y.mem (y.mem (y.regs pc + i)) (cyc d i) (y.regs frontier)) ∧
      RatAt w y.mem (y.regs z0) 0 (y.regs frontier) ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs d1 = d + 2 ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + setupAlloc d ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 128, 106 ≤ q.val → q ≠ frontier → y.regs q = x.regs q := by
  have : NeZero d := ⟨hd.ne'⟩
  have hφd : d.totient ≤ d := Nat.totient_le d
  have hSA : setupAlloc d = 11 + d + d * coeffAlloc d + (d + 2) + (d + 1) + (d + 2) := rfl
  have hφc : d.totient * coeffAlloc d ≤ d * coeffAlloc d := Nat.mul_le_mul_right _ hφd
  have hφct : d.totient * (coeffTime d + 2) ≤ d * (coeffTime d + 2) := Nat.mul_le_mul_right _ hφd
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  unfold setup
  wram_exec [h1, h2]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁F : x₁.regs frontier = f := by subst hx₁; wram_simp [hf]
  have e₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have e₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have e₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have e₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁r : ∀ q : Fin 128, q ≠ one → q ≠ two → q ≠ zero → x₁.regs q = x.regs q := by
    intro q h₁ h₂ h₃
    subst hx₁
    wram_simp
  -- the rationals `0` and `1`
  wram_call (consts01_exec hw x₁ e₁F e₁one e₁two e₁zero (hfit.of_le (by omega)))
    with x₂ ⟨h₂z0, h₂z1, h₂F, h₂0, h₂1, h₂m, h₂r⟩
  have hr₂ (q : Fin 128) (b₁ : q ≠ z0 := by decide) (b₂ : q ≠ tmp := by decide) (b₃ : q ≠ addr := by decide)
      (b₄ : q ≠ z1 := by decide) (b₅ : q ≠ frontier := by decide) : x₂.regs q = x₁.regs q :=
    h₂r q b₁ b₂ b₃ b₄ b₅
  have hr₂₁ (q : Fin 128) (hq : 106 ≤ q.val) (hqF : q ≠ frontier) : x₂.regs q = x.regs q := by
    have hne : ∀ j : Fin 128, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
    rw [hr₂ q (hne z0 (by decide)) (hne tmp (by decide)) (hne addr (by decide)) (hne z1 (by decide)) hqF,
      e₁r q (hne one (by decide)) (hne two (by decide)) (hne zero (by decide))]
  have x₂one : x₂.regs one = 1 := by rw [hr₂ one, e₁one]
  have x₂two : x₂.regs two = 2 := by rw [hr₂ two, e₁two]
  have hm₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [h₂m a ha, e₁m]
  have hΦ₂ : IntListAt w x₂.mem P (cycListZ d) (f + 11) := (hΦ.mono_mem hm₂).mono (by omega)
  -- the coefficients
  refine WP.seq ?_
  wram_call (coeffs_exec hw x₂ h₂F (by rw [hr₂₁ phi (by decide) (by decide), hphi])
    (by rw [hr₂₁ pphi (by decide) (by decide), hP]) x₂one (by rw [hr₂₁ beta (by decide) (by decide), hbeta]) hΦ₂
    (hfit.of_le (by omega)))
    with x₃ ⟨h₃pc, h₃F0, h₃F1, h₃cs, h₃m, h₃r⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', x₃.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₃] at h₃F0 h₃F1 h₃cs
  have hr₃ (q : Fin 128) (hq : 77 ≤ q.val := by decide) (b₁ : q ≠ addr := by decide) (b₂ : q ≠ tmp := by decide)
      (b₃ : q ≠ ii := by decide) (b₄ : q ≠ frontier := by decide) (b₅ : q ≠ pc := by decide) :
      x₃.regs q = x₂.regs q := h₃r q hq b₁ b₂ b₃ b₄ b₅
  have x₃dd : x₃.regs dd = d := by rw [hr₃ dd, hr₂₁ dd (by decide) (by decide), hdd]
  have x₃phi : x₃.regs phi = d.totient := by rw [hr₃ phi, hr₂₁ phi (by decide) (by decide), hphi]
  have x₃one : x₃.regs one = 1 := by rw [hr₃ one, x₂one]
  have x₃two : x₃.regs two = 2 := by rw [hr₃ two, x₂two]
  -- the first table
  have hfT1 : Fits w (F₃ + 1) := hfit.of_le (by clear * - hφd hφc h₃F1 hSA; omega)
  have hfd2 : Fits w (d + 2) := hfit.of_le (by clear * - hSA; omega)
  have hfTd : Fits w (F₃ + (d + 2)) := hfit.of_le (by clear * - hφd hφc h₃F1 hSA; omega)
  wram_exec [hF₃, x₃dd, x₃phi, x₃one, x₃two, hfT1, hfd2, hfTd]
  refine WP.name fun x₄ hx₄ => ?_
  have e₄F : x₄.regs frontier = F₃ + (d + 2) := by subst hx₄; wram_simp [hF₃, x₃dd, x₃two]
  have e₄tab : x₄.regs tab = F₃ := by subst hx₄; wram_simp [hF₃]
  have e₄d1 : x₄.regs d1 = d + 2 := by subst hx₄; wram_simp [x₃dd, x₃two]
  have e₄T0 : x₄.mem F₃ = d := by subst hx₄; wram_simp [hF₃, x₃dd, x₃one]
  have e₄T1 : x₄.mem (F₃ + 1) = d.totient := by subst hx₄; wram_simp [hF₃, x₃phi, x₃one]
  have e₄m : ∀ a < F₃, x₄.mem a = x₃.mem a := fun a ha => by subst hx₄; wram_simp [hF₃, x₃one]
  have e₄r : ∀ q : Fin 128, q ≠ tab → q ≠ tmp → q ≠ d1 → q ≠ frontier → x₄.regs q = x₃.regs q := by
    intro q h₁ h₂ h₃ h₄
    subst hx₄
    wram_simp
  -- `Z[0]`
  have hm₄₂ : ∀ a < f + 11, x₄.mem a = x₂.mem a := fun a ha => by
    rw [e₄m a (by clear * - ha h₃F0; omega), h₃m a ha]
  have hZ0₄ : RatAt w x₄.mem f 0 (F₃ + (d + 2)) :=
    (h₂0.mono_mem fun a ha => hm₄₂ a (by clear * - ha; omega)).mono (by clear * - h₃F0; omega)
  have hZ1₄ : RatAt w x₄.mem (f + 6) 1 (F₃ + (d + 2)) :=
    (h₂1.mono_mem fun a ha => hm₄₂ a ha).mono (by clear * - h₃F0; omega)
  have x₄phi : x₄.regs phi = d.totient := by
    rw [e₄r phi (by decide) (by decide) (by decide) (by decide), x₃phi]
  have x₄one : x₄.regs one = 1 := by rw [e₄r one (by decide) (by decide) (by decide) (by decide), x₃one]
  have x₄z0 : x₄.regs z0 = f := by rw [e₄r z0 (by decide) (by decide) (by decide) (by decide), hr₃ z0, h₂z0]
  have x₄z1 : x₄.regs z1 = f + 6 := by
    rw [e₄r z1 (by decide) (by decide) (by decide) (by decide), hr₃ z1, h₂z1]
  wram_call (row0_exec x₄ hd e₄F x₄phi x₄one x₄z0 x₄z1 hZ0₄ hZ1₄
    (hfit.of_le (by clear * - hφd hφc h₃F1 hSA; omega)))
    with x₅ ⟨h₅pv, h₅v, h₅F, h₅m, h₅r⟩
  have hr₅ (q : Fin 128) (b₁ : q ≠ pv := by decide) (b₂ : q ≠ tmp := by decide) (b₃ : q ≠ frontier := by decide)
      (b₄ : q ≠ ii := by decide) (b₅ : q ≠ addr := by decide) : x₅.regs q = x₄.regs q := h₅r q b₁ b₂ b₃ b₄ b₅
  have x₅two : x₅.regs two = 2 := by
    rw [hr₅ two, e₄r two (by decide) (by decide) (by decide) (by decide), x₃two]
  -- the table with `Z[0]`
  wram_exec [x₅two, h₅pv]
  refine WP.name fun x₆ hx₆ => ?_
  have e₆m : x₆.mem = x₅.mem := by subst hx₆; rfl
  have e₆ee : x₆.regs ee = 2 := by subst hx₆; wram_simp [x₅two]
  have e₆pPhi : x₆.regs pPhi = F₃ + (d + 2) := by subst hx₆; wram_simp [h₅pv]
  have e₆r : ∀ q : Fin 128, q ≠ ee → q ≠ pPhi → x₆.regs q = x₅.regs q := by
    intro q h₁ h₂
    subst hx₆
    wram_simp
  have x₆tab : x₆.regs tab = F₃ := by rw [e₆r tab (by decide) (by decide), hr₅ tab, e₄tab]
  have x₆d1 : x₆.regs d1 = d + 2 := by rw [e₆r d1 (by decide) (by decide), hr₅ d1, e₄d1]
  have x₆one : x₆.regs one = 1 := by rw [e₆r one (by decide) (by decide), hr₅ one, x₄one]
  have x₆F : x₆.regs frontier = F₃ + (d + 2) + d.totient + 1 := by
    rw [e₆r frontier (by decide) (by decide), h₅F]
  have hPT₀ : PTab w x₆.mem F₃ d 0 (F₃ + (d + 2) + d.totient + 1) := by
    refine ⟨by omega, ?_, ?_, fun s' hs' => absurd hs' (Nat.not_lt_zero _)⟩
    · rw [e₆m, h₅m F₃ (by clear * -; omega), e₄T0]
    · rw [e₆m, h₅m (F₃ + 1) (by clear * -; omega), e₄T1]
  have hrow₀ : CycVecAt w x₆.mem (F₃ + (d + 2)) (cycZetaPow d 0) (F₃ + (d + 2) + d.totient + 1) := by
    rw [e₆m]
    exact h₅v
  wram_call (CycPolyW.tabCopy_exec x₆ (d := d + 1) (E := 2) (T := F₃) (F := F₃ + (d + 2) + d.totient + 1)
    (Q := F₃ + (d + 2)) (by clear * - hd; omega) x₆tab (x₆d1.trans (by norm_num)) e₆ee e₆pPhi x₆one x₆F
    (by clear * -; omega) (hfit.of_le (by clear * - hφd hφc h₃F1 hSA; omega)))
    with x₇ ⟨h₇tab, h₇F, h₇E, h₇e, h₇m, h₇r⟩
  have hPT₁ : PTab w x₇.mem (F₃ + (d + 2) + d.totient + 1) d 1 (F₃ + (d + 2) + d.totient + 1 + (d + 1) + 1) :=
    PTab.step (s := 0) hd hPT₀ hrow₀ h₇E h₇e h₇m
  have hr₇ (q : Fin 128) (b₁ : q ≠ ntab := by decide) (b₂ : q ≠ frontier := by decide)
      (b₃ : q ≠ ix := by decide) (b₄ : q ≠ addr := by decide) (b₅ : q ≠ tmp := by decide)
      (b₆ : q ≠ tab := by decide) : x₇.regs q = x₆.regs q := h₇r q b₁ b₂ b₃ b₄ b₅ b₆
  have e₇low (q : Fin 128) (b₂ : q ≠ ntab := by decide) (b₃ : q ≠ frontier := by decide)
      (b₄ : q ≠ ix := by decide) (b₅ : q ≠ addr := by decide) (b₆ : q ≠ tmp := by decide)
      (b₇ : q ≠ tab := by decide) (b₈ : q ≠ ee := by decide) (b₉ : q ≠ pPhi := by decide)
      (b₁₀ : q ≠ pv := by decide) (b₁₁ : q ≠ ii := by decide) : x₇.regs q = x₄.regs q := by
    rw [hr₇ q b₂ b₃ b₄ b₅ b₆ b₇, e₆r q b₈ b₉, hr₅ q b₁₀ b₆ b₃ b₁₁ b₅]
  have x₇pc : x₇.regs pc = f + 11 := by
    rw [e₇low pc, e₄r pc (by decide) (by decide) (by decide) (by decide), h₃pc]
  have hm₇₃ : ∀ a < F₃, x₇.mem a = x₃.mem a := fun a ha => by
    rw [h₇m a (by clear * - ha; omega), e₆m, h₅m a (by clear * - ha; omega), e₄m a ha]
  refine ⟨by unfold setupTime; clear * - hφd hφct; omega, by rw [h₇tab]; clear * - h₃F0; omega,
    by rw [h₇tab, h₇F]; exact hPT₁, ?_, by rw [x₇pc, h₇F]; clear * - h₃F0; omega, fun i hi => ?_, ?_,
    by rw [e₇low one, x₄one], by rw [e₇low two, e₄r two (by decide) (by decide) (by decide) (by decide), x₃two],
    by rw [e₇low d1, e₄d1], by rw [h₇F]; clear * - h₃F0; omega, by rw [h₇F]; clear * - hφd hφc h₃F1 hSA; omega,
    fun a ha => by rw [hm₇₃ a (by clear * - ha h₃F0; omega), h₃m a (by clear * - ha; omega), hm₂ a ha],
    fun q hq hqF => ?_⟩
  · rw [hr₇ pv, e₆r pv (by decide) (by decide), h₅pv, h₇F]
    exact RatVec.vecAt_mono (VecAt.mono_mem hrow₀ h₇m) (by clear * -; omega)
  · rw [x₇pc, h₇F, hm₇₃ _ (by clear * - hi h₃F0; omega)]
    dsimp only [cyc]
    exact ((h₃cs i hi).mono_mem hm₇₃).mono (by clear * -; omega)
  · rw [e₇low z0, x₄z0, h₇F]
    exact (h₂0.mono_mem fun a ha => by
      rw [hm₇₃ a (by clear * - ha h₃F0; omega), h₃m a (by clear * - ha; omega)]).mono (by clear * - h₃F0; omega)
  · have hne : ∀ j : Fin 128, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
    rw [hr₇ q (hne ntab (by decide)) hqF (hne ix (by decide)) (hne addr (by decide)) (hne tmp (by decide))
      (hne tab (by decide)), e₆r q (hne ee (by decide)) (hne pPhi (by decide)),
      hr₅ q (hne pv (by decide)) (hne tmp (by decide)) hqF (hne ii (by decide)) (hne addr (by decide)),
      e₄r q (hne tab (by decide)) (hne tmp (by decide)) (hne d1 (by decide)) hqF,
      hr₃ q (by clear * - hq; omega) (hne addr (by decide)) (hne tmp (by decide)) (hne ii (by decide)) hqF
      (hne pc (by decide)), hr₂₁ q hq hqF]

/-! ### The program -/

/-- The instruction bound of `ZTabW.program`. -/
def ztabTime (d : ℕ) : ℕ := d * (coeffTime d + 2) + 13 * d + d * (rowTime d + 2) + 81

/-- The cells allocated by `ZTabW.program`: the set-up and the rows. -/
def ztabAlloc (d : ℕ) : ℕ := 11 + d + d * coeffAlloc d + (d + 2) + (d + 1) + (d + 2) + d * rowAlloc d

/-- **The table of the powers of `ζ_d` on the word RAM.** For `d > 0` in `dd`, `φ(d)` in `phi`, the coefficient list
`cycListZ d` of `Φ_d` at `P` (in `pphi`) below the frontier `f`, the radix in `beta`, `w / 2` in `half` and the largest
address `f + ztabAlloc d` fitting a word, the program writes the table of the powers of `ζ_d` (`ZTabAt`) at or above
`f`, its address in `res`, within `ztabTime d` instructions, advancing the frontier to at most `f + ztabAlloc d`.
Memory below `f` and the registers `106, …, 127` other than the frontier and `res` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {d f P : ℕ} (hd : 0 < d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hphi : x.regs phi = d.totient) (hP : x.regs pphi = P)
    (hΦ : IntListAt w x.mem P (cycListZ d) f) (hfit : Fits w (f + ztabAlloc d)) :
    ∃ y, ExecWithin w program x y (ztabTime d) ∧ f ≤ y.regs res ∧
      ZTabAt w y.mem (y.regs res) d (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + ztabAlloc d ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 128, 106 ≤ q.val → q ≠ frontier → q ≠ res → y.regs q = x.regs q := by
  have : NeZero d := ⟨hd.ne'⟩
  have hZA : ztabAlloc d = setupAlloc d + d * rowAlloc d := rfl
  have hZT : ztabTime d = setupTime d + d * (rowTime d + 2) + 4 := by unfold ztabTime setupTime; omega
  have hdr : (d - 1) * (rowTime d + 2) ≤ d * (rowTime d + 2) := Nat.mul_le_mul_right _ (Nat.sub_le d 1)
  have h1 : Fits w 1 := hfit.of_le (by unfold ztabAlloc; omega)
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (setup_exec hw x hd hbeta hf hdd hphi hP hΦ (hfit.of_le (by clear * - hZA; omega)))
    with x₇ ⟨h₇L, h₇T, h₇v, h₇C, h₇cs, h₇0, h₇one, h₇two, h₇d1, h₇F0, h₇F1, h₇m, h₇r⟩
  obtain ⟨F₇, hF₇⟩ : ∃ F', x₇.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₇] at h₇T h₇v h₇C h₇cs h₇0 h₇F0 h₇F1
  wram_exec [h1]
  refine WP.name fun x₈ hx₈ => ?_
  have e₈m : x₈.mem = x₇.mem := by subst hx₈; rfl
  have e₈ss : x₈.regs ss = 1 := by subst hx₈; wram_simp
  have e₈r : ∀ q : Fin 128, q ≠ ss → x₈.regs q = x₇.regs q := by
    intro q h
    subst hx₈
    wram_simp
  have hr₈ : ∀ q : Fin 128, 106 ≤ q.val → q ≠ frontier → x₈.regs q = x.regs q := fun q hq hqF => by
    have hne : ∀ j : Fin 128, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
    rw [e₈r q (hne ss (by decide)), h₇r q hq hqF]
  have e₈F : x₈.regs frontier = F₇ := by rw [e₈r frontier (by decide), hF₇]
  have hI : RInv w d f (rowAlloc d) x₈ 1 x₈ := by
    refine ⟨le_rfl, ?_, ?_, by rw [e₈r tab (by decide)]; exact h₇L, le_rfl, by clear * -; omega, fun a _ => rfl,
      rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    · rw [e₈m, e₈r tab (by decide), e₈F]
      exact h₇T
    · rw [e₈m, e₈r pv (by decide), e₈F]
      exact h₇v
  obtain ⟨y, hrun, hInv, -⟩ := ExecWithin.loop_count (index := ss) (limit := dd) (N := d) (T := rowTime d)
    (body := rowStep) (RInv w d f (rowAlloc d) x₈) (x := x₈)
    (fun y hy => by rw [hy.2.2.2.2.2.2.2.2.2.2.2.2 dd (by decide) (by decide), hr₈ dd (by decide) (by decide), hdd])
    (rowStep_exec hw x₈ e₈F (C := x₇.regs pc) (Z0 := x₇.regs z0) (by rw [e₈r pc (by decide)])
      (by rw [e₈r z0 (by decide)]) (by rw [hr₈ phi (by decide) (by decide), hphi]) (by rw [e₈r one (by decide), h₇one])
      (by rw [e₈r two (by decide), h₇two]) (by rw [hr₈ beta (by decide) (by decide), hbeta])
      (by rw [hr₈ half (by decide) (by decide), hhalf]) (by rw [e₈r d1 (by decide), h₇d1]) (by rw [e₈m]; exact h₇cs)
      h₇C (by rw [e₈m]; exact h₇0) (hfit.of_le (by clear * - h₇F1 hZA; omega)))
    (by clear * - e₈ss hd; omega) (by rw [e₈ss]; exact hI)
  rw [e₈ss] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨-, hT, -, hLT, hF0, hFs, hmem, -, -, -, -, -, hreg⟩ := hInv
  rw [e₈F] at hF0 hFs hmem
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun q hq hqF hqr => ?_⟩
  · wram_simp
    exact hLT
  · wram_simp
    exact hT.ztabAt
  · wram_simp
    clear * - h₇F0 hF0
    omega
  · wram_simp
    clear * - hFs h₇F1 hZA
    omega
  · wram_simp
    rw [hmem a (by clear * - ha h₇F0; omega), e₈m, h₇m a ha]
  · wram_simp
    rw [hreg q hq hqF, hr₈ q hq hqF]

end ZTabW

end ShortestVectorLIP.WordRAM.IqsW
