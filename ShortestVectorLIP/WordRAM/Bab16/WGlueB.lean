import ShortestVectorLIP.WordRAM.Bab16.WGlueA

/-!
# [Bab16], route A, stage 2: the color keys of a graph

The first loop of the conversion of a vertex-colored graph into its colored string
(`Bab16.babStr`, `docs/notes/Bab16-color-handoff.md`): for each vertex `u` of the graph, scan the
table of all colors (`gScan`) for the first occurrence of the color of `u`, and store a pointer to
a block of its index (the color key `Bab16.colorKey`) in the cell `A + 1 + u` of the array under
construction (`gKeys_spec`). No numbered lemma of the paper corresponds to this file; it serves the
removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-- The registers the loops of the conversion write. -/
def gW : List (Fin R) := [t3, t4, t5, t6, t8, t9, t13, frontier]

theorem ne_of_not_mem_gW {j k : Fin R} (hj : j ∉ gW) (hk : k ∈ gW := by decide) : j ≠ k :=
  fun h => hj (h ▸ hk)

/-- The key stored for vertex `u`: the first occurrence in `L` of the word at `C + off + u`. -/
def gKeyVal (L : List ℕ) (C off : ℕ) (x : Data R) (u : ℕ) : ℕ := L.idxOf (x.mem (C + (off + u)))

/-- Key `t3` of the vertex at offset `t12` in the color table at `t10`, as a block whose pointer is
stored in the cell `t2 + 1 + t3`. -/
def gKeyBody : Code .standard R := ram[
  t13 ← t10 + t12; t13 ← t13 + t3; t4 ← *t13; ⟪gScan⟫; t9 ← t5; ⟪ofWordC⟫;
  t13 ← t2 + one; t13 ← t13 + t3; *t13 ← t8; t3 ← t3 + one ]

/-- The keys of the `t0` vertices. -/
def gKeys : Code .standard R := .seq ram[ t3 ← zero ] (.loop (.lt t3 t0) gKeyBody)

/-- The invariant of `gKeys` after `k` keys. -/
def KeyInv (w A lo : ℕ) (v : ℕ → ℕ) (x : Data R) (k : ℕ) (y : Data R) : Prop :=
  y.regs t3 = k ∧ lo ≤ y.regs frontier ∧ y.regs frontier ≤ lo + 4 * k ∧
    (∀ q ≤ A, y.mem q = x.mem q) ∧ BlocksAt w y.mem (A + 1) lo k v (y.regs frontier) ∧
    ∀ j : Fin R, 16 ≤ j.val → j ∉ gW → y.regs j = x.regs j

theorem gKeyBody_step {w : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {n A C off lo : ℕ}
    {L : List ℕ} (h0 : x.regs t0 = n) (h2 : x.regs t2 = A) (h10 : x.regs t10 = C)
    (h12 : x.regs t12 = off) (hAlo : A + 1 + n ≤ lo)
    (hl : ∀ (i : ℕ) (hi : i < L.length), x.mem (C + i) = L[i]) (hCA : C + L.length ≤ A)
    (hoff : off + n ≤ L.length) (hfit : Fits w (lo + 4 * n)) {k : ℕ} (hk : k < n) {y : Data R}
    (hy : KeyInv w A lo (gKeyVal L C off x) x k y) :
    (Cond.lt t3 t0).Holds y ∧ ∃ z, ExecWithin w gKeyBody y z (8 * L.length + 56) ∧
      KeyInv w A lo (gKeyVal L C off x) x (k + 1) z := by
  obtain ⟨hy3, hyf, hyf', hym, hyb, hyr⟩ := hy
  obtain ⟨hb, ho, hz, -⟩ := hg
  have hy0 : y.regs t0 = n := by rw [hyr t0 (by decide) (by decide), h0]
  have hy2 : y.regs t2 = A := by rw [hyr t2 (by decide) (by decide), h2]
  have hy10 : y.regs t10 = C := by rw [hyr t10 (by decide) (by decide), h10]
  have hy12 : y.regs t12 = off := by rw [hyr t12 (by decide) (by decide), h12]
  have hyo : y.regs one = 1 := by rw [hyr one (by decide) (by decide), ho]
  have hyz : y.regs zero = 0 := by rw [hyr zero (by decide) (by decide), hz]
  have hyb' : y.regs beta = radix w := by rw [hyr beta (by decide) (by decide), hb]
  refine ⟨by rw [Cond.holds_lt, hy3, hy0]; exact hk, ?_⟩
  obtain ⟨g, hg'⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  rw [hg'] at hyf hyf' hyb
  have hkL : off + k < L.length := by omega
  have hc : y.mem (C + off + k) = L[off + k] := by
    rw [hym _ (by omega), show C + off + k = C + (off + k) by omega, hl]
  have hcm : L[off + k] ∈ L := List.getElem_mem hkL
  have hidx : L.idxOf L[off + k] < L.length := List.idxOf_lt_length_of_mem hcm
  have hval : gKeyVal L C off x k = L.idxOf L[off + k] := by unfold gKeyVal; rw [hl]
  have hfC1 : Fits w (C + off) := hfit.of_le (by omega)
  have hfC2 : Fits w (C + off + k) := hfit.of_le (by omega)
  have hfA1 : Fits w (A + 1) := hfit.of_le (by omega)
  have hfA2 : Fits w (A + 1 + k) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold gKeyBody
  wram_exec [hy10, hy12, hy3, hc]
  refine WP.name fun y₁ hy₁ => ?_
  have hg₁ : Glob w y₁ := by
    subst hy₁
    exact ⟨by wram_simp [hyb'], by wram_simp [hyo], by wram_simp [hyz], by wram_simp [hg']; omega⟩
  wram_call (gScan_spec hg₁ (C := C) (c := L[off + k]) (l := L) (by subst hy₁; wram_simp [hy10])
    (by subst hy₁; wram_simp) (fun i hi => by subst hy₁; wram_simp; rw [hym _ (by omega), hl])
    hcm (hfit.of_le (by omega))) with y₂ ⟨h5, hm₂, hr₂⟩
  have hr₂' : ∀ j : Fin R, 16 ≤ j.val → j ∉ gW → y₂.regs j = y.regs j := by
    intro j hj hjW
    rw [hr₂ j (ne_of_not_mem_gW hjW) (ne_of_not_mem_gW hjW) (ne_of_not_mem_gW hjW)]
    have := ne_of_not_mem_gW hjW (k := t4)
    have := ne_of_not_mem_gW hjW (k := t13)
    subst hy₁
    wram_simp
  wram_exec [h5]
  refine WP.name fun y₃ hy₃ => ?_
  have hr₃ : ∀ j : Fin R, 16 ≤ j.val → j ∉ gW → y₃.regs j = y.regs j := by
    intro j hj hjW
    have := ne_of_not_mem_gW hjW (k := t9)
    subst hy₃
    wram_simp [hr₂' j hj hjW]
  have hf₃ : y₃.regs frontier = g := by
    subst hy₃
    wram_simp [hr₂ frontier (by decide) (by decide) (by decide)]
    subst hy₁
    wram_simp [hg']
  have hm₃ : y₃.mem = y.mem := by
    subst hy₃
    wram_simp [hm₂]
    subst hy₁
    rfl
  have hg₃ : Glob w y₃ := ⟨by rw [hr₃ beta (by decide) (by decide), hyb'],
    by rw [hr₃ one (by decide) (by decide), hyo], by rw [hr₃ zero (by decide) (by decide), hyz],
    by rw [hf₃]; omega⟩
  wram_call (ofWordC_spec hw hg₃ (v := L.idxOf L[off + k]) (by subst hy₃; wram_simp [h5])
    (hfit.of_le (by omega)) (by rw [hf₃]; exact hfit.of_le (by omega)))
    with y₄ ⟨h8, hnat, hlt, hle, hmem, hout⟩
  rw [hf₃] at h8 hnat hlt hle hmem
  have hr₄ : ∀ j : Fin R, 16 ≤ j.val → j ∉ gW → y₄.regs j = x.regs j := fun j hj hjW => by
    rw [hout j hj (ne_of_not_mem_gW hjW) (ne_of_not_mem_gW hjW), hr₃ j hj hjW, hyr j hj hjW]
  have h42 : y₄.regs t2 = A := by rw [hr₄ t2 (by decide) (by decide), h2]
  have h4o : y₄.regs one = 1 := by rw [hr₄ one (by decide) (by decide), ho]
  have h43 : y₄.regs t3 = k := by
    rw [hout t3 (by decide) (by decide) (by decide)]
    subst hy₃
    wram_simp [hr₂ t3 (by decide) (by decide) (by decide)]
    subst hy₁
    wram_simp [hy3]
  wram_exec [h42, h4o, h43, h8]
  refine ⟨by wram_simp, by wram_simp; omega, by wram_simp; omega, fun q hq => ?_, ?_,
    fun j hj hjW => ?_⟩
  · have hq' : A + 1 + k ≠ q := by omega
    wram_simp
    rw [hmem q (by omega), hm₃, hym q hq]
  · wram_simp
    refine BlocksAt.snoc (hyb.frame (fun u hu => ?_) (fun a ha1 ha2 => ?_) hlt.le) ?_ ?_
    · rw [Function.update_of_ne (by omega), hmem _ (by omega), hm₃]
    · rw [Function.update_of_ne (by omega), hmem a ha2, hm₃]
    · rw [Function.update_self]
      omega
    · rw [Function.update_self, hval]
      exact ⟨Holds.of_eqOn hnat.1 fun a ha1 _ => Function.update_of_ne (by omega) _ _, hnat.2⟩
  · have := ne_of_not_mem_gW hjW (k := t13)
    have := ne_of_not_mem_gW hjW (k := t3)
    wram_simp [hr₄ j hj hjW]

/-- **The color keys.** From `x` with `n` in `t0`, the array cell `A` in `t2`, the color table
`L` at `C` (register `t10`) and the offset `off` in `t12`, with the frontier `lo ≥ A + 1 + n`,
`gKeys` stores in the cells `A + 1 + u`, `u < n`, pointers to blocks of the keys
`L.idxOf (L[off + u])`, within `n (8 |L| + 58) + 3` instructions. -/
theorem gKeys_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {n A C off lo : ℕ}
    {L : List ℕ} (h0 : x.regs t0 = n) (h2 : x.regs t2 = A) (h10 : x.regs t10 = C)
    (h12 : x.regs t12 = off) (hlo : x.regs frontier = lo) (hAlo : A + 1 + n ≤ lo)
    (hl : ∀ (i : ℕ) (hi : i < L.length), x.mem (C + i) = L[i]) (hCA : C + L.length ≤ A)
    (hoff : off + n ≤ L.length) (hfit : Fits w (lo + 4 * n)) :
    ∃ y, ExecWithin w gKeys x y (n * (8 * L.length + 58) + 3) ∧
      KeyInv w A lo (gKeyVal L C off x) x n y := by
  have h₀ : ExecWithin w (ram[ t3 ← zero ] : Code .standard R) x (x.set t3 (x.regs zero)) 1 :=
    ExecWithin.copy
  rw [hg.2.2.1] at h₀
  have hI₀ : KeyInv w A lo (gKeyVal L C off x) x 0 (x.set t3 0) :=
    ⟨by wram_simp, by wfin [hlo], by wfin [hlo], fun q _ => rfl,
      BlocksAt.zero _ _ _ _ _ _, fun j _ hjW => by
        have := ne_of_not_mem_gW hjW (k := t3)
        wram_simp⟩
  obtain ⟨y, hy, hIy⟩ := loop_steps n (8 * L.length + 56) (KeyInv w A lo (gKeyVal L C off x) x)
    (cond := .lt t3 t0) (body := gKeyBody)
    (fun y hy => by
      obtain ⟨hy3, -, -, -, -, hyr⟩ := hy
      rw [Cond.holds_lt, hy3, hyr t0 (by decide) (by decide), h0]
      exact Nat.lt_irrefl _)
    (fun k hk y hy => gKeyBody_step hw hg h0 h2 h10 h12 hAlo hl hCA hoff hfit hk hy) hI₀
  refine ⟨y, (h₀.seq hy).mono ?_, hIy⟩
  rw [show 8 * L.length + 58 = 8 * L.length + 56 + 2 by omega]
  omega

end ShortestVectorLIP.WordRAM.Bab16
