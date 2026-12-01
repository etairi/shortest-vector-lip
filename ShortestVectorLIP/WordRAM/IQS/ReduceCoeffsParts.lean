import ShortestVectorLIP.WordRAM.IQS.RoundUpRankWParts

/-!
# [IQS18] on the word RAM, XIV: flattening families of coefficients

The coefficient reduction `reduceCoeffs F B N X = unflatCoeffs (dataReduce … (flatCoeffs X))` of the main loop
(`ShrunkSubspace/IQS/MainLoop.lean`) runs data reduction on the flattened coefficients. This module moves between a
family of `p` rational `D × D` matrices (`RatFamAt`) and the vector of its `p D²` entries, entry `t` at the position
`t = i D² + j D + k` of `blowupFlatIdx` (`flatCoeffs`), stored as a vector of pointers to rationals. No number is
copied. It proves no numbered lemma of the paper.

* `FlatW`: the pointers of the entries of a family, cell `V + t` pointing to `flatCoeffs X t`.
* `PtrFamW`: the family `unflatCoeffs c` of a vector of pointers, by the selection program `SelMatW.famCore`
  (`BlowupSel.lean`) with the selector `PtrFamW.sel`, which loads the pointer of the entry `(g, i, j)` from the cell
  `V + g D² + i D + j`.

## Costs

`FlatW.time q = 13 q + 6`; `PtrFamW.time p D = famTime p D D 6 + 3`, at most `famAlloc p D D` cells.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-- The position `t = i D² + j D + k` of the entry `(i, j, k)`, read back: `(t / D², (t mod D²) / D, t mod D)`. -/
theorem blowupFlatIdx_symm_vals {p D : ℕ} (t : Fin (p * (D * D))) :
    (((blowupFlatIdx p D).symm t).1 : ℕ) = t / (D * D) ∧ (((blowupFlatIdx p D).symm t).2.1 : ℕ) = t % (D * D) / D ∧
      (((blowupFlatIdx p D).symm t).2.2 : ℕ) = t % D := by
  rw [blowupFlatIdx_eq_iqsIdx_symm, Equiv.symm_symm]
  exact ⟨iqsIdx_fst_val t, iqsIdx_snd_fst_val t, iqsIdx_snd_snd_val t⟩

/-! ### Flattening -/

namespace FlatW

/-- Input: the family (preserved). -/
abbrev fPx : Fin 16 := 0
/-- Input: the base `V` of the vector (preserved). -/
abbrev fV : Fin 16 := 1
/-- Input: the length `q = p D²` (preserved). -/
abbrev fQ : Fin 16 := 2
/-- Input: `D²` (preserved). -/
abbrev fDD : Fin 16 := 3
/-- Constant one. -/
abbrev fOne : Fin 16 := 4
/-- Constant two. -/
abbrev fTwo : Fin 16 := 5
/-- Constant three. -/
abbrev fThree : Fin 16 := 6
/-- The position `t`. -/
abbrev fT : Fin 16 := 7
/-- The matrix `t / D²`. -/
abbrev fG : Fin 16 := 8
/-- The entry `t mod D²` of the matrix. -/
abbrev fE : Fin 16 := 9
/-- Scratch address. -/
abbrev fA : Fin 16 := 10
/-- The matrix. -/
abbrev fM : Fin 16 := 11
/-- The pointer of the entry. -/
abbrev fP : Fin 16 := 12

/-- One entry: the pointer of the entry `t mod D²` of the matrix `t / D²` into the cell `V + t`. -/
def body : Code .standard 16 := ram[
  fG ← fT / fDD; fE ← fT % fDD; fA ← fPx + fThree; fA ← fA + fG; fM ← *fA; fA ← fM + fTwo; fA ← fA + fE;
  fP ← *fA; fA ← fV + fT; *fA ← fP; fT ← fT + fOne ]

/-- **The pointers of the entries of a family.** -/
def program : Code .standard 16 := ram[
  fOne ← #1; fTwo ← #2; fThree ← #3; fT ← #0;
  while fT < fQ do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (q : ℕ) : ℕ := 13 * q + 6

/-- The invariant after `i` entries, from the data `x₀` at the start of the loop. -/
def P (x₀ : Data 16) (PX V q DD i : ℕ) (y : Data 16) : Prop :=
  y.regs fPx = PX ∧ y.regs fV = V ∧ y.regs fQ = q ∧ y.regs fDD = DD ∧ y.regs fOne = 1 ∧ y.regs fTwo = 2 ∧
    y.regs fThree = 3 ∧ (∀ c < V, y.mem c = x₀.mem c) ∧
    ∀ t < i, y.mem (V + t) = x₀.mem (x₀.mem (PX + 3 + t / DD) + 2 + t % DD)

/-- **One entry.** -/
theorem body_exec {w : ℕ} (x₀ : Data 16) {PX V p D f : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hX : RatFamAt w x₀.mem PX X f) (hfV : f ≤ V) (hfit : Fits w (V + p * (D * D))) (y : Data 16)
    (hy : P x₀ PX V (p * (D * D)) (D * D) (y.regs fT) y) (hlt : y.regs fT < p * (D * D)) :
    ∃ z, ExecWithin w body y z 11 ∧ P x₀ PX V (p * (D * D)) (D * D) (y.regs fT + 1) z ∧
      z.regs fT = y.regs fT + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, y.regs fT = t := ⟨_, rfl⟩
  rw [ht] at hy hlt ⊢
  obtain ⟨hpx, hv, hq, hdd, h1, h2, h3, hlow, hcells⟩ := hy
  have hD : 0 < D * D := by
    rcases Nat.eq_zero_or_pos (D * D) with h0 | h0
    · rw [h0, Nat.mul_zero] at hlt; omega
    · exact h0
  have hg : t / (D * D) < p := (Nat.div_lt_iff_lt_mul hD).2 hlt
  have he : t % (D * D) < D * D := Nat.mod_lt _ hD
  obtain ⟨hfam, -, -, -, hmats⟩ := hX
  have hgf : PX + 3 + t / (D * D) < f := by omega
  obtain ⟨Mg, hMg⟩ : ∃ v, x₀.mem (PX + 3 + t / (D * D)) = v := ⟨_, rfl⟩
  have hMat := hmats ⟨t / (D * D), hg⟩
  simp only at hMat
  rw [hMg] at hMat
  obtain ⟨hMf, -, -, -⟩ := hMat
  have hef : Mg + 2 + t % (D * D) < f := by omega
  have r_a : y.mem (PX + 3 + t / (D * D)) = Mg := by rw [hlow _ (by omega), hMg]
  have r_b : y.mem (Mg + 2 + t % (D * D)) = x₀.mem (Mg + 2 + t % (D * D)) := hlow _ (by omega)
  have hf₁ : Fits w (t / (D * D)) := hfit.of_le (by have := Nat.div_le_self t (D * D); omega)
  have hf₂ : Fits w (t % (D * D)) := hfit.of_le (by have := Nat.mod_le t (D * D); omega)
  have hf₃ : Fits w (PX + 3) := hfit.of_le (by omega)
  have hf₄ : Fits w (PX + 3 + t / (D * D)) := hfit.of_le (by omega)
  have hf₅ : Fits w (Mg + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (Mg + 2 + t % (D * D)) := hfit.of_le (by omega)
  have hf₇ : Fits w (V + t) := hfit.of_le (by omega)
  have hf₈ : Fits w (t + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [ht, hdd, hpx, h3, r_a, h2, r_b, hv, h1]
  refine ⟨⟨by wram_simp [hpx], by wram_simp [hv], by wram_simp [hq], by wram_simp [hdd], by wram_simp [h1],
    by wram_simp [h2], by wram_simp [h3], fun c hc => ?_, fun t' ht' => ?_⟩, by wram_simp⟩
  · have n : c ≠ V + t := by omega
    wram_simp
    exact hlow c hc
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht'' | rfl
    · have n : V + t' ≠ V + t := by omega
      wram_simp
      exact hcells t' ht''
    · wram_simp
      rw [hMg]

/-- **The pointers of the entries of a family.** For `w ≥ 2`, the family `X` at `PX` (below `f`), the base `V ≥ f`, the
length `q = p D²` and `D²` in `fPx`, `fV`, `fQ`, `fDD`, the program writes into the cell `V + t` a pointer to the
rational `flatCoeffs X t` (below `f`), for every `t < p D²`, within `time (p D²)` instructions. Memory below `V` is
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {PX V p D f : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ}
    (hpx : x.regs fPx = PX) (hv : x.regs fV = V) (hq : x.regs fQ = p * (D * D)) (hdd : x.regs fDD = D * D)
    (hX : RatFamAt w x.mem PX X f) (hfV : f ≤ V) (hfit : Fits w (V + p * (D * D) + 3)) :
    ∃ y, ExecWithin w program x y (time (p * (D * D))) ∧
      (∀ t : Fin (p * (D * D)), RatAt w y.mem (y.mem (V + t)) (flatCoeffs X t) f) ∧
      ∀ c < V, y.mem c = x.mem c := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hfit' : Fits w (V + p * (D * D)) := hfit.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have x₀T : x₀.regs fT = 0 := by subst hx₀; wram_simp
  have hX₀ : RatFamAt w x₀.mem PX X f := by rw [hm₀]; exact hX
  have hP₀ : P x₀ PX V (p * (D * D)) (D * D) (x₀.regs fT) x₀ := by
    rw [x₀T]
    exact ⟨by subst hx₀; wram_simp [hpx], by subst hx₀; wram_simp [hv], by subst hx₀; wram_simp [hq],
      by subst hx₀; wram_simp [hdd], by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun c _ => rfl, fun t ht => absurd ht (by omega)⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := fT) (limit := fQ) (N := p * (D * D)) (T := 11)
    (body := body) (P x₀ PX V (p * (D * D)) (D * D)) (fun y hy => hy.2.2.1)
    (fun y hy hlt => body_exec x₀ hX₀ hfV hfit' y hy hlt) (by rw [x₀T]; omega) hP₀
  rw [x₀T, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨-, -, -, -, -, -, -, hlow, hcells⟩ := hPy
  refine ⟨by unfold time; omega, fun t => ?_, fun c hc => by rw [hlow c hc, hm₀]⟩
  -- the entry
  have hq0 : 0 < p * (D * D) := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  have hD : 0 < D * D := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hq0; exact absurd hq0 (lt_irrefl 0)
  obtain ⟨hg, hj, hk⟩ := blowupFlatIdx_symm_vals t
  have hMat := hX₀.matAt ((blowupFlatIdx p D).symm t).1
  have hent := hMat.2.2.2 ((blowupFlatIdx p D).symm t).2.1 ((blowupFlatIdx p D).symm t).2.2
  have hidx : ((((blowupFlatIdx p D).symm t).2.1 : ℕ) * D + (((blowupFlatIdx p D).symm t).2.2 : ℕ)) =
      (t : ℕ) % (D * D) := by
    rw [hj, hk, ← Nat.mod_mod_of_dvd (t : ℕ) (dvd_mul_left D D)]
    exact Nat.div_add_mod' _ _
  rw [hidx, hg] at hent
  rw [hcells t t.isLt]
  have hlow' : ∀ c < f, y.mem c = x₀.mem c := fun c hc => hlow c (by omega)
  exact RatAt.mono_mem hent fun c hc => by rw [hlow' c hc]

end FlatW

/-! ### The family of a vector of pointers -/

namespace PtrFamW

open SelMatW

/-- Selector input: the vector of pointers. -/
abbrev cV : Fin 40 := 23
/-- Selector input: `D²`. -/
abbrev cDD : Fin 40 := 24
/-- Selector scratch. -/
abbrev s0 : Fin 40 := 32

/-- **The selector**: the entry `(g, i, j)` is the pointer in the cell `V + g D² + i D + j`. -/
def sel : Code .standard 40 := ram[
  s0 ← gi * cDD; ptr ← ii * nc; s0 ← s0 + ptr; s0 ← s0 + jj; s0 ← cV + s0; ptr ← *s0 ]

/-- **The family of a vector of pointers.** -/
def program : Code .standard 40 := ram[ one ← #1; two ← #2; cDD ← nr * nc; ⟪famCore sel⟫ ]

/-- The instruction bound. -/
def time (p D : ℕ) : ℕ := famTime p D D 6 + 3

set_option maxHeartbeats 1000000 in
/-- **The contract of the selector**: for the vector of pointers at `V` to the rationals `c t`, all below `f`, the
selector points every entry `(g, i, j)` to a rational with value `unflatCoeffs c g i j`. -/
theorem sel_spec {w : ℕ} (x : Data 40) {M₀ : ℕ → ℕ} {f p D V : ℕ} {c : Fin (p * (D * D)) → ℚ}
    (hnc : x.regs nc = D) (hV : x.regs cV = V) (hDD : x.regs cDD = D * D) (hVf : V + p * (D * D) ≤ f)
    (hc : ∀ t : Fin (p * (D * D)), RatAt w M₀ (M₀ (V + t)) (c t) f) (hfit : Fits w f) :
    FamSelSpec w sel x M₀ f p D D 6 (unflatCoeffs c) := by
  intro g x₀ hg hx₀ y i j hi hj hii hjj hy hmem
  have r_gi : y.regs gi = g := by rw [hy gi (by decide) (by decide), hg]
  have r_nc : y.regs nc = D := by rw [hy nc (by decide) (by decide), hx₀ nc (by decide) (by decide), hnc]
  have r_V : y.regs cV = V := by rw [hy cV (by decide) (by decide), hx₀ cV (by decide) (by decide), hV]
  have r_DD : y.regs cDD = D * D := by rw [hy cDD (by decide) (by decide), hx₀ cDD (by decide) (by decide), hDD]
  obtain ⟨t, ht⟩ : ∃ t : Fin (p * (D * D)), blowupFlatIdx p D (g, (⟨i, hi⟩, ⟨j, hj⟩)) = t := ⟨_, rfl⟩
  have htv : (t : ℕ) = g * (D * D) + (i * D + j) := by rw [← ht, blowupFlatIdx_val]
  have htq := t.isLt
  have hval : unflatCoeffs c g ⟨i, hi⟩ ⟨j, hj⟩ = c t := by rw [← ht]; rfl
  have hyP : y.mem (V + (↑g * (D * D) + i * D + j)) = M₀ (V + t) := by
    rw [hmem _ (by omega)]
    congr 1
    omega
  have hf₁ : Fits w (↑g * (D * D)) := hfit.of_le (by omega)
  have hf₂ : Fits w (i * D) := hfit.of_le (by omega)
  have hf₃ : Fits w (↑g * (D * D) + i * D) := hfit.of_le (by omega)
  have hf₄ : Fits w (↑g * (D * D) + i * D + j) := hfit.of_le (by omega)
  have hf₅ : Fits w (V + (↑g * (D * D) + i * D + j)) := hfit.of_le (by omega)
  unfold sel
  wram_exec [r_gi, r_DD, hii, r_nc, hjj, r_V, hyP]
  refine ⟨by wram_simp, fun q hq hqp => ?_, ?_⟩
  · have n₀ : q ≠ s0 := fun e => by rw [e] at hq; exact absurd hq (by decide)
    wram_simp
  · wram_simp
    rw [hval]
    exact hc t

/-- **The family of a vector of pointers.** For `w ≥ 2`, the frontier `F`, `p` in `np`, `D` in `nr` and `nc`, and the
vector at `V` in `cV` of pointers to the rationals `c t` (all below `F`), the program writes the family
`unflatCoeffs c` (`RatFamAt`) at the frontier, within `time p D` instructions and `famAlloc p D D` cells. Memory below
`F` is unchanged. -/
theorem exec {w : ℕ} (x : Data 40) {F p D V : ℕ} {c : Fin (p * (D * D)) → ℚ}
    (hF : x.regs frontier = F) (hp : x.regs np = p) (hK : x.regs nr = D) (hL : x.regs nc = D)
    (hV : x.regs cV = V) (hVF : V + p * (D * D) ≤ F)
    (hc : ∀ t : Fin (p * (D * D)), RatAt w x.mem (x.mem (V + t)) (c t) F)
    (hfit : Fits w (F + famAlloc p D D)) :
    ∃ y, ExecWithin w program x y (time p D) ∧ RatFamAt w y.mem (y.regs res) (unflatCoeffs c) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + famAlloc p D D ∧ (∀ a < F, y.mem a = x.mem a) := by
  have hfF : Fits w F := hfit.of_le (by omega)
  have hdd : D * D ≤ famAlloc p D D := by unfold famAlloc; nlinarith
  have hfdd : Fits w (D * D) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by unfold famAlloc; omega)
  have h2 : Fits w 2 := hfit.of_le (by unfold famAlloc; omega)
  unfold program
  wram_exec [hK, hL]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ q : Fin 40, q ≠ one → q ≠ two → q ≠ cDD → x₁.regs q = x.regs q :=
    fun q n₁ n₂ n₃ => by subst hx₁; wram_simp
  wram_call (famCore_exec sel x₁ (M₀ := x.mem) (f := F) (F := F) (p := p) (K := D) (L := D) (T := 6)
    (val := unflatCoeffs c) (by rw [k₁ frontier (by decide) (by decide) (by decide), hF]) le_rfl
    (by rw [k₁ np (by decide) (by decide) (by decide), hp])
    (by rw [k₁ nr (by decide) (by decide) (by decide), hK])
    (by rw [k₁ nc (by decide) (by decide) (by decide), hL])
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (fun a _ => by rw [hm₁])
    (sel_spec x₁ (by rw [k₁ nc (by decide) (by decide) (by decide), hL])
      (by rw [k₁ cV (by decide) (by decide) (by decide), hV]) (by subst hx₁; wram_simp [hK, hL])
      hVF hc hfF) hfit)
    with y ⟨hfam, hlo, hhi, hmem, -⟩
  exact ⟨by unfold time; omega, hfam, hlo, hhi, fun a ha => by rw [hmem a ha, hm₁]⟩

end PtrFamW

end ShortestVectorLIP.WordRAM.IqsW
