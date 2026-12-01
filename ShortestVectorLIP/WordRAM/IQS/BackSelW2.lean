import ShortestVectorLIP.WordRAM.IQS.BackSelW

/-!
# [IQS18] on the word RAM: the backward selection of the rank increment, II

The loops of `BackSelW` (`BackSelW.lean`): the candidates of one level (`innerLoop_exec`), one level (`obody_exec`) and
the program (`BackSelW.exec`): it computes `backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ []` ([IQS17]
Algorithm 2, line 9), the flag `1` and the list `cs` (`CsListAt`), or the flag `0`. It proves no numbered lemma of the
paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

namespace BackSelW

variable {p m n d : ℕ}

/-! ### The candidates of a level -/

set_option maxHeartbeats 1000000 in
/-- **The candidates of a level**: from the data `z₀` at the start of the loop over the candidates (flag `0`,
candidate `0`), the loop ends with the result of all `p d²` candidates. -/
theorem innerLoop_exec {w : ℕ} (hw : 2 ≤ w) (z₀ : Data 202) {ℓ K f F₀ PB PA PQ P TL ST DL AD i : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    {cs : List (Fin p × Fin d × Fin d)}
    (r_pb : z₀.regs pb = PB) (r_dd : z₀.regs dd = d) (r_pa : z₀.regs pa = PA) (r_pq : z₀.regs pq = PQ)
    (r_beta : z₀.regs beta = radix w) (r_half : z₀.regs half = w / 2) (r_one : z₀.regs one = 1)
    (r_zero : z₀.regs zero = 0) (r_pos : z₀.regs pos = P) (r_tl : z₀.regs tl = TL)
    (r_nc : z₀.regs nc = cs.length + 1) (r_cst : z₀.regs cst = ST) (r_cdl : z₀.regs cdl = DL)
    (r_cad : z₀.regs cad = AD) (r_ncard : z₀.regs ncard = p * (d * d)) (r_cand : z₀.regs cand = 0)
    (r_fnd : z₀.regs fnd = 0) (r_fr : z₀.regs frontier = F₀)
    (hB : RatFamAt w z₀.mem PB B f) (hA : FMatAt w z₀.mem PA A₀ f) (hQ : A0DataAt w z₀.mem PQ A₀ f)
    (hST : BareissStateAt w z₀.mem ST (MaxMinorFinder.bareissState A₀) f)
    (hDL : RatAt w z₀.mem DL (MaxMinorFinder.bareiss.delta A₀) f)
    (hAD : MatAt w z₀.mem AD (A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate f)
    (hTL : FVecListAt w z₀.mem TL (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i) f)
    (hfP : f ≤ P) (hcsm : ∀ (t' : ℕ) (ht : t' < cs.length), z₀.mem (P + 1 + t') = FinEnum.equiv cs[t'])
    (hPF : P + 1 + cs.length ≤ F₀) (hiℓ : i + cs.length + 1 = ℓ)
    (hAb : ∀ a b, ratBits (A₀ a b) ≤ K) (hBb : ∀ g a b, ratBits (B g a b) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hPb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i'), ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i')).map (MaxMinorFinder.bareiss.pre A₀) ++
        MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (F₀ + p * (d * d) * iAlloc m n d ℓ K + p * (d * d))) :
    ∃ z, ExecWithin w (.loop (.lt cand ncard) ibody) z₀ z (p * (d * d) * (iTime m n d ℓ K + 2) + 2) ∧
      IInv z₀ B A₀ i cs P F₀ (iAlloc m n d ℓ K) (p * (d * d)) z := by
  have hI₀ : IInv z₀ B A₀ i cs P F₀ (iAlloc m n d ℓ K) (z₀.regs cand) z₀ := by
    rw [r_cand]
    exact ⟨fun _ _ _ _ _ _ => rfl, by rw [r_fr], by rw [r_fr]; omega, fun _ _ _ => rfl,
      Or.inl ⟨r_fnd, fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩⟩
  obtain ⟨z, hrun, hinv, -⟩ := ExecWithin.loop_count (index := cand) (limit := ncard) (N := p * (d * d))
    (T := iTime m n d ℓ K) (body := ibody) (IInv z₀ B A₀ i cs P F₀ (iAlloc m n d ℓ K))
    (fun z hz => by rw [hz.1 ncard (by decide) (by decide) (by decide) (by decide) (by decide), r_ncard])
    (ibody_exec hw z₀ r_pb r_dd r_pa r_pq r_beta r_half r_one r_zero r_pos r_tl r_nc r_cst r_cdl r_cad hB hA hQ
      hST hDL hAD hTL hfP hcsm hPF hiℓ hAb hBb hδb hadjb hPb hUb hfit)
    (by omega) hI₀
  rw [r_cand, Nat.sub_zero] at hrun
  exact ⟨z, hrun, hinv⟩

/-! ### One level -/

/-- The invariant of the loop over the levels after `e` levels, from the data `y₀` at its start (buffer at `Q`, input
frontier `f ≤ Q`): the registers at or above `175` other than those of a level, the frontier, the memory below `Q`, the
cell `Q`, and either the flag `1`, a suffix `cs` of length `e` in the buffer cells from `Q + 1 + (ℓ - e)` with
`backwardSelect ℓ [] = backwardSelect (ℓ - e) cs`, and the chain of the lists `wongGens (ℓ - e - 1), …, wongGens 0` at
`cur`, or the flag `0` and `backwardSelect ℓ [] = none`. -/
def OInv (w : ℕ) (y₀ : Data 202) (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) (ℓ Q f A : ℕ) (e : ℕ) (y : Data 202) : Prop :=
  (∀ q : Fin 202, 175 ≤ q.val → q ≠ frontier → q ≠ flag → q ≠ ee → q ≠ cur → q ≠ tl → q ≠ pos → q ≠ nc →
    q ≠ cand → q ≠ fnd → q ≠ t → y.regs q = y₀.regs q) ∧
  Q + 1 + ℓ ≤ y.regs frontier ∧ y.regs frontier ≤ Q + 1 + ℓ + e * A ∧ (∀ a < Q, y.mem a = y₀.mem a) ∧
  y.mem Q = ℓ ∧
  ((y.regs flag = 1 ∧ ∃ cs : List (Fin p × Fin d × Fin d), cs.length = e ∧
      backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ [] =
        backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) (ℓ - e) cs ∧
      (∀ (t' : ℕ) (ht : t' < cs.length), y.mem (Q + 1 + (ℓ - e) + t') = FinEnum.equiv cs[t']) ∧
      ChainOf (FListP w) y.mem (y.regs cur)
        ((List.range (ℓ - e)).reverse.map (wongGens MaxMinorFinder.bareiss A₀ (blowup B d))) f) ∨
    (y.regs flag = 0 ∧ backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ [] = none))

set_option maxHeartbeats 4000000 in
/-- **One level.** -/
theorem obody_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 202) {ℓ K f Q PB PA PQ ST DL AD : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (r_pb : y₀.regs pb = PB) (r_dd : y₀.regs dd = d) (r_pa : y₀.regs pa = PA) (r_pq : y₀.regs pq = PQ)
    (r_ell : y₀.regs ell = ℓ) (r_beta : y₀.regs beta = radix w) (r_half : y₀.regs half = w / 2)
    (r_one : y₀.regs one = 1) (r_zero : y₀.regs zero = 0) (r_cst : y₀.regs cst = ST) (r_cdl : y₀.regs cdl = DL)
    (r_cad : y₀.regs cad = AD) (r_ncard : y₀.regs ncard = p * (d * d)) (r_q0 : y₀.regs q0 = Q)
    (hfQ : f ≤ Q)
    (hB : RatFamAt w y₀.mem PB B f) (hA : FMatAt w y₀.mem PA A₀ f) (hQ : A0DataAt w y₀.mem PQ A₀ f)
    (hST : BareissStateAt w y₀.mem ST (MaxMinorFinder.bareissState A₀) f)
    (hDL : RatAt w y₀.mem DL (MaxMinorFinder.bareiss.delta A₀) f)
    (hAD : MatAt w y₀.mem AD (A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate f)
    (hAb : ∀ a b, ratBits (A₀ a b) ≤ K) (hBb : ∀ g a b, ratBits (B g a b) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hPb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i'), ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i')).map (MaxMinorFinder.bareiss.pre A₀) ++
        MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (Q + 1 + ℓ + ℓ * oAlloc p m n d ℓ K + p * (d * d))) (y : Data 202)
    (hy : OInv w y₀ B A₀ ℓ Q f (oAlloc p m n d ℓ K) (y.regs ee) y) (hlt : y.regs ee < ℓ) :
    ∃ z, ExecWithin w obody y z (oTime p m n d ℓ K) ∧
      OInv w y₀ B A₀ ℓ Q f (oAlloc p m n d ℓ K) (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hmem, hQc, hres⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1
  set A := oAlloc p m n d ℓ K with hAdef
  have hAe : p * (d * d) * iAlloc m n d ℓ K = A := rfl
  have hAt : F + A ≤ Q + 1 + ℓ + ℓ * A := by
    have : (e + 1) * A ≤ ℓ * A := Nat.mul_le_mul_right A hlt
    rw [Nat.succ_mul] at this; omega
  have g : ∀ q : Fin 202, 175 ≤ q.val → q ≠ frontier → q ≠ flag → q ≠ ee → q ≠ cur → q ≠ tl → q ≠ pos →
      q ≠ nc → q ≠ cand → q ≠ fnd → q ≠ t → y.regs q = y₀.regs q := hregs
  have s_pb : y.regs pb = PB := by
    rw [g pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_pb]
  have s_dd : y.regs dd = d := by
    rw [g dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_dd]
  have s_pa : y.regs pa = PA := by
    rw [g pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_pa]
  have s_pq : y.regs pq = PQ := by
    rw [g pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_pq]
  have s_ell : y.regs ell = ℓ := by
    rw [g ell (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_ell]
  have s_beta : y.regs beta = radix w := by
    rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_beta]
  have s_half : y.regs half = w / 2 := by
    rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_half]
  have s_one : y.regs one = 1 := by
    rw [g one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_one]
  have s_zero : y.regs zero = 0 := by
    rw [g zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_zero]
  have s_cst : y.regs cst = ST := by
    rw [g cst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_cst]
  have s_cdl : y.regs cdl = DL := by
    rw [g cdl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_cdl]
  have s_cad : y.regs cad = AD := by
    rw [g cad (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_cad]
  have s_ncard : y.regs ncard = p * (d * d) := by
    rw [g ncard (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_ncard]
  have s_q0 : y.regs q0 = Q := by
    rw [g q0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r_q0]
  have he1 : Fits w (e + 1) := hfit.of_le (by omega)
  rcases hres with ⟨hfl, cs, hcslen, hsel, hbuf, hch⟩ | ⟨hfl, hnone⟩
  swap
  · -- the selection failed earlier: only the counter advances
    unfold obody
    wram_exec [hfl, s_one, he]
    refine ⟨by unfold oTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => ?_, by wram_simp; omega, ?_,
      fun a ha => by wram_simp; exact hmem a ha, by wram_simp; exact hQc, Or.inr ⟨by wram_simp; exact hfl, hnone⟩⟩,
      by wram_simp⟩
    · wram_simp
      exact g q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
    · wram_simp
      have : e * A ≤ (e + 1) * A := Nat.mul_le_mul_right A (by omega)
      omega
  -- the level `i = ℓ - 1 - e`
  obtain ⟨i, hi⟩ : ∃ i, ℓ - 1 - e = i := ⟨_, rfl⟩
  have hiℓ : i + cs.length + 1 = ℓ := by omega
  have hle : ℓ - e = i + 1 := by omega
  rw [hle] at hsel hbuf hch
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons] at hch
  obtain ⟨hcur1, hTL, hrest⟩ := hch
  obtain ⟨C, hC⟩ : ∃ c, y.regs cur = c := ⟨_, rfl⟩
  rw [hC] at hcur1 hTL hrest
  obtain ⟨TL, hTLe⟩ : ∃ v, y.mem C = v := ⟨_, rfl⟩
  rw [hTLe] at hTL
  have hmf : ∀ a < f, y.mem a = y₀.mem a := fun a ha => hmem a (by omega)
  have hf₁ : Fits w (ℓ - e) := hfit.of_le (by omega)
  have hf₂ : Fits w (Q + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (Q + 1 + i) := hfit.of_le (by omega)
  have hf₄ : Fits w (C + 1) := hfit.of_le (by omega)
  have hif : Fits w i := hfit.of_le (by omega)
  have hf₅ : Fits w (ℓ - e - 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (Q + 1 + (ℓ - e - 1)) := hfit.of_le (by omega)
  have hf₇ : Fits w (ℓ - (ℓ - e - 1)) := hfit.of_le (by omega)
  have hell : ℓ - (ℓ - e - 1) = cs.length + 1 := by omega
  have hfl1 : y.regs flag = y.regs one := by rw [hfl, s_one]
  -- the setup of the level
  unfold obody
  wram_exec [hfl1, s_ell, he, s_q0, hC, hTLe, s_zero]
  refine WP.name fun z₀ hz₀ => ?_
  have ez : z₀.mem = y.mem := by subst hz₀; rfl
  have z_cand : z₀.regs cand = 0 := by subst hz₀; wram_simp
  have z_fnd : z₀.regs fnd = 0 := by subst hz₀; wram_simp
  have z_pos : z₀.regs pos = Q + 1 + i := by subst hz₀; wram_simp [s_ell, he, s_q0]; omega
  have z_nc : z₀.regs nc = cs.length + 1 := by subst hz₀; wram_simp [s_ell, he]; omega
  have z_tl : z₀.regs tl = TL := by subst hz₀; wram_simp [hC, hTLe]
  have z_r : ∀ q : Fin 202, q ≠ t → q ≠ pos → q ≠ nc → q ≠ tl → q ≠ fnd → q ≠ cand → z₀.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆; subst hz₀; wram_simp
  have z_pb : z₀.regs pb = PB := by
    rw [z_r pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pb]
  have z_dd : z₀.regs dd = d := by
    rw [z_r dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_dd]
  have z_pa : z₀.regs pa = PA := by
    rw [z_r pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pa]
  have z_pq : z₀.regs pq = PQ := by
    rw [z_r pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pq]
  have z_beta : z₀.regs beta = radix w := by
    rw [z_r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_beta]
  have z_half : z₀.regs half = w / 2 := by
    rw [z_r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_half]
  have z_one : z₀.regs one = 1 := by
    rw [z_r one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_one]
  have z_zero : z₀.regs zero = 0 := by
    rw [z_r zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_zero]
  have z_cst : z₀.regs cst = ST := by
    rw [z_r cst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_cst]
  have z_cdl : z₀.regs cdl = DL := by
    rw [z_r cdl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_cdl]
  have z_cad : z₀.regs cad = AD := by
    rw [z_r cad (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_cad]
  have z_ncard : z₀.regs ncard = p * (d * d) := by
    rw [z_r ncard (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_ncard]
  have z_fr : z₀.regs frontier = F := by
    rw [z_r frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hF]
  have hsub : ∀ a < f, z₀.mem a = y₀.mem a := fun a ha => by rw [ez, hmf a ha]
  have hcsm : ∀ (t' : ℕ) (ht : t' < cs.length), z₀.mem (Q + 1 + i + 1 + t') = FinEnum.equiv cs[t'] :=
    fun t' ht => by rw [ez, show Q + 1 + i + 1 + t' = Q + 1 + (i + 1) + t' by omega]; exact hbuf t' ht
  obtain ⟨z, hrun, hinv⟩ := innerLoop_exec hw z₀ (ℓ := ℓ) (K := K) (f := f) (F₀ := F) (i := i) (cs := cs)
    z_pb z_dd z_pa z_pq z_beta z_half z_one z_zero z_pos z_tl z_nc z_cst z_cdl z_cad z_ncard z_cand z_fnd z_fr
    (hB.mono_mem hsub) (hA.mono_mem hsub) (hQ.mono_mem hsub) (hST.mono_mem hsub) (hDL.mono_mem hsub)
    (hAD.mono_mem hsub) (by rw [ez]; exact hTL.mono_mem fun a ha => rfl) (by omega) hcsm (by omega) hiℓ
    hAb hBb hδb hadjb hPb hUb (hfit.of_le (by omega))
  refine WP.of_execWithin hrun ?_
  obtain ⟨zregs, zF0, zF1, zmem, zres⟩ := hinv
  obtain ⟨G, hG⟩ : ∃ G, z.regs frontier = G := ⟨_, rfl⟩
  rw [hG] at zF0 zF1
  have zr : ∀ q : Fin 202, 175 ≤ q.val → q ≠ frontier → q ≠ fnd → q ≠ cand → q ≠ t → z.regs q = z₀.regs q := zregs
  have w_zero : z.regs zero = 0 := by rw [zr zero (by decide) (by decide) (by decide) (by decide) (by decide), z_zero]
  have w_one : z.regs one = 1 := by rw [zr one (by decide) (by decide) (by decide) (by decide) (by decide), z_one]
  have w_cur : z.regs cur = C := by
    rw [zr cur (by decide) (by decide) (by decide) (by decide) (by decide),
      z_r cur (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hC]
  have w_ee : z.regs ee = e := by
    rw [zr ee (by decide) (by decide) (by decide) (by decide) (by decide),
      z_r ee (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), he]
  have w_flag : z.regs flag = 1 := by
    rw [zr flag (by decide) (by decide) (by decide) (by decide) (by decide),
      z_r flag (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hfl]
  have w_regs : ∀ q : Fin 202, 175 ≤ q.val → q ≠ frontier → q ≠ flag → q ≠ ee → q ≠ cur → q ≠ tl → q ≠ pos →
      q ≠ nc → q ≠ cand → q ≠ fnd → q ≠ t → z.regs q = y₀.regs q :=
    fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => by
      rw [zr q h₁ h₂ h₁₀ h₉ h₁₁, z_r q h₁₁ h₇ h₈ h₆ h₁₀ h₉]
      exact g q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  have hzf : ∀ a < f, z.mem a = y.mem a := fun a ha => by rw [zmem a (by omega) (by omega), ez]
  have hzQ : ∀ a < Q, z.mem a = y₀.mem a := fun a ha => by rw [zmem a (by omega) (by omega), ez, hmem a ha]
  have hzQc : z.mem Q = ℓ := by rw [zmem Q (by omega) (by omega), ez, hQc]
  have hzC : z.mem (C + 1) = y.mem (C + 1) := hzf _ hcur1
  have hFA : G ≤ Q + 1 + ℓ + (e + 1) * A := by
    have hGF : G ≤ F + p * (d * d) * iAlloc m n d ℓ K := zF1
    rw [Nat.succ_mul]; omega
  have hcard := backSel_card_members (p := p) (d := d)
  rcases zres with ⟨zfl, hall⟩ | ⟨zfl, t₀, ht₀, hok, hbef, hP⟩
  · -- no candidate succeeded: the selection fails
    have hsel' : backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ [] = none := by
      rw [hsel, backwardSelect_succ_of_none B A₀ i cs fun t' ht' => hall t' (by rw [hcard] at ht'; exact ht')]
    have hz0 : z.regs fnd = z.regs zero := by rw [zfl, w_zero]
    wram_exec [hz0, w_one, w_cur, hzC, w_ee, hG]
    refine ⟨by unfold oTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => ?_, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hzQ a ha, by wram_simp; exact hzQc,
      Or.inr ⟨by wram_simp; exact w_zero, hsel'⟩⟩, by wram_simp⟩
    wram_simp
    exact w_regs q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  · -- the candidate `t₀` succeeded: the next suffix
    have h₀ : t₀ < FinEnum.card (Fin p × Fin d × Fin d) := by rw [hcard]; exact ht₀
    have hsel' : backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ [] =
        backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) (ℓ - (e + 1))
          (FinEnum.equiv.symm (⟨t₀, h₀⟩ : Fin (FinEnum.card (Fin p × Fin d × Fin d))) :: cs) := by
      rw [hsel, backwardSelect_succ_of_found B A₀ i cs h₀ hok hbef, show ℓ - (e + 1) = i by omega]
    have hz1 : z.regs fnd ≠ z.regs zero := by rw [zfl, w_zero]; decide
    wram_exec [hz1, w_one, w_cur, hzC, w_ee, hG]
    refine ⟨by unfold oTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => ?_, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hzQ a ha, by wram_simp; exact hzQc,
      Or.inl ⟨by wram_simp; exact w_flag, _, by rw [List.length_cons, hcslen], hsel', fun t' ht' => ?_, ?_⟩⟩,
      by wram_simp⟩
    · wram_simp
      exact w_regs q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
    · wram_simp
      rw [show ℓ - (e + 1) = i by omega]
      rcases t' with _ | t''
      · rw [Nat.add_zero, hP]
        simp only [List.getElem_cons_zero, Equiv.apply_symm_apply]
      · have ht'' : t'' < cs.length := by simp only [List.length_cons] at ht'; omega
        rw [zmem (Q + 1 + i + (t'' + 1)) (by omega) (by omega), ez,
          show Q + 1 + i + (t'' + 1) = Q + 1 + (i + 1) + t'' by omega, hbuf t'' ht'']
        simp only [List.getElem_cons_succ]
    · wram_simp
      rw [show ℓ - (e + 1) = i by omega]
      exact (hrest.mono_mem_list hzf).mono_list le_rfl

/-! ### The program -/

set_option maxHeartbeats 2000000 in
/-- **The backward selection on the word RAM.** For `w ≥ 2`, a family `B` of `p` rational `m × n` matrices at `pb`
(`RatFamAt`), `d` in `dd`, `A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ` at `pa` (`FMatAt`), its record `A0DataAt`
at `pq`, and a chain at `pt` of the lists `wongGens (ℓ - 1), …, wongGens 0` (newest first), all below the frontier
`f`, `ℓ` in `ell`, every entry of `A₀`, `B`, `δ`, `adj S` and of the lists `pathMapGens cs' (wongGens i)` and of their
preimage lists (`i + |cs'| ≤ ℓ`) of at most `K` bits, the radix in `beta`, `w / 2` in `half`, and the largest address
`f + alloc p m n d ℓ K` fitting a word, the program computes `backwardSelect bareiss A₀ (blowup B d) ℓ []`: the flag `1`
and the list `cs` at the address in `res` (`CsListAt`), or the flag `0`, within `time p m n d ℓ K` instructions; all new
cells lie in `[f, f + alloc p m n d ℓ K)`. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 202) {ℓ K f : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hell : x.regs ell = ℓ) (hB : RatFamAt w x.mem (x.regs pb) B f)
    (hA : FMatAt w x.mem (x.regs pa) A₀ f) (hQ : A0DataAt w x.mem (x.regs pq) A₀ f)
    (hT : ChainOf (FListP w) x.mem (x.regs pt)
      ((List.range ℓ).reverse.map (wongGens MaxMinorFinder.bareiss A₀ (blowup B d))) f)
    (hAb : ∀ a b, ratBits (A₀ a b) ≤ K) (hBb : ∀ g a b, ratBits (B g a b) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hPb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i'), ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i')).map (MaxMinorFinder.bareiss.pre A₀) ++
        MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + alloc p m n d ℓ K)) :
    ∃ y, ExecWithin w program x y (time p m n d ℓ K) ∧
      (match backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ [] with
        | some cs => y.regs flag = 1 ∧ CsListAt y.mem (y.regs res) cs (y.regs frontier)
        | none => y.regs flag = 0) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc p m n d ℓ K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pb = x.regs pb ∧ y.regs dd = d ∧
      y.regs pa = x.regs pa ∧ y.regs pq = x.regs pq ∧ y.regs pt = x.regs pt ∧ y.regs ell = ℓ := by
  obtain ⟨PB, hPB⟩ : ∃ q, x.regs pb = q := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ q, x.regs pq = q := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ q, x.regs pt = q := ⟨_, rfl⟩
  rw [hPB] at hB ⊢
  rw [hPA] at hA ⊢
  rw [hPQ] at hQ ⊢
  rw [hPT] at hT ⊢
  have hQ' := hQ
  obtain ⟨hPQf, hST, hDL, hAD, -⟩ := hQ'
  have hp : x.mem PB = p := hB.2.1
  have hPBf : PB < f := by have := hB.1; omega
  have hal : alloc p m n d ℓ K = ℓ * oAlloc p m n d ℓ K + ℓ + 1 + p * (d * d) + d * d := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := (fits_one (by omega)).of_le (by omega)
  have hfd : Fits w (d * d) := hfit.of_le (by omega)
  have hfpd : Fits w (p * (d * d)) := hfit.of_le (by omega)
  have hfq : Fits w (PQ + 1) := hfit.of_le (by omega)
  have hfq2 : Fits w (PQ + 1 + 1) := hfit.of_le (by omega)
  have hff : Fits w (f + 1) := hfit.of_le (by omega)
  have hffl : Fits w (f + 1 + ℓ) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPQ, hPB, hp, hdd, hf, hell, hPT]
  refine WP.name fun y₀ hy₀ => ?_
  have e_ee : y₀.regs ee = 0 := by subst hy₀; wram_simp
  have e_flag : y₀.regs flag = 1 := by subst hy₀; wram_simp
  have e_one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e_zero : y₀.regs zero = 0 := by subst hy₀; wram_simp
  have e_cur : y₀.regs cur = PT := by subst hy₀; wram_simp [hPT]
  have e_q0 : y₀.regs q0 = f := by subst hy₀; wram_simp [hf]
  have e_fr : y₀.regs frontier = f + 1 + ℓ := by subst hy₀; wram_simp [hf, hell]
  have e_ncard : y₀.regs ncard = p * (d * d) := by subst hy₀; wram_simp [hPB, hp, hdd]
  have e_cst : y₀.regs cst = x.mem PQ := by subst hy₀; wram_simp [hPQ]
  have e_cdl : y₀.regs cdl = x.mem (PQ + 1) := by subst hy₀; wram_simp [hPQ]
  have e_cad : y₀.regs cad = x.mem (PQ + 1 + 1) := by subst hy₀; wram_simp [hPQ]
  have e_r : ∀ q : Fin 202, q ≠ one → q ≠ zero → q ≠ cst → q ≠ t → q ≠ cdl → q ≠ cad → q ≠ ncard → q ≠ q0 →
      q ≠ frontier → q ≠ cur → q ≠ flag → q ≠ ee → y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂; subst hy₀; wram_simp
  have e_pb : y₀.regs pb = PB := by
    rw [e_r pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPB]
  have e_dd : y₀.regs dd = d := by
    rw [e_r dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hdd]
  have e_pa : y₀.regs pa = PA := by
    rw [e_r pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPA]
  have e_pq : y₀.regs pq = PQ := by
    rw [e_r pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPQ]
  have e_pt : y₀.regs pt = PT := by
    rw [e_r pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPT]
  have e_ell : y₀.regs ell = ℓ := by
    rw [e_r ell (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hell]
  have e_beta : y₀.regs beta = radix w := by
    rw [e_r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hbeta]
  have e_half : y₀.regs half = w / 2 := by
    rw [e_r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hhalf]
  have e_mem : ∀ a < f, y₀.mem a = x.mem a := by intro a ha; subst hy₀; wram_simp
  have e_Q : y₀.mem f = ℓ := by subst hy₀; wram_simp [hf, hell]
  have hI₀ : OInv w y₀ B A₀ ℓ f f (oAlloc p m n d ℓ K) (y₀.regs ee) y₀ := by
    rw [e_ee]
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, by rw [e_fr], by rw [e_fr]; omega, fun _ _ => rfl, e_Q,
      Or.inl ⟨e_flag, [], rfl, by rw [Nat.sub_zero], fun t' ht' => absurd ht' (Nat.not_lt_zero _), ?_⟩⟩
    rw [e_cur, Nat.sub_zero]
    exact hT.mono_mem_list e_mem
  obtain ⟨y, hrun, ⟨hregs, hF0, hF1, hmem, hQc, hres⟩, -⟩ := ExecWithin.loop_count (index := ee) (limit := ell)
    (N := ℓ) (T := oTime p m n d ℓ K) (body := obody) (OInv w y₀ B A₀ ℓ f f (oAlloc p m n d ℓ K))
    (fun z hz => by
      rw [hz.1 ell (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), e_ell])
    (obody_exec hw y₀ e_pb e_dd e_pa e_pq e_ell e_beta e_half e_one e_zero e_cst e_cdl e_cad e_ncard e_q0 le_rfl
      (hB.mono_mem e_mem) (hA.mono_mem e_mem) (hQ.mono_mem e_mem) (hST.mono_mem e_mem) (hDL.mono_mem e_mem)
      (hAD.mono_mem e_mem) hAb hBb hδb hadjb hPb hUb (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [e_ee, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have g : ∀ q : Fin 202, 175 ≤ q.val → q ≠ frontier → q ≠ flag → q ≠ ee → q ≠ cur → q ≠ tl → q ≠ pos → q ≠ nc →
      q ≠ cand → q ≠ fnd → q ≠ t → y.regs q = y₀.regs q := hregs
  have y_q0 : y.regs q0 = f := by
    rw [g q0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_q0]
  obtain ⟨G, hG⟩ : ∃ G, y.regs frontier = G := ⟨_, rfl⟩
  rw [hG] at hF0 hF1
  wram_exec [y_q0]
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem a ha, e_mem a ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hres with ⟨hfl, cs, hcslen, hsel, hbuf, -⟩ | ⟨hfl, hnone⟩
    · rw [Nat.sub_self] at hsel hbuf
      have hsome : backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ [] = some cs := by
        rw [hsel]; rfl
      rw [hsome]
      refine ⟨by wram_simp; exact hfl, ?_⟩
      wram_simp
      refine ⟨by omega, by rw [hQc, hcslen], fun t' ht' => ?_⟩
      rw [show f + 1 + t' = f + 1 + 0 + t' by omega]
      exact hbuf t' ht'
    · rw [hnone]
      wram_simp
      exact hfl
  · wram_simp
    rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_beta]
  · wram_simp
    rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_half]
  · wram_simp
    rw [g pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_pb]
  · wram_simp
    rw [g dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_dd]
  · wram_simp
    rw [g pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_pa]
  · wram_simp
    rw [g pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_pq]
  · wram_simp
    rw [g pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_pt]
  · wram_simp
    rw [g ell (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e_ell]

/-- **The backward selection on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 202 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {ℓ K f : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hdd : x.regs (g dd) = d) (hell : x.regs (g ell) = ℓ) (hB : RatFamAt w x.mem (x.regs (g pb)) B f)
    (hA : FMatAt w x.mem (x.regs (g pa)) A₀ f) (hQ : A0DataAt w x.mem (x.regs (g pq)) A₀ f)
    (hT : ChainOf (FListP w) x.mem (x.regs (g pt))
      ((List.range ℓ).reverse.map (wongGens MaxMinorFinder.bareiss A₀ (blowup B d))) f)
    (hAb : ∀ a b, ratBits (A₀ a b) ≤ K) (hBb : ∀ g a b, ratBits (B g a b) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hPb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i'), ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i')).map (MaxMinorFinder.bareiss.pre A₀) ++
        MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + alloc p m n d ℓ K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p m n d ℓ K) ∧
      (match backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) ℓ [] with
        | some cs => y.regs (g flag) = 1 ∧ CsListAt y.mem (y.regs (g res)) cs (y.regs (g frontier))
        | none => y.regs (g flag) = 0) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc p m n d ℓ K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pb) = x.regs (g pb) ∧ y.regs (g dd) = d ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pq) = x.regs (g pq) ∧ y.regs (g pt) = x.regs (g pt) ∧
      y.regs (g ell) = ℓ ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hell hB hA hQ hT hAb hBb hδb hadjb hPb hUb
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end BackSelW

end ShortestVectorLIP.WordRAM.IqsW
