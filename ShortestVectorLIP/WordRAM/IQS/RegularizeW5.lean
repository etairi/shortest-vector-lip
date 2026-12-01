import ShortestVectorLIP.WordRAM.IQS.RegularizeW4

/-!
# [IQS18] on the word RAM, VIII (continued): one round of the window loop

`RegularizeW.round_exec`: one round of the window loop (`RegularizeW.body`) computes `iqsWindowRound` (`FormsFWin.lean`)
from the masks and coefficients of the round: on a result (`inl`) it writes the coefficients and the optional window and
stops the loop; otherwise (`inr`) it holds the masks and coefficients of the next round and counts one more round. It
proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace RegularizeW

/-! ### The cases of a round at Level F -/

section Round

variable {p m n d r : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (aR : Fin m → Bool) (aC : Fin n → Bool)
  (X : Fin p → Matrix (Fin d) (Fin d) ℚ)

/-- A round without a minor returns the rounded coefficients and no window. -/
theorem iqsWindowRound_of_none
    (h : iqsSizedMinor MaxMinorFinder.bareiss (blowupMatrix (iqsMask aR aC B)
      (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X)) (r * d) = none) :
    iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X =
      .inl (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X, none) := by
  simp only [iqsWindowRound, h]

/-- A round with a minor whose columns meet a partial block deletes the first one. -/
theorem iqsWindowRound_of_col {I : Fin (r * d) → Fin m × Fin d} {J : Fin (r * d) → Fin n × Fin d} {b : Fin n}
    (h : iqsSizedMinor MaxMinorFinder.bareiss (blowupMatrix (iqsMask aR aC B)
      (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X)) (r * d) = some (I, J))
    (hb : (List.finRange n).find? (iqsPartial J) = some b) :
    iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X =
      .inr (aR, Function.update aC b false, roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X) := by
  simp only [iqsWindowRound, h, hb]

/-- A round with a minor whose columns meet no partial block, but whose rows do, deletes the first partial block
row. -/
theorem iqsWindowRound_of_row {I : Fin (r * d) → Fin m × Fin d} {J : Fin (r * d) → Fin n × Fin d} {a : Fin m}
    (h : iqsSizedMinor MaxMinorFinder.bareiss (blowupMatrix (iqsMask aR aC B)
      (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X)) (r * d) = some (I, J))
    (hb : (List.finRange n).find? (iqsPartial J) = none) (ha : (List.finRange m).find? (iqsPartial I) = some a) :
    iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X =
      .inr (Function.update aR a false, aC, roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X) := by
  simp only [iqsWindowRound, h, hb, ha]

/-- A round with a minor meeting no partial block returns the rounded coefficients and the window of the blocks. -/
theorem iqsWindowRound_of_win {I : Fin (r * d) → Fin m × Fin d} {J : Fin (r * d) → Fin n × Fin d}
    (h : iqsSizedMinor MaxMinorFinder.bareiss (blowupMatrix (iqsMask aR aC B)
      (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X)) (r * d) = some (I, J))
    (hb : (List.finRange n).find? (iqsPartial J) = none) (ha : (List.finRange m).find? (iqsPartial I) = none) :
    iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X =
      .inl (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X, iqsWindowOf I J) := by
  simp only [iqsWindowRound, h, hb, ha]

end Round

/-! ### One round on the word RAM -/

/-- The registers `≥ 384` written by a round. -/
def roundRegs : List (Fin 448) := frontRegs ++ someRegs

/-- A register outside `roundRegs` is outside `frontRegs` and `someRegs`. -/
theorem roundRegs_split {q : Fin 448} (h : q ∉ roundRegs) : q ∉ frontRegs ∧ q ∉ someRegs := by
  rw [roundRegs, List.mem_append, not_or] at h
  exact h

/-- A register outside `someRegs` is none of the registers written by `noneCode`. -/
theorem ne_of_not_mem_someRegs {q : Fin 448} (h : q ∉ someRegs) :
    q ≠ qw ∧ q ≠ rgFrontier ∧ q ≠ t ∧ q ≠ rgRes ∧ q ≠ rgWin ∧ q ≠ done ∧ q ≠ cnt := by
  simp only [someRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, h12, h13, -, -, -, h17, h18, h19, h20⟩ := h
  exact ⟨h13, h12, h1, h18, h19, h20, h17⟩

set_option maxHeartbeats 16000000 in
/-- **One round of the window loop.** For the family `B` at `rgPb`, the masks `aR`, `aC` at `pR`, `pC` and the
coefficients `X` at `pXc`, all below the frontier `F`, with `IqsFracBound B h` and `IqsFracBound X (h + r + d)`, the
round computes `iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X` within `roundTime RU SM p m n d r h` instructions
and cells: on `inl res` it writes the coefficients `res.1` (at `rgRes`) and the window `res.2` (at `rgWin`), sets
`done` and the counter to `L` (`lim`); on `inr st` it holds the masks `st.1`, `st.2.1` at `pR`, `pC` and the
coefficients `st.2.2` (of size `h + r + d`) at `pXc`, and counts one more round. -/
theorem round_exec (RU : RoundUpRankSpec) (SM : SizedMinorSpec) {w : ℕ} (hw : 2 ≤ w) (y : Data 448)
    {p m n d r h F PB AR AC PX j L : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {aR : Fin m → Bool}
    {aC : Fin n → Bool} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hbeta : y.regs rgBeta = radix w) (hhalf : y.regs rgHalf = w / 2) (hf : y.regs rgFrontier = F)
    (hpb : y.regs rgPb = PB) (hd : y.regs rgD = d) (hr : y.regs rgR = r) (hpr : y.regs pR = AR)
    (hpc : y.regs pC = AC) (hpx : y.regs pXc = PX) (hrd : y.regs rd = r * d) (hmm : y.regs mm = m)
    (hnn : y.regs nn = n) (hone : y.regs one = 1) (hthree : y.regs three = 3) (hlim : y.regs lim = L)
    (hcnt : y.regs cnt = j)
    (hB : RatFamAt w y.mem PB B F) (hR : MaskAt y.mem AR aR F) (hC : MaskAt y.mem AC aC F)
    (hX : RatFamAt w y.mem PX X F) (hBs : IqsFracBound B h) (hXs : IqsFracBound X (h + r + d))
    (hfit : Fits w (F + roundTime RU SM p m n d r h)) (hfj : Fits w (j + 1)) :
    ∃ z, ExecWithin w (body RU.program SM.program) y z (roundTime RU SM p m n d r h) ∧
      (∀ res, iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X = .inl res →
        RatFamAt w z.mem (z.regs rgRes) res.1 (z.regs rgFrontier) ∧
        OptWindowAt z.mem (z.regs rgWin) res.2 (z.regs rgFrontier) ∧ z.regs done = 1 ∧ z.regs cnt = L) ∧
      (∀ st, iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X = .inr st →
        MaskAt z.mem (z.regs pR) st.1 (z.regs rgFrontier) ∧ MaskAt z.mem (z.regs pC) st.2.1 (z.regs rgFrontier) ∧
        RatFamAt w z.mem (z.regs pXc) st.2.2 (z.regs rgFrontier) ∧ IqsFracBound st.2.2 (h + r + d) ∧
        z.regs done = y.regs done ∧ z.regs cnt = j + 1) ∧
      F ≤ z.regs rgFrontier ∧ z.regs rgFrontier ≤ F + roundTime RU SM p m n d r h ∧
      (∀ a < F, z.mem a = y.mem a) ∧ ∀ q : Fin 448, 384 ≤ q.val → q ∉ roundRegs → z.regs q = y.regs q := by
  obtain ⟨-, -, -, hXns, -⟩ := front_bounds (r := r) aR aC X hBs
  have hRT : roundTime RU SM p m n d r h = frontTime RU SM p m n d r h + backTime m n d r := rfl
  have hback : someTime m n d r + 1 ≤ backTime m n d r := by unfold someTime backTime; omega
  have hback' : someAlloc m n d ≤ backTime m n d r := by unfold someAlloc backTime; omega
  have hb12 : 12 ≤ backTime m n d r := by unfold backTime; omega
  obtain ⟨TF, hTF⟩ : ∃ T, frontTime RU SM p m n d r h = T := ⟨_, rfl⟩
  obtain ⟨TK, hTK⟩ : ∃ T, backTime m n d r = T := ⟨_, rfl⟩
  obtain ⟨TS, hTS⟩ : ∃ T, someTime m n d r = T := ⟨_, rfl⟩
  obtain ⟨TA, hTA⟩ : ∃ T, someAlloc m n d = T := ⟨_, rfl⟩
  rw [hTK, hTS] at hback
  rw [hTK, hTA] at hback'
  rw [hTK] at hb12
  rw [hRT, hTF, hTK] at hfit ⊢
  obtain ⟨y₁, hrun₁, hXn₁, hS₁, hflg₁, hF₁a, hF₁b, hm₁, hk₁⟩ :=
    front_exec RU SM hw y hbeta hhalf hf hpb hd hr hpr hpc hpx hrd hB hR hC hX hBs hXs
      (hfit.of_le (by rw [hTF]; omega))
  rw [hTF] at hrun₁ hF₁b
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs rgFrontier = v := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ v, y₁.regs pSm = v := ⟨_, rfl⟩
  obtain ⟨PXn, hPXn⟩ : ∃ v, y₁.regs pXn = v := ⟨_, rfl⟩
  rw [hF₁, hPS] at hS₁
  rw [hF₁, hPXn] at hXn₁
  rw [hPS] at hflg₁
  rw [hF₁] at hF₁a hF₁b
  have kf : ∀ q : Fin 448, q ∉ frontRegs → 384 ≤ q.val → y₁.regs q = y.regs q := fun q hn hq => hk₁ q hq hn
  have y₁one : y₁.regs one = 1 := by rw [kf one (by decide) (by decide), hone]
  have y₁three : y₁.regs three = 3 := by rw [kf three (by decide) (by decide), hthree]
  have y₁lim : y₁.regs lim = L := by rw [kf lim (by decide) (by decide), hlim]
  have y₁cnt : y₁.regs cnt = j := by rw [kf cnt (by decide) (by decide), hcnt]
  have y₁pr : y₁.regs pR = AR := by rw [kf pR (by decide) (by decide), hpr]
  have y₁pc : y₁.regs pC = AC := by rw [kf pC (by decide) (by decide), hpc]
  have y₁m : y₁.regs mm = m := by rw [kf mm (by decide) (by decide), hmm]
  have y₁n : y₁.regs nn = n := by rw [kf nn (by decide) (by decide), hnn]
  have y₁d : y₁.regs rgD = d := by rw [kf rgD (by decide) (by decide), hd]
  have y₁r : y₁.regs rgR = r := by rw [kf rgR (by decide) (by decide), hr]
  have y₁rd : y₁.regs rd = r * d := by rw [kf rd (by decide) (by decide), hrd]
  have y₁done : y₁.regs done = y.regs done := kf done (by decide) (by decide)
  have hR₁ : MaskAt y₁.mem AR aR F₁ := (hR.mono_mem hm₁).mono hF₁a
  have hC₁ : MaskAt y₁.mem AC aC F₁ := (hC.mono_mem hm₁).mono hF₁a
  unfold body
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hrun₁ ?_)
  cases hso : iqsSizedMinor MaxMinorFinder.bareiss (blowupMatrix (iqsMask aR aC B)
      (roundUpRank MaxMinorFinder.bareiss (iqsMask aR aC B) d r X)) (r * d) with
  | none =>
    rw [hso] at hS₁
    obtain ⟨hPS₂, hPS₀⟩ := hS₁
    have hflg : y₁.regs flg = 0 := by rw [hflg₁, hPS₀]
    have hround := iqsWindowRound_of_none B aR aC X hso
    wram_exec [hflg, y₁one]
    refine WP.name fun y₂ hy₂ => ?_
    have k₂ : ∀ q, y₂.regs q = y₁.regs q := by intro q; subst hy₂; rfl
    have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
    wram_call (noneCode_exec y₂ (F := F₁) (L := L) (by rw [k₂]; exact hF₁) (by rw [k₂]; exact y₁three)
      (by rw [k₂]; exact y₁one) (by rw [k₂]; exact y₁lim) (hfit.of_le (by omega)))
      with z ⟨hFz, hresz, hwinz, hmz0, hmz, hdz, hcz, hkz⟩
    refine ⟨by omega, fun res hres => ?_, fun st hst => ?_, by omega, by omega, fun a ha => ?_,
      fun q hq hn => ?_⟩
    · rw [hround] at hres
      have hres' := Sum.inl.inj hres
      subst hres'
      refine ⟨?_, ?_, hdz, hcz⟩
      · rw [hresz, k₂, hPXn, hFz]
        exact (hXn₁.mono_mem fun c hc => by rw [hmz c (by omega), em₂]).mono (by omega)
      · rw [hwinz, hFz]
        exact ⟨by omega, hmz0⟩
    · rw [hround] at hst
      exact nomatch hst
    · rw [hmz a (by omega), em₂, hm₁ a ha]
    · obtain ⟨hnf, hns⟩ := roundRegs_split hn
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := ne_of_not_mem_someRegs hns
      rw [hkz q n₁ n₂ n₃ n₄ n₅ n₆ n₇, k₂, kf q hnf hq]
  | some IJ =>
    obtain ⟨I, J⟩ := IJ
    rw [hso] at hS₁
    have hPS₁ : y₁.mem PS = 1 := hS₁.2.1
    have hflg : y₁.regs flg = 1 := by rw [hflg₁, hPS₁]
    wram_exec [hflg, y₁one]
    refine WP.name fun y₂ hy₂ => ?_
    have k₂ : ∀ q, y₂.regs q = y₁.regs q := by intro q; subst hy₂; rfl
    have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
    wram_call (some_exec hw y₂ (m := m) (n := n) (d := d) (r := r) (F := F₁) (j := j) (L := L) (PS := PS)
      (AR := AR) (AC := AC) (I := I) (J := J) (aR := aR) (aC := aC)
      (by rw [k₂]; exact hF₁) (by rw [k₂]; exact hPS) (by rw [em₂]; exact hS₁) (by rw [k₂]; exact y₁pr)
      (by rw [k₂]; exact y₁pc) (by rw [em₂]; exact hR₁) (by rw [em₂]; exact hC₁) (by rw [k₂]; exact y₁m)
      (by rw [k₂]; exact y₁n) (by rw [k₂]; exact y₁d) (by rw [k₂]; exact y₁r) (by rw [k₂]; exact y₁rd)
      (by rw [k₂]; exact y₁one) (by rw [k₂]; exact y₁three) (by rw [k₂]; exact y₁lim) (by rw [k₂]; exact y₁cnt)
      (hfit.of_le (by rw [hTA]; omega)) hfj)
      with z ⟨hcase, hFza, hFzb, hmz, hkz⟩
    rw [hTA] at hFzb
    have hmz' : ∀ c < F₁, z.mem c = y₁.mem c := fun c hc => by rw [hmz c hc, em₂]
    refine ⟨by rw [hTS]; omega, fun res hres => ?_, fun st hst => ?_, by omega, by omega, fun a ha => ?_,
      fun q hq hn => ?_⟩
    · rcases hcase with ⟨b, hb, -⟩ | ⟨hb, a, ha, -⟩ | ⟨hb, ha, hresz, hwinz, hdz, hcz⟩
      · rw [iqsWindowRound_of_col B aR aC X hso hb] at hres
        exact nomatch hres
      · rw [iqsWindowRound_of_row B aR aC X hso hb ha] at hres
        exact nomatch hres
      · rw [iqsWindowRound_of_win B aR aC X hso hb ha] at hres
        have hres' := Sum.inl.inj hres
        subst hres'
        refine ⟨?_, hwinz, hdz, hcz⟩
        rw [hresz, k₂, hPXn]
        exact (hXn₁.mono_mem hmz').mono hFza
    · rcases hcase with ⟨b, hb, hCz, hprz, hxz, hcz, hdz⟩ | ⟨hb, a, ha, hRz, hpcz, hxz, hcz, hdz⟩ |
        ⟨hb, ha, -⟩
      · rw [iqsWindowRound_of_col B aR aC X hso hb] at hst
        have hst' := Sum.inr.inj hst
        subst hst'
        refine ⟨?_, hCz, ?_, hXns, ?_, hcz⟩
        · rw [hprz]
          exact (hR₁.mono_mem hmz').mono hFza
        · rw [hxz, k₂, hPXn]
          exact (hXn₁.mono_mem hmz').mono hFza
        · rw [hdz, k₂, y₁done]
      · rw [iqsWindowRound_of_row B aR aC X hso hb ha] at hst
        have hst' := Sum.inr.inj hst
        subst hst'
        refine ⟨hRz, ?_, ?_, hXns, ?_, hcz⟩
        · rw [hpcz]
          exact (hC₁.mono_mem hmz').mono hFza
        · rw [hxz, k₂, hPXn]
          exact (hXn₁.mono_mem hmz').mono hFza
        · rw [hdz, k₂, y₁done]
      · rw [iqsWindowRound_of_win B aR aC X hso hb ha] at hst
        exact nomatch hst
    · rw [hmz a (by omega), em₂, hm₁ a ha]
    · obtain ⟨hnf, hns⟩ := roundRegs_split hn
      rw [hkz q hq hns, k₂, kf q hnf hq]

end RegularizeW

end ShortestVectorLIP.WordRAM.IqsW
